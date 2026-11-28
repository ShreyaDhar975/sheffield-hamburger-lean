import SheffieldHamburger.All

/-!
Verification script (run from `SheffieldHamburger/`: `lake env lean ../tools/verify.lean`).
For each of the 133 theorems listed in `tools/theorem_names.txt` (first column) it
* writes the pretty-printed type (and a structural hash of the type) to `types_after.txt`,
* computes the axioms it depends on and reports any axiom other than
  `propext`, `Classical.choice`, `Quot.sound` (in particular `sorryAx`).
It also checks that the project contains no constant in namespace `Sheffield.Proved` with the
name of one of the 133 theorems.
It then does the same axiom check for the further headline theorems in
`tools/extra_theorem_names.txt` (`encodeClass_bijective`, the global forms of T1 and R1),
writing their types to `types_extra.txt`.

Note: the pretty-printed types omit explicit measurable-space arguments, e.g. `Sheffield.wald`
prints `MeasurableSet {ω | T ω ≤ n}` for the source's `MeasurableSet[ltFiltration Z hZ n] …`
(a stopping-time condition). Read statements in the Lean source, not only in the dump.
-/

open Lean Meta Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let lines ← IO.FS.lines "../tools/theorem_names.txt"
  let names := (lines.filterMap fun l =>
    match (l.splitOn " ").head? with
    | some s => if s.isEmpty || s.startsWith "#" then none else some (`Sheffield ++ s.toName)
    | none => none).qsort (·.toString < ·.toString)
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut out := ""
  let mut bad : Nat := 0
  let mut axCount : Std.HashMap String Nat := {}
  for n in names do
    let some ci := env.find? n
      | do logError m!"missing theorem {n}"; bad := bad + 1; continue
    unless ci.isThm do logError m!"{n} is not a theorem"
    let fmt ← liftTermElabM <| ppExpr ci.type
    out := out ++ s!"{n} : {fmt.pretty 1000000} -- hash {ci.type.hash}\n"
    let axs ← collectAxioms n
    let key := toString (axs.qsort (·.toString < ·.toString)).toList
    axCount := axCount.insert key (axCount.getD key 0 + 1)
    for a in axs do
      unless ok.contains a do
        logError m!"{n} depends on axiom {a}"
        bad := bad + 1
    if (env.find? (`Sheffield.Proved ++ n.replacePrefix `Sheffield .anonymous)).isSome then
      logError m!"duplicate copy Sheffield.Proved.{n}"
  IO.FS.writeFile "types_after.txt" out
  logInfo m!"{names.size} theorems checked, {bad} problems; axiom sets: {axCount.toList}"

/-! The further headline theorems of `tools/extra_theorem_names.txt` (fully qualified names):
same axiom check; types written to `types_extra.txt`. -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let lines ← IO.FS.lines "../tools/extra_theorem_names.txt"
  let names := lines.filterMap fun l =>
    match (l.splitOn " ").head? with
    | some s => if s.isEmpty || s.startsWith "#" then none else some s.toName
    | none => none
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut out := ""
  let mut bad : Nat := 0
  for n in names do
    let some ci := env.find? n
      | do logError m!"missing theorem {n}"; bad := bad + 1; continue
    unless ci.isThm do logError m!"{n} is not a theorem"
    let fmt ← liftTermElabM <| ppExpr ci.type
    out := out ++ s!"{n} : {fmt.pretty 1000000} -- hash {ci.type.hash}\n"
    for a in ← collectAxioms n do
      unless ok.contains a do
        logError m!"{n} depends on axiom {a}"
        bad := bad + 1
  IO.FS.writeFile "types_extra.txt" out
  logInfo m!"{names.size} extra theorems checked, {bad} problems"
