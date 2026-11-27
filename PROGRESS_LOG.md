# Statements not fully formalized (running list)

Status legend: STATED = precise Lean statement exists, proof is `sorry` or depends on explicit hypotheses. NOT STATED = no Lean statement yet.
This list is provisional (from the blueprint's difficulty ratings, before any proving). It will be finalized at the end of the run with the actual outcome for every statement, and the reason (budget, missing Mathlib infrastructure, or error in the paper).

## Expected to be unproved: missing infrastructure
- T1 (Theorem 1, Brownian limit): needs Donsker-type convergence in C[0,T], tightness, Gaussian characterization. Not in Mathlib.
- R1 (generalization remark): not proved in the paper itself.
- L16 (tightness lemma): Bessel-3 / h-transform / Radon-Nikodym sketch.
- L2, and the p > 1/2 half of L1: depend on L16.
- P4 (bottleneck proposition): needs Markov-chain renewal theory, absent from Mathlib.
- U8-U12 (planar maps, tree/dual tree, Mullin and generalized bijections, statistics table): Mathlib has no planar maps. Only the word-side counting parts can be proved.
- U14, U15 (subexponential return, infinite-volume FK limit): depend on T1 and Cramer/Sanov-type results.

## Expected to be hard / at risk under the budget
- P2 (all matched a.s.): needs a shift-invariant 0-1 law.
- L4, L5, L6, L7, L9 (conditional part), L11, L13, L14, L15, V5, U5, U6: long probabilistic arguments. L13 and L16 are only sketches in the paper.

## Source errors found in the paper (corrected in the Lean statements)
- l.687 (L12): exponent should be e^{-C_2 a}, not e^{-C_2 n}.
- L4: condition on Z_1..Z_n not Z_1..Z_k; delta^{k-1} should be (1-delta)^{k-1}; beta should be (b+c)/c.
- l.506: R_0 should be 0, not -1.
- l.507-508: index j used where m is meant.

---
## Progress log (verified by independent compile + `#print axioms`, statements diffed mechanically against Statements.lean)
As of this update: 38 of the 62 stated theorems are proved (only propext, Classical.choice, Quot.sound; no sorry), in `SheffieldHamburger/Proofs/`:
- Reduction.lean (13): P1 (all 6), U1 (all 3), P3 list version, U2 (isMatch_iff_finMatch, isMatch_unique, isMatch_iff_cases).
- Martingales.lean (2): L3 `wald`, L10 `martingalebound`.
- Stacks.lean (4): L8 `monotonicity`, L9 core `dis_change_le_two`, L12a `wordlength_det_stack`, `wordlength_det`.
- Words.lean (18): U10a (2), V1 (2), U4a,b (2), isMatch_congr, isMatch_unique_left, P3 on Z, D1 (7), measurePreserving swap and shift (2).
- FosterLyapunov.lean (1): L4 `foster_lyapunov` (independence, identical distribution and 0<C hypotheses turned out unnecessary).
In progress: Jtime_finite_ae, V2, V3, V4 (Variance.lean).
Note: `segIdx` is duplicated as `Sheffield.Proved.segIdx` in Words.lean (same text as Statements.lean); to be merged at the final assembly step.

### Update: Variance.lean verified
43 of 62 stated theorems proved and verified (independent compile, axioms = propext/Classical.choice/Quot.sound, statements diffed against Statements.lean with 0 mismatches).
Added (Variance.lean, 5): `Jtime_finite_ae`, V2 `chi_mem_Icc`, V3 `chi_eq_two_iff`, V4 `integral_disSeg_J`, `tailD_tendsto_of_chi_eq_two`.
In progress: V5/V6 (VarianceChain.lean), L9 conditional/L11/L12/L14 (Tails.lean), P2 and U4c (AllMatched.lean).

### Update: VarianceChain.lean and AllMatched.lean verified
52 of 62 stated theorems proved and verified (independent compile; axioms = propext/Classical.choice/Quot.sound only; statement diff against Statements.lean: 0 mismatches).
Added: V5 `integral_disc_mul_disSeg_J`, `tendsto_integral_disc_mul_disSeg`; V6 `var_of_tailD`, `p12`, `chivalue`; P2 `allmatched` (proved with a tail-event argument and Kolmogorov 0-1, no shift-invariant 0-1 law needed); U4c `lintegral_Ktime`.
In progress: Tails.lean (L9 conditional, L11, L12, L14).

### Update: Tails.lean verified (and a count correction)
54 of 62 stated theorems proved and verified (independent compile; standard axioms only; 0 sorry/axiom in all proof files; statement diff: 0 mismatches).
Correction: the "52" in the previous update was computed by name matching while Tails.lean already existed, so it included `condexpbound` and `condexpbound_C` before they were independently compiled. All 54 are now verified.
Added: L9 `condexpbound`, `condexpbound_C`; L11 `translateprob`; L12 `wordlength`.

Remaining 8 stated theorems with no proof:
- `zerovariancemeansmaximumdnsmall` (L14): needs the infinite-past stack as a valid EStack (U3), the identity linking Dwalk increments to a stack run, and independence of the stack from the future.
- `expEfinite` (L5), `chinot2zerovariance` (L13), `half_le_of_expE_finite` (L15): need the iid-blocks-at-stopping-times infrastructure (U5, U6, L6, L7).
- `distightness` (L16), `chigives` (L2), `pchivariance` (L1): L16 needs the Bessel-3 / conditioned-walk tightness argument; L2, L1 depend on it.
- `brownianlimit` (T1): needs Donsker-type convergence.

### Update: Statements2.lean written; Easy2.lean and InfStacks.lean verified
Statements2.lean adds 44 more precise statements (U3, U5, U6, L6, L7, P4, R1, U8-U12 via combinatorial maps, U13, U14, U15). Total stated: 106 (62 + 44).
Verified proved (compile + axioms; statement diff against Statements and Statements2 shows no mismatch for the main theorems): 54 + 14 = 68.
Added: Easy2 (8): p_eq_iff_sqrt_q, sqrt_pow_eq_rpow, count_ordH_reduce_append, no_flex_at_left_record, record_blocks_eq, deltahm, prob_segment_eq, fk_weight_word. InfStacks (6): window_burgers_eq_pastStack, window_orders_eq_futureQueue, window_stacks_monotone, infinite_stacks_ae, pastStack_limit, futureQueue_limit.
L14 (`zerovariancemeansmaximumdnsmall`): proved only conditionally, as `zerovariancemeansmaximumdnsmall_of_translateprob` with the (already proved) `translateprob` as hypothesis. The verbatim theorem is blocked only by a name clash between Stacks.lean/Reduction.lean (`inv_step`) and Words.lean/Tails.lean (`flatMap_single`, `segment_length`): needs a rename, then one line.
Faithfulness issues found while stating Statements2 (each marked in the file): U12 table rows for #comp(T) and #comp(T') are swapped in the paper (brute-force verified for n<=3); U13 map form uses #F = loops - 1; U6 typo fixes; planar maps are modelled as combinatorial maps; not stated: the U9 triangulation claim and the l.814 explored-region claim.

### Update: Maps.lean verified (planar maps via combinatorial maps)
81 of 106 stated theorems verified (68 + 13). Added (Maps.lean, 13): quad_isPlanar, quad_injective, quad_surjective (U8); dual_isPlanar, dual_spanningTree, tour_single_cycle (U9); mullinWord_spec, mullinWord_match_iff, mullinWord_injective, mullinWord_surjective (U10); encodes_spanningTree, encodes_injective, encodes_surjective (U11). Standard axioms only; 0 sorry; statements identical to Statements2.lean.
Still open in Section 4: encodes_existsUnique (U11a), encodes_statistics (U12), and fk_weight_map (needs those). Agent resumed on U11a and U12.

### Update: Blocks.lean, L14 verified; name clashes fixed
91 of 106 stated theorems verified. Added: Blocks.lean (9): record_times_finite_ae, Eright_one_eq_excursion, excursion_decomposition (U5), LR/O/B/LH/RH_blocks_iid (U6), expEfinite (L5); and L14 `zerovariancemeansmaximumdnsmall` verbatim (Proofs/L14.lean: conditional theorem + proved translateprob).
Name clashes removed by renaming helpers (Stacks: inv_step -> stk_inv_step; Tails: flatMap_single -> tl_flatMap_single, segment_length -> tl_segment_length). Stacks and Tails oleans rebuilt.

### Update: encodes_statistics verified
92 of 106 stated theorems verified. Added: `encodes_statistics` (U12, corrected table). Also proved (not counted as a statement): `encodes_existsUnique_of_spanningTree` (U11a only when T is a spanning tree).
Still open: `encodes_existsUnique` (U11a) for arbitrary edge-closed T: needs the paper's loop-merging construction (l.830-846), existence and canonicity. `fk_weight_map` depends on it.

### Update: U11a and fk_weight_map verified
94 of 106 stated theorems verified. Added: `encodes_existsUnique` (U11a, induction on loops with a canonical flipped edge), `fk_weight_map` (U13c). All of Section 4 (U8-U13, as combinatorial maps) is now proved. Standard axioms only; 0 sorry in Maps.lean (4858 lines).
Plan for the remaining 12 is in hard_plans.md (L16 elementary route; T1 without Donsker; U14/U15 elementary; P4 longest).

### Update: L16 verified
95 of 106 stated theorems verified. Added: `distightness` (L16) and the stronger `distightness'` (Var D_n = o(n) alone implies tailD -> 0; chi != 2 not needed). Proved by an elementary route (killed simple random walk moment identities + window counting using L14), replacing the paper's Bessel-3 sketch. Standard axioms only.
Remaining open (11): chinot2zerovariance (L13), chigives (L2), pchivariance (L1), half_le_of_expE_finite (L15), finiteexpectationequivalence (L6), stackfraction (L7), bottleneck_finite (P4), brownianlimit (T1), generalization (R1), logprobtozero (U14), infinite_volume_limit (U15). L6, L7, L15 and U14, U15 are in progress.

### Update: U14 and U15 verified
97 of 106 stated theorems verified. Added: `logprobtozero` (U14, lower bound exp(-C sqrt N) via L12) and `infinite_volume_limit` (U15, Hoeffding on residue classes; no Cramer/Sanov). Standard axioms only.
Remaining open (9): L6 `finiteexpectationequivalence`, L7 `stackfraction`, L15 `half_le_of_expE_finite` (agent running); L13 `chinot2zerovariance`, L2 `chigives`, L1 `pchivariance` (wait on L6/L7); T1 `brownianlimit` (agent started), R1 `generalization`; P4 `bottleneck_finite`.
Known name clashes for the final single-module assembly: Easy2 vs Tails both declare `Sheffield.Proved.cntW_append`; Words vs InfStacks/others share some helper names (InfStacks and Subexp copy lemmas into private namespaces).

### Update: T1 progress (not yet proved)
Brownian.lean (about 1600 lines) proves, sorry-free: tightness criterion in C([-T,T],R^2) (Arzela-Ascoli + Prokhorov), finite-dimensional laws determine a measure on C(K,E), characteristic-function Taylor/product bounds, block independence, increment law of the limit path (`T1_charFun_bm`), measurability, `T1_tight` (from the proved `Sheffield.Proved.wordlength`), and the assembly `brownianlimit_of_tight_charFun`. `BrownianS7.lean` proves S7 (`S7_burgerless_proved`: sqrt(k) P(J>k) -> 0 when chi=2; verified). T1_EF_small then follows from it.
Still open for T1 (verbatim `brownianlimit`): `T1_charFun_walk` (finite-dimensional limits of the walk; agent running) and L1 `pchivariance` (via the L13 chain; agent running). 
Also running: P4 (Bottleneck.lean).
Note: the paper's step "infinitely divisible + finite variance + mean zero => Gaussian" (l.754) is false as stated (centred Poisson); the Lean proof uses a third-moment bound instead.

### Update: Fractions.lean and Fractions2.lean verified
103 of 106 stated theorems verified. Added: `finiteexpectationequivalence` (L6), `stackfraction` (L7), `chinot2zerovariance` (L13), `half_le_of_expE_finite` (L15), `chigives` (L2), `pchivariance` (L1). Standard axioms only; no sorry in either file.
L13 was proved with a repaired argument (a deterministic one-type lemma replaces the paper's gap); the paper's own argument for L6 (4),(5)=>(1) was wrong (machine-checked counterexample in Proofs/PaperErrors.lean: X(-3..0) = H c C c; the simpler X(-1)X(0)=Cc does NOT work) and was replaced by a Wald argument.
Remaining open (3): T1 `brownianlimit` (needs `T1_charFun_walk`; L1 and S7 now available), R1 `generalization` (follows T1), P4 `bottleneck_finite` (agent running).

### Update: T1 (the main theorem) verified
104 of 106 stated theorems verified. Added: `brownianlimit` (T1, verbatim, Proofs/FinalT1.lean). Standard axioms only; no sorry in Brownian.lean, BrownianS7.lean, BrownianWalk.lean, FinalT1.lean.
Route: tightness in C([-T,T],R^2) from the proved L12 + Arzela-Ascoli + Prokhorov; limit-path characteristic function; fdd limits of the walk via a uniform-grid block argument (no Donsker, no martingale CLT) using the proved L1, L12 and S7. Brownian.lean was refactored so that S7 and the walk limit are hypotheses of `brownianlimit_of_inputs`, discharged in FinalT1.lean.
Remaining open (2): R1 `generalization` (follows T1 machinery), P4 `bottleneck_finite` (agent running).

### Update: P4 verified
105 of 106 stated theorems verified. Added: `bottleneck_finite` (P4, Proofs/Bottleneck.lean, about 2700 lines; direct strong-Markov / iid-segments argument, Foster-Lyapunov twice, Wald). Standard axioms only; no sorry; statement identical to Statements2.lean.
Remaining open (1): R1 `generalization` (agent running).

### Update (26 Nov): restructuring after the audit (no `sorry` placeholders)
The `sorry` placeholder statements are gone. Before, `Statements.lean`, `Statements2.lean` and `Statements3.lean` held the 133 statements with `sorry`, and the proofs were separate copies `Sheffield.Proved.X`. Now each theorem appears once, in `Proofs/*.lean`, with the docstring and FAITHFULNESS NOTEs of the reviewed statement and its proof, named `Sheffield.X`. The statement text was already identical (whitespace-normalized) to the proved copy for all 133. The definitions of the statement files moved to `Defs.lean` (`segIdx`, `bmLimitPath`, `maxAbsD`), `DefsBlocksMaps.lean` (ex-`Statements2`) and `DefsRemarks.lean` (ex-`Statements3`). The duplicate `Proved.segIdx` was removed: it made the types of `reduce_segment_Y` and `window_toWord_eq_unmatched` refer to a copy of `segIdx`.
The types of the 133 theorems were dumped before (from the `sorry` statements) and after (from the proved theorems): `SheffieldHamburger/types_before.txt` and `types_after.txt` are identical.
Unused declarations were removed: a MetaM closure from the 133 theorems, the `Conjectures.lean` definitions and the extra results (`brownianlimitGlobal*`, `generalizationGlobal*`, `mullinWord_of_riso`, `encodes_of_riso`, `encodeClass_bijective`, `PaperErrors.not_*`). That removed 24 unused declarations (13 more do not occur in the final proof terms but were kept: `simp`/`dsimp` uses them as `rfl` lemmas): extractFirst_eq_none, instMeasurableSpace/DiscreteMeasurableSpace Demand, Blk.{ms_allD, isBurger_toSym, measurable_LJ, Pc_pre}, BM.{toWord_swapR', norm_pow_sub_pow_le_of_le_one, tendsto_of_tight_of_fdd, brownianlimit_of_tight_fdd, charFun_pow_sub_gaussian_le}, Gen.Tsum_congr, Frac.noflex_concat, Bot.ms_preSet, encodes_existsUnique_of_spanningTree, P0_notFp, upd_apply_self, Frac2.{dxs_nil, abs_dxs_le}, SE.meas_red, step_burger, Var.ind_le_one, Proved.segIdx. Also removed: `Basic.lean`, `Test.lean`, `CheckRemarks.lean`, the `#print axioms`/`example` checks inside proof files, and `tools/compare_statements.py`. `tools/assemble.sh` was rewritten (full rebuild in dependency order); `tools/verify.lean` was added.
