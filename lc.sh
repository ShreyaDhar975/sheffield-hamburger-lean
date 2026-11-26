#!/bin/bash
# Serialized, low-priority Lean compile: ./lc.sh <file.lean relative to SheffieldHamburger>
export PATH="$HOME/.elan/bin:$PATH"
LOCK="/tmp/lean-compile.lock"
until mkdir "$LOCK" 2>/dev/null; do
  # clear stale lock if holder process is gone
  if [ -f "$LOCK/pid" ] && ! kill -0 "$(cat "$LOCK/pid")" 2>/dev/null; then rm -rf "$LOCK"; fi
  sleep 3
done
echo $$ > "$LOCK/pid"
trap 'rm -rf "$LOCK"' EXIT
cd "/Users/shrey/claude lean compilation/SheffieldHamburger" || exit 1
nice -n 10 lake env lean "$@"
