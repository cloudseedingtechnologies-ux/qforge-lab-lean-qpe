# Re-checking

Requirements: Lean 4.36.0 and a Mathlib build compatible with it (replayed against Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

1. Compile: `lake env lean lean/ANTIGRAVITY_G5_1_QPECosetLaw.lean` (same for G5_2, G5_3). Expect no errors and no `sorry` warnings. Append `#print axioms AntigravityG51.qpeCosetProb_eq_dirichlet` etc. to see the axioms.
2. Second kernel: `lean -o X.olean file.lean`, then `leanexport X -- <fully qualified declaration names>` (e.g. `AntigravityG51.qpeCosetProb_sum_eq_one`), then run `nanoda_bin` with a config permitting only `propext`, `Classical.choice`, `Quot.sound` and `"unpermitted_axiom_hard_error": true`.
   Negative control: drop `Classical.choice` (or `propext`) from the permitted list -- nanoda must reject.
