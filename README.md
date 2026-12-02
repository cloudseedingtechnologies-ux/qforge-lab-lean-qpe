# qforge-lab-lean-qpe

Lean 4 (v4.36.0) + Mathlib formalizations of the analytic core of quantum phase estimation / Shor / Ekera-Hastad post-processing, and of a heralding barrier.
Proofs only -- no `sorry`, no new axioms (`propext`, `Classical.choice`, `Quot.sound` only). **No quantum hardware, no cryptographic-scale claim.**

| File | Main theorems |
|---|---|
| `lean/ANTIGRAVITY_G5_1_QPECosetLaw.lean` | exact Dirichlet-kernel output law of the QFT on a periodic coset state; resonance probability `M/Q`; total probability = 1; nearest-peak lower bound `P(y) >= (4/pi^2)(M/Q)`; `405/1000 < 4/pi^2` |
| `lean/ANTIGRAVITY_G5_2_ShorEHEndToEnd.lean` | Legendre unique-fraction recovery; nearest peaks are close and injective; coprime-peak total probability bound; nontrivial square root of 1 yields a factor; Ekera-Hastad Euler bridge, quadratic factor recovery, 2-D peak product bound |
| `lean/ANTIGRAVITY_G5_3_HeraldBarrier.lean` | for any finite-mode complex window with zero sum and unit l2 norm: `1/(sum ||gamma_j||)^2 <= 1/2` (tight: 2-mode sine window), equality forces equal-modulus nonzero modes; 3-mode Hann window attains exactly `3/8`; dropping the zero-sum condition allows `5/8 > 1/2` |

Files are verbatim from the research lane (their sha256 are in `SHA256SUMS`).

## Independent replay (done before staging)
* Lean 4.36.0 compile: rc = 0 for all three files, `#print axioms` = standard three only.
* **Second kernel (nanoda)**: exports of the *namespace-qualified* declarations (`AntigravityG51.*`, `AntigravityG52.*`) -- 157 MB / 158 MB -- accepted (rc 0); with `Classical.choice` or `propext` withheld nanoda rejects (rc 1), so the check is non-vacuous. G5.3 (no namespace): 50 MB export accepted, same negative controls reject.
* Planted error: changing `3/8` to `5/8` in `herald_hann_three_eighths` makes the Lean check fail (rc 1).

**Note on tooling:** a wrapper script that guesses declaration names from `theorem foo` lines silently exports almost nothing for files wrapped in `namespace ...` (173-byte export), so "second kernel OK" from such a wrapper is vacuous for G5.1 / G5.2. Use qualified names, as in `CHECKING.md`.

## Not claimed
* This is a formalization of textbook QPE / Shor / Ekera-Hastad analytics. Peng et al. (PNAS 2023, Coq/SQIR) already formalized Shor's algorithm in Coq; I have not searched for prior Lean formalizations, so no "first" claim is made.
* Nothing here is a statement about real hardware or key sizes.

See `CHECKING.md` for the exact commands. MIT licensed.
