import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option Elab.async false

open scoped BigOperators

/-!
# Campaign 7 — Milestone G5.3: Universal 1/2 Herald-Barrier Theorem (Lean 4.36.0 + nanoda_bin)

Formally certifies the Universal 1/2 Herald-Barrier Theorem from Round 6 T03 for ANY finite-mode
complex zero-edge Fourier window `γ : ι → ℂ`:
  1. `zero_sum_norm_le_half_sum`           : `∑ j, γ j = 0 → 2 * ‖γ k‖ ≤ ∑ j, ‖γ j‖`
  2. `zero_sum_l2_le_half_l1_sq`           : `∑ j, γ j = 0 → ∑ k, ‖γ k‖^2 ≤ (1/2) * (∑ j, ‖γ j‖)^2`
  3. `herald_barrier_half`                 : `∑ j, γ j = 0 ∧ ∑ k, ‖γ k‖^2 = 1 → 1 / (∑ j, ‖γ j‖)^2 ≤ 1 / 2`
  4. `herald_barrier_equality_nonzero_norm`: equality `1 / S^2 = 1 / 2` forces every nonzero mode
                                             to satisfy `‖γ k‖ = S / 2` (so strictly `< 1/2` whenever
                                             ≥ 3 modes are nonzero!)
  5. `herald_barrier_tight_sine`           : 2-mode sine window `(1/√2, -1/√2)` attains exact `1/2`
  6. `herald_hann_three_eighths`           : 3-mode Hann window `(1/√6, -2/√6, 1/√6)` attains exact `3/8`
  7. `herald_non_zero_edge_beats_half`     : relaxing `∑ γ j = 0` attains `5/8 > 1/2` (necessity!)

Flags: QPU=false, clay_proof=0.
-/

/-- 1. Any single mode norm in a zero-sum complex vector is at most half the L1 norm. -/
theorem zero_sum_norm_le_half_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℂ) (hzero : ∑ j : ι, γ j = 0) (k : ι) :
    2 * ‖γ k‖ ≤ ∑ j : ι, ‖γ j‖ := by
  have hsplit : γ k + ∑ j ∈ Finset.univ.erase k, γ j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ k), hzero]
  have hneg : γ k = -(∑ j ∈ Finset.univ.erase k, γ j) := eq_neg_of_add_eq_zero_left hsplit
  have hle : ‖γ k‖ ≤ ∑ j ∈ Finset.univ.erase k, ‖γ j‖ := by
    calc ‖γ k‖ = ‖-(∑ j ∈ Finset.univ.erase k, γ j)‖ := by rw [hneg]
      _ = ‖∑ j ∈ Finset.univ.erase k, γ j‖ := norm_neg _
      _ ≤ ∑ j ∈ Finset.univ.erase k, ‖γ j‖ := norm_sum_le _ _
  have hsum : ‖γ k‖ + ∑ j ∈ Finset.univ.erase k, ‖γ j‖ = ∑ j : ι, ‖γ j‖ :=
    Finset.add_sum_erase _ (fun j => ‖γ j‖) (Finset.mem_univ k)
  linarith

/-- 2. Zero-sum L2-vs-L1 inequality: ∑ ‖γ k‖^2 ≤ (1/2) * (∑ ‖γ j‖)^2 for arbitrary finite K and ℂ. -/
theorem zero_sum_l2_le_half_l1_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℂ) (hzero : ∑ j : ι, γ j = 0) :
    ∑ k : ι, ‖γ k‖ ^ 2 ≤ (1 / 2 : ℝ) * (∑ j : ι, ‖γ j‖) ^ 2 := by
  set S : ℝ := ∑ j : ι, ‖γ j‖
  have hterm : ∀ k ∈ (Finset.univ : Finset ι), ‖γ k‖ ^ 2 ≤ (S / 2) * ‖γ k‖ := by
    intro k _
    have hk := zero_sum_norm_le_half_sum γ hzero k
    have hnn : 0 ≤ ‖γ k‖ := norm_nonneg _
    have hk' : ‖γ k‖ ≤ S / 2 := by linarith
    calc ‖γ k‖ ^ 2 = ‖γ k‖ * ‖γ k‖ := sq _
      _ ≤ (S / 2) * ‖γ k‖ := mul_le_mul_of_nonneg_right hk' hnn
  calc ∑ k : ι, ‖γ k‖ ^ 2
      ≤ ∑ k : ι, (S / 2) * ‖γ k‖ := Finset.sum_le_sum hterm
    _ = (S / 2) * ∑ k : ι, ‖γ k‖ := by rw [← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * S ^ 2 := by ring

/-- 3. Universal 1/2 Herald-Barrier Theorem (T03): for any normalized zero-edge complex Fourier
window (`∑ γ j = 0`, `∑ ‖γ k‖^2 = 1`), the heralding probability `1 / (∑ ‖γ j‖)^2` is ≤ `1/2`. -/
theorem herald_barrier_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℂ) (hzero : ∑ j : ι, γ j = 0) (hnorm : ∑ k : ι, ‖γ k‖ ^ 2 = 1) :
    1 / (∑ j : ι, ‖γ j‖) ^ 2 ≤ (1 / 2 : ℝ) := by
  set S : ℝ := ∑ j : ι, ‖γ j‖
  have h2 : (2 : ℝ) ≤ S ^ 2 := by
    have hle := zero_sum_l2_le_half_l1_sq γ hzero
    rw [hnorm] at hle
    linarith
  have hpos : (0 : ℝ) < S ^ 2 := by linarith
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- 4. Equality characterization: if a normalized zero-edge window attains the 1/2 barrier
(`1 / S^2 = 1/2`), then EVERY nonzero mode must have exact norm `S / 2` (so strictly `< 1/2`
for any genuinely ≥ 3-mode zero-edge window, since ∑ ‖γ k‖ = S forces at most 2 nonzero modes!). -/
theorem herald_barrier_equality_nonzero_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℂ) (hzero : ∑ j : ι, γ j = 0) (hnorm : ∑ k : ι, ‖γ k‖ ^ 2 = 1)
    (heq : 1 / (∑ j : ι, ‖γ j‖) ^ 2 = (1 / 2 : ℝ)) :
    ∀ k : ι, γ k ≠ 0 → ‖γ k‖ = (∑ j : ι, ‖γ j‖) / 2 := by
  set S : ℝ := ∑ j : ι, ‖γ j‖
  have hS2 : S ^ 2 = 2 := by
    have hle := zero_sum_l2_le_half_l1_sq γ hzero
    rw [hnorm] at hle
    have hpos : (0 : ℝ) < S ^ 2 := by linarith
    have hmul : (1 : ℝ) * 2 = 1 * S ^ 2 := (div_eq_div_iff (ne_of_gt hpos) (by norm_num)).mp heq
    linarith
  have hsum_zero : ∑ k : ι, ((S / 2) * ‖γ k‖ - ‖γ k‖ ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm]
    have : (S / 2) * S - 1 = 0 := by nlinarith [hS2]
    exact this
  have hnn : ∀ k ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ (S / 2) * ‖γ k‖ - ‖γ k‖ ^ 2 := by
    intro k _
    have hk := zero_sum_norm_le_half_sum γ hzero k
    have hk' : ‖γ k‖ ≤ S / 2 := by linarith
    have hkn : 0 ≤ ‖γ k‖ := norm_nonneg _
    nlinarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero
  intro k hne
  have hk0 : (S / 2) * ‖γ k‖ - ‖γ k‖ ^ 2 = 0 := hall_zero k (Finset.mem_univ k)
  have hpos_k : 0 < ‖γ k‖ := norm_pos_iff.mpr hne
  nlinarith

/-- 5. Tightness witness: 2-mode 1-ancilla Sine window `(1/√2, -1/√2)` is normalized,
zero-edge, and attains exact heralding probability `1/2`. -/
theorem herald_barrier_tight_sine :
    let γ : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((-(1 / Real.sqrt 2) : ℝ) : ℂ)]
    (∑ j : Fin 2, γ j = 0) ∧
    (∑ j : Fin 2, ‖γ j‖ ^ 2 = 1) ∧
    (1 / (∑ j : Fin 2, ‖γ j‖) ^ 2 = (1 / 2 : ℝ)) := by
  dsimp only
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hn0 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn1 : ‖((-(1 / Real.sqrt 2) : ℝ) : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hn0, hn1]
    field_simp
    linarith [hsq2]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hn0, hn1]
    field_simp
    linarith [hsq2]

/-- 6. 3-mode Hann window `(1/√6, -2/√6, 1/√6)` is normalized, zero-edge, and attains exact
heralding probability `3/8` (matching Round 6 T03 `0.375` identically). -/
theorem herald_hann_three_eighths :
    let γ : Fin 3 → ℂ :=
      ![((1 / Real.sqrt 6 : ℝ) : ℂ), ((-(2 / Real.sqrt 6) : ℝ) : ℂ), ((1 / Real.sqrt 6 : ℝ) : ℂ)]
    (∑ j : Fin 3, γ j = 0) ∧
    (∑ j : Fin 3, ‖γ j‖ ^ 2 = 1) ∧
    (1 / (∑ j : Fin 3, ‖γ j‖) ^ 2 = (3 / 8 : ℝ)) := by
  dsimp only
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpos6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hn1 : ‖((1 / Real.sqrt 6 : ℝ) : ℂ)‖ = 1 / Real.sqrt 6 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn2 : ‖((-(2 / Real.sqrt 6) : ℝ) : ℂ)‖ = 2 / Real.sqrt 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    push_cast
    ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hn1, hn2]
    field_simp
    linarith [hsq6]
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hn1, hn2]
    field_simp
    linarith [hsq6]

/-- 7. Necessity of the zero-edge condition: relaxing `∑ γ j = 0` allows a normalized 2-mode
window `(3/√10, -1/√10)` with heralding probability `5/8 > 1/2`! -/
theorem herald_non_zero_edge_beats_half :
    let γ : Fin 2 → ℂ := ![((3 / Real.sqrt 10 : ℝ) : ℂ), ((-(1 / Real.sqrt 10) : ℝ) : ℂ)]
    (∑ j : Fin 2, γ j ≠ 0) ∧
    (∑ j : Fin 2, ‖γ j‖ ^ 2 = 1) ∧
    (1 / (∑ j : Fin 2, ‖γ j‖) ^ 2 = (5 / 8 : ℝ)) ∧
    ((1 / 2 : ℝ) < 1 / (∑ j : Fin 2, ‖γ j‖) ^ 2) := by
  dsimp only
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hpos10 : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hn3 : ‖((3 / Real.sqrt 10 : ℝ) : ℂ)‖ = 3 / Real.sqrt 10 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn1 : ‖((-(1 / Real.sqrt 10) : ℝ) : ℂ)‖ = 1 / Real.sqrt 10 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hval : 1 / (∑ j : Fin 2, ‖![((3 / Real.sqrt 10 : ℝ) : ℂ), ((-(1 / Real.sqrt 10) : ℝ) : ℂ)] j‖) ^ 2 = (5 / 8 : ℝ) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hn3, hn1]
    field_simp
    linarith [hsq10]
  refine ⟨?_, ?_, hval, ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hcomb : (3 : ℝ) / Real.sqrt 10 + -(1 / Real.sqrt 10) = 2 / Real.sqrt 10 := by ring
    have hne : (2 : ℝ) / Real.sqrt 10 > 0 := by positivity
    linarith
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hn3, hn1]
    field_simp
    linarith [hsq10]
  · rw [hval]
    norm_num

#print axioms zero_sum_norm_le_half_sum
#print axioms zero_sum_l2_le_half_l1_sq
#print axioms herald_barrier_half
#print axioms herald_barrier_equality_nonzero_norm
#print axioms herald_barrier_tight_sine
#print axioms herald_hann_three_eighths
#print axioms herald_non_zero_edge_beats_half
