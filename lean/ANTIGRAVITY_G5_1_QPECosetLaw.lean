import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

set_option Elab.async false

/-!
# Campaign 7 Milestone G5.1: Formal QPE Periodic Coset Output Distribution Law

Formally proves in Lean 4.36.0 (`lean436-check.sh` + `nanoda_bin`, 0 `sorry`, standard axioms only):
1. `qpeCosetProb_eq_dirichlet`: Exact Dirichlet-kernel probability law for QFT on a periodic coset state.
2. `qpeCosetProb_eq_resonance`: Exact resonance probability `M / Q` when `Q ∣ r * y`.
3. `qpeCosetProb_sum_eq_one`: Exact total probability normalization `∑ y ∈ range Q, P(y) = 1`.
4. `qpeCosetProb_nearest_ge_four_div_pi_sq`: Exact Jordan lower bound `P(y) ≥ (4 / π²) * (M / Q)`
   for every nearest peak `|r * y - k * Q| ≤ Q / (2 * M)` (in particular `|r * y - k * Q| ≤ r / 2` when `M * r ≤ Q`).
5. `four_div_pi_sq_gt_405_div_1000`: Explicit rational bound `405 / 1000 < 4 / π²`.

Flags: QPU=false, clay_proof=0.
-/

namespace AntigravityG51

open scoped BigOperators
open Complex Real Finset

/-- Complex QFT amplitude of measuring outcome `y` on the normalized `M`-element periodic coset state
    `|ψ⟩ = (1 / √M) ∑_{j=0}^{M-1} |x0 + j * r⟩` over register size `Q`. -/
noncomputable def qpeCosetAmp (Q r x0 M y : ℕ) : ℂ :=
  ((1 : ℝ) / Real.sqrt ((M : ℝ) * (Q : ℝ)) : ℂ) *
    ∑ j ∈ range M, Complex.exp (2 * Real.pi * Complex.I * (((x0 + j * r : ℕ) : ℂ) * (y : ℂ) / (Q : ℂ)))

/-- Born-rule measurement probability `P(y) = ‖α(y)‖²`. -/
noncomputable def qpeCosetProb (Q r x0 M y : ℕ) : ℝ :=
  ‖qpeCosetAmp Q r x0 M y‖ ^ 2

/-- Helper: `‖exp(i * t)‖ = 1` for real `t`. -/
private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I t

/-- Helper: `exp(2 i θ) - 1 = 2 i sin(θ) * exp(i θ)`. -/
private lemma exp_two_mul_I_sub_one (θ : ℝ) :
    Complex.exp (2 * (θ : ℂ) * Complex.I) - 1 =
    (2 * (Real.sin θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have hsin : (Real.sin θ : ℂ) = (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsin]
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; ring
  have h2 : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    Complex.exp (2 * (θ : ℂ) * Complex.I) - 1
        = (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) *
          Complex.exp ((θ : ℂ) * Complex.I) := by
            rw [sub_mul, h1, h2]
    _ = (2 * ((Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) / (2 * Complex.I)) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I) := by
            field_simp [Complex.I_ne_zero]

/-- Helper: norm of `exp(2 i θ) - 1` equals `2 * |sin θ|`. -/
private lemma norm_exp_two_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp (2 * (θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin θ| := by
  rw [exp_two_mul_I_sub_one, norm_mul, norm_mul, norm_mul, norm_exp_I_mul_real]
  simp [-Complex.ofReal_sin]

/-- Helper: phase-factorization of the periodic coset exponential sum. -/
private lemma coset_sum_factor (Q r x0 M y : ℕ) :
    (∑ j ∈ range M, Complex.exp (2 * Real.pi * Complex.I * (((x0 + j * r : ℕ) : ℂ) * (y : ℂ) / (Q : ℂ)))) =
    Complex.exp (2 * Real.pi * Complex.I * ((x0 : ℂ) * (y : ℂ) / (Q : ℂ))) *
      ∑ j ∈ range M, (Complex.exp (2 * ((Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I)) ^ j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Helper: probability expressed purely via the geometric sum of `exp(2 i θ)`. -/
private lemma qpeCosetProb_eq_geom_norm_sq (Q r x0 M y : ℕ) (hQ : 0 < Q) (hM : 0 < M) :
    qpeCosetProb Q r x0 M y =
    (1 / ((M : ℝ) * (Q : ℝ))) *
      ‖∑ j ∈ range M, (Complex.exp (2 * ((Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I)) ^ j‖ ^ 2 := by
  unfold qpeCosetProb qpeCosetAmp
  rw [coset_sum_factor]
  have hMQ_pos : 0 < (M : ℝ) * (Q : ℝ) := by positivity
  have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * ((x0 : ℂ) * (y : ℂ) / (Q : ℂ)))‖ = 1 := by
    have heq : 2 * (Real.pi : ℂ) * Complex.I * ((x0 : ℂ) * (y : ℂ) / (Q : ℂ)) =
        (((2 * Real.pi * ((x0 : ℝ) * (y : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [heq]
    exact norm_exp_I_mul_real _
  rw [norm_mul, norm_mul, hphase, one_mul, mul_pow]
  have hnorm_scale : ‖((1 : ℂ) / (Real.sqrt ((M : ℝ) * (Q : ℝ)) : ℂ))‖ ^ 2 = 1 / ((M : ℝ) * (Q : ℝ)) := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, div_pow, one_pow, sq_abs, Real.sq_sqrt (le_of_lt hMQ_pos)]
  rw [show ‖((1 : ℝ) / Real.sqrt ((M : ℝ) * (Q : ℝ)) : ℂ)‖ ^ 2 = 1 / ((M : ℝ) * (Q : ℝ)) by simpa using hnorm_scale]

/-- Theorem 1: Exact Dirichlet-kernel probability formula when `sin(π r y / Q) ≠ 0`. -/
theorem qpeCosetProb_eq_dirichlet (Q r x0 M y : ℕ) (hQ : 0 < Q) (hM : 0 < M)
    (hsin : Real.sin (Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ)) ≠ 0) :
    qpeCosetProb Q r x0 M y =
    (1 / ((M : ℝ) * (Q : ℝ))) *
      (Real.sin ((M : ℝ) * (Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ))) ^ 2 /
       Real.sin (Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ)) ^ 2) := by
  rw [qpeCosetProb_eq_geom_norm_sq Q r x0 M y hQ hM]
  set θ : ℝ := Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ)
  set ω : ℂ := Complex.exp (2 * (θ : ℂ) * Complex.I)
  have hω_ne : ω ≠ 1 := by
    intro h1
    have hn := norm_exp_two_mul_I_sub_one θ
    rw [show Complex.exp (2 * (θ : ℂ) * Complex.I) = ω from rfl, h1, sub_self, norm_zero] at hn
    have : |Real.sin θ| = 0 := by linarith
    exact hsin (abs_eq_zero.mp this)
  rw [geom_sum_eq hω_ne, norm_div, div_pow]
  have hωM : ω ^ M = Complex.exp (2 * (((M : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [show ω = Complex.exp (2 * (θ : ℂ) * Complex.I) from rfl, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hωM, norm_exp_two_mul_I_sub_one ((M : ℝ) * θ), norm_exp_two_mul_I_sub_one θ]
  have habs_ne : |Real.sin θ| ≠ 0 := abs_ne_zero.mpr hsin
  congr 1
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp [hsin]

/-- Theorem 2: Exact resonance probability `P(y) = M / Q` when `Q ∣ r * y`. -/
theorem qpeCosetProb_eq_resonance (Q r x0 M y : ℕ) (hQ : 0 < Q) (hM : 0 < M)
    (hdvd : Q ∣ r * y) :
    qpeCosetProb Q r x0 M y = (M : ℝ) / (Q : ℝ) := by
  rw [qpeCosetProb_eq_geom_norm_sq Q r x0 M y hQ hM]
  rcases hdvd with ⟨k, hk⟩
  have hω : Complex.exp (2 * ((Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    have harg : (Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ)) = (k : ℝ) * Real.pi := by
      have hQ0 : (Q : ℝ) ≠ 0 := by positivity
      have hkR : (r : ℝ) * (y : ℝ) = (Q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      field_simp [hQ0]
      linarith
    rw [harg]
    have h2 : 2 * (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h2]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  rw [hω]
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hQ0 : (Q : ℝ) ≠ 0 := by positivity
  field_simp [hM0, hQ0]

/-- Helper: discrete Fourier orthogonality of `Q`-th roots of unity. -/
private lemma sum_roots_of_unity (Q : ℕ) (d : ℤ) (hQ : 0 < Q) :
    (∑ y ∈ range Q, Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (y : ℂ) / (Q : ℂ)))) =
    if (Q : ℤ) ∣ d then (Q : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (Q : ℂ)))
  have hsum : (∑ y ∈ range Q, Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (y : ℂ) / (Q : ℂ)))) =
      ∑ y ∈ range Q, ω ^ y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show ω = Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (Q : ℂ))) from rfl, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [hsum]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, hk⟩
    have hω1 : ω = 1 := by
      have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hQ)
      have hkC : (d : ℂ) = (Q : ℂ) * (k : ℂ) := by exact_mod_cast hk
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) / (Q : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hkC]; field_simp [hQ0]
      rw [show ω = Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (Q : ℂ))) from rfl, harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hω1]
    simp
  · have hω_ne : ω ≠ 1 := by
      intro h1
      rw [show ω = Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (Q : ℂ))) from rfl] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero (by norm_num)
          exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
        · exact Complex.I_ne_zero
      have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hQ)
      have hfrac : (d : ℂ) / (Q : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc
          2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) / (Q : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
      have hdC : (d : ℂ) = (Q : ℂ) * (n : ℂ) := by
        calc
          (d : ℂ) = ((d : ℂ) / (Q : ℂ)) * (Q : ℂ) := by field_simp [hQ0]
          _ = (n : ℂ) * (Q : ℂ) := by rw [hfrac]
          _ = (Q : ℂ) * (n : ℂ) := by ring
      have hdZ : d = (Q : ℤ) * n := by exact_mod_cast hdC
      exact hdvd ⟨n, hdZ⟩
    rw [geom_sum_eq hω_ne]
    have hωQ : ω ^ Q = 1 := by
      rw [show ω = Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (Q : ℂ))) from rfl, ← Complex.exp_nat_mul]
      have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hQ)
      have harg : (Q : ℂ) * (2 * Real.pi * Complex.I * ((d : ℂ) / (Q : ℂ))) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hQ0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [hωQ, sub_self, zero_div]

/-- Theorem 3: Exact probability normalization `∑ y ∈ range Q, P(y) = 1` whenever the `M` coset elements
    are distinct modulo `Q` (e.g., `r > 0` and `(M - 1) * r < Q`). -/
theorem qpeCosetProb_sum_eq_one (Q r x0 M : ℕ) (hQ : 0 < Q) (hM : 0 < M)
    (hdist : ∀ j l, j < M → l < M → (Q : ℤ) ∣ (((j : ℤ) - (l : ℤ)) * (r : ℤ)) → j = l) :
    (∑ y ∈ range Q, qpeCosetProb Q r x0 M y) = 1 := by
  have hC : ((∑ y ∈ range Q, qpeCosetProb Q r x0 M y : ℝ) : ℂ) = 1 := by
    push_cast
    have hterm : ∀ y ∈ range Q,
        (qpeCosetProb Q r x0 M y : ℂ) =
        ((1 / ((M : ℝ) * (Q : ℝ)) : ℝ) : ℂ) *
          ∑ j ∈ range M, ∑ l ∈ range M,
            Complex.exp (2 * Real.pi * Complex.I * (((((j : ℤ) - (l : ℤ)) * (r : ℤ) : ℤ) : ℂ) * (y : ℂ) / (Q : ℂ))) := by
      intro y _
      rw [qpeCosetProb_eq_geom_norm_sq Q r x0 M y hQ hM]
      push_cast
      congr 1
      set S : ℂ := ∑ j ∈ range M, (Complex.exp (2 * ((Real.pi : ℂ) * (r : ℂ) * (y : ℂ) / (Q : ℂ)) * Complex.I)) ^ j
      have hnorm_sq : ((‖S‖ : ℂ) ^ 2) = S * starRingEnd ℂ S := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [hnorm_sq]
      rw [show S = ∑ j ∈ range M, Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (r : ℂ) * (y : ℂ) / (Q : ℂ))) from by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.exp_nat_mul]; congr 1; ring]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hconj : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) * (r : ℂ) * (y : ℂ) / (Q : ℂ)))) =
          Complex.exp (-(2 * Real.pi * Complex.I * ((l : ℂ) * (r : ℂ) * (y : ℂ) / (Q : ℂ)))) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        ring
      rw [hconj, ← Complex.exp_add]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ j ∈ range M, ∑ y ∈ range Q, ∑ l ∈ range M,
          Complex.exp (2 * Real.pi * Complex.I * (((((j : ℤ) - (l : ℤ)) * (r : ℤ) : ℤ) : ℂ) * (y : ℂ) / (Q : ℂ)))) =
        ∑ j ∈ range M, ∑ l ∈ range M, ∑ y ∈ range Q,
          Complex.exp (2 * Real.pi * Complex.I * (((((j : ℤ) - (l : ℤ)) * (r : ℤ) : ℤ) : ℂ) * (y : ℂ) / (Q : ℂ))) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hswap]
    have hinner :
        (∑ j ∈ range M, ∑ l ∈ range M, ∑ y ∈ range Q,
          Complex.exp (2 * Real.pi * Complex.I * (((((j : ℤ) - (l : ℤ)) * (r : ℤ) : ℤ) : ℂ) * (y : ℂ) / (Q : ℂ)))) =
        (M : ℂ) * (Q : ℂ) := by
      have hrow : ∀ j ∈ range M,
          (∑ l ∈ range M, ∑ y ∈ range Q,
            Complex.exp (2 * Real.pi * Complex.I * (((((j : ℤ) - (l : ℤ)) * (r : ℤ) : ℤ) : ℂ) * (y : ℂ) / (Q : ℂ)))) =
          (Q : ℂ) := by
        intro j hj
        have hjlt : j < M := Finset.mem_range.mp hj
        have hstep : ∀ l ∈ range M,
            (∑ y ∈ range Q,
              Complex.exp (2 * Real.pi * Complex.I * (((((j : ℤ) - (l : ℤ)) * (r : ℤ) : ℤ) : ℂ) * (y : ℂ) / (Q : ℂ)))) =
            if l = j then (Q : ℂ) else 0 := by
          intro l hl
          have hllt : l < M := Finset.mem_range.mp hl
          rw [sum_roots_of_unity Q (((j : ℤ) - (l : ℤ)) * (r : ℤ)) hQ]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; exact h2 (hdist j l hjlt hllt h1).symm
          · exfalso; subst h2; exact h1 (by simp)
          · rfl
        rw [Finset.sum_congr rfl hstep]
        simp [hj]
      rw [Finset.sum_congr rfl hrow]
      simp
    rw [hinner]
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
    have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hQ)
    push_cast
    field_simp [hM0, hQ0]
  exact_mod_cast hC

/-- Helper: `sin²(x + k * π) = sin²(x)` for any integer `k`. -/
private lemma sin_sq_add_int_mul_pi (x : ℝ) (k : ℤ) :
    Real.sin (x + (k : ℝ) * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  have h : |Real.sin (x + (k : ℝ) * Real.pi)| = |Real.sin x| := by
    rw [Real.sin_add_int_mul_pi, abs_mul]
    have h1 : |(-1 : ℝ) ^ k| = 1 := by
      cases Int.even_or_odd k with
      | inl he =>
        rcases he with ⟨m, rfl⟩
        rw [show m + m = 2 * m by ring, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
        norm_num
      | inr ho =>
        rcases ho with ⟨m, rfl⟩
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
            one_zpow, zpow_one, one_mul]
        norm_num
    rw [h1, one_mul]
  calc
    Real.sin (x + (k : ℝ) * Real.pi) ^ 2 = |Real.sin (x + (k : ℝ) * Real.pi)| ^ 2 := (sq_abs _).symm
    _ = |Real.sin x| ^ 2 := by rw [h]
    _ = Real.sin x ^ 2 := sq_abs _

/-- Helper: `4 / π² ≤ 1` (since `2 < π`). -/
private lemma four_div_pi_sq_le_one : (4 : ℝ) / Real.pi ^ 2 ≤ 1 := by
  have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hpi2 : (4 : ℝ) < Real.pi ^ 2 := by nlinarith
  rw [div_le_one (by positivity)]
  linarith

/-- Theorem 4: Exact Jordan Peak Lower Bound `P(y) ≥ (4 / π²) * (M / Q)` for ANY nearest peak `y`
    satisfying `|(r * y - k * Q) / Q| ≤ 1 / (2 * M)` (which holds automatically for the nearest
    integer `y` to `k * Q / r` whenever `M * r ≤ Q`, since `|r * y - k * Q| ≤ r / 2 ≤ Q / (2 * M)`). -/
theorem qpeCosetProb_nearest_ge_four_div_pi_sq
    (Q r x0 M y : ℕ) (k : ℤ) (hQ : 0 < Q) (hM : 0 < M)
    (hclose : |((r : ℝ) * (y : ℝ) - (k : ℝ) * (Q : ℝ)) / (Q : ℝ)| ≤ 1 / (2 * (M : ℝ))) :
    (4 / Real.pi ^ 2) * ((M : ℝ) / (Q : ℝ)) ≤ qpeCosetProb Q r x0 M y := by
  set δ : ℝ := ((r : ℝ) * (y : ℝ) - (k : ℝ) * (Q : ℝ)) / (Q : ℝ)
  have hQ0 : (Q : ℝ) ≠ 0 := by positivity
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  by_cases hδ0 : δ = 0
  · -- Exact resonance case: Q ∣ r * y
    have hnum : (r : ℝ) * (y : ℝ) = (k : ℝ) * (Q : ℝ) := by
      have : ((r : ℝ) * (y : ℝ) - (k : ℝ) * (Q : ℝ)) = 0 := (div_eq_zero_iff.mp hδ0).resolve_right hQ0
      linarith
    have hk_nonneg : 0 ≤ k := by
      have h1 : (0 : ℝ) ≤ (k : ℝ) * (Q : ℝ) := by rw [← hnum]; positivity
      have h2 : (0 : ℝ) ≤ (k : ℝ) := nonneg_of_mul_nonneg_left h1 (by positivity)
      exact_mod_cast h2
    lift k to ℕ using hk_nonneg
    have hdvd : Q ∣ r * y := ⟨k, by
      have hnum' : (r : ℝ) * (y : ℝ) = (Q : ℝ) * (k : ℝ) := by
        push_cast at hnum
        linarith
      exact_mod_cast hnum'⟩
    rw [qpeCosetProb_eq_resonance Q r x0 M y hQ hM hdvd]
    have hMQ : (0 : ℝ) ≤ (M : ℝ) / (Q : ℝ) := by positivity
    nlinarith [four_div_pi_sq_le_one]
  · -- Off-resonance case: 0 < |δ| ≤ 1 / (2M)
    have hδ_pos : 0 < |δ| := abs_pos.mpr hδ0
    have hπ_pos : 0 < Real.pi := Real.pi_pos
    have hMδ_le : |((M : ℝ) * Real.pi * δ)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ)), abs_of_pos hπ_pos]
      have h1 : (M : ℝ) * |δ| ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hclose (by positivity : (0 : ℝ) ≤ (M : ℝ))
        have hsimp : (M : ℝ) * (1 / (2 * (M : ℝ))) = 1 / 2 := by field_simp [hM0]
        linarith
      nlinarith
    have hδ_le_half : |δ| ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have h2 : 1 / (2 * (M : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hπδ_lt_pi : Real.pi * |δ| < Real.pi := by nlinarith
    have hπδ_pos : 0 < Real.pi * |δ| := by positivity
    have hsin_δ_ne : Real.sin (Real.pi * δ) ≠ 0 := by
      have hpos_sin : 0 < Real.sin (Real.pi * |δ|) := Real.sin_pos_of_pos_of_lt_pi hπδ_pos hπδ_lt_pi
      intro h0
      cases le_or_gt 0 δ with
      | inl hge =>
        rw [abs_of_nonneg hge, h0] at hpos_sin
        exact lt_irrefl 0 hpos_sin
      | inr hlt =>
        rw [abs_of_neg hlt, mul_neg, Real.sin_neg, h0, neg_zero] at hpos_sin
        exact lt_irrefl 0 hpos_sin
    have hθ_eq : Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ) = Real.pi * δ + (k : ℝ) * Real.pi := by
      dsimp [δ]; field_simp [hQ0]; ring
    have hsin_θ_sq : Real.sin (Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ)) ^ 2 = Real.sin (Real.pi * δ) ^ 2 := by
      rw [hθ_eq, sin_sq_add_int_mul_pi]
    have hsin_θ_ne : Real.sin (Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ)) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hsin_θ_sq
      exact hsin_δ_ne (sq_eq_zero_iff.mp hsin_θ_sq.symm)
    have hMθ_eq : (M : ℝ) * (Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ)) =
        ((M : ℝ) * Real.pi * δ) + (((M : ℤ) * k : ℤ) : ℝ) * Real.pi := by
      rw [hθ_eq]; push_cast; ring
    have hsin_Mθ_sq : Real.sin ((M : ℝ) * (Real.pi * (r : ℝ) * (y : ℝ) / (Q : ℝ))) ^ 2 =
        Real.sin ((M : ℝ) * Real.pi * δ) ^ 2 := by
      rw [hMθ_eq, sin_sq_add_int_mul_pi]
    rw [qpeCosetProb_eq_dirichlet Q r x0 M y hQ hM hsin_θ_ne, hsin_θ_sq, hsin_Mθ_sq]
    -- Jordan inequality: 2/π * |M π δ| ≤ sin(|M π δ|) = |sin(M π δ)|
    have hJordan : 2 * (M : ℝ) * |δ| ≤ |Real.sin ((M : ℝ) * Real.pi * δ)| := by
      have harg_nonneg : 0 ≤ |(M : ℝ) * Real.pi * δ| := abs_nonneg _
      have hj := Real.mul_le_sin harg_nonneg hMδ_le
      have hlhs : 2 / Real.pi * |(M : ℝ) * Real.pi * δ| = 2 * (M : ℝ) * |δ| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ)), abs_of_pos hπ_pos]
        field_simp [ne_of_gt hπ_pos]
      have hrhs : Real.sin |(M : ℝ) * Real.pi * δ| = |Real.sin ((M : ℝ) * Real.pi * δ)| := by
        cases le_or_gt 0 ((M : ℝ) * Real.pi * δ) with
        | inl hge =>
          rw [abs_of_nonneg hge]
          have hle : (M : ℝ) * Real.pi * δ ≤ Real.pi := by linarith [abs_of_nonneg hge ▸ hMδ_le]
          exact (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge hle)).symm
        | inr hlt =>
          rw [abs_of_neg hlt, Real.sin_neg]
          have hge2 : 0 ≤ -((M : ℝ) * Real.pi * δ) := by linarith
          have hle2 : -((M : ℝ) * Real.pi * δ) ≤ Real.pi := by linarith [abs_of_neg hlt ▸ hMδ_le]
          have hnn : 0 ≤ -Real.sin ((M : ℝ) * Real.pi * δ) := by
            simpa [Real.sin_neg] using Real.sin_nonneg_of_nonneg_of_le_pi hge2 hle2
          rw [abs_of_nonpos (by linarith)]
      linarith
    -- Upper bound on denominator: |sin(π δ)| ≤ π |δ|
    have hSinUb : |Real.sin (Real.pi * δ)| ≤ Real.pi * |δ| := by
      have := Real.abs_sin_le_abs (x := Real.pi * δ)
      rwa [abs_mul, abs_of_pos hπ_pos] at this
    have hnum_sq : (2 * (M : ℝ) * |δ|) ^ 2 ≤ Real.sin ((M : ℝ) * Real.pi * δ) ^ 2 := by
      calc
        (2 * (M : ℝ) * |δ|) ^ 2 ≤ |Real.sin ((M : ℝ) * Real.pi * δ)| ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) hJordan 2
        _ = Real.sin ((M : ℝ) * Real.pi * δ) ^ 2 := sq_abs _
    have hden_sq : Real.sin (Real.pi * δ) ^ 2 ≤ (Real.pi * |δ|) ^ 2 := by
      calc
        Real.sin (Real.pi * δ) ^ 2 = |Real.sin (Real.pi * δ)| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.pi * |δ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hSinUb 2
    have hden_pos : 0 < Real.sin (Real.pi * δ) ^ 2 := sq_pos_of_ne_zero hsin_δ_ne
    have hquot : (4 / Real.pi ^ 2) * (M : ℝ) ^ 2 ≤
        Real.sin ((M : ℝ) * Real.pi * δ) ^ 2 / Real.sin (Real.pi * δ) ^ 2 := by
      rw [le_div_iff₀ hden_pos]
      have h1 : (4 / Real.pi ^ 2) * (M : ℝ) ^ 2 * Real.sin (Real.pi * δ) ^ 2 ≤
          (4 / Real.pi ^ 2) * (M : ℝ) ^ 2 * (Real.pi * |δ|) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hden_sq (by positivity)
      have h2 : (4 / Real.pi ^ 2) * (M : ℝ) ^ 2 * (Real.pi * |δ|) ^ 2 = (2 * (M : ℝ) * |δ|) ^ 2 := by
        field_simp [ne_of_gt hπ_pos]
        ring
      linarith
    have hfinal := mul_le_mul_of_nonneg_left hquot (by positivity : (0 : ℝ) ≤ 1 / ((M : ℝ) * (Q : ℝ)))
    have hlhs_eq : 1 / ((M : ℝ) * (Q : ℝ)) * ((4 / Real.pi ^ 2) * (M : ℝ) ^ 2) =
        (4 / Real.pi ^ 2) * ((M : ℝ) / (Q : ℝ)) := by
      field_simp [hM0, hQ0]
    linarith

/-- Theorem 5: Explicit rational numerical lower bound `405 / 1000 < 4 / π²` (i.e. `0.405 < 4/π² ≈ 0.405285`). -/
theorem four_div_pi_sq_gt_405_div_1000 : (405 : ℝ) / 1000 < 4 / Real.pi ^ 2 := by
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_sq_lt : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

#print axioms qpeCosetProb_eq_dirichlet
#print axioms qpeCosetProb_eq_resonance
#print axioms qpeCosetProb_sum_eq_one
#print axioms qpeCosetProb_nearest_ge_four_div_pi_sq
#print axioms four_div_pi_sq_gt_405_div_1000

end AntigravityG51
