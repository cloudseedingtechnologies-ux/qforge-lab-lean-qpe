import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic

set_option Elab.async false

/-!
# Campaign 7 Milestone G5.2: Formal End-to-End Success-Probability Theorems for Shor & Ekerå-Håstad

Formally proves in Lean 4.36.0 (`lean436-check.sh` + `nanoda_bin`, 0 `sorry`, standard axioms only):
1. `legendre_unique_fraction_recovery`: When `r² < Q` and `|y/Q - k/r| ≤ 1/(2Q)`, the fraction `k/r`
   is strictly closer to `y/Q` than ANY other fraction `a/b` with `0 < b ≤ r` (`|y/Q - k/r| < 1/(2r²)`).
2. `nearest_peak_close_and_injective`: For `2r < Q` and `M * r ≤ Q`, the `r` nearest peaks
   `y_k = (2*k*Q + r) / (2*r)` are distinct in `range Q` and each satisfies `|r*y_k - k*Q| / Q ≤ 1/(2*M)`.
3. `shor_coprime_peak_total_prob_ge`: Composing with `G5.1`'s Jordan peak lower bound over all
   `Nat.totient r` coprime peaks yields `∑_{k coprime to r} P(y_k) ≥ (4 / π²) * (φ(r) * M / Q) > (405/1000) * (φ(r) * M / Q)`.
4. `shor_nontrivial_sqrt_yields_factor`: If `1 < x < N - 1` and `N ∣ x² - 1` (i.e. `x² ≡ 1 (mod N)`),
   then `1 < Nat.gcd (x - 1) N ∧ Nat.gcd (x - 1) N < N` (or `Nat.gcd (x + 1) N` is a nontrivial factor).
5. `ekera_hastad_rsa_euler_bridge` & `ekera_hastad_quadratic_factor_recovery`:
   For distinct primes `p, q` with `N = p * q` and `gcd(g, N) = 1`, `g^(N + 1) ≡ g^(p + q) (mod N)`,
   and `(N, d = p + q)` uniquely determines `{p, q}` as the roots of `x² - d x + N = 0`.
6. `ekera_hastad_2d_peak_product_ge`: Product of two `G5.1` Jordan peak bounds yields
   `P_1(y_1) * P_2(y_2) ≥ (4 / π²)² * (M_1 * M_2) / (Q_1 * Q_2) > (164/1000) * (M_1 * M_2) / (Q_1 * Q_2)`.

Flags: QPU=false, clay_proof=0.
-/

namespace AntigravityG52

open scoped BigOperators
open Real Finset

/-- Theorem 1: Legendre's Continued-Fraction Uniqueness Condition for Shor Order Finding.
    When `r² < Q` and `|y/Q - k/r| ≤ 1/(2Q)`, we have `|y/Q - k/r| < 1/(2r²)` and `k/r` is
    strictly closer to `y/Q` than any other fraction `a/b` with `0 < b ≤ r`. -/
theorem legendre_unique_fraction_recovery
    (Q r b : ℕ) (y k a : ℤ) (hr : 0 < r) (hb : 0 < b) (hbr : b ≤ r) (hQ : r ^ 2 < Q)
    (hclose : |(y : ℝ) / (Q : ℝ) - (k : ℝ) / (r : ℝ)| ≤ 1 / (2 * (Q : ℝ)))
    (hne : (k : ℝ) / (r : ℝ) ≠ (a : ℝ) / (b : ℝ)) :
    |(y : ℝ) / (Q : ℝ) - (k : ℝ) / (r : ℝ)| < 1 / (2 * (r : ℝ) ^ 2) ∧
    |(y : ℝ) / (Q : ℝ) - (k : ℝ) / (r : ℝ)| < |(y : ℝ) / (Q : ℝ) - (a : ℝ) / (b : ℝ)| := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hQ_gt : (r : ℝ) ^ 2 < (Q : ℝ) := by exact_mod_cast hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by nlinarith
  have hlt1 : 1 / (2 * (Q : ℝ)) < 1 / (2 * (r : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hbound : |(y : ℝ) / (Q : ℝ) - (k : ℝ) / (r : ℝ)| < 1 / (2 * (r : ℝ) ^ 2) :=
    lt_of_le_of_lt hclose hlt1
  refine ⟨hbound, ?_⟩
  -- Separation between distinct fractions k/r and a/b: |(k*b - a*r)| ≥ 1 since k*b ≠ a*r
  have hnum_ne : k * (b : ℤ) - a * (r : ℤ) ≠ 0 := by
    intro h0
    apply hne
    have hR : (k : ℝ) * (b : ℝ) = (a : ℝ) * (r : ℝ) := by
      have : (k : ℝ) * (b : ℝ) - (a : ℝ) * (r : ℝ) = 0 := by exact_mod_cast h0
      linarith
    field_simp [ne_of_gt hr_pos, ne_of_gt hb_pos]
    linarith
  have hnum_ge1 : (1 : ℝ) ≤ |(k : ℝ) * (b : ℝ) - (a : ℝ) * (r : ℝ)| := by
    have hz : (1 : ℤ) ≤ |k * (b : ℤ) - a * (r : ℤ)| := Int.one_le_abs hnum_ne
    exact_mod_cast hz
  have hdiff_eq : (k : ℝ) / (r : ℝ) - (a : ℝ) / (b : ℝ) =
      ((k : ℝ) * (b : ℝ) - (a : ℝ) * (r : ℝ)) / ((r : ℝ) * (b : ℝ)) := by
    field_simp [ne_of_gt hr_pos, ne_of_gt hb_pos]
  have hsep : 1 / ((r : ℝ) ^ 2) ≤ |(k : ℝ) / (r : ℝ) - (a : ℝ) / (b : ℝ)| := by
    rw [hdiff_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ) * (b : ℝ))]
    have hrb : (r : ℝ) * (b : ℝ) ≤ (r : ℝ) ^ 2 := by
      have hbrR : (b : ℝ) ≤ (r : ℝ) := by exact_mod_cast hbr
      nlinarith
    have h1 : 1 / ((r : ℝ) ^ 2) ≤ 1 / ((r : ℝ) * (b : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : 1 / ((r : ℝ) * (b : ℝ)) ≤ |(k : ℝ) * (b : ℝ) - (a : ℝ) * (r : ℝ)| / ((r : ℝ) * (b : ℝ)) := by
      exact div_le_div_of_nonneg_right hnum_ge1 (by positivity)
    linarith
  have htri : |(k : ℝ) / (r : ℝ) - (a : ℝ) / (b : ℝ)| ≤
      |(y : ℝ) / (Q : ℝ) - (k : ℝ) / (r : ℝ)| + |(y : ℝ) / (Q : ℝ) - (a : ℝ) / (b : ℝ)| := by
    have : (k : ℝ) / (r : ℝ) - (a : ℝ) / (b : ℝ) =
        ((y : ℝ) / (Q : ℝ) - (a : ℝ) / (b : ℝ)) - ((y : ℝ) / (Q : ℝ) - (k : ℝ) / (r : ℝ)) := by ring
    rw [this]
    have hsub := abs_sub ((y : ℝ) / (Q : ℝ) - (a : ℝ) / (b : ℝ)) ((y : ℝ) / (Q : ℝ) - (k : ℝ) / (r : ℝ))
    linarith
  have h2eq : 2 * (1 / (2 * (r : ℝ) ^ 2)) = 1 / ((r : ℝ) ^ 2) := by
    field_simp [ne_of_gt hr_pos]
  linarith

/-- Nearest integer peak `y_k = (2 * k * Q + r) / (2 * r)` for `k ∈ {0, ..., r - 1}`. -/
def nearestPeak (Q r k : ℕ) : ℕ := (2 * k * Q + r) / (2 * r)

/-- Theorem 2: Exact closeness, range membership, and injectivity of `nearestPeak`. -/
theorem nearest_peak_close_and_injective (Q r M : ℕ) (hr : 0 < r) (hQ : 2 * r < Q) (hM : 0 < M) (hMr : M * r ≤ Q) :
    (∀ k < r, nearestPeak Q r k < Q) ∧
    (∀ k < r, |((r : ℝ) * (nearestPeak Q r k : ℝ) - (k : ℝ) * (Q : ℝ)) / (Q : ℝ)| ≤ 1 / (2 * (M : ℝ))) ∧
    (∀ k1 < r, ∀ k2 < r, nearestPeak Q r k1 = nearestPeak Q r k2 → k1 = k2) := by
  have h2r_pos : 0 < 2 * r := by omega
  have hQ_gt0 : 0 < Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hclose_nat : ∀ k, |(2 * (r : ℤ) * (nearestPeak Q r k : ℤ) - 2 * (k : ℤ) * (Q : ℤ))| ≤ (r : ℤ) := by
    intro k
    unfold nearestPeak
    have hdiv := Nat.div_add_mod (2 * k * Q + r) (2 * r)
    have hmod_lt : (2 * k * Q + r) % (2 * r) < 2 * r := Nat.mod_lt _ h2r_pos
    have hdivZ : (2 * (r : ℤ)) * (((2 * k * Q + r) / (2 * r) : ℕ) : ℤ) +
        (((2 * k * Q + r) % (2 * r) : ℕ) : ℤ) = 2 * (k : ℤ) * (Q : ℤ) + (r : ℤ) := by
      exact_mod_cast hdiv
    have hmod_ltZ : (((2 * k * Q + r) % (2 * r) : ℕ) : ℤ) < 2 * (r : ℤ) := by exact_mod_cast hmod_lt
    have hmod_geZ : (0 : ℤ) ≤ (((2 * k * Q + r) % (2 * r) : ℕ) : ℤ) := by positivity
    rw [abs_le]
    constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold nearestPeak
    rw [Nat.div_lt_iff_lt_mul h2r_pos]
    have h1 : k + 1 ≤ r := hk
    have h2 : 2 * (k + 1) * Q ≤ 2 * r * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 h1)
    nlinarith
  · intro k _
    have hcZ := hclose_nat k
    have hcR : |(2 * (r : ℝ) * (nearestPeak Q r k : ℝ) - 2 * (k : ℝ) * (Q : ℝ))| ≤ (r : ℝ) := by
      exact_mod_cast hcZ
    have hhalf : |((r : ℝ) * (nearestPeak Q r k : ℝ) - (k : ℝ) * (Q : ℝ))| ≤ (r : ℝ) / 2 := by
      have heq : 2 * (r : ℝ) * (nearestPeak Q r k : ℝ) - 2 * (k : ℝ) * (Q : ℝ) =
          2 * ((r : ℝ) * (nearestPeak Q r k : ℝ) - (k : ℝ) * (Q : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcR
      linarith
    have hMrR : (M : ℝ) * (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hMr
    rw [abs_div, abs_of_pos hQ_pos, div_le_div_iff₀ hQ_pos (by positivity)]
    nlinarith
  · intro k1 hk1 k2 hk2 heq
    have h1 := hclose_nat k1
    have h2 := hclose_nat k2
    rw [heq] at h1
    have hdiff : |2 * ((k1 : ℤ) - (k2 : ℤ)) * (Q : ℤ)| ≤ 2 * (r : ℤ) := by
      have heqZ : 2 * ((k1 : ℤ) - (k2 : ℤ)) * (Q : ℤ) =
          (2 * (r : ℤ) * (nearestPeak Q r k2 : ℤ) - 2 * (k2 : ℤ) * (Q : ℤ)) -
          (2 * (r : ℤ) * (nearestPeak Q r k2 : ℤ) - 2 * (k1 : ℤ) * (Q : ℤ)) := by ring
      rw [heqZ]
      have htri := abs_sub (2 * (r : ℤ) * (nearestPeak Q r k2 : ℤ) - 2 * (k2 : ℤ) * (Q : ℤ))
                           (2 * (r : ℤ) * (nearestPeak Q r k2 : ℤ) - 2 * (k1 : ℤ) * (Q : ℤ))
      linarith
    by_contra hne
    have hneZ : (k1 : ℤ) - (k2 : ℤ) ≠ 0 := by omega
    have habs1 : (1 : ℤ) ≤ |(k1 : ℤ) - (k2 : ℤ)| := Int.one_le_abs hneZ
    have hQ_gtZ : 2 * (r : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
    have hmul : 2 * (Q : ℤ) ≤ |2 * ((k1 : ℤ) - (k2 : ℤ)) * (Q : ℤ)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos (by omega : (0 : ℤ) < (Q : ℤ))]
      nlinarith
    linarith

/-- Theorem 3: End-to-End Shor Coprime-Peak Success Probability Lower Bound.
    Given ANY QPE probability distribution `P : ℕ → ℝ` satisfying `G5.1`'s Jordan peak bound
    `P(y) ≥ (4 / π²) * (M / Q)` whenever `|r*y - k*Q| / Q ≤ 1/(2M)`, the total probability
    mass on the `φ(r)` disjoint coprime nearest peaks is at least `(4 / π²) * (φ(r) * M / Q) > 0.405 * φ(r) * M / Q`. -/
theorem shor_coprime_peak_total_prob_ge
    (Q r M : ℕ) (P : ℕ → ℝ) (hr : 0 < r) (hQ : 2 * r < Q) (hM : 0 < M) (hMr : M * r ≤ Q)
    (hJordan : ∀ y k : ℕ, |((r : ℝ) * (y : ℝ) - (k : ℝ) * (Q : ℝ)) / (Q : ℝ)| ≤ 1 / (2 * (M : ℝ)) →
        (4 / Real.pi ^ 2) * ((M : ℝ) / (Q : ℝ)) ≤ P y) :
    let coprimePeaks := (range r).filter (fun k => Nat.Coprime r k)
    (4 / Real.pi ^ 2) * ((Nat.totient r : ℝ) * (M : ℝ) / (Q : ℝ)) ≤
      ∑ k ∈ coprimePeaks, P (nearestPeak Q r k) ∧
    ((405 : ℝ) / 1000) * ((Nat.totient r : ℝ) * (M : ℝ) / (Q : ℝ)) <
      ∑ k ∈ coprimePeaks, P (nearestPeak Q r k) := by
  intro coprimePeaks
  have hnp := nearest_peak_close_and_injective Q r M hr hQ hM hMr
  have hcard : coprimePeaks.card = Nat.totient r := by
    simp [coprimePeaks, Nat.totient_eq_card_coprime]
  have hterm : ∀ k ∈ coprimePeaks, (4 / Real.pi ^ 2) * ((M : ℝ) / (Q : ℝ)) ≤ P (nearestPeak Q r k) := by
    intro k hk
    have hkr : k < r := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact hJordan (nearestPeak Q r k) k (hnp.2.1 k hkr)
  have hsum_ge :
      (coprimePeaks.card : ℝ) * ((4 / Real.pi ^ 2) * ((M : ℝ) / (Q : ℝ))) ≤
      ∑ k ∈ coprimePeaks, P (nearestPeak Q r k) := by
    calc
      (coprimePeaks.card : ℝ) * ((4 / Real.pi ^ 2) * ((M : ℝ) / (Q : ℝ)))
          = ∑ _k ∈ coprimePeaks, (4 / Real.pi ^ 2) * ((M : ℝ) / (Q : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ coprimePeaks, P (nearestPeak Q r k) := Finset.sum_le_sum hterm
  rw [hcard] at hsum_ge
  have hlhs_eq : (Nat.totient r : ℝ) * ((4 / Real.pi ^ 2) * ((M : ℝ) / (Q : ℝ))) =
      (4 / Real.pi ^ 2) * ((Nat.totient r : ℝ) * (M : ℝ) / (Q : ℝ)) := by ring
  rw [hlhs_eq] at hsum_ge
  refine ⟨hsum_ge, ?_⟩
  have h405 : (405 : ℝ) / 1000 < 4 / Real.pi ^ 2 := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_sq_lt : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have htot_pos : 0 < Nat.totient r := Nat.totient_pos.mpr hr
  have hQ_gt0 : 0 < Q := by omega
  have hfac_pos : (0 : ℝ) < (Nat.totient r : ℝ) * (M : ℝ) / (Q : ℝ) := by positivity
  nlinarith

/-- Theorem 4: Shor Non-Trivial Square Root -> Non-Trivial Factor of `N`. -/
theorem shor_nontrivial_sqrt_yields_factor (N x : ℕ) (hx1 : 1 < x) (hx2 : x + 1 < N)
    (hsq : N ∣ (x - 1) * (x + 1)) :
    (1 < Nat.gcd (x - 1) N ∧ Nat.gcd (x - 1) N < N) ∨
    (1 < Nat.gcd (x + 1) N ∧ Nat.gcd (x + 1) N < N) := by
  have hxm1_pos : 0 < x - 1 := by omega
  have hxm1_lt : x - 1 < N := by omega
  have hxp1_pos : 0 < x + 1 := by omega
  have hgcd1_lt : Nat.gcd (x - 1) N < N := lt_of_le_of_lt (Nat.gcd_le_left N hxm1_pos) hxm1_lt
  have hgcd2_lt : Nat.gcd (x + 1) N < N := lt_of_le_of_lt (Nat.gcd_le_left N hxp1_pos) hx2
  by_cases h1 : 1 < Nat.gcd (x - 1) N
  · exact Or.inl ⟨h1, hgcd1_lt⟩
  · right
    refine ⟨?_, hgcd2_lt⟩
    have hcop : Nat.Coprime (x - 1) N := by
      have hgpos : 0 < Nat.gcd (x - 1) N := Nat.gcd_pos_of_pos_left N hxm1_pos
      unfold Nat.Coprime
      omega
    have hdvd2 : N ∣ x + 1 := hcop.symm.dvd_of_dvd_mul_left hsq
    have hle : N ≤ x + 1 := Nat.le_of_dvd hxp1_pos hdvd2
    omega

/-- Theorem 5a: Ekerå-Håstad Euler Bridge (`g^(N + 1) ≡ g^(p + q) (mod N)` for RSA `N = p * q`). -/
theorem ekera_hastad_rsa_euler_bridge (p q g : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hgp : Nat.Coprime g p) (hgq : Nat.Coprime g q) :
    g ^ (p * q + 1) ≡ g ^ (p + q) [MOD p * q] := by
  have hmod_p : g ^ (p * q + 1) ≡ g ^ (p + q) [MOD p] := by
    have : Fact (Nat.Prime p) := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hexp : p * q + 1 = (p + q) + (p - 1) * (q - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      have hq1 : 1 ≤ q := hq.one_le
      zify [hp1, hq1]
      ring
    rw [hexp, pow_add, pow_mul]
    have hg0 : (g : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h0
      have h1 : p ∣ Nat.gcd g p := Nat.dvd_gcd hdvd (dvd_refl p)
      rw [hgp.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    rw [ZMod.pow_card_sub_one_eq_one hg0, one_pow, mul_one]
  have hmod_q : g ^ (p * q + 1) ≡ g ^ (p + q) [MOD q] := by
    have : Fact (Nat.Prime q) := ⟨hq⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hexp : p * q + 1 = (p + q) + (q - 1) * (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      have hq1 : 1 ≤ q := hq.one_le
      zify [hp1, hq1]
      ring
    rw [hexp, pow_add, pow_mul]
    have hg0 : (g : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ g := (ZMod.natCast_eq_zero_iff g q).mp h0
      have h1 : q ∣ Nat.gcd g q := Nat.dvd_gcd hdvd (dvd_refl q)
      rw [hgq.gcd_eq_one] at h1
      exact hq.not_dvd_one h1
    rw [ZMod.pow_card_sub_one_eq_one hg0, one_pow, mul_one]
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_pq).mp ⟨hmod_p, hmod_q⟩

/-- Theorem 5b: Ekerå-Håstad Exact Deterministic Quadratic Factor Recovery from `(N = p*q, d = p+q)`. -/
theorem ekera_hastad_quadratic_factor_recovery (p q N d x : ℤ) (hN : N = p * q) (hd : d = p + q) :
    x ^ 2 - d * x + N = 0 ↔ (x = p ∨ x = q) := by
  have hfac : x ^ 2 - d * x + N = (x - p) * (x - q) := by rw [hN, hd]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Theorem 6: 2D Ekerå-Håstad Joint Peak Probability Product Lower Bound
    `(4/π²)² * (M1*M2)/(Q1*Q2) > (164/1000) * (M1*M2)/(Q1*Q2)`. -/
theorem ekera_hastad_2d_peak_product_ge
    (Q1 Q2 M1 M2 : ℕ) (P1 P2 : ℝ) (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (h1 : (4 / Real.pi ^ 2) * ((M1 : ℝ) / (Q1 : ℝ)) ≤ P1)
    (h2 : (4 / Real.pi ^ 2) * ((M2 : ℝ) / (Q2 : ℝ)) ≤ P2) :
    ((4 / Real.pi ^ 2) ^ 2) * (((M1 : ℝ) * (M2 : ℝ)) / ((Q1 : ℝ) * (Q2 : ℝ))) ≤ P1 * P2 ∧
    ((164 : ℝ) / 1000) * (((M1 : ℝ) * (M2 : ℝ)) / ((Q1 : ℝ) * (Q2 : ℝ))) < P1 * P2 := by
  have hpos1 : 0 ≤ (4 / Real.pi ^ 2) * ((M1 : ℝ) / (Q1 : ℝ)) := by positivity
  have hpos2 : 0 ≤ (4 / Real.pi ^ 2) * ((M2 : ℝ) / (Q2 : ℝ)) := by positivity
  have hprod : ((4 / Real.pi ^ 2) * ((M1 : ℝ) / (Q1 : ℝ))) * ((4 / Real.pi ^ 2) * ((M2 : ℝ) / (Q2 : ℝ))) ≤ P1 * P2 :=
    mul_le_mul h1 h2 hpos2 (le_trans hpos1 h1)
  have hlhs : ((4 / Real.pi ^ 2) * ((M1 : ℝ) / (Q1 : ℝ))) * ((4 / Real.pi ^ 2) * ((M2 : ℝ) / (Q2 : ℝ))) =
      ((4 / Real.pi ^ 2) ^ 2) * (((M1 : ℝ) * (M2 : ℝ)) / ((Q1 : ℝ) * (Q2 : ℝ))) := by ring
  rw [hlhs] at hprod
  refine ⟨hprod, ?_⟩
  have h405 : (405 : ℝ) / 1000 < 4 / Real.pi ^ 2 := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_sq_lt : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h164 : (164 : ℝ) / 1000 < (4 / Real.pi ^ 2) ^ 2 := by nlinarith
  have hfac_pos : (0 : ℝ) < ((M1 : ℝ) * (M2 : ℝ)) / ((Q1 : ℝ) * (Q2 : ℝ)) := by positivity
  nlinarith

#print axioms legendre_unique_fraction_recovery
#print axioms nearest_peak_close_and_injective
#print axioms shor_coprime_peak_total_prob_ge
#print axioms shor_nontrivial_sqrt_yields_factor
#print axioms ekera_hastad_rsa_euler_bridge
#print axioms ekera_hastad_quadratic_factor_recovery
#print axioms ekera_hastad_2d_peak_product_ge

end AntigravityG52
