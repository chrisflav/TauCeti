/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.BooleanPatterns
public import TauCeti.NumberTheory.ArithmeticFunction.PrimeDivisibilitySum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Mixed divisibility products and higher finite moments

Let `m : ℕ`, put `N = m + 1`, and let `μ_N = empiricalMeasure (· + 1) m` be the uniform
probability measure on `{1, …, N}`. For `p : ℕ` write `f_p(n) = 1_{p ∣ n} - 1 / p` for the
centered divisibility indicator, and for `e : ℕ` write
`ν_p(e) = (1 / p) (1 - 1 / p) ^ e + (1 - 1 / p) (-1 / p) ^ e` for the `e`-th centered moment of
a `Bernoulli(1 / p)` variable.

* For any finite set `P` and natural exponent function `α : ℕ → ℕ`, the `μ_N`-average of
  `∏ p ∈ P, f_p(n) ^ α p` expands exactly over subsets `D ⊆ P` in terms of `⌊N / D.lcm id⌋ / N`
  (`integral_prod_centered_dvd_empiricalMeasure_add_one`), and over `∏ p ∈ D, p` when `P` is
  pairwise coprime (`integral_prod_centered_dvd_empiricalMeasure_add_one_of_pairwise_coprime`).
* When `P` is pairwise coprime, the difference between this mixed product average and the
  independent model product `∏ p ∈ P, ν_p(α p)` admits an explicit remainder bound
  (`abs_integral_prod_centered_dvd_empiricalMeasure_add_one_sub_le`), is uniformly at most
  `(3 / 2) ^ P.card / N` (`abs_integral_prod_centered_dvd_empiricalMeasure_add_one_sub_le_pow`),
  and vanishes over a complete period `(∏ p ∈ P, p) ∣ N`
  (`integral_prod_centered_dvd_empiricalMeasure_add_one_of_dvd`).
* Expanding `(primeDivisibilitySum P a n - A) ^ k` over ordered `k`-tuples `t : Fin k → P` and
  grouping repeated coordinates yields the finite weighted `k`-th moment comparison within
  `(3 / 2) ^ k (∑ p ∈ P, |a p|) ^ k / N` of the model `k`-th moment
  (`abs_integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one_sub_le`), as well as the
  exact complete-period identity
  (`integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one_of_dvd`).

## References

* A. Granville and K. Soundararajan, *Sieving and the Erdős–Kac theorem*, in Equidistribution in
  Number Theory, an Introduction, NATO Sci. Ser. II Math. Phys. Chem. 237, Springer (2007),
  pp. 15–27, Propositions 2 and 4.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti

namespace Probability

/-- Rewriting a power of a centered divisibility indicator in `1_{p ∣ n}`. -/
private lemma centered_dvd_pow_eq (p e n : ℕ) :
    ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^ e =
      ((1 - (p : ℝ)⁻¹) ^ e - (-(p : ℝ)⁻¹) ^ e) * (if p ∣ n then (1 : ℝ) else 0) +
        (-(p : ℝ)⁻¹) ^ e := by
  by_cases hp : p ∣ n <;> simp [hp]

/-- Expansion of a product of powers of centered divisibility indicators over subsets of `P`. -/
private lemma prod_centered_dvd_pow_eq_sum (P : Finset ℕ) (α : ℕ → ℕ) (n : ℕ) :
    (∏ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^ α p) =
      ∑ D ∈ P.powerset,
        (∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
          (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) *
          (if D.lcm id ∣ n then (1 : ℝ) else 0) := by
  simp_rw [centered_dvd_pow_eq]
  rw [prod_add]
  refine sum_congr rfl fun D _ => ?_
  rw [prod_mul_distrib, mul_right_comm _ (∏ p ∈ D, if p ∣ n then (1 : ℝ) else 0)]
  congr 1
  split_ifs with hD
  · exact prod_eq_one fun p hp => by
      have hp' : p ∣ n := (Finset.lcm_dvd_iff.1 hD) p hp
      simp [hp']
  · rw [Finset.lcm_dvd_iff] at hD
    push Not at hD
    rcases hD with ⟨p, hp, hpn⟩
    have hpn' : ¬ p ∣ n := hpn
    exact prod_eq_zero hp (by simp [hpn'])

/-- For any finite `P : Finset ℕ` and exponent function `α : ℕ → ℕ`, the average under the uniform
probability measure on `{1, …, N}` of `∏ p ∈ P, (1_{p ∣ n} - 1 / p) ^ α p` expands over
subsets `D ⊆ P` in terms of `⌊N / D.lcm id⌋ / N`. -/
theorem integral_prod_centered_dvd_empiricalMeasure_add_one
    (m : ℕ) (P : Finset ℕ) (α : ℕ → ℕ) :
    ∫ n, (∏ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^ α p)
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∑ D ∈ P.powerset,
        (∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
          (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) *
          (((m + 1) / D.lcm id : ℕ) / (m + 1 : ℝ)) := by
  simp_rw [integral_empiricalMeasure_add_one, smul_eq_mul, prod_centered_dvd_pow_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [← mul_sum, ← mul_sum, mul_left_comm, sum_range_ite_dvd_add_one, ← div_eq_inv_mul]

/-- For a pairwise coprime finite set `P`, the average under the uniform probability measure on
`{1, …, N}` of `∏ p ∈ P, (1_{p ∣ n} - 1 / p) ^ α p` expands over subsets `D ⊆ P` in terms of
`⌊N / ∏ p ∈ D, p⌋ / N`. -/
theorem integral_prod_centered_dvd_empiricalMeasure_add_one_of_pairwise_coprime
    {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) (α : ℕ → ℕ) (m : ℕ) :
    ∫ n, (∏ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^ α p)
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∑ D ∈ P.powerset,
        (∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
          (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) *
          (((m + 1) / ∏ p ∈ D, p : ℕ) / (m + 1 : ℝ)) := by
  rw [integral_prod_centered_dvd_empiricalMeasure_add_one]
  refine sum_congr rfl fun D hD => ?_
  rw [Finset.lcm_eq_prod (f := id) (hP.mono (coe_subset.2 (mem_powerset.1 hD)))]
  rfl

/-- Subset expansion of the independent Bernoulli centered-product model. -/
private lemma prod_bernoulli_centered_moment_eq_sum (P : Finset ℕ) (α : ℕ → ℕ) :
    (∏ p ∈ P, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p)) =
      ∑ D ∈ P.powerset,
        (∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
          (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) *
          ((∏ p ∈ D, p : ℕ) : ℝ)⁻¹ := by
  have hterm (p : ℕ) :
      (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p =
        ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p) * (p : ℝ)⁻¹ + (-(p : ℝ)⁻¹) ^ α p := by
    ring
  simp_rw [hterm]
  rw [prod_add]
  refine sum_congr rfl fun D _ => ?_
  rw [prod_mul_distrib, Nat.cast_prod, prod_inv_distrib]
  ring

/-- Explicit remainder bound between the uniform-measure average of
`∏ p ∈ P, (1_{p ∣ n} - 1 / p) ^ α p` and the independent Bernoulli model `∏ p ∈ P, ν_p(α p)`,
for any pairwise coprime `P`. -/
theorem abs_integral_prod_centered_dvd_empiricalMeasure_add_one_sub_le
    {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) (α : ℕ → ℕ) (m : ℕ) :
    |∫ n, (∏ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^ α p)
          ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
        ∏ p ∈ P, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p +
          (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p)| ≤
      (∏ p ∈ P, (|(-(p : ℝ)⁻¹) ^ α p| + |(1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p|) -
        ∏ p ∈ P, |(-(p : ℝ)⁻¹) ^ α p|) / (m + 1 : ℝ) := by
  rw [integral_prod_centered_dvd_empiricalMeasure_add_one_of_pairwise_coprime hP,
    prod_bernoulli_centered_moment_eq_sum, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [← add_sum_erase _ _ (empty_mem_powerset P)]
  have hempty :
      (∏ p ∈ (∅ : Finset ℕ), ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
          (∏ p ∈ P \ ∅, (-(p : ℝ)⁻¹) ^ α p) *
          (((m + 1) / ∏ p ∈ (∅ : Finset ℕ), p : ℕ) / (m + 1 : ℝ) -
            ((∏ p ∈ (∅ : Finset ℕ), p : ℕ) : ℝ)⁻¹) = 0 := by
    have hm : (m + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero m
    simp [hm]
  rw [hempty, zero_add]
  calc
    |∑ D ∈ P.powerset.erase ∅,
        (∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
          (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) *
          (((m + 1) / ∏ p ∈ D, p : ℕ) / (m + 1 : ℝ) - ((∏ p ∈ D, p : ℕ) : ℝ)⁻¹)|
      ≤ ∑ D ∈ P.powerset.erase ∅,
          |(∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
            (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) *
            (((m + 1) / ∏ p ∈ D, p : ℕ) / (m + 1 : ℝ) - ((∏ p ∈ D, p : ℕ) : ℝ)⁻¹)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ D ∈ P.powerset.erase ∅,
          (∏ p ∈ D, |(1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p|) *
            (∏ p ∈ P \ D, |(-(p : ℝ)⁻¹) ^ α p|) * (m + 1 : ℝ)⁻¹ := by
        refine sum_le_sum fun D _ => ?_
        rw [abs_mul, abs_mul, abs_prod, abs_prod, ← empiricalMeasure_add_one_real_dvd]
        gcongr
        exact abs_empiricalMeasure_add_one_real_dvd_sub_inv_le m _
    _ = (∑ D ∈ P.powerset.erase ∅,
          (∏ p ∈ D, |(1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p|) *
            (∏ p ∈ P \ D, |(-(p : ℝ)⁻¹) ^ α p|)) * (m + 1 : ℝ)⁻¹ := by
        rw [sum_mul]
    _ = (∏ p ∈ P, (|(-(p : ℝ)⁻¹) ^ α p| + |(1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p|) -
          ∏ p ∈ P, |(-(p : ℝ)⁻¹) ^ α p|) / (m + 1 : ℝ) := by
        rw [div_eq_mul_inv]
        congr 1
        have hsum :
            ∑ D ∈ P.powerset,
                (∏ p ∈ D, |(1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p|) *
                  (∏ p ∈ P \ D, |(-(p : ℝ)⁻¹) ^ α p|) =
              ∏ p ∈ P, (|(-(p : ℝ)⁻¹) ^ α p| + |(1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p|) := by
          rw [← prod_add]
          exact prod_congr rfl fun p _ => add_comm _ _
        rw [eq_sub_iff_add_eq, ← hsum, ← add_sum_erase _ _ (empty_mem_powerset P)]
        simp [add_comm]

/-- Single-factor bound `|v_p| + |w_p| ≤ 3 / 2` whenever `p ≠ 1` or `α p = 0`. -/
private lemma abs_centered_term_add_abs_sub_le {p e : ℕ} (hp : p = 1 → e = 0) :
    |(-(p : ℝ)⁻¹) ^ e| + |(1 - (p : ℝ)⁻¹) ^ e - (-(p : ℝ)⁻¹) ^ e| ≤ (3 / 2 : ℝ) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rcases eq_or_ne e 0 with rfl | he
    · norm_num
    · simp [zero_pow he]
      norm_num
  rcases eq_or_ne p 1 with rfl | hp1
  · simp [hp rfl]
    norm_num
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hu0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hu1 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hp2
  rcases eq_or_ne e 0 with rfl | he
  · norm_num
  have h1 : |(-(p : ℝ)⁻¹) ^ e| ≤ (p : ℝ)⁻¹ := by
    rw [abs_pow, abs_neg, abs_of_nonneg hu0]
    exact pow_le_of_le_one hu0 (hu1.trans (by norm_num)) he
  have h2 : |(1 - (p : ℝ)⁻¹) ^ e - (-(p : ℝ)⁻¹) ^ e| ≤ 1 := by
    have h1u0 : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith
    have h1u1 : 1 - (p : ℝ)⁻¹ ≤ 1 := by linarith
    calc
      |(1 - (p : ℝ)⁻¹) ^ e - (-(p : ℝ)⁻¹) ^ e|
        ≤ |(1 - (p : ℝ)⁻¹) ^ e| + |(-(p : ℝ)⁻¹) ^ e| := abs_sub _ _
      _ ≤ (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹ := by
          rw [abs_of_nonneg (pow_nonneg h1u0 _)]
          exact add_le_add (pow_le_of_le_one h1u0 h1u1 he) h1
      _ = 1 := by ring
  linarith

/-- Uniform mixed-moment comparison: for any pairwise coprime finite set `P` and natural
exponents `α : ℕ → ℕ`, the `μ_N`-average of `∏ p ∈ P, (1_{p ∣ n} - 1 / p) ^ α p` is within
`(3 / 2) ^ P.card / N` of the independent Bernoulli product `∏ p ∈ P, ν_p(α p)`. -/
theorem abs_integral_prod_centered_dvd_empiricalMeasure_add_one_sub_le_pow
    {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) (α : ℕ → ℕ) (m : ℕ) :
    |∫ n, (∏ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^ α p)
          ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
        ∏ p ∈ P, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p +
          (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p)| ≤
      (3 / 2 : ℝ) ^ P.card / (m + 1 : ℝ) := by
  by_cases h1 : ∃ p ∈ P, p = 1 ∧ 0 < α p
  · rcases h1 with ⟨p, hpP, rfl, hα⟩
    have hint : ∀ n : ℕ,
        (∏ q ∈ P, ((if q ∣ n then (1 : ℝ) else 0) - (q : ℝ)⁻¹) ^ α q) = 0 := fun n =>
      prod_eq_zero hpP (by simp [hα.ne'])
    have hmod :
        (∏ q ∈ P, ((q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) ^ α q +
          (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ α q)) = 0 :=
      prod_eq_zero hpP (by simp [hα.ne'])
    simp_rw [hint]
    rw [integral_zero, hmod, sub_zero, abs_zero]
    positivity
  · push Not at h1
    refine (abs_integral_prod_centered_dvd_empiricalMeasure_add_one_sub_le hP α m).trans ?_
    gcongr
    calc
      ∏ p ∈ P, (|(-(p : ℝ)⁻¹) ^ α p| + |(1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p|) -
          ∏ p ∈ P, |(-(p : ℝ)⁻¹) ^ α p|
        ≤ ∏ p ∈ P, (|(-(p : ℝ)⁻¹) ^ α p| + |(1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p|) :=
          sub_le_self _ (prod_nonneg fun _ _ => abs_nonneg _)
      _ ≤ ∏ _p ∈ P, (3 / 2 : ℝ) := by
          gcongr with p hp
          exact abs_centered_term_add_abs_sub_le fun hp1 =>
            Nat.le_zero.1 (h1 p hp hp1)
      _ = (3 / 2 : ℝ) ^ P.card := by rw [prod_const]

/-- Over a complete period, when `∏ p ∈ P, p` divides `N`, the `μ_N`-average of
`∏ p ∈ P, (1_{p ∣ n} - 1 / p) ^ α p` equals the independent Bernoulli product
`∏ p ∈ P, ν_p(α p)` exactly. -/
theorem integral_prod_centered_dvd_empiricalMeasure_add_one_of_dvd
    {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime)
    {m : ℕ} (h : (∏ p ∈ P, p) ∣ m + 1) (α : ℕ → ℕ) :
    ∫ n, (∏ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^ α p)
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∏ p ∈ P, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p +
        (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) := by
  rw [integral_prod_centered_dvd_empiricalMeasure_add_one_of_pairwise_coprime hP,
    prod_bernoulli_centered_moment_eq_sum]
  refine sum_congr rfl fun D hD => ?_
  have hdvd : (∏ p ∈ D, p) ∣ m + 1 :=
    (prod_dvd_prod_of_subset _ _ _ (mem_powerset.1 hD)).trans h
  rw [← empiricalMeasure_add_one_real_dvd, empiricalMeasure_add_one_real_dvd_of_dvd hdvd]

end Probability

end TauCeti

namespace ArithmeticFunction

open TauCeti.Probability

/-- Expansion of the `k`-th moment of `primeDivisibilitySum P a - ∑ p ∈ P, a p / p` over ordered
`k`-tuples in `P`, with repeated coordinates grouped by multiplicity. -/
private lemma integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one
    (P : Finset ℕ) (a : ℕ → ℝ) (k m : ℕ) :
    ∫ n, (primeDivisibilitySum P a n - ∑ p ∈ P, a p / p) ^ k
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin k => P), (∏ j : Fin k, a (t j)) *
        ∫ n, (∏ p ∈ univ.image t, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^
            #{j : Fin k | t j = p})
          ∂(empiricalMeasure (· + 1) m : Measure ℕ) := by
  have hpow (n : ℕ) (hn : n ≠ 0) :
      (primeDivisibilitySum P a n - ∑ p ∈ P, a p / p) ^ k =
        ∑ t ∈ Fintype.piFinset (fun _ : Fin k => P), (∏ j : Fin k, a (t j)) *
          (∏ p ∈ univ.image t, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^
            #{j : Fin k | t j = p}) := by
    have hlin : primeDivisibilitySum P a n - ∑ p ∈ P, a p / p =
        ∑ p ∈ P, a p * ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) := by
      rw [primeDivisibilitySum_apply _ _ hn, sum_filter, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hlin, sum_pow']
    refine sum_congr rfl fun t _ => ?_
    rw [prod_mul_distrib]
    congr 1
    exact prod_comp (fun p => ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹)) t
  rw [integral_empiricalMeasure_add_one, smul_eq_mul]
  simp_rw [hpow _ (Nat.succ_ne_zero _)]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, mul_left_comm, integral_empiricalMeasure_add_one, smul_eq_mul]

/-- Finite weighted `k`-th moment comparison: for a pairwise coprime finite set `P`, arbitrary real
weights `a`, and `k : ℕ`, the `k`-th centered moment of `primeDivisibilitySum P a` about
`∑ p ∈ P, a p / p` under `μ_N` differs from the independent Bernoulli model `k`-th moment by at
most `(3 / 2) ^ k (∑ p ∈ P, |a p|) ^ k / N`. -/
theorem abs_integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one_sub_le
    {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) (a : ℕ → ℝ) (k m : ℕ) :
    |∫ n, (primeDivisibilitySum P a n - ∑ p ∈ P, a p / p) ^ k
          ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
        ∑ t ∈ Fintype.piFinset (fun _ : Fin k => P), (∏ j : Fin k, a (t j)) *
          ∏ p ∈ univ.image t, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ #{j : Fin k | t j = p} +
            (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ #{j : Fin k | t j = p})| ≤
      (3 / 2 : ℝ) ^ k * (∑ p ∈ P, |a p|) ^ k / (m + 1 : ℝ) := by
  rw [integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ t ∈ Fintype.piFinset (fun _ : Fin k => P), (∏ j : Fin k, a (t j)) *
        (∫ n, (∏ p ∈ univ.image t, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^
            #{j : Fin k | t j = p}) ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
          ∏ p ∈ univ.image t, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ #{j : Fin k | t j = p} +
            (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ #{j : Fin k | t j = p}))|
      ≤ ∑ t ∈ Fintype.piFinset (fun _ : Fin k => P),
          |(∏ j : Fin k, a (t j)) *
            (∫ n, (∏ p ∈ univ.image t, ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) ^
                #{j : Fin k | t j = p}) ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
              ∏ p ∈ univ.image t, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ #{j : Fin k | t j = p} +
                (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ #{j : Fin k | t j = p}))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Fintype.piFinset (fun _ : Fin k => P),
          (∏ j : Fin k, |a (t j)|) * ((3 / 2 : ℝ) ^ k / (m + 1 : ℝ)) := by
        refine sum_le_sum fun t ht => ?_
        have hsub : univ.image t ⊆ P :=
          image_subset_iff.2 fun j _ => Fintype.mem_piFinset.1 ht j
        have hcard : (univ.image t).card ≤ k :=
          Finset.card_image_le.trans_eq (Fintype.card_fin k)
        rw [abs_mul, abs_prod]
        gcongr
        exact (abs_integral_prod_centered_dvd_empiricalMeasure_add_one_sub_le_pow
          (hP.mono (coe_subset.2 hsub)) _ m).trans
          (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) (by positivity))
    _ = (3 / 2 : ℝ) ^ k * (∑ p ∈ P, |a p|) ^ k / (m + 1 : ℝ) := by
        rw [← sum_mul, ← sum_pow' (f := fun p => |a p|), mul_div_assoc',
          mul_comm ((∑ p ∈ P, |a p|) ^ k)]

/-- Over a complete period, when `∏ p ∈ P, p` divides `N`, the `k`-th centered moment of
`primeDivisibilitySum P a` under `μ_N` equals the independent Bernoulli model `k`-th moment
exactly. -/
theorem integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one_of_dvd
    {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime)
    {m : ℕ} (h : (∏ p ∈ P, p) ∣ m + 1) (a : ℕ → ℝ) (k : ℕ) :
    ∫ n, (primeDivisibilitySum P a n - ∑ p ∈ P, a p / p) ^ k
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin k => P), (∏ j : Fin k, a (t j)) *
        ∏ p ∈ univ.image t, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ #{j : Fin k | t j = p} +
          (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ #{j : Fin k | t j = p}) := by
  rw [integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one]
  refine sum_congr rfl fun t ht => ?_
  have hsub : univ.image t ⊆ P :=
    image_subset_iff.2 fun j _ => Fintype.mem_piFinset.1 ht j
  rw [integral_prod_centered_dvd_empiricalMeasure_add_one_of_dvd
    (hP.mono (coe_subset.2 hsub)) ((prod_dvd_prod_of_subset _ _ _ hsub).trans h)]

end ArithmeticFunction
