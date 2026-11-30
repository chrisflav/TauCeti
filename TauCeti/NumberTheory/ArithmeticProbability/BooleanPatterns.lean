/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Divisibility
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Boolean divisibility patterns for a uniform positive integer

For `m : ℕ` put `N = m + 1` and let `μ_N = empiricalMeasure (· + 1) m` be the uniform
probability measure on `{1, …, N}`. Extending the pairwise divisibility counts of
`TauCeti.NumberTheory.ArithmeticProbability.Divisibility`, this file evaluates probabilities of
arbitrary finite conjunctions of divisibility and non-divisibility conditions.

* The event that every member of `P : Finset ℕ` divides the sample has probability
  `⌊N / P.lcm id⌋ / N` (`empiricalMeasure_add_one_real_forall_dvd`); for pairwise coprime moduli
  this becomes `⌊N / ∏ p ∈ P, p⌋ / N`.
* Inclusion–exclusion expands the probability of the Boolean pattern
  `{n | (∀ d ∈ S, d ∣ n) ∧ (∀ e ∈ T, ¬ e ∣ n)}` as an alternating sum over `U ⊆ T` of the
  simultaneous divisibility probabilities for `S ∪ U`
  (`empiricalMeasure_add_one_real_dvd_and_not_dvd`).
* When `S` and `T` are disjoint and `S ∪ T` is pairwise coprime, the pattern probability differs
  from the independent Bernoulli model `(∏ p ∈ S, 1 / p) * (∏ q ∈ T, (1 - 1 / q))` by at most
  `2 ^ T.card / N` (`abs_empiricalMeasure_add_one_real_dvd_and_not_dvd_sub_le`), and equals it
  exactly over a complete period `(∏ p ∈ S ∪ T, p) ∣ N`
  (`empiricalMeasure_add_one_real_dvd_and_not_dvd_of_dvd`).
* Summing over all `S ⊆ P` for pairwise coprime `P` gives total absolute atom error at most
  `3 ^ P.card / N` (`sum_abs_empiricalMeasure_add_one_real_dvd_and_not_dvd_sub_le`).

## References

* T. Tao, *254A, Supplement 4: Probabilistic models and heuristics for the primes*, lecture
  notes (2015), Section 3.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti

namespace Probability

/-- Under the uniform probability measure on `{1, …, N}`, the probability that every member of `P`
divides the sample is `⌊N / P.lcm id⌋ / N`. -/
theorem empiricalMeasure_add_one_real_forall_dvd (m : ℕ) (P : Finset ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ d ∈ P, d ∣ n} =
      ((m + 1) / P.lcm id : ℕ) / (m + 1 : ℝ) := by
  simp_rw [← Finset.lcm_dvd_iff]
  exact empiricalMeasure_add_one_real_dvd m (P.lcm id)

/-- For a pairwise coprime finite set `P`, the probability under the uniform measure on `{1, …, N}`
that every member of `P` divides the sample is `⌊N / ∏ p ∈ P, p⌋ / N`. -/
theorem empiricalMeasure_add_one_real_forall_dvd_of_pairwise_coprime {P : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (m : ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ p ∈ P, p ∣ n} =
      ((m + 1) / ∏ p ∈ P, p : ℕ) / (m + 1 : ℝ) := by
  rw [empiricalMeasure_add_one_real_forall_dvd, Finset.lcm_eq_prod (f := id) hP]
  rfl

/-- Inclusion–exclusion indicator identity for a Boolean divisibility pattern. -/
private lemma indicator_dvd_and_not_dvd_eq_sum (S T : Finset ℕ) (n : ℕ) :
    {n | (∀ d ∈ S, d ∣ n) ∧ (∀ e ∈ T, ¬ e ∣ n)}.indicator (1 : ℕ → ℝ) n =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card *
        {n | ∀ x ∈ S ∪ U, x ∣ n}.indicator (1 : ℕ → ℝ) n := by
  classical
  have hind :
      {n | (∀ d ∈ S, d ∣ n) ∧ (∀ e ∈ T, ¬ e ∣ n)}.indicator (1 : ℕ → ℝ) n =
        (∏ d ∈ S, if d ∣ n then (1 : ℝ) else 0) *
          ∏ e ∈ T, (1 + -(if e ∣ n then (1 : ℝ) else 0)) := by
    by_cases h : (∀ d ∈ S, d ∣ n) ∧ (∀ e ∈ T, ¬ e ∣ n)
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      rw [prod_eq_one (fun d hd => by simp [h.1 d hd]),
        prod_eq_one (fun e he => by simp [h.2 e he]), mul_one]
    · rw [Set.indicator_of_notMem h]
      rw [not_and_or] at h
      rcases h with hS | hT
      · push Not at hS
        rcases hS with ⟨d, hd, hdn⟩
        rw [prod_eq_zero hd (by simp [hdn]), zero_mul]
      · push Not at hT
        rcases hT with ⟨e, he, hen⟩
        rw [prod_eq_zero he (by simp [hen]), mul_zero]
  rw [hind, prod_one_add, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  have hprod : ∏ e ∈ U, -(if e ∣ n then (1 : ℝ) else 0) =
      (-1 : ℝ) ^ U.card * ∏ e ∈ U, (if e ∣ n then (1 : ℝ) else 0) := by
    rw [prod_neg]
  rw [hprod, mul_left_comm]
  congr 1
  by_cases hSU : ∀ x ∈ S ∪ U, x ∣ n
  · rw [Set.indicator_of_mem hSU, Pi.one_apply,
      prod_eq_one (fun d hd => by simp [hSU d (mem_union_left U hd)]),
      prod_eq_one (fun e he => by simp [hSU e (mem_union_right S he)]), mul_one]
  · rw [Set.indicator_of_notMem hSU]
    push Not at hSU
    rcases hSU with ⟨x, hx, hxn⟩
    rcases mem_union.1 hx with hxS | hxU
    · rw [prod_eq_zero hxS (by simp [hxn]), zero_mul]
    · rw [prod_eq_zero hxU (by simp [hxn]), mul_zero]

/-- Under the uniform probability measure on `{1, …, N}`, the probability of the Boolean
divisibility pattern `{n | (∀ d ∈ S, d ∣ n) ∧ (∀ e ∈ T, ¬ e ∣ n)}` is given by
inclusion–exclusion over subsets `U ⊆ T`. -/
theorem empiricalMeasure_add_one_real_dvd_and_not_dvd (m : ℕ) (S T : Finset ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real
        {n | (∀ d ∈ S, d ∣ n) ∧ (∀ e ∈ T, ¬ e ∣ n)} =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card *
        (((m + 1) / (S ∪ U).lcm id : ℕ) / (m + 1 : ℝ)) := by
  rw [Measure.real_def, empiricalMeasure_apply_toReal .of_discrete]
  simp_rw [indicator_dvd_and_not_dvd_eq_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [← mul_sum, mul_left_comm, ← empiricalMeasure_apply_toReal .of_discrete, ← Measure.real_def,
    empiricalMeasure_add_one_real_forall_dvd]

/-- Inclusion–exclusion for Boolean divisibility patterns when `S ∪ T` is pairwise coprime. -/
theorem empiricalMeasure_add_one_real_dvd_and_not_dvd_of_pairwise_coprime
    {S T : Finset ℕ} (hcop : ((S ∪ T : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime) (m : ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real
        {n | (∀ p ∈ S, p ∣ n) ∧ (∀ q ∈ T, ¬ q ∣ n)} =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card *
        (((m + 1) / ∏ p ∈ S ∪ U, p : ℕ) / (m + 1 : ℝ)) := by
  rw [empiricalMeasure_add_one_real_dvd_and_not_dvd]
  refine sum_congr rfl fun U hU => ?_
  have hSU : ((S ∪ U : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime :=
    hcop.mono (coe_subset.2 (union_subset_union Subset.rfl (mem_powerset.1 hU)))
  rw [Finset.lcm_eq_prod (f := id) hSU]
  rfl

/-- Inclusion–exclusion expansion of the Bernoulli-product pattern probability. -/
private lemma prod_inv_mul_prod_one_sub_inv_eq_sum {S T : Finset ℕ} (hST : Disjoint S T) :
    (∏ p ∈ S, (p : ℝ)⁻¹) * (∏ q ∈ T, (1 - (q : ℝ)⁻¹)) =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card * ((∏ p ∈ S ∪ U, p : ℕ) : ℝ)⁻¹ := by
  have hsub : ∏ q ∈ T, (1 - (q : ℝ)⁻¹) =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card * ∏ q ∈ U, (q : ℝ)⁻¹ := by
    simp_rw [sub_eq_add_neg]
    rw [prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_neg]
  rw [hsub, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [mul_left_comm, prod_union (hST.mono_right (mem_powerset.1 hU)), Nat.cast_mul, mul_inv,
    Nat.cast_prod, Nat.cast_prod, prod_inv_distrib, prod_inv_distrib]

/-- For disjoint `S` and `T` whose union is pairwise coprime, the probability of the Boolean
divisibility pattern `{n | (∀ p ∈ S, p ∣ n) ∧ (∀ q ∈ T, ¬ q ∣ n)}` under the uniform measure on
`{1, …, N}` differs from `(∏ p ∈ S, 1 / p) * (∏ q ∈ T, (1 - 1 / q))` by at most
`2 ^ T.card / N`. -/
theorem abs_empiricalMeasure_add_one_real_dvd_and_not_dvd_sub_le
    {S T : Finset ℕ} (hST : Disjoint S T)
    (hcop : ((S ∪ T : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime) (m : ℕ) :
    |(empiricalMeasure (· + 1) m : Measure ℕ).real
        {n | (∀ p ∈ S, p ∣ n) ∧ (∀ q ∈ T, ¬ q ∣ n)} -
      (∏ p ∈ S, (p : ℝ)⁻¹) * (∏ q ∈ T, (1 - (q : ℝ)⁻¹))| ≤
      (2 : ℝ) ^ T.card / (m + 1 : ℝ) := by
  rw [empiricalMeasure_add_one_real_dvd_and_not_dvd_of_pairwise_coprime hcop,
    prod_inv_mul_prod_one_sub_inv_eq_sum hST, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card *
        (((m + 1) / ∏ p ∈ S ∪ U, p : ℕ) / (m + 1 : ℝ) - ((∏ p ∈ S ∪ U, p : ℕ) : ℝ)⁻¹)|
      ≤ ∑ U ∈ T.powerset, |(-1 : ℝ) ^ U.card *
          (((m + 1) / ∏ p ∈ S ∪ U, p : ℕ) / (m + 1 : ℝ) - ((∏ p ∈ S ∪ U, p : ℕ) : ℝ)⁻¹)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ T.powerset, (m + 1 : ℝ)⁻¹ := by
        refine sum_le_sum fun U _ => ?_
        rw [abs_mul, abs_neg_one_pow, one_mul, ← empiricalMeasure_add_one_real_dvd]
        exact abs_empiricalMeasure_add_one_real_dvd_sub_inv_le m (∏ p ∈ S ∪ U, p)
    _ = (2 : ℝ) ^ T.card / (m + 1 : ℝ) := by
        rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]

/-- Over a complete period, when `∏ p ∈ S ∪ T, p` divides `N`, the Boolean divisibility pattern
`{n | (∀ p ∈ S, p ∣ n) ∧ (∀ q ∈ T, ¬ q ∣ n)}` has exact Bernoulli product probability
`(∏ p ∈ S, 1 / p) * (∏ q ∈ T, (1 - 1 / q))`. -/
theorem empiricalMeasure_add_one_real_dvd_and_not_dvd_of_dvd
    {S T : Finset ℕ} (hST : Disjoint S T)
    (hcop : ((S ∪ T : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime)
    {m : ℕ} (h : (∏ p ∈ S ∪ T, p) ∣ m + 1) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real
        {n | (∀ p ∈ S, p ∣ n) ∧ (∀ q ∈ T, ¬ q ∣ n)} =
      (∏ p ∈ S, (p : ℝ)⁻¹) * (∏ q ∈ T, (1 - (q : ℝ)⁻¹)) := by
  rw [empiricalMeasure_add_one_real_dvd_and_not_dvd_of_pairwise_coprime hcop,
    prod_inv_mul_prod_one_sub_inv_eq_sum hST]
  refine sum_congr rfl fun U hU => ?_
  have hdvd : (∏ p ∈ S ∪ U, p) ∣ m + 1 :=
    (prod_dvd_prod_of_subset _ _ _ (union_subset_union Subset.rfl (mem_powerset.1 hU))).trans h
  rw [← empiricalMeasure_add_one_real_dvd, empiricalMeasure_add_one_real_dvd_of_dvd hdvd]

/-- For a pairwise coprime finite set `P`, the sum over all `S ⊆ P` of the absolute errors
between the empirical Boolean pattern probabilities on `{1, …, N}` and the corresponding
independent Bernoulli product probabilities is at most `3 ^ P.card / N`. -/
theorem sum_abs_empiricalMeasure_add_one_real_dvd_and_not_dvd_sub_le
    {P : Finset ℕ} (hcop : (P : Set ℕ).Pairwise Nat.Coprime) (m : ℕ) :
    ∑ S ∈ P.powerset,
        |(empiricalMeasure (· + 1) m : Measure ℕ).real
            {n | (∀ p ∈ S, p ∣ n) ∧ (∀ q ∈ P \ S, ¬ q ∣ n)} -
          (∏ p ∈ S, (p : ℝ)⁻¹) * (∏ q ∈ P \ S, (1 - (q : ℝ)⁻¹))| ≤
      (3 : ℝ) ^ P.card / (m + 1 : ℝ) := by
  calc
    ∑ S ∈ P.powerset,
        |(empiricalMeasure (· + 1) m : Measure ℕ).real
            {n | (∀ p ∈ S, p ∣ n) ∧ (∀ q ∈ P \ S, ¬ q ∣ n)} -
          (∏ p ∈ S, (p : ℝ)⁻¹) * (∏ q ∈ P \ S, (1 - (q : ℝ)⁻¹))|
      ≤ ∑ S ∈ P.powerset, (2 : ℝ) ^ (P \ S).card / (m + 1 : ℝ) := by
        refine sum_le_sum fun S hS => ?_
        have hSsub : S ⊆ P := mem_powerset.1 hS
        exact abs_empiricalMeasure_add_one_real_dvd_and_not_dvd_sub_le
          disjoint_sdiff_self_right (by rwa [union_sdiff_of_subset hSsub]) m
    _ = (∑ S ∈ P.powerset, (1 : ℝ) ^ S.card * (2 : ℝ) ^ (P.card - S.card)) / (m + 1 : ℝ) := by
        rw [sum_div]
        refine sum_congr rfl fun S hS => ?_
        rw [one_pow, one_mul, card_sdiff_of_subset (mem_powerset.1 hS)]
    _ = (3 : ℝ) ^ P.card / (m + 1 : ℝ) := by
        rw [sum_pow_mul_eq_add_pow]
        norm_num

end Probability

end TauCeti
