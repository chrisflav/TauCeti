/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import TauCeti.Algebra.Module.Lattice
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
import TauCeti.RingTheory.DedekindDomain.AdicValuation.TensorFractionField
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Local
import TauCeti.RingTheory.DedekindDomain.PseudoBasis

/-!
# Existence of common pseudo-bases for lattices

Any two full `R`-lattices `M` and `N` in a finite-dimensional `K`-vector space `V` over the
fraction field `K` of a Dedekind domain `R` admit a common pseudo-basis: a `K`-basis `b` of `V`
and nonzero fractional ideals `𝔞` and `𝔟` such that `M = ⊕ 𝔞ᵢ bᵢ`, `N = ⊕ 𝔟ᵢ bᵢ`, and the
ratios `𝔟ᵢ 𝔞ᵢ⁻¹` satisfy `Antitone (fun i ↦ 𝔟 i * (𝔞 i)⁻¹)`.

## Main results

* `Submodule.exists_common_pseudoBasis`: existence of an ordered common pseudo-basis for any two
  full lattices.
-/

public section

open Module Submodule TensorProduct WithZero IsDedekindDomain
open scoped nonZeroDivisors Pointwise

namespace Submodule

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a field, every full lattice is the whole ambient space, giving a trivial common
pseudo-basis. -/
private theorem exists_common_pseudoBasis_of_isField (hR : IsField R)
    {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (M N : Submodule R V) [M.IsFullLattice K] [N.IsFullLattice K] :
    ∃ (b : Basis (Fin (finrank K V)) K V)
      (𝔞 𝔟 : Fin (finrank K V) → FractionalIdeal R⁰ K),
      (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔟 i ≠ 0) ∧
      Antitone (fun i ↦ 𝔟 i * (𝔞 i)⁻¹) ∧
      (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ (𝔞 i : Submodule R K)) ∧
      (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔟 i : Submodule R K)) := by
  have : Module.Finite K V := Module.Finite.of_isFullLattice M
  let : Field R := hR.toField
  have hsurj : Function.Surjective (algebraMap R K) := by
    intro y
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj R⁰ y
    refine ⟨r * (s : R)⁻¹, ?_⟩
    apply (IsLocalization.map_units K s).mul_left_injective
    calc
      algebraMap R K (r * (s : R)⁻¹) * algebraMap R K s
          = algebraMap R K r * (algebraMap R K (s : R)⁻¹ * algebraMap R K s) := by
        rw [map_mul, mul_assoc]
      _ = algebraMap R K r := by
        rw [← map_mul, inv_mul_cancel₀ (nonZeroDivisors.ne_zero s.property), map_one, mul_one]
      _ = y * algebraMap R K s := hrs.symm
  have hall_eq_top (L : Submodule R V) [L.IsFullLattice K] : (L : Set V) = Set.univ := by
    have hK : ∀ (c : K) (x : V), x ∈ L → c • x ∈ L := fun c x hx ↦ by
      obtain ⟨r, rfl⟩ := hsurj c
      rw [algebraMap_smul]
      exact L.smul_mem r hx
    let LK : Submodule K V :=
      { carrier := L
        add_mem' := L.add_mem
        zero_mem' := L.zero_mem
        smul_mem' := hK }
    have htop : LK = ⊤ := eq_top_iff.mpr <| by
      rw [← IsFullLattice.span_eq_top (A := K) (M := L), Submodule.span_le]
      exact fun x hx ↦ hx
    exact Set.eq_univ_iff_forall.mpr fun x ↦ show x ∈ LK from htop ▸ Submodule.mem_top
  refine ⟨Module.finBasis K V, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_ne_zero,
    fun _ ↦ one_ne_zero, fun _ _ _ ↦ by simp, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx : x ∈ M := (Set.eq_univ_iff_forall.mp (hall_eq_top M)) x
    refine iff_of_true hx fun i ↦ ?_
    obtain ⟨r, hr⟩ := hsurj ((Module.finBasis K V).repr x i)
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r, hr⟩
  · have hx : x ∈ N := (Set.eq_univ_iff_forall.mp (hall_eq_top N)) x
    refine iff_of_true hx fun i ↦ ?_
    obtain ⟨r, hr⟩ := hsurj ((Module.finBasis K V).repr x i)
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r, hr⟩

/-- Local data for the induction step when `N ≤ M` and `N ≠ M`: extracts the finite set `S` of
places where the completions differ, adapted local bases `b_v`, and the minimal global ideal divisor
`D₀` such that `N' := D₀⁻¹ • N` satisfies `N ≤ N' ≤ M` and captures `b_v v 0`. -/
private theorem exists_minimal_divisor_split (hR : ¬IsField R)
    {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    {n : ℕ} (hn : finrank K V = n + 1)
    {M N : Submodule R V} [M.IsFullLattice K] [N.IsFullLattice K]
    (hNM : N ≤ M) (hne : N ≠ M) :
    ∃ (S : Finset (HeightOneSpectrum R))
      (a_v : HeightOneSpectrum R → Fin (n + 1) → ℤ)
      (b_v : ∀ v : HeightOneSpectrum R,
        Basis (Fin (n + 1)) (v.adicCompletionIntegers K) (completionLattice (K := K) v M))
      (D₀ : Ideal R),
      S.Nonempty ∧
      (∀ v, v ∉ S → completionLattice (K := K) v M = completionLattice (K := K) v N) ∧
      D₀ ≠ ⊥ ∧
      smulFrac ((D₀ : FractionalIdeal R⁰ K)⁻¹) N ≤ M ∧
      N ≤ smulFrac ((D₀ : FractionalIdeal R⁰ K)⁻¹) N ∧
      (∀ v, (b_v v 0 : v.adicCompletion K ⊗[K] V) ∈
        completionLattice (K := K) v (smulFrac ((D₀ : FractionalIdeal R⁰ K)⁻¹) N)) ∧
      (∀ v, Monotone (a_v v) ∧
        (letI := completionLattice_isFullLattice (K := K) v M
         letI := completionLattice_isFullLattice (K := K) v N
         (completionLattice (K := K) v M).latticeElementaryDivisors (v.adicCompletion K)
           (completionLattice (K := K) v N) = Finset.univ.val.map (a_v v)) ∧
        FractionalIdeal.count K v (D₀ : FractionalIdeal R⁰ K) = a_v v 0) := by
  classical
  have : Module.Finite K V := Module.Finite.of_isFullLattice M
  have hev : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite,
      completionLattice (K := K) v M = completionLattice (K := K) v N := by
    filter_upwards [TauCeti.eventually_baseChange_le (K := K) (IsLattice.fg K M)
      (IsFullLattice.span_eq_top (A := K) (M := N))] with v hv
    exact completionLattice_eq_iff.mpr (le_antisymm hv (Submodule.baseChange_mono _ hNM))
  let S : Finset (HeightOneSpectrum R) :=
    (Filter.eventually_cofinite.mp hev).toFinset
  have hS_iff (v : HeightOneSpectrum R) :
      v ∈ S ↔ completionLattice (K := K) v M ≠ completionLattice (K := K) v N := by
    simp [S]
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    rw [TauCeti.eq_iff_forall_baseChange_adicCompletionIntegers_eq K hR]
    intro v
    rw [← completionLattice_eq_iff]
    by_contra hne_v
    have hv : v ∈ S := (hS_iff v).mpr fun heq ↦ hne_v heq.symm
    rw [h] at hv
    exact Finset.notMem_empty v hv
  have hloc (v : HeightOneSpectrum R) :
      ∃ (π : v.adicCompletionIntegers K) (_ : Irreducible π)
        (a : Fin (n + 1) → ℤ)
        (b : Basis (Fin (n + 1)) (v.adicCompletionIntegers K) (completionLattice (K := K) v M))
        (c : Basis (Fin (n + 1)) (v.adicCompletionIntegers K) (completionLattice (K := K) v N)),
        Monotone a ∧
        (letI := completionLattice_isFullLattice (K := K) v M
         letI := completionLattice_isFullLattice (K := K) v N
         (completionLattice (K := K) v M).latticeElementaryDivisors (v.adicCompletion K)
           (completionLattice (K := K) v N) = Finset.univ.val.map a) ∧
        ∀ i, (c i : v.adicCompletion K ⊗[K] V) =
          (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π ^ a i) •
            (b i : v.adicCompletion K ⊗[K] V) := by
    have := completionLattice_isFullLattice (K := K) v M
    have := completionLattice_isFullLattice (K := K) v N
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
    obtain ⟨a₀, b₀, c₀, ha₀, hD, hbc⟩ :=
      (completionLattice (K := K) v M).exists_basis_latticeElementaryDivisors
        (completionLattice (K := K) v N) hπ (K := v.adicCompletion K)
    have hfr : finrank (v.adicCompletion K) (v.adicCompletion K ⊗[K] V) = n + 1 := by
      rw [Module.finrank_eq_card_basis
        ((TensorProduct.isBaseChange K V (v.adicCompletion K)).basis (Module.finBasis K V)),
        Fintype.card_fin, hn]
    let e : Fin (n + 1) ≃ Fin (finrank (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)) :=
      (finCongr hfr).symm
    refine ⟨π, hπ, a₀ ∘ e, b₀.reindex e.symm, c₀.reindex e.symm, fun i j hij ↦ ha₀ ?_, ?_,
      fun i ↦ ?_⟩
    · simpa [e] using hij
    · rw [hD, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    · simp [hbc (e i)]
  choose π_v hπ_v a_v b_v c_v ha_v hD_v hbc_v using hloc
  let πK (v : HeightOneSpectrum R) : v.adicCompletion K :=
    algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (π_v v)
  have hπval (v : HeightOneSpectrum R) : Valued.v (πK v) = exp (-1) :=
    v.valued_algebraMap_eq_exp_neg_one_of_irreducible (hπ_v v)
  have ha0 (v : HeightOneSpectrum R) (i : Fin (n + 1)) : 0 ≤ a_v v i := by
    have := completionLattice_isFullLattice (K := K) v M
    let BM := (b_v v).extendOfIsFullLattice (v.adicCompletion K)
    have hmemM : (c_v v i : v.adicCompletion K ⊗[K] V) ∈ completionLattice (K := K) v M :=
      completionLattice_mono hNM (c_v v i).property
    let z : completionLattice (K := K) v M := ⟨_, hmemM⟩
    have hcoord : πK v ^ a_v v i =
        algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ((b_v v).repr z i) := by
      have hz : (z : v.adicCompletion K ⊗[K] V) = πK v ^ a_v v i • BM i := by
        change (c_v v i : v.adicCompletion K ⊗[K] V) = _
        rw [hbc_v v i, Basis.extendOfIsFullLattice_apply]
      have hrepr := congrArg (fun y ↦ BM.repr y i) hz
      rw [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same,
        Module.Basis.extendOfIsFullLattice_repr_coe (v.adicCompletion K)] at hrepr
      exact hrepr.symm
    have hle1 : Valued.v (πK v ^ a_v v i) ≤ 1 := by
      rw [hcoord]
      exact ((b_v v).repr z i).property
    rw [map_zpow₀, hπval v, ← exp_zsmul, zsmul_eq_mul, mul_neg_one, exp_le_one_iff] at hle1
    exact neg_nonpos.mp hle1
  have ha_notMem (v : HeightOneSpectrum R) (hv : v ∉ S) (i : Fin (n + 1)) : a_v v i = 0 := by
    have := completionLattice_isFullLattice (K := K) v M
    have := completionLattice_isFullLattice (K := K) v N
    have heq : completionLattice (K := K) v M = completionLattice (K := K) v N := by
      by_contra hne_v
      exact hv ((hS_iff v).mpr hne_v)
    have hD := hD_v v
    rw [(Submodule.latticeElementaryDivisors_eq_replicate_zero_iff
      (completionLattice (K := K) v M) (completionLattice (K := K) v N)).mpr heq] at hD
    refine Multiset.eq_of_mem_replicate
      (n := finrank (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)) ?_
    rw [hD]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, rfl⟩
  let D₀ : Ideal R := ∏ v ∈ S, v.asIdeal ^ (a_v v 0).toNat
  have hD₀ : D₀ ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ v.ne_bot
  have hD₀_count (v : HeightOneSpectrum R) :
      FractionalIdeal.count K v (D₀ : FractionalIdeal R⁰ K) = a_v v 0 := by
    change FractionalIdeal.count K v (FractionalIdeal.coeIdealHom R⁰ K D₀) = a_v v 0
    rw [map_prod]
    simp only [FractionalIdeal.coeIdealHom_apply]
    rw [FractionalIdeal.count_prod K v S _ fun w _ ↦
      FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero _ w.ne_bot)]
    have hsum : (∑ w ∈ S, FractionalIdeal.count K v
        ((w.asIdeal ^ (a_v w 0).toNat : Ideal R) : FractionalIdeal R⁰ K)) =
        ∑ w ∈ S, if w = v then a_v w 0 else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow K v,
        FractionalIdeal.count_maximal]
      split_ifs with hw
      · subst hw
        rw [mul_one, Int.toNat_of_nonneg (ha0 w 0)]
      · rw [mul_zero]
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with hv
    · rfl
    · exact (ha_notMem v hv 0).symm
  let N' := smulFrac ((D₀ : FractionalIdeal R⁰ K)⁻¹) N
  have hN'M : N' ≤ M := by
    rw [TauCeti.le_iff_forall_baseChange_adicCompletionIntegers_le K hR]
    intro v
    rw [← completionLattice_le_iff, completionLattice_le_iff_forall_one_tmul_mem]
    intro y hy
    let T : Submodule R V := ((completionLattice (K := K) v M).restrictScalars R).comap
      ((TensorProduct.mk K (v.adicCompletion K) V 1).restrictScalars R)
    have hT : N' ≤ T := fun z hz ↦ by
      induction hz using smulFrac_induction with
      | zero => exact T.zero_mem
      | add _ _ _ _ ha hb => exact T.add_mem ha hb
      | smul r _ _ ha => exact T.smul_mem r ha
      | mem r hr x hx =>
        change (1 : v.adicCompletion K) ⊗ₜ[K] (r • x) ∈ completionLattice (K := K) v M
        rw [← TensorProduct.smul_tmul, ← algebraMap_smul (v.adicCompletion K) r,
          ← TensorProduct.smul_tmul']
        have hx_mem : (1 : v.adicCompletion K) ⊗ₜ[K] x ∈ completionLattice (K := K) v N :=
          one_tmul_mem_completionLattice hx
        let coord := (c_v v).repr ⟨_, hx_mem⟩
        have hx_sum : (1 : v.adicCompletion K) ⊗ₜ[K] x =
            ∑ i, (coord i : v.adicCompletion K) • (c_v v i : v.adicCompletion K ⊗[K] V) := by
          have h := congrArg Subtype.val ((c_v v).sum_repr ⟨_, hx_mem⟩)
          rw [AddSubmonoidClass.coe_finsetSum] at h
          refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [SetLike.val_smul, ← algebraMap_smul (v.adicCompletion K)]
          rfl
        rw [hx_sum, Finset.smul_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [hbc_v v i,
          smul_comm (algebraMap K (v.adicCompletion K) r) (coord i : v.adicCompletion K),
          smul_smul (algebraMap K (v.adicCompletion K) r) (πK v ^ a_v v i)]
        have hval_r : Valued.v (algebraMap K (v.adicCompletion K) r) = v.valuation K r := by
          rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
            Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        have hrval : Valued.v (algebraMap K (v.adicCompletion K) r * πK v ^ a_v v i) ≤ 1 := by
          have h1 : Valued.v (algebraMap K (v.adicCompletion K) r) ≤ exp (a_v v 0) := by
            rw [hval_r]
            calc
              v.valuation K r ≤ exp (-FractionalIdeal.count K v
                  ((D₀ : FractionalIdeal R⁰ K)⁻¹)) :=
                FractionalIdeal.valuation_le_exp_neg_count_of_mem v hr
              _ = exp (a_v v 0) := by
                rw [FractionalIdeal.count_inv, neg_neg, hD₀_count v]
          rw [map_mul, map_zpow₀, hπval v, ← exp_zsmul, zsmul_eq_mul, mul_neg_one]
          calc
            Valued.v (algebraMap K (v.adicCompletion K) r) * exp (-a_v v i)
                ≤ exp (a_v v 0) * exp (-a_v v i) := by gcongr
            _ = exp (a_v v 0 - a_v v i) := by rw [← exp_add, sub_eq_add_neg]
            _ ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr (ha_v v (Fin.zero_le i)))
        let s₀ : v.adicCompletionIntegers K :=
          ⟨algebraMap K (v.adicCompletion K) r * πK v ^ a_v v i,
            (HeightOneSpectrum.mem_adicCompletionIntegers R K v).mpr hrval⟩
        change algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (coord i) •
            (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) s₀ •
              (b_v v i : v.adicCompletion K ⊗[K] V)) ∈
          completionLattice (K := K) v M
        rw [algebraMap_smul, algebraMap_smul]
        exact Submodule.smul_mem _ (coord i) (Submodule.smul_mem _ s₀ (b_v v i).property)
    exact hT hy
  have hb0_mem (v : HeightOneSpectrum R) :
      (b_v v 0 : v.adicCompletion K ⊗[K] V) ∈ completionLattice (K := K) v N' := by
    have hD₀_inv : (D₀ : FractionalIdeal R⁰ K)⁻¹ ≠ 0 :=
      inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hD₀)
    obtain ⟨r, hr, hrval⟩ := FractionalIdeal.exists_mem_valuation_eq_exp_neg_count v hD₀_inv
    have hsmul_N' : ∀ y ∈ completionLattice (K := K) v N,
        algebraMap K (v.adicCompletion K) r • y ∈ completionLattice (K := K) v N' := by
      intro y hy
      induction hy using completionLattice_induction with
      | zero => simp
      | add _ _ _ _ ha hb =>
        rw [smul_add]
        exact add_mem ha hb
      | smul o _ _ ha =>
        rw [smul_comm]
        exact Submodule.smul_mem _ o ha
      | mem x hx =>
        rw [algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
        exact one_tmul_mem_completionLattice (smul_mem_smulFrac hr hx)
    have hc0 := hsmul_N' _ (c_v v 0).property
    rw [hbc_v v 0, smul_smul] at hc0
    let u : v.adicCompletion K := algebraMap K (v.adicCompletion K) r * πK v ^ a_v v 0
    have hval_r : Valued.v (algebraMap K (v.adicCompletion K) r) = v.valuation K r := by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hu_val : Valued.v u = 1 := by
      rw [map_mul, map_zpow₀, hπval v, ← exp_zsmul, zsmul_eq_mul, mul_neg_one,
        hval_r, hrval, FractionalIdeal.count_inv, neg_neg, hD₀_count v, ← exp_add]
      simp
    have hu0 : u ≠ 0 := by
      intro h
      have h0 : Valued.v u = 0 := by rw [h, map_zero]
      rw [hu_val] at h0
      exact one_ne_zero h0
    have huinv_val : Valued.v u⁻¹ ≤ 1 := by
      rw [map_inv₀, hu_val, inv_one]
    let uinv : v.adicCompletionIntegers K :=
      ⟨u⁻¹, (HeightOneSpectrum.mem_adicCompletionIntegers R K v).mpr huinv_val⟩
    have hmem := Submodule.smul_mem _ uinv hc0
    change u⁻¹ • (u • (b_v v 0 : v.adicCompletion K ⊗[K] V)) ∈
      completionLattice (K := K) v N' at hmem
    rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at hmem
  have hNN' : N ≤ N' := by
    have h1 : (1 : FractionalIdeal R⁰ K) ≤ (D₀ : FractionalIdeal R⁰ K)⁻¹ := by
      have hne : (D₀ : FractionalIdeal R⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hD₀
      calc
        (1 : FractionalIdeal R⁰ K) = (D₀ : FractionalIdeal R⁰ K) * (D₀ : FractionalIdeal R⁰ K)⁻¹ :=
          (mul_inv_cancel₀ hne).symm
        _ ≤ 1 * (D₀ : FractionalIdeal R⁰ K)⁻¹ := by
          gcongr
          exact FractionalIdeal.coeIdeal_le_one
        _ = (D₀ : FractionalIdeal R⁰ K)⁻¹ := one_mul _
    intro x hx
    simpa using smul_mem_smulFrac
      (h1 ((FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one (algebraMap R K)⟩)) hx
  refine ⟨S, a_v, b_v, D₀, hS_ne, fun v hv ↦ by by_contra hne_v; exact hv ((hS_iff v).mpr hne_v),
    hD₀, hN'M, hNN', hb0_mem, fun v ↦ ⟨ha_v v, hD_v v, hD₀_count v⟩⟩

/-- Approximates the 0-th coordinate functionals of the local adapted bases at the finitely many
places `S` by a single global functional `f : V →ₗ[K] K`, producing `N'.map f = M.map f ≠ ⊥`. -/
private theorem exists_functional_split_of_lt (hR : ¬IsField R)
    {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    {n : ℕ} (hn : finrank K V = n + 1)
    {M N : Submodule R V} [M.IsFullLattice K] [N.IsFullLattice K]
    (hNM : N ≤ M) (hne : N ≠ M) :
    ∃ (D₀ : Ideal R) (f : V →ₗ[K] K),
      D₀ ≠ ⊥ ∧ f ≠ 0 ∧
      smulFrac ((D₀ : FractionalIdeal R⁰ K)⁻¹) N ≤ M ∧
      (smulFrac ((D₀ : FractionalIdeal R⁰ K)⁻¹) N).map (f.restrictScalars R) =
        M.map (f.restrictScalars R) ∧
      M.map (f.restrictScalars R) ≠ ⊥ ∧
      ∀ v : HeightOneSpectrum R, ∃ a_v : Fin (n + 1) → ℤ,
        Monotone a_v ∧
        (letI := completionLattice_isFullLattice (K := K) v M
         letI := completionLattice_isFullLattice (K := K) v N
         (completionLattice (K := K) v M).latticeElementaryDivisors (v.adicCompletion K)
           (completionLattice (K := K) v N) = Finset.univ.val.map a_v) ∧
        FractionalIdeal.count K v (D₀ : FractionalIdeal R⁰ K) = a_v 0 := by
  classical
  have : Module.Finite K V := Module.Finite.of_isFullLattice M
  obtain ⟨S, a_v, b_v, D₀, hS_ne, h_notMem, hD₀, hN'M, hNN', hb0_mem, hloc_D₀⟩ :=
    exists_minimal_divisor_split hR hn hNM hne
  let N' := smulFrac ((D₀ : FractionalIdeal R⁰ K)⁻¹) N
  -- Choose a `K`-basis `e` of `V` contained in `M`.
  let e₀ : Basis (Fin (n + 1)) K V := Module.finBasisOfFinrankEq K V hn
  choose ce hce0 hceM using fun j : Fin (n + 1) ↦
    IsLattice.exists_ne_zero_smul_mem K M (IsFullLattice.span_eq_top (A := K) (M := M)) (e₀ j)
  let e : Basis (Fin (n + 1)) K V := e₀.unitsSMul fun j ↦
    Units.mk0 (algebraMap R K (ce j))
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (hce0 j))
  have heM (j : Fin (n + 1)) : e j ∈ M := by
    simp only [e, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, algebraMap_smul]
    exact hceM j
  let Bv (v : HeightOneSpectrum R) : Basis (Fin (n + 1)) (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] V) :=
    (TensorProduct.isBaseChange K V (v.adicCompletion K)).basis e
  have hBv (v : HeightOneSpectrum R) (j : Fin (n + 1)) :
      Bv v j = (1 : v.adicCompletion K) ⊗ₜ[K] e j :=
    (TensorProduct.isBaseChange K V (v.adicCompletion K)).basis_apply e j
  have hBvM (v : HeightOneSpectrum R) (j : Fin (n + 1)) :
      Bv v j ∈ completionLattice (K := K) v M := by
    rw [hBv]
    exact one_tmul_mem_completionLattice (heM j)
  let w (j : Fin (n + 1)) (v : HeightOneSpectrum R) : v.adicCompletionIntegers K :=
    (b_v v).repr ⟨Bv v j, hBvM v j⟩ 0
  let m₀ : ℕ :=
    S.sup fun v ↦ Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦
      (log (Valued.v ((Bv v).repr (b_v v i : v.adicCompletion K ⊗[K] V) j))).toNat
  choose r hr using fun j : Fin (n + 1) ↦
    HeightOneSpectrum.exists_forall_valued_sub_le (K := K) S (w j) (fun _ ↦ m₀ + 1)
  let f : V →ₗ[K] K := e.constr K fun j ↦ algebraMap R K (r j)
  have hfe (j : Fin (n + 1)) : f (e j) = algebraMap R K (r j) := by simp [f]
  let fv (v : HeightOneSpectrum R) :
      (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K] v.adicCompletion K :=
    AlgebraTensorModule.lift
      { toFun := fun c ↦ c • (Algebra.linearMap K (v.adicCompletion K) ∘ₗ f)
        map_add' := fun c₁ c₂ ↦ by ext x; simp [add_smul]
        map_smul' := fun r c ↦ by ext x; simp [mul_smul] }
  have hfv_tmul (v : HeightOneSpectrum R) (c : v.adicCompletion K) (x : V) :
      fv v (c ⊗ₜ[K] x) = c * algebraMap K (v.adicCompletion K) (f x) := by
    simp [fv]
  have hfv_ge (v : HeightOneSpectrum R) (hv : v ∈ S) :
      Valued.v (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V)) = 1 ∧
        ∀ i : Fin (n + 1), Valued.v (fv v (b_v v i : v.adicCompletion K ⊗[K] V)) ≤ 1 := by
    have := completionLattice_isFullLattice (K := K) v M
    let gv : (v.adicCompletion K ⊗[K] V) →ₗ[v.adicCompletion K] v.adicCompletion K :=
      ((b_v v).extendOfIsFullLattice (v.adicCompletion K)).coord 0
    have hgv_Bv (j : Fin (n + 1)) : gv (Bv v j) = (w j v : v.adicCompletion K) := by
      simp only [gv, w, Basis.coord_apply]
      change ((b_v v).extendOfIsFullLattice (v.adicCompletion K)).repr
        (⟨Bv v j, hBvM v j⟩ : completionLattice (K := K) v M) 0 = _
      rw [Module.Basis.extendOfIsFullLattice_repr_coe (v.adicCompletion K)]
      rfl
    have hgv_b (i : Fin (n + 1)) :
        gv (b_v v i : v.adicCompletion K ⊗[K] V) = if i = 0 then 1 else 0 := by
      simp only [gv, Basis.coord_apply]
      rw [← Basis.extendOfIsFullLattice_apply (v.adicCompletion K) (b_v v) i, Basis.repr_self,
        Finsupp.single_apply]
    have hdiff (i : Fin (n + 1)) :
        Valued.v (fv v (b_v v i : v.adicCompletion K ⊗[K] V) -
          gv (b_v v i : v.adicCompletion K ⊗[K] V)) ≤ exp (-1) := by
      have hsum : (b_v v i : v.adicCompletion K ⊗[K] V) =
          ∑ j, ((Bv v).repr (b_v v i : v.adicCompletion K ⊗[K] V) j) • Bv v j :=
        ((Bv v).sum_repr _).symm
      have heq : fv v (b_v v i : v.adicCompletion K ⊗[K] V) -
          gv (b_v v i : v.adicCompletion K ⊗[K] V) =
          ∑ j, ((Bv v).repr (b_v v i : v.adicCompletion K ⊗[K] V) j) *
            (fv v (Bv v j) - gv (Bv v j)) := by
        conv_lhs => rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_sub]
      rw [heq]
      refine Valuation.map_sum_le _ fun j _ ↦ ?_
      have hBbound : Valued.v ((Bv v).repr (b_v v i : v.adicCompletion K ⊗[K] V) j) ≤
          exp (m₀ : ℤ) := by
        set x := Valued.v ((Bv v).repr (b_v v i : v.adicCompletion K ⊗[K] V) j)
        have h1 : (log x).toNat ≤
            Finset.univ.sup fun j' ↦
              (log (Valued.v ((Bv v).repr (b_v v i : v.adicCompletion K ⊗[K] V) j'))).toNat :=
          Finset.le_sup (f := fun j' ↦
            (log (Valued.v ((Bv v).repr (b_v v i : v.adicCompletion K ⊗[K] V) j'))).toNat)
            (Finset.mem_univ j)
        have h2 : (Finset.univ.sup fun j' ↦
              (log (Valued.v ((Bv v).repr (b_v v i : v.adicCompletion K ⊗[K] V) j'))).toNat) ≤
            Finset.univ.sup fun i' ↦ Finset.univ.sup fun j' ↦
              (log (Valued.v ((Bv v).repr (b_v v i' : v.adicCompletion K ⊗[K] V) j'))).toNat :=
          Finset.le_sup (f := fun i' ↦ Finset.univ.sup fun j' ↦
            (log (Valued.v ((Bv v).repr (b_v v i' : v.adicCompletion K ⊗[K] V) j'))).toNat)
            (Finset.mem_univ i)
        have h3 : (Finset.univ.sup fun i' ↦ Finset.univ.sup fun j' ↦
              (log (Valued.v ((Bv v).repr (b_v v i' : v.adicCompletion K ⊗[K] V) j'))).toNat) ≤
            m₀ :=
          Finset.le_sup (f := fun v' ↦ Finset.univ.sup fun i' ↦ Finset.univ.sup fun j' ↦
            (log (Valued.v ((Bv v').repr (b_v v' i' : v'.adicCompletion K ⊗[K] V) j'))).toNat)
            hv
        have hle_sup : (log x).toNat ≤ m₀ := h1.trans (h2.trans h3)
        rcases eq_or_ne x 0 with hx0 | hx0
        · simp [hx0]
        · calc
            x = exp (log x) := (exp_log hx0).symm
            _ ≤ exp ((log x).toNat : ℤ) := exp_le_exp.mpr (Int.self_le_toNat _)
            _ ≤ exp (m₀ : ℤ) := exp_le_exp.mpr (Nat.cast_le.mpr hle_sup)
      have hrbound : Valued.v (fv v (Bv v j) - gv (Bv v j)) ≤ exp (-((m₀ + 1 : ℕ) : ℤ)) := by
        rw [hgv_Bv, hBv, hfv_tmul, one_mul, hfe j, Valuation.map_sub_swap]
        simpa [IsScalarTower.algebraMap_apply R K (v.adicCompletion K)] using hr j v hv
      rw [map_mul]
      calc
        Valued.v ((Bv v).repr (b_v v i : v.adicCompletion K ⊗[K] V) j) *
            Valued.v (fv v (Bv v j) - gv (Bv v j))
            ≤ exp (m₀ : ℤ) * exp (-((m₀ + 1 : ℕ) : ℤ)) := by gcongr
        _ = exp (-1) := by
          rw [← exp_add]
          congr 1
          push_cast
          ring
    have h0 : Valued.v (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V)) = 1 := by
      have hd0 := hdiff 0
      simp only [hgv_b 0, ↓reduceIte] at hd0
      have hlt : Valued.v (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V) - 1) < 1 :=
        hd0.trans_lt (by simp)
      refine le_antisymm ?_ ?_
      · have heq : fv v (b_v v 0 : v.adicCompletion K ⊗[K] V) =
            (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V) - 1) + 1 := by ring
        rw [heq]
        exact Valuation.map_add_le _ hlt.le (by simp)
      · by_contra hlt1
        rw [not_le] at hlt1
        have heq1 : (1 : v.adicCompletion K) =
            fv v (b_v v 0 : v.adicCompletion K ⊗[K] V) -
              (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V) - 1) := by ring
        have hbad : (1 : ℤᵐ⁰) < 1 := by
          calc
            (1 : ℤᵐ⁰) = Valued.v (1 : v.adicCompletion K) := (map_one _).symm
            _ = Valued.v (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V) -
                (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V) - 1)) := congrArg Valued.v heq1
            _ ≤ max (Valued.v (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V)))
                (Valued.v (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V) - 1)) :=
              Valuation.map_sub _ _ _
            _ < 1 := max_lt hlt1 hlt
        exact lt_irrefl 1 hbad
    refine ⟨h0, fun i ↦ ?_⟩
    have hdi := hdiff i
    have hgvi : Valued.v (gv (b_v v i : v.adicCompletion K ⊗[K] V)) ≤ 1 := by
      rw [hgv_b i]
      split_ifs <;> simp
    have heqi : fv v (b_v v i : v.adicCompletion K ⊗[K] V) =
        (fv v (b_v v i : v.adicCompletion K ⊗[K] V) -
          gv (b_v v i : v.adicCompletion K ⊗[K] V)) +
          gv (b_v v i : v.adicCompletion K ⊗[K] V) := by ring
    rw [heqi]
    exact Valuation.map_add_le _ (hdi.trans (by simp)) hgvi
  have hmap_eq : N'.map (f.restrictScalars R) = M.map (f.restrictScalars R) := by
    rw [TauCeti.eq_iff_forall_baseChange_adicCompletionIntegers_eq K hR]
    intro v
    let ev := (v.adicCompletionIntegersTensorEquiv K).toLinearEquiv
    rw [← (Submodule.map_injective_of_injective ev.injective).eq_iff]
    have hbridge (L : Submodule R V) :
        ((L.map (f.restrictScalars R)).baseChange (v.adicCompletionIntegers K)).map
            ev.toLinearMap =
          (completionLattice (K := K) v L).map
            ((fv v).restrictScalars (v.adicCompletionIntegers K)) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨y, ⟨m, rfl⟩, rfl⟩
        induction m using TensorProduct.inductionOn with
        | tmul o z =>
          obtain ⟨x, hx, hxz⟩ := z.property
          change ev (o ⊗ₜ[R] (z : K)) ∈ _
          rw [← hxz, LinearMap.restrictScalars_apply]
          have himg : ev (o ⊗ₜ[R] f x) =
              fv v ((o : v.adicCompletion K) ⊗ₜ[K] x) := by
            simp [ev, hfv_tmul]
          rw [himg, show (o : v.adicCompletion K) = o • (1 : v.adicCompletion K) by
              simp [Algebra.smul_def],
            ← TensorProduct.smul_tmul',
            show fv v (o • ((1 : v.adicCompletion K) ⊗ₜ[K] x)) =
                o • fv v ((1 : v.adicCompletion K) ⊗ₜ[K] x) from
              ((fv v).restrictScalars (v.adicCompletionIntegers K)).map_smul o _]
          exact Submodule.smul_mem _ o
            (Submodule.mem_map_of_mem (one_tmul_mem_completionLattice hx))
        | add a b ha hb =>
          rw [map_add, map_add]
          exact add_mem ha hb
      · rintro _ ⟨y, hy, rfl⟩
        induction hy using completionLattice_induction with
        | mem x hx =>
          refine ⟨(1 : v.adicCompletionIntegers K) ⊗ₜ[R] (f x),
            Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.mem_map_of_mem hx), ?_⟩
          simp [ev, hfv_tmul]
        | zero => simp
        | add _ _ _ _ ha hb =>
          rw [LinearMap.map_add]
          exact add_mem ha hb
        | smul o _ _ ha =>
          rw [LinearMap.map_smul]
          exact Submodule.smul_mem _ o ha
    rw [hbridge N', hbridge M]
    by_cases hv : v ∈ S
    · refine le_antisymm (Submodule.map_mono (completionLattice_mono hN'M)) ?_
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨h0, hle1⟩ := hfv_ge v hv
      have hne0 : fv v (b_v v 0 : v.adicCompletion K ⊗[K] V) ≠ 0 := by
        intro h
        have hval0 : Valued.v (fv v (b_v v 0 : v.adicCompletion K ⊗[K] V)) = 0 := by
          rw [h, map_zero]
        rw [h0] at hval0
        exact one_ne_zero hval0
      let coord := (b_v v).repr ⟨m, hm⟩
      have hm_sum : m = ∑ i, (coord i : v.adicCompletion K) •
          (b_v v i : v.adicCompletion K ⊗[K] V) := by
        have h := congrArg Subtype.val ((b_v v).sum_repr ⟨m, hm⟩)
        rw [AddSubmonoidClass.coe_finsetSum] at h
        refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [SetLike.val_smul, ← algebraMap_smul (v.adicCompletion K)]
        rfl
      let q (i : Fin (n + 1)) : v.adicCompletionIntegers K :=
        ⟨fv v (b_v v i : v.adicCompletion K ⊗[K] V) /
            fv v (b_v v 0 : v.adicCompletion K ⊗[K] V), by
          rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀, h0, div_one]
          exact hle1 i⟩
      let c : v.adicCompletionIntegers K := ∑ i, coord i * q i
      refine ⟨c • (b_v v 0 : v.adicCompletion K ⊗[K] V),
        Submodule.smul_mem _ c (hb0_mem v), ?_⟩
      simp only [LinearMap.restrictScalars_apply]
      change fv v ((c : v.adicCompletion K) • (b_v v 0 : v.adicCompletion K ⊗[K] V)) = fv v m
      rw [LinearMap.map_smul, smul_eq_mul, hm_sum, map_sum]
      simp only [c, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, q,
        Finset.sum_mul, mul_assoc, div_mul_cancel₀ _ hne0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ = fv v ((coord i : v.adicCompletion K) • (b_v v i : v.adicCompletion K ⊗[K] V))
      rw [LinearMap.map_smul, smul_eq_mul]
    · have hN'_eq : completionLattice (K := K) v N' = completionLattice (K := K) v M := by
        refine le_antisymm (completionLattice_mono hN'M) ?_
        rw [h_notMem v hv]
        exact completionLattice_mono hNN'
      rw [hN'_eq]
  obtain ⟨v₀, hv₀⟩ := hS_ne
  obtain ⟨hv₀_eq, _⟩ := hfv_ge v₀ hv₀
  have hfv₀_ne : fv v₀ (b_v v₀ 0 : v₀.adicCompletion K ⊗[K] V) ≠ 0 := by
    intro h
    have hval0 : Valued.v (fv v₀ (b_v v₀ 0 : v₀.adicCompletion K ⊗[K] V)) = 0 := by
      rw [h, map_zero]
    rw [hv₀_eq] at hval0
    exact one_ne_zero hval0
  have hf0 : f ≠ 0 := by
    intro hf_zero
    apply hfv₀_ne
    have hfv0 : fv v₀ = 0 := by
      apply AlgebraTensorModule.ext
      intro c y
      simp [hfv_tmul, hf_zero]
    simp [hfv0]
  have hM_ne : M.map (f.restrictScalars R) ≠ ⊥ := by
    intro hbot
    apply hf0
    apply e.ext
    intro j
    have hmem : f (e j) ∈ M.map (f.restrictScalars R) := Submodule.mem_map_of_mem (heM j)
    rw [hbot, Submodule.mem_bot] at hmem
    simp [hmem]
  exact ⟨D₀, f, hD₀, hf0, hN'M, hmap_eq, hM_ne, fun v ↦ ⟨a_v v, hloc_D₀ v⟩⟩

/-- Inductive construction of a common pseudo-basis for nested full lattices `N ≤ M`. -/
private theorem exists_common_pseudoBasis_of_le (hR : ¬IsField R)
    {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] :
    ∀ {n : ℕ} (_ : finrank K V = n) {M N : Submodule R V}
      [M.IsFullLattice K] [N.IsFullLattice K] (_ : N ≤ M),
      ∃ (b : Basis (Fin n) K V) (𝔞 𝔟 : Fin n → FractionalIdeal R⁰ K),
        (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔟 i ≠ 0) ∧
        Antitone (fun i ↦ 𝔟 i * (𝔞 i)⁻¹) ∧
        (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ (𝔞 i : Submodule R K)) ∧
        (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔟 i : Submodule R K))
  | 0, hn, M, N, _, _, _ => by
    have := Module.Finite.of_isFullLattice (A := K) M
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    refine ⟨(Module.finBasis K V).reindex (finCongr hn), Fin.elim0, Fin.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [Subsingleton.elim _ (0 : V)]
    · simp [Subsingleton.elim _ (0 : V)]
  | n + 1, hn, M, N, _, _, hNM => by
    by_cases hEq : N = M
    · have := Module.Finite.of_isFullLattice (A := K) M
      obtain ⟨b, J, hJ, hM⟩ := Submodule.exists_pseudoBasis (R := R) (K := K) (ι := Fin (n + 1)) M
        (IsLattice.fg K M) (IsFullLattice.span_eq_top (A := K) (M := M))
        (by simp [hn])
      refine ⟨b, fun i ↦ (J i : FractionalIdeal R⁰ K), fun i ↦ (J i : FractionalIdeal R⁰ K),
        fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i),
        fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i),
        fun i j _ ↦ by
          dsimp only
          rw [mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr (hJ j)),
            mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i))],
        fun x ↦ ?_, fun x ↦ ?_⟩
      · simpa only [FractionalIdeal.coeToSubmodule_coeIdeal] using hM x
      · rw [hEq]
        simpa only [FractionalIdeal.coeToSubmodule_coeIdeal] using hM x
    · obtain ⟨D₀, f, hD₀, _, hN'M, hmap_eq, hM_ne, hD₀_count⟩ :=
        exists_functional_split_of_lt hR hn hNM hEq
      let N' := smulFrac ((D₀ : FractionalIdeal R⁰ K)⁻¹) N
      have hN'FG : N'.FG := (IsLattice.fg K M).of_le hN'M
      have hN'map_ne : N'.map (f.restrictScalars R) ≠ ⊥ := by rwa [hmap_eq]
      obtain ⟨x₀, hx₀f, hx₀N'⟩ := N'.exists_apply_eq_one_forall_smul_mem f (hN'FG.map _) hN'map_ne
      have hx₀M : ∀ t ∈ M.map (f.restrictScalars R), t • x₀ ∈ M := fun t ht ↦
        hN'M (hx₀N' t (hmap_eq ▸ ht))
      have hD₀_frac : (D₀ : FractionalIdeal R⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hD₀
      have hsmul_D₀ : smulFrac (D₀ : FractionalIdeal R⁰ K) N' = N := by
        dsimp only [N']
        rw [← mul_smulFrac, mul_inv_cancel₀ hD₀_frac, one_smulFrac]
      have hmap_N : N.map (f.restrictScalars R) =
          smulFrac (D₀ : FractionalIdeal R⁰ K) (N'.map (f.restrictScalars R)) := by
        rw [← hsmul_D₀, map_smulFrac]
      have hx₀N : ∀ t ∈ N.map (f.restrictScalars R), t • x₀ ∈ N := fun t ht ↦ by
        rw [hmap_N] at ht
        induction ht using smulFrac_induction with
        | zero => simp
        | add a b _ _ ha hb =>
          rw [add_smul]
          exact N.add_mem ha hb
        | smul r a _ ha =>
          rw [smul_assoc]
          exact N.smul_mem r ha
        | mem d hd s hs =>
          rw [smul_assoc]
          exact hsmul_D₀ ▸ smul_mem_smulFrac hd (hx₀N' s hs)
      -- Split along `W := ker f`.
      let W := LinearMap.ker f
      have hW_finrank : finrank K W = n := by
        have := Module.Finite.of_isFullLattice (A := K) M
        have hsurj : LinearMap.range f = ⊤ := eq_top_iff.mpr fun c _ ↦
          ⟨c • x₀, by simp [hx₀f]⟩
        have hrk := f.finrank_range_add_finrank_ker
        rw [hsurj, finrank_top, Module.finrank_self, hn] at hrk
        dsimp only [W]
        omega
      let MW := M.comap (W.subtype.restrictScalars R)
      let NW := N.comap (W.subtype.restrictScalars R)
      have := Submodule.isFullLattice_comap M W.subtype W.injective_subtype
      have := Submodule.isFullLattice_comap N W.subtype W.injective_subtype
      have hNMW : NW ≤ MW := Submodule.comap_mono hNM
      obtain ⟨b', 𝔞', 𝔟', h𝔞', h𝔟', hanti', hMW, hNW⟩ :=
        exists_common_pseudoBasis_of_le hR hW_finrank hNMW
      let 𝔞₀ : FractionalIdeal R⁰ K :=
        ⟨M.map (f.restrictScalars R), FractionalIdeal.isFractional_of_fg ((IsLattice.fg K M).map _)⟩
      let 𝔟₀ : FractionalIdeal R⁰ K :=
        ⟨N.map (f.restrictScalars R), FractionalIdeal.isFractional_of_fg ((IsLattice.fg K N).map _)⟩
      have h𝔞₀ : 𝔞₀ ≠ 0 := fun h ↦ hM_ne <| by
        simpa [𝔞₀, FractionalIdeal.coeToSubmodule_zero] using
          congrArg FractionalIdeal.coeToSubmodule h
      have h𝔟₀_eq : 𝔟₀ = (D₀ : FractionalIdeal R⁰ K) * 𝔞₀ := by
        apply FractionalIdeal.coeToSubmodule_injective
        dsimp only
        rw [← smulFrac_eq_mul_coeToSubmodule]
        change N.map (f.restrictScalars R) =
          smulFrac (D₀ : FractionalIdeal R⁰ K) (M.map (f.restrictScalars R))
        rw [hmap_N, hmap_eq]
      have h𝔟₀ : 𝔟₀ ≠ 0 := by rw [h𝔟₀_eq]; exact mul_ne_zero hD₀_frac h𝔞₀
      have h𝔡₀ : 𝔟₀ * 𝔞₀⁻¹ = (D₀ : FractionalIdeal R⁰ K) := by
        rw [h𝔟₀_eq, mul_assoc, mul_inv_cancel₀ h𝔞₀, mul_one]
      let vec : Fin (n + 1) → V := Fin.cons x₀ (fun i ↦ (b' i : V))
      have hli : LinearIndependent K vec := by
        refine (b'.linearIndependent.map' W.subtype W.ker_subtype).finCons fun hx₀_span ↦ ?_
        have hx₀W : x₀ ∈ W :=
          Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (b' i).property) hx₀_span
        exact one_ne_zero (hx₀f.symm.trans hx₀W)
      have hsp : ⊤ ≤ Submodule.span K (Set.range vec) := by
        intro x _
        let y : W := ⟨x - f x • x₀, by simp [W, hx₀f]⟩
        have hy_span : y ∈ Submodule.span K (Set.range b') := by
          rw [b'.span_eq]
          trivial
        have hyV : (y : V) ∈ Submodule.span K (Set.range (fun i ↦ (b' i : V))) := by
          have := Submodule.mem_map_of_mem (f := W.subtype) hy_span
          rwa [Submodule.map_span, ← Set.range_comp] at this
        have hx_eq : x = f x • x₀ + (y : V) := by simp [y]
        rw [hx_eq]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
        refine Submodule.span_mono ?_ hyV
        rintro _ ⟨i, rfl⟩
        exact ⟨i.succ, rfl⟩
      let b : Basis (Fin (n + 1)) K V := Basis.mk hli hsp
      have hb0 : b 0 = x₀ := by simp [b, Basis.mk_apply, vec]
      have hbsucc (i : Fin n) : b i.succ = (b' i : V) := by simp [b, Basis.mk_apply, vec]
      have hrepr (x : V) :
          b.repr x 0 = f x ∧
            ∀ i : Fin n, b.repr x i.succ = b'.repr ⟨x - f x • x₀, by simp [W, hx₀f]⟩ i := by
        let y : W := ⟨x - f x • x₀, by simp [W, hx₀f]⟩
        have hsum : f x • b 0 + ∑ i, (b'.repr y i) • b i.succ = x := by
          have hy : ∑ i, (b'.repr y i) • (b' i : V) = (y : V) := by
            have := congrArg W.subtype (b'.sum_repr y)
            simpa only [map_sum, map_smul, W.coe_subtype] using this
          rw [hb0]
          simp_rw [hbsucc]
          rw [hy]
          simp [y]
        have hrepr_sum := congrArg b.repr hsum
        rw [map_add, map_smul, map_sum, b.repr_self] at hrepr_sum
        simp_rw [map_smul, b.repr_self] at hrepr_sum
        refine ⟨?_, fun i ↦ ?_⟩
        · have h0 := congrArg (fun c ↦ c 0) hrepr_sum
          simpa using h0.symm
        · have hi := congrArg (fun c ↦ c i.succ) hrepr_sum
          simpa [Fin.succ_ne_zero, Finsupp.single_apply, Finset.sum_apply] using hi.symm
      let 𝔞 : Fin (n + 1) → FractionalIdeal R⁰ K := Fin.cons 𝔞₀ 𝔞'
      let 𝔟 : Fin (n + 1) → FractionalIdeal R⁰ K := Fin.cons 𝔟₀ 𝔟'
      have h𝔞_ne : ∀ i, 𝔞 i ≠ 0 := Fin.cases h𝔞₀ h𝔞'
      have h𝔟_ne : ∀ i, 𝔟 i ≠ 0 := Fin.cases h𝔟₀ h𝔟'
      have hM_iff (x : V) : x ∈ M ↔ ∀ i, b.repr x i ∈ (𝔞 i : Submodule R K) := by
        obtain ⟨hr0, hrsucc⟩ := hrepr x
        let y : W := ⟨x - f x • x₀, by simp [W, hx₀f]⟩
        have hy_iff : y ∈ MW ↔ ∀ i : Fin n, b.repr x i.succ ∈ (𝔞' i : Submodule R K) := by
          simp_rw [hrsucc]
          exact hMW y
        constructor
        · intro hx
          refine Fin.cases ?_ (fun i ↦ (hy_iff.mp ?_) i)
          · rw [hr0]
            exact Submodule.mem_map_of_mem hx
          · exact M.sub_mem hx (hx₀M (f x) (Submodule.mem_map_of_mem hx))
        · intro h
          have hf_mem : f x ∈ (𝔞₀ : Submodule R K) := hr0 ▸ h 0
          have hyM : y ∈ MW := hy_iff.mpr fun i ↦ h i.succ
          have hxy : x = f x • x₀ + (y : V) := by simp [y]
          rw [hxy]
          exact M.add_mem (hx₀M (f x) hf_mem) hyM
      have hN_iff (x : V) : x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔟 i : Submodule R K) := by
        obtain ⟨hr0, hrsucc⟩ := hrepr x
        let y : W := ⟨x - f x • x₀, by simp [W, hx₀f]⟩
        have hy_iff : y ∈ NW ↔ ∀ i : Fin n, b.repr x i.succ ∈ (𝔟' i : Submodule R K) := by
          simp_rw [hrsucc]
          exact hNW y
        constructor
        · intro hx
          refine Fin.cases ?_ (fun i ↦ (hy_iff.mp ?_) i)
          · rw [hr0]
            exact Submodule.mem_map_of_mem hx
          · exact N.sub_mem hx (hx₀N (f x) (Submodule.mem_map_of_mem hx))
        · intro h
          have hf_mem : f x ∈ (𝔟₀ : Submodule R K) := hr0 ▸ h 0
          have hyN : y ∈ NW := hy_iff.mpr fun i ↦ h i.succ
          have hxy : x = f x • x₀ + (y : V) := by simp [y]
          rw [hxy]
          exact N.add_mem (hx₀N (f x) hf_mem) hyN
      have hanti : Antitone (fun i ↦ 𝔟 i * (𝔞 i)⁻¹) := by
        have hstep (k : Fin n) : 𝔟' k * (𝔞' k)⁻¹ ≤ 𝔟₀ * 𝔞₀⁻¹ := by
          have : NeZero n := ⟨Nat.ne_of_gt (Fin.pos k)⟩
          refine (hanti' (Fin.zero_le k)).trans ?_
          rw [h𝔡₀]
          refine (FractionalIdeal.le_iff_forall_count_le
            (mul_ne_zero (h𝔟' 0) (inv_ne_zero (h𝔞' 0))) hD₀_frac).mpr fun v ↦ ?_
          obtain ⟨a_v, ha_v, hDv, hcount_v⟩ := hD₀_count v
          have := completionLattice_isFullLattice (K := K) v M
          have := completionLattice_isFullLattice (K := K) v N
          let e := finCongr hn.symm
          have hcomp := latticeElementaryDivisors_completionLattice_eq_of_common_pseudoBasis
            (K := K) v (b.reindex e) (𝔞 ∘ e.symm) (𝔟 ∘ e.symm)
            (fun i ↦ h𝔞_ne (e.symm i)) (fun i ↦ h𝔟_ne (e.symm i))
            (fun x ↦ by
              rw [hM_iff]
              simp only [Module.Basis.repr_reindex_apply, Function.comp_apply]
              exact e.symm.surjective.forall)
            (fun x ↦ by
              rw [hN_iff]
              simp only [Module.Basis.repr_reindex_apply, Function.comp_apply]
              exact e.symm.surjective.forall)
          have he_map :
              Finset.univ.val.map (fun i ↦ FractionalIdeal.count K v
                ((𝔟 ∘ e.symm) i * ((𝔞 ∘ e.symm) i)⁻¹)) =
              Finset.univ.val.map (fun j ↦ FractionalIdeal.count K v (𝔟 j * (𝔞 j)⁻¹)) := by
            rw [show (fun i ↦ FractionalIdeal.count K v
                  ((𝔟 ∘ e.symm) i * ((𝔞 ∘ e.symm) i)⁻¹)) =
                (fun j ↦ FractionalIdeal.count K v (𝔟 j * (𝔞 j)⁻¹)) ∘ e.symm from rfl,
              ← Multiset.map_map, Multiset.map_univ_val_equiv]
          rw [hDv] at hcomp
          have hmem_map : FractionalIdeal.count K v (𝔟' 0 * (𝔞' 0)⁻¹) ∈
              Finset.univ.val.map a_v := by
            rw [hcomp, he_map]
            exact Multiset.mem_map.mpr ⟨Fin.succ 0, Finset.mem_univ_val _, rfl⟩
          obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem_map
          rw [hcount_v, ← hj]
          exact ha_v (Fin.zero_le j)
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact le_rfl
          | succ k => exact hstep k
        | succ l =>
          cases j using Fin.cases with
          | zero => exact (Nat.not_succ_le_zero l hij).elim
          | succ k => exact hanti' (by simpa using hij)
      exact ⟨b, 𝔞, 𝔟, h𝔞_ne, h𝔟_ne, hanti, hM_iff, hN_iff⟩

/-- **Common pseudo-bases.** Any two full `R`-lattices `M` and `N` in a finite-dimensional
`K`-vector space `V` admit a common pseudo-basis: a `K`-basis `b` of `V` and nonzero fractional
ideals `𝔞` and `𝔟` with `M = ⊕ 𝔞ᵢ bᵢ` and `N = ⊕ 𝔟ᵢ bᵢ`, such that the ratios `𝔟ᵢ 𝔞ᵢ⁻¹` form a
divisibility chain `𝔡₀ ∣ 𝔡₁ ∣ ⋯` (equivalently `Antitone (fun i ↦ 𝔟 i * (𝔞 i)⁻¹)`). -/
theorem exists_common_pseudoBasis {V : Type*} [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] (M N : Submodule R V) [M.IsFullLattice K] [N.IsFullLattice K] :
    ∃ (b : Basis (Fin (finrank K V)) K V) (𝔞 𝔟 : Fin (finrank K V) → FractionalIdeal R⁰ K),
      (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔟 i ≠ 0) ∧
      Antitone (fun i ↦ 𝔟 i * (𝔞 i)⁻¹) ∧
      (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ (𝔞 i : Submodule R K)) ∧
      (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔟 i : Submodule R K)) := by
  by_cases hR : IsField R
  · exact exists_common_pseudoBasis_of_isField hR M N
  · obtain ⟨c, hc0, hcN⟩ := IsLattice.exists_ne_zero_forall_smul_mem K M
      (IsFullLattice.span_eq_top (A := K) (M := M)) (IsLattice.fg K N)
    let u : Kˣ := Units.mk0 (algebraMap R K c)
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc0)
    have huN : (u • N : Submodule R V) ≤ M := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [u, algebraMap_smul] using hcN x hx
    have : (u • N : Submodule R V).IsFullLattice K := inferInstance
    obtain ⟨b, 𝔞, 𝔟', h𝔞, h𝔟', hanti', hM, hN'⟩ :=
      exists_common_pseudoBasis_of_le (K := K) (M := M) (N := (u • N : Submodule R V))
        hR rfl huN
    let 𝔟 : Fin (finrank K V) → FractionalIdeal R⁰ K :=
      fun i ↦ FractionalIdeal.spanSingleton R⁰ (u⁻¹ : K) * 𝔟' i
    have h𝔟 (i : Fin (finrank K V)) : 𝔟 i ≠ 0 :=
      mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr u⁻¹.ne_zero) (h𝔟' i)
    have hanti : Antitone (fun i ↦ 𝔟 i * (𝔞 i)⁻¹) := fun i j hij ↦ by
      simp only [𝔟, mul_assoc]
      exact mul_le_mul_right (hanti' hij) _
    refine ⟨b, 𝔞, 𝔟, h𝔞, h𝔟, hanti, hM, fun x ↦ ?_⟩
    have hx_iff : x ∈ N ↔ (u : K) • x ∈ (u • N : Submodule R V) := by
      refine ⟨fun hx ↦ Submodule.smul_mem_pointwise_smul x u N hx, fun hx ↦ ?_⟩
      rw [Units.smul_def u N, Submodule.mem_smul_pointwise_iff_exists] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have hyx' : y = x := by
        have := congrArg ((u : K)⁻¹ • ·) hyx
        simpa only [inv_smul_smul₀ u.ne_zero] using this
      exact hyx' ▸ hy
    rw [hx_iff, hN']
    refine forall_congr' fun i ↦ ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h
      have : (u⁻¹ : K) * ((u : K) * b.repr x i) ∈
          ((FractionalIdeal.spanSingleton R⁰ (u⁻¹ : K) * 𝔟' i :
            FractionalIdeal R⁰ K) : Submodule R K) :=
        FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ (u⁻¹ : K)) h
      simpa only [𝔟, ← mul_assoc, inv_mul_cancel₀ u.ne_zero, one_mul] using this
    · intro h
      have h' : (u : K) * b.repr x i ∈
          ((FractionalIdeal.spanSingleton R⁰ (u : K) * 𝔟 i :
            FractionalIdeal R⁰ K) : Submodule R K) :=
        FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ (u : K)) h
      simpa only [𝔟, ← mul_assoc, ← map_mul, mul_inv_cancel₀ u.ne_zero, map_one, one_mul] using h'

end Submodule
