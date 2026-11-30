/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Invariant.AdicCompletion
public import TauCeti.RingTheory.LocalRing.FixedPoints.Basic
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.AdicCompletion.CofinalLimit
import TauCeti.RingTheory.AdicCompletion.Extended
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Depth.Finite
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.Free

/-!
# Preliminaries for tame invariant rings of regular local rings

This file develops the foundational tools for Serre's regular-invariants criterion under a tame
inertial finite group action on a Noetherian or regular local ring `(A, 𝔪, k)`:

1. **Reynolds projection and Noetherianity**: when `|G|` is a unit in `A`, the Reynolds operator
   `reynoldsLinearMap` retracts `A` onto `A^G`, so `A^G` is Noetherian whenever `A` is.
2. **Residue fields and adic completions**: `A^G` is Noetherian local with the same residue field
   as `A`, `(Â)^G` identifies with the `𝔪_{A^G}`-adic completion `B̂`, and
   `B̂ ⊗[B] A ≃ₗ[B̂] Â`.
3. **Freeness characterization**: for a finite invariant extension `A / A^G` of a regular local
   ring, `A^G` is regular if and only if `A` is a finite free `A^G`-module.
4. **Cotangent representation and tame inertia ideals**: `G` acts `k`-linearly on `𝔪 / 𝔪²`,
   and the inertia ideal `I_σ = (σ(a) - a : a ∈ A)` is principal (allowing zero) if and only if
   `rank_k (1 - σ |_{𝔪 / 𝔪²}) ≤ 1`.

## Main definitions and results

* `TauCeti.reynoldsLinearMap`: the `A^G`-linear Reynolds projection `A →ₗ[A^G] A^G`.
* `TauCeti.isNoetherianRing_fixedPoints_subring`: `A^G` is Noetherian whenever `A` is Noetherian
  and `|G|` is a unit in `A`.
* `TauCeti.finiteInvariantModule_completion`: `B = A^G` is Noetherian local, completion identifies
  `B̂` with `(Â)^G`, and base change gives `B̂ ⊗[B] A ≃ₗ[B̂] Â`.
* `TauCeti.regularInvariants_freeness`: for a finite regular extension `A / A^G`, `A^G` is
  regular if and only if `A` is a finite free `A^G`-module.
* `TauCeti.cotangentRepresentation`: the `k`-linear representation of `G` on `CotangentSpace A`.
* `TauCeti.tameInertiaIdeal_cotangent`: `I_σ = (σ(a) - a : a ∈ A)` is principal if and only if
  `1 - σ` on `𝔪 / 𝔪²` has rank at most one.

## References

* J.-P. Serre, *Groupes finis d'automorphismes d'anneaux locaux réguliers*, Colloque d'Algèbre
  (Paris, 1967), Exp. 8 (Théorème I₅).
* B. Edixhoven, *L'action de l'algèbre de Hecke sur les groupes de composantes des jacobiennes
  des courbes modulaires est "Eisenstein"*, Astérisque 196–197 (1991) / Ann. Inst. Fourier 40
  (1990), Theorem 1.1.4.1 and Remark 1.1.4.2.
-/

public section

open IsLocalRing Ideal TensorProduct
open scoped Pointwise

namespace TauCeti

/-! ### 1. Reynolds projection and Noetherianity of invariant rings -/

section Reynolds

variable {A G : Type*} [CommRing A] [Group G] [Fintype G] [MulSemiringAction G A]

omit [Group G] [MulSemiringAction G A] in
/-- If `|G|` is invertible in `ResidueField A`, then `|G|` is invertible in `A`. -/
theorem isUnit_card_of_residue [IsLocalRing A]
    (htame : IsUnit (Fintype.card G : ResidueField A)) :
    IsUnit (Fintype.card G : A) := by
  refine (residue_ne_zero_iff_isUnit (Fintype.card G : A)).mp ?_
  simpa only [map_natCast] using htame.ne_zero

omit [MulSemiringAction G A] in
private theorem isUnit_card_subgroup {H : Subgroup G} [Fintype H]
    (hG : IsUnit (Fintype.card G : A)) :
    IsUnit (Fintype.card H : A) := by
  obtain ⟨k, hk⟩ := Subgroup.card_subgroup_dvd_card H
  have hcast : (Fintype.card H : A) * (k : A) = (Fintype.card G : A) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.cast_mul, ← hk]
  exact isUnit_of_mul_isUnit_left (hcast ▸ hG)

/-- The Reynolds projection `a ↦ |G|⁻¹ ∑ g : G, g • a` onto `FixedPoints.subring A G`, when
`|G|` is a unit in `A`. -/
noncomputable def reynoldsLinearMap (hG : IsUnit (Fintype.card G : A)) :
    A →ₗ[FixedPoints.subring A G] FixedPoints.subring A G where
  toFun a :=
    ⟨((hG.unit⁻¹ : Aˣ) : A) * ∑ g : G, g • a, fun g' ↦ by
      have hu : g' • ((hG.unit⁻¹ : Aˣ) : A) = ((hG.unit⁻¹ : Aˣ) : A) := by
        apply hG.unit.eq_inv_of_mul_eq_one_right
        calc
          (g' • ((hG.unit⁻¹ : Aˣ) : A)) * (hG.unit : A)
              = (g' • ((hG.unit⁻¹ : Aˣ) : A)) * (g' • (hG.unit : A)) := by
                congr 1
                change (Fintype.card G : A) = g' • (Fintype.card G : A)
                exact (map_natCast (MulSemiringAction.toRingHom G A g') (Fintype.card G)).symm
          _ = g' • (((hG.unit⁻¹ : Aˣ) : A) * (hG.unit : A)) := (smul_mul' g' _ _).symm
          _ = g' • (1 : A) := by simp
          _ = 1 := smul_one g'
      rw [smul_mul', hu, Finset.smul_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft g') _ _ fun g ↦ ?_
      simp [mul_smul]⟩
  map_add' x y := Subtype.ext <| by
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' b a := Subtype.ext <| by
    simp only [RingHom.id_apply, Algebra.smul_def, Algebra.algebraMap_ofSubsemiring_apply,
      Subring.coe_mul]
    rw [Finset.mul_sum]
    have hsmul : ∀ g : G, g • ((b : A) * a) = (b : A) * (g • a) := fun g ↦ by
      rw [smul_mul', b.property g]
    simp_rw [hsmul, ← Finset.mul_sum]
    exact mul_left_comm _ _ _

/-- The underlying element in `A` of the Reynolds projection `reynoldsLinearMap hG a`. -/
theorem coe_reynoldsLinearMap (hG : IsUnit (Fintype.card G : A)) (a : A) :
    ((reynoldsLinearMap hG a : FixedPoints.subring A G) : A) =
      ((hG.unit⁻¹ : Aˣ) : A) * ∑ g : G, g • a := by
  rfl

/-- The Reynolds projection is a retraction of `A` onto `FixedPoints.subring A G`. -/
theorem reynoldsLinearMap_algebraMap (hG : IsUnit (Fintype.card G : A))
    (b : FixedPoints.subring A G) :
    reynoldsLinearMap hG (algebraMap (FixedPoints.subring A G) A b) = b := by
  ext
  rw [coe_reynoldsLinearMap]
  have hb : ∀ g : G, g • (b : A) = (b : A) := b.property
  have hsum : ∑ g : G, g • (b : A) = (Fintype.card G : A) * (b : A) := by
    simp_rw [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ((hG.unit⁻¹ : Aˣ) : A) * ∑ g : G, g • (b : A) = (b : A)
  rw [hsum, ← mul_assoc]
  have hmul : ((hG.unit⁻¹ : Aˣ) : A) * (Fintype.card G : A) = 1 := Units.inv_mul hG.unit
  rw [hmul, one_mul]

/-- **Noetherianity of tame invariant subrings.** If `A` is Noetherian and a finite group `G` acts
by ring automorphisms with `|G|` a unit in `A`, then `FixedPoints.subring A G` is Noetherian. -/
theorem isNoetherianRing_fixedPoints_subring [IsNoetherianRing A]
    (hG : IsUnit (Fintype.card G : A)) :
    IsNoetherianRing (FixedPoints.subring A G) := by
  classical
  let B := FixedPoints.subring A G
  let R : A →ₗ[B] B := reynoldsLinearMap hG
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  have hI_fg : (I.map (algebraMap B A)).FG := IsNoetherian.noetherian _
  obtain ⟨S, hS_span⟩ := hI_fg
  have hmap_eq : I.map (algebraMap B A) = Ideal.span (algebraMap B A '' (I : Set B)) := rfl
  have hS_mem : ∀ s : S, (s : A) ∈ Ideal.span (algebraMap B A '' (I : Set B)) := fun s ↦ by
    rw [← hmap_eq, ← hS_span]
    exact Ideal.subset_span s.property
  choose c T hT_sub _ hT_sum using fun s : S ↦
    Submodule.mem_span_iff_exists_finset_subset.mp (hS_mem s)
  let U : Finset A := S.attach.biUnion T
  have hU_sub : (U : Set A) ⊆ algebraMap B A '' (I : Set B) := by
    intro u hu
    obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
    exact hT_sub s hs
  choose b hbI hb_eq using fun u : U ↦ hU_sub u.property
  let J : Finset B := U.attach.image b
  refine ⟨J, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨u, -, rfl⟩
    exact hbI u
  · intro x hx
    have hxA : algebraMap B A x ∈ Ideal.span (U : Set A) := by
      have hx1 : algebraMap B A x ∈ Ideal.span (S : Set A) := by
        rw [hS_span]
        exact Ideal.mem_map_of_mem _ hx
      refine Ideal.span_le.mpr (fun s hs ↦ ?_) hx1
      have hts := hT_sum ⟨s, Finset.mem_coe.mp hs⟩
      dsimp only at hts
      rw [← hts]
      refine Ideal.sum_mem _ fun t ht ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨⟨s, Finset.mem_coe.mp hs⟩, Finset.mem_attach _ _, Finset.mem_coe.mp ht⟩)
    have hU_sub_J : (U : Set A) ⊆ algebraMap B A '' (J : Set B) := by
      intro u hu
      refine ⟨b ⟨u, hu⟩, ?_, hb_eq ⟨u, hu⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
    have hxJ : algebraMap B A x ∈ Submodule.span A (algebraMap B A '' (J : Set B)) :=
      Submodule.span_mono hU_sub_J hxA
    obtain ⟨f, hf_supp, hf_eq⟩ := (Finsupp.mem_span_image_iff_linearCombination A).mp hxJ
    have hR : R (algebraMap B A x) = R (f.sum fun y r ↦ r • algebraMap B A y) := by
      rw [← hf_eq]
      rfl
    rw [reynoldsLinearMap_algebraMap hG x, map_finsuppSum] at hR
    rw [hR]
    refine Submodule.sum_mem _ fun y hy ↦ ?_
    change R (f y • algebraMap B A y) ∈ Ideal.span (J : Set B)
    rw [Algebra.smul_def, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (hf_supp hy))

end Reynolds

/-! ### 2. Residue field and adic completion comparison -/

section Completion

variable (A G : Type*) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [Group G] [MulSemiringAction G A]

omit [IsNoetherianRing A] in
/-- The preimage of the maximal ideal of `A` in `A^G` is the maximal ideal of `A^G`. -/
theorem comap_maximalIdeal_fixedPoints :
    (maximalIdeal A).comap (algebraMap (FixedPoints.subring A G) A) =
      maximalIdeal (FixedPoints.subring A G) := by
  ext b
  simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  exact isUnit_coe_fixedPoints_subring_iff.not

omit [IsNoetherianRing A] in
/-- Every element of an inertially acting group stabilizes the maximal ideal of `A`. -/
theorem smul_maximalIdeal_eq_self
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a) (g : G) :
    g • maximalIdeal A = maximalIdeal A := by
  ext a
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← residue_eq_zero_iff,
    ← residue_eq_zero_iff, hresidue]

omit [IsNoetherianRing A] in
/-- For a tame inertial action on a local ring `A`, the inclusion `A^G ↪ A` induces an
isomorphism on residue fields. -/
noncomputable def residueFieldFixedPointsEquiv [Fintype G]
    (htame : IsUnit (Fintype.card G : ResidueField A))
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a) :
    ResidueField (FixedPoints.subring A G) ≃+* ResidueField A := by
  have : IsLocalHom (algebraMap (FixedPoints.subring A G) A) :=
    TauCeti.instIsLocalHomSubtypeFixedPointsSubring
  refine RingEquiv.ofBijective (ResidueField.map (algebraMap (FixedPoints.subring A G) A))
    ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := residue_surjective y
  have hG := isUnit_card_of_residue htame
  refine ⟨residue _ (reynoldsLinearMap hG a), ?_⟩
  change residue A ((reynoldsLinearMap hG a : FixedPoints.subring A G) : A) = residue A a
  rw [coe_reynoldsLinearMap, map_mul, map_sum]
  simp_rw [hresidue]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← map_natCast (residue A),
    ← map_mul]
  have hmul : ((hG.unit⁻¹ : Aˣ) : A) * (Fintype.card G : A) = 1 := Units.inv_mul hG.unit
  rw [hmul, map_one, one_mul]

omit [IsNoetherianRing A] in
/-- The residue-field isomorphism `residueFieldFixedPointsEquiv` acts by `residue A` on lifts. -/
@[simp]
theorem residueFieldFixedPointsEquiv_residue [Fintype G]
    (htame : IsUnit (Fintype.card G : ResidueField A))
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a)
    (b : FixedPoints.subring A G) :
    residueFieldFixedPointsEquiv A G htame hresidue (residue _ b) = residue A (b : A) := by
  rfl

/-- A power of `maximalIdeal A` is contained in the extension of `maximalIdeal (A^G)` to `A`. -/
theorem exists_maximalIdeal_pow_le_map_fixedPoints [Finite G]
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a) :
    ∃ k : ℕ, maximalIdeal A ^ k ≤
      (maximalIdeal (FixedPoints.subring A G)).map
        (algebraMap (FixedPoints.subring A G) A) := by
  have huniv : ∀ g : G, ∀ a ∈ maximalIdeal A, g • a ∈ maximalIdeal A := fun g a ha ↦ by
    rwa [← residue_eq_zero_iff, hresidue, residue_eq_zero_iff]
  refine Ideal.exists_pow_le_of_le_radical_of_fg (fun a ha ↦ ?_)
    (IsNoetherian.noetherian (maximalIdeal A))
  refine ⟨Nat.card G, ?_⟩
  have h := Ideal.pow_card_mem_map_under (FixedPoints.subring A G) G huniv ha
  rwa [Ideal.under_def, comap_maximalIdeal_fixedPoints] at h

/-- Completion of `A` as a module over the completion of `B = A^G` is naturally isomorphic to
`B̂ ⊗[B] A`. -/
noncomputable def adicCompletionFixedPointsTensorEquiv [Fintype G]
    [Module.Finite (FixedPoints.subring A G) A]
    (htame : IsUnit (Fintype.card G : ResidueField A))
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a) :
    let B := FixedPoints.subring A G
    let hle : maximalIdeal B ≤ (maximalIdeal A).comap (Algebra.ofId B A) :=
      (comap_maximalIdeal_fixedPoints A G).ge
    letI : Algebra (AdicCompletion (maximalIdeal B) B) (AdicCompletion (maximalIdeal A) A) :=
      (AdicCompletion.mapₐ (Algebra.ofId B A) hle).toRingHom.toAlgebra
    AdicCompletion (maximalIdeal B) B ⊗[B] A ≃ₗ[AdicCompletion (maximalIdeal B) B]
      AdicCompletion (maximalIdeal A) A := by
  intro B hle
  letI : IsNoetherianRing B := isNoetherianRing_fixedPoints_subring (isUnit_card_of_residue htame)
  letI : Algebra (AdicCompletion (maximalIdeal B) B) (AdicCompletion (maximalIdeal A) A) :=
    (AdicCompletion.mapₐ (Algebra.ofId B A) hle).toRingHom.toAlgebra
  have hpow1 : ∃ k : ℕ, maximalIdeal A ^ k ≤ (maximalIdeal B).map (algebraMap B A) :=
    exists_maximalIdeal_pow_le_map_fixedPoints A G hresidue
  have hpow2 : ∃ k : ℕ, ((maximalIdeal B).map (algebraMap B A)) ^ k ≤ maximalIdeal A :=
    ⟨1, by rw [pow_one, Ideal.map_le_iff_le_comap]; exact hle⟩
  have hleA : (maximalIdeal B).map (algebraMap B A) ≤ (maximalIdeal A).comap (AlgHom.id A A) :=
    Ideal.map_le_iff_le_comap.mpr hle
  let e1 : AdicCompletion (maximalIdeal B) B ⊗[B] A ≃ₗ[AdicCompletion (maximalIdeal B) B]
      AdicCompletion (maximalIdeal B) A :=
    AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (maximalIdeal B) A
  let e2 : AdicCompletion (maximalIdeal B) A ≃ₗ[B]
      AdicCompletion ((maximalIdeal B).map (algebraMap B A)) A :=
    AdicCompletion.mapAlgebraMapLinearEquiv (maximalIdeal B) A A
  let e3 : AdicCompletion ((maximalIdeal B).map (algebraMap B A)) A ≃ₐ[A]
      AdicCompletion (maximalIdeal A) A :=
    AdicCompletion.equivOfPowLe hpow2 hpow1
  let eB : AdicCompletion (maximalIdeal B) B ⊗[B] A ≃ₗ[B] AdicCompletion (maximalIdeal A) A :=
    (e1.restrictScalars B).trans (e2.trans (e3.toLinearEquiv.restrictScalars B))
  refine
    { toFun := eB
      invFun := eB.symm
      left_inv := eB.left_inv
      right_inv := eB.right_inv
      map_add' := eB.map_add
      map_smul' := fun bhat x ↦ ?_ }
  have heB : ∀ z, eB z = e3 (e2 (e1 z)) := fun _ ↦ rfl
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    change eB ((bhat * r) ⊗ₜ a) =
      AdicCompletion.mapₐ (Algebra.ofId B A) hle bhat * eB (r ⊗ₜ a)
    rw [heB, heB]
    have hmul_comp (u : AdicCompletion (maximalIdeal B) B) :
        e3 (e2 (e1 (u ⊗ₜ a))) =
          AdicCompletion.mapₐ (Algebra.ofId B A) hle u *
            AdicCompletion.of (maximalIdeal A) A a := by
      have h1 : e1 (u ⊗ₜ a) = u • AdicCompletion.of (maximalIdeal B) A a := by
        simp [e1, AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply]
      rw [h1]
      apply AdicCompletion.ext_evalₐ
      intro n
      obtain ⟨b, hb⟩ :=
        Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal B) n u)
      let u' : AdicCompletion (maximalIdeal B) B := u - AdicCompletion.of (maximalIdeal B) B b
      have hu'_eval : AdicCompletion.evalₐ (maximalIdeal B) n u' = 0 := by
        simp [u', hb]
      have hu'_val : u'.val n = 0 := by
        have h0 := AdicCompletion.factor_evalₐ_eq_eval (maximalIdeal B) u'
          (show maximalIdeal B ^ n ≤ maximalIdeal B ^ n • ⊤ by simp)
        rw [hu'_eval, map_zero] at h0
        exact h0.symm
      have hzero_val : AdicCompletion.evalₐ (maximalIdeal A) n
          (e3 (e2 (u' • AdicCompletion.of (maximalIdeal B) A a))) = 0 := by
        have hstep1 : (u' • AdicCompletion.of (maximalIdeal B) A a).val n = 0 := by
          rw [AdicCompletion.smul_eval, hu'_val, zero_smul]
        have hstep2 : (e2 (u' • AdicCompletion.of (maximalIdeal B) A a)).val n = 0 := by
          simp [e2, AdicCompletion.val_mapAlgebraMapLinearEquiv, hstep1]
        have heval2 : AdicCompletion.evalₐ ((maximalIdeal B).map (algebraMap B A)) n
            (e2 (u' • AdicCompletion.of (maximalIdeal B) A a)) = 0 := by
          have hfac : ((maximalIdeal B).map (algebraMap B A)) ^ n • ⊤ ≤
              ((maximalIdeal B).map (algebraMap B A)) ^ n := le_of_eq (Ideal.mul_top _)
          rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ hfac]
          change Ideal.Quotient.factor hfac
            ((e2 (u' • AdicCompletion.of (maximalIdeal B) A a)).val n) = 0
          rw [hstep2, map_zero]
        have he3_eq : (e3 : AdicCompletion ((maximalIdeal B).map (algebraMap B A)) A →ₐ[A]
            AdicCompletion (maximalIdeal A) A) = AdicCompletion.mapₐ (AlgHom.id A A) hleA := by
          rw [AdicCompletion.toAlgHom_equivOfPowLe]
          exact AdicCompletion.ofPowLe_eq_mapₐ_id hpow2 hleA
        have hmap_eq := AlgHom.congr_fun he3_eq (e2 (u' • AdicCompletion.of (maximalIdeal B) A a))
        change e3 (e2 (u' • AdicCompletion.of (maximalIdeal B) A a)) =
          AdicCompletion.mapₐ (AlgHom.id A A) hleA
            (e2 (u' • AdicCompletion.of (maximalIdeal B) A a)) at hmap_eq
        rw [hmap_eq, AdicCompletion.evalₐ_mapₐ, heval2, map_zero]
      have hmap_u' : AdicCompletion.evalₐ (maximalIdeal A) n
          (AdicCompletion.mapₐ (Algebra.ofId B A) hle u') = 0 := by
        rw [AdicCompletion.evalₐ_mapₐ, hu'_eval, map_zero]
      have hu_split : u = AdicCompletion.of (maximalIdeal B) B b + u' := by simp [u']
      have hbase : e3 (e2 (AdicCompletion.of (maximalIdeal B) B b •
          AdicCompletion.of (maximalIdeal B) A a)) =
          AdicCompletion.mapₐ (Algebra.ofId B A) hle (AdicCompletion.of (maximalIdeal B) B b) *
            AdicCompletion.of (maximalIdeal A) A a := by
        have hofB : AdicCompletion.of (maximalIdeal B) B b =
            algebraMap B (AdicCompletion (maximalIdeal B) B) b := rfl
        rw [hofB, algebraMap_smul, map_smul, AdicCompletion.mapAlgebraMapLinearEquiv_of]
        change (e3 : AdicCompletion ((maximalIdeal B).map (algebraMap B A)) A →ₐ[A]
            AdicCompletion (maximalIdeal A) A)
            (b • AdicCompletion.of ((maximalIdeal B).map (algebraMap B A)) A a) = _
        have he3_of : (e3 : AdicCompletion ((maximalIdeal B).map (algebraMap B A)) A →ₐ[A]
            AdicCompletion (maximalIdeal A) A)
            (AdicCompletion.of ((maximalIdeal B).map (algebraMap B A)) A a) =
            AdicCompletion.of (maximalIdeal A) A a :=
          AdicCompletion.equivOfPowLe_of hpow2 hpow1 a
        rw [← IsScalarTower.algebraMap_smul A b, map_smul, he3_of, Algebra.smul_def]
        change AdicCompletion.of (maximalIdeal A) A (algebraMap B A b) *
            AdicCompletion.of (maximalIdeal A) A a =
          AdicCompletion.mapₐ (Algebra.ofId B A) hle (algebraMap B _ b) *
            AdicCompletion.of (maximalIdeal A) A a
        rw [← hofB, AdicCompletion.mapₐ_of]
        rfl
      conv_lhs => rw [hu_split, add_smul, map_add, map_add, map_add, hzero_val, add_zero]
      conv_rhs =>
        rw [hu_split, map_add, add_mul, map_add, map_mul, map_mul, hmap_u', zero_mul, add_zero]
      rw [hbase, map_mul]
    rw [hmul_comp (bhat * r), hmul_comp r, map_mul, mul_assoc]
  | add x y hx hy =>
    simp only [smul_add, map_add] at hx hy ⊢
    rw [hx, hy]

/-- **Finite invariant modules and completions** (README §0.2). Under the tame inertial
hypotheses, `B = A^G` is Noetherian local, completion identifies `B̂` with `(Â)^G`, and
`B̂ ⊗[B] A ≃ₗ[B̂] Â`. -/
theorem finiteInvariantModule_completion [Fintype G]
    [Module.Finite (FixedPoints.subring A G) A]
    (htame : IsUnit (Fintype.card G : ResidueField A))
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a) :
    let B := FixedPoints.subring A G
    let hle : maximalIdeal B ≤ (maximalIdeal A).comap (Algebra.ofId B A) :=
      (comap_maximalIdeal_fixedPoints A G).ge
    letI : Algebra (AdicCompletion (maximalIdeal B) B) (AdicCompletion (maximalIdeal A) A) :=
      (AdicCompletion.mapₐ (Algebra.ofId B A) hle).toRingHom.toAlgebra
    IsNoetherianRing B ∧ IsLocalRing B ∧
      Function.Injective (AdicCompletion.mapₐ (Algebra.ofId B A) hle) ∧
      Set.range (AdicCompletion.mapₐ (Algebra.ofId B A) hle) =
        {z | ∀ g : G, AdicCompletion.mapₐ (MulSemiringAction.toAlgHom B A g)
          (fun a ha ↦ Ideal.mem_comap.mpr
            ((smul_maximalIdeal_eq_self A G hresidue g).symm ▸
              Ideal.smul_mem_pointwise_smul g a (maximalIdeal A) ha)) z = z} ∧
      Nonempty (AdicCompletion (maximalIdeal B) B ⊗[B] A ≃ₗ[AdicCompletion (maximalIdeal B) B]
        AdicCompletion (maximalIdeal A) A) := by
  intro B hle
  have : IsNoetherianRing B := isNoetherianRing_fixedPoints_subring (isUnit_card_of_residue htame)
  have : FaithfulSMul B A := ⟨fun h ↦ Subtype.ext (by simpa [Algebra.smul_def] using h 1)⟩
  have : (maximalIdeal A).LiesOver (maximalIdeal B) :=
    ⟨(comap_maximalIdeal_fixedPoints A G).symm⟩
  refine ⟨inferInstance, inferInstance,
    TauCeti.Algebra.IsInvariant.mapₐ_ofId_injective_of_isMaximal
      G (maximalIdeal B) (maximalIdeal A) hle,
    ?_, ⟨adicCompletionFixedPointsTensorEquiv A G htame hresidue⟩⟩
  ext z
  rw [TauCeti.Algebra.IsInvariant.mem_range_mapₐ_ofId_iff_of_isMaximal
    (G := G) (maximalIdeal B) (maximalIdeal A) hle z]
  refine ⟨fun hz g ↦ ?_, fun hz g _ ↦ ?_⟩
  · have hstab : g ∈ MulAction.stabilizer G (maximalIdeal A) :=
      smul_maximalIdeal_eq_self A G hresidue g
    exact (AdicCompletion.mapₐ_congr (fun _ ↦ rfl) z).trans (hz g hstab)
  · exact (AdicCompletion.mapₐ_congr (fun _ ↦ rfl) z).trans (hz g)

end Completion

/-! ### 3. Freeness characterization for regular invariant extensions -/

section Freeness

/-- A finite faithful extension between regular local rings is finite free. -/
theorem free_of_isRegularLocalRing {R S : Type u}
    [CommRing R] [CommRing S] [IsRegularLocalRing R] [IsRegularLocalRing S]
    [Algebra R S] [Module.Finite R S] [FaithfulSMul R S] :
    Module.Free R S := by
  have : Algebra.IsIntegral R S := inferInstance
  have hdim : ringKrullDim R = ringKrullDim S :=
    (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul).symm
  have hdepthS : (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) = ringKrullDim S :=
    TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim
  have hdepthR : (IsLocalRing.depth (ModuleCat.of S S) : ℕ∞) ≤
      IsLocalRing.depth (ModuleCat.of R S) := by
    rw [IsLocalRing.le_depth_iff_forall_isMaximal (R := R) (S := S) (N := S)]
    intro 𝔫 h𝔫
    have hmax : 𝔫 = maximalIdeal S := IsLocalRing.eq_maximalIdeal h𝔫
    subst hmax
    have hloc : IsLocalization.AtPrime S (maximalIdeal S) :=
      { map_units := fun s ↦ notMem_maximalIdeal.mp s.property
        surj := fun z ↦ ⟨⟨z, 1⟩, by simp⟩
        exists_of_eq := fun h ↦ ⟨1, by simpa using h⟩ }
    have hmod : IsLocalizedModule (maximalIdeal S).primeCompl (LinearMap.id : S →ₗ[S] S) :=
      { map_units := fun s ↦ by
          have hu : IsUnit (s : S) := notMem_maximalIdeal.mp s.property
          rw [Module.End.isUnit_iff]
          exact ⟨fun a b hab ↦ hu.mul_left_cancel hab,
            fun b ↦ ⟨((hu.unit⁻¹ : Sˣ) : S) * b, by
              change (s : S) * (((hu.unit⁻¹ : Sˣ) : S) * b) = b
              rw [← mul_assoc]
              have hinv : (s : S) * ((hu.unit⁻¹ : Sˣ) : S) = 1 := Units.mul_inv hu.unit
              rw [hinv, one_mul]⟩⟩
        surj := fun x ↦ ⟨⟨x, 1⟩, by simp⟩
        exists_of_eq := fun h ↦ ⟨1, by simpa using h⟩ }
    rw [← IsLocalRing.depth_eq_of_isLocalizedModule (maximalIdeal S) S
      (f := (LinearMap.id : S →ₗ[S] S))]
  refine TauCeti.IsRegularLocalRing.free_of_ringKrullDim_le_depth S ?_
  rw [hdim, ← hdepthS]
  exact WithBot.coe_le_coe.mpr hdepthR

/-- **Freeness characterization for regular invariants** (README §0.2). For a finite invariant
extension `A / A^G` of a regular local ring, `A^G` is regular if and only if `A` is a finite
free `A^G`-module. -/
theorem regularInvariants_freeness
    (A G : Type*) [CommRing A] [IsRegularLocalRing A]
    [Group G] [MulSemiringAction G A]
    [Module.Finite (FixedPoints.subring A G) A] :
    IsRegularLocalRing (FixedPoints.subring A G) ↔ Module.Free (FixedPoints.subring A G) A := by
  refine ⟨fun _ ↦ free_of_isRegularLocalRing, fun hfree ↦ ?_⟩
  have : Module.Flat (FixedPoints.subring A G) A := Module.Flat.of_free
  exact TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := A)

end Freeness

/-! ### 4. Cotangent representation and tame inertia ideals -/

section CotangentInertia

variable (A G : Type*) [CommRing A] [IsLocalRing A] [Group G] [MulSemiringAction G A]

/-- The `ResidueField A`-linear representation of `G` on `CotangentSpace A`, when `G` acts
trivially on the residue field. -/
@[expose] noncomputable def cotangentRepresentation
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a) :
    Representation (ResidueField A) G (CotangentSpace A) where
  toFun g :=
    let φ : maximalIdeal A →ₗ[ℤ] CotangentSpace A :=
      { toFun := fun x ↦ (maximalIdeal A).toCotangent
          ⟨g • (x : A), by
            rw [← residue_eq_zero_iff, hresidue, residue_eq_zero_iff]
            exact x.property⟩
        map_add' := fun x y ↦ by
          rw [← map_add]
          congr 1
          ext
          exact smul_add g (x : A) (y : A)
        map_smul' := fun n x ↦ by
          rw [RingHom.id_apply, ← map_zsmul]
          congr 1
          ext
          change g • (n • (x : A)) = n • (g • (x : A))
          exact smul_comm g n (x : A) }
    let l : CotangentSpace A →ₗ[ℤ] CotangentSpace A :=
      Ideal.Cotangent.lift φ fun x y ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Ideal.toCotangent_eq_zero]
        have hx : g • (x : A) ∈ maximalIdeal A := by
          rw [← residue_eq_zero_iff, hresidue, residue_eq_zero_iff]
          exact x.property
        have hy : g • (y : A) ∈ maximalIdeal A := by
          rw [← residue_eq_zero_iff, hresidue, residue_eq_zero_iff]
          exact y.property
        change g • ((x : A) * (y : A)) ∈ maximalIdeal A ^ 2
        rw [smul_mul', pow_two]
        exact Ideal.mul_mem_mul hx hy
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun r v ↦ by
        obtain ⟨a, rfl⟩ := residue_surjective r
        obtain ⟨x, rfl⟩ := (maximalIdeal A).toCotangent_surjective v
        have hsmul (b : A) (y : maximalIdeal A) :
            residue A b • (maximalIdeal A).toCotangent y =
              (maximalIdeal A).toCotangent (b • y) := by
          rw [← ResidueField.algebraMap_eq, algebraMap_smul, ← map_smul]
        change l (residue A a • (maximalIdeal A).toCotangent x) =
          residue A a • l ((maximalIdeal A).toCotangent x)
        rw [hsmul a x]
        change (maximalIdeal A).toCotangent ⟨g • (a * (x : A)), _⟩ =
          residue A a • (maximalIdeal A).toCotangent ⟨g • (x : A), _⟩
        rw [hsmul a _, Ideal.toCotangent_eq]
        have hsub :
            g • (a * (x : A)) - a * (g • (x : A)) = (g • a - a) * (g • (x : A)) := by
          rw [smul_mul']; ring
        change g • (a * (x : A)) - a * (g • (x : A)) ∈ maximalIdeal A ^ 2
        rw [hsub, pow_two]
        exact Ideal.mul_mem_mul
          (by rw [← residue_eq_zero_iff, map_sub, hresidue, sub_self])
          (by rw [← residue_eq_zero_iff, hresidue, residue_eq_zero_iff]; exact x.property) }
  map_one' := by
    ext v
    obtain ⟨x, rfl⟩ := (maximalIdeal A).toCotangent_surjective v
    change (maximalIdeal A).toCotangent ⟨(1 : G) • (x : A), _⟩ =
      (maximalIdeal A).toCotangent x
    congr 1
    ext
    exact one_smul G (x : A)
  map_mul' g h := by
    ext v
    obtain ⟨x, rfl⟩ := (maximalIdeal A).toCotangent_surjective v
    change (maximalIdeal A).toCotangent ⟨(g * h) • (x : A), _⟩ =
      (maximalIdeal A).toCotangent ⟨g • (h • (x : A)), _⟩
    congr 1
    ext
    exact mul_smul g h (x : A)

/-- Formula for `cotangentRepresentation` on `(maximalIdeal A).toCotangent x`. -/
@[simp]
theorem cotangentRepresentation_toCotangent
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a)
    (g : G) (x : maximalIdeal A) :
    cotangentRepresentation A G hresidue g ((maximalIdeal A).toCotangent x) =
      (maximalIdeal A).toCotangent
        ⟨g • (x : A), by
          rw [← residue_eq_zero_iff, hresidue, residue_eq_zero_iff]
          exact x.property⟩ := by
  rfl

variable {A G}

private theorem mul_smul_sub_mem_pow_succ
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a)
    (σ : G) (hker : σ ∈ (cotangentRepresentation A G hresidue).ker) :
    ∀ k : ℕ, ∀ x ∈ maximalIdeal A ^ k, σ • x - x ∈ maximalIdeal A ^ (k + 1) := by
  have h1 : ∀ x ∈ maximalIdeal A, σ • x - x ∈ maximalIdeal A ^ 2 := fun x hx ↦ by
    have h0 := LinearMap.congr_fun hker ((maximalIdeal A).toCotangent ⟨x, hx⟩)
    rw [cotangentRepresentation_toCotangent, one_apply_eq_self, Ideal.toCotangent_eq] at h0
    exact h0
  intro k
  induction k with
  | zero =>
    intro x _
    rw [zero_add, pow_one, ← residue_eq_zero_iff, map_sub, hresidue, sub_self]
  | succ k ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      have hid : σ • (u * v) - u * v = (σ • u) * (σ • v - v) + (σ • u - u) * v := by
        rw [smul_mul']; ring
      rw [hid]
      have hsu : σ • u ∈ maximalIdeal A := by
        rwa [← residue_eq_zero_iff, hresidue, residue_eq_zero_iff]
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hsu (ih v hv)
      · rw [show k + 1 + 1 = 2 + k by omega, pow_add]
        exact Ideal.mul_mem_mul (h1 u hu) hv
    · intro a b ha hb
      rw [smul_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

private theorem smul_eq_self_of_mem_ker_cotangentRepresentation
    [IsNoetherianRing A] [Fintype G]
    (htame : IsUnit (Fintype.card G : ResidueField A))
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a)
    {σ : G} (hker : σ ∈ (cotangentRepresentation A G hresidue).ker) (a : A) :
    σ • a = a := by
  classical
  let H := Subgroup.zpowers σ
  let d := Fintype.card G
  have hd_unit : IsUnit (d : A) := isUnit_card_of_residue htame
  have hd_nonneg : IsUnit (Fintype.card G : A) := hd_unit
  have hH_unit : IsUnit (Fintype.card H : A) := isUnit_card_subgroup hd_nonneg
  let b := reynoldsLinearMap hH_unit a
  let x : A := a - (b : A)
  have hbx : σ • (b : A) = (b : A) :=
    (b : FixedPoints.subring A H).property ⟨σ, Subgroup.mem_zpowers σ⟩
  suffices hx0 : x = 0 by
    have : a - (b : A) = 0 := hx0
    rw [sub_eq_zero.mp this, hbx]
  have hT_all : ∀ k : ℕ, x ∈ maximalIdeal A ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      have hx_sum : ∑ h : H, (h : G) • x = 0 := by
        have hsum_b : ∑ h : H, (h : G) • (b : A) = (Fintype.card H : A) * (b : A) := by
          have hbH : ∀ h : H, (h : G) • (b : A) = (b : A) := fun h ↦ b.property h
          simp_rw [hbH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsum_a : ∑ h : H, (h : G) • a = (Fintype.card H : A) * (b : A) := by
          change ∑ h : H, h • a = (Fintype.card H : A) * (reynoldsLinearMap hH_unit a : A)
          rw [coe_reynoldsLinearMap, ← mul_assoc]
          have hmul : (Fintype.card H : A) * ((hH_unit.unit⁻¹ : Aˣ) : A) = 1 :=
            Units.mul_inv hH_unit.unit
          rw [hmul, one_mul]
        simp_rw [x, smul_sub, Finset.sum_sub_distrib, hsum_a, hsum_b, sub_self]
      have hcard_x : (Fintype.card H : A) * x = ∑ h : H, (x - (h : G) • x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx_sum,
          sub_zero]
      have hsub_pow : ∀ h : H, x - (h : G) • x ∈ maximalIdeal A ^ (k + 1) := by
        intro h
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
        have hstep : ∀ m : ℕ, σ ^ m • x - x ∈ maximalIdeal A ^ (k + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have h1 : (σ ^ (m + 1)) • x - x =
                (σ • (σ ^ m • x) - σ ^ m • x) + (σ ^ m • x - x) := by
              rw [pow_succ', mul_smul]; abel
            rw [h1]
            have hpowm : σ ^ m • x ∈ maximalIdeal A ^ k := by
              rw [← sub_add_cancel (σ ^ m • x) x]
              exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ k) ihm) ih
            exact Ideal.add_mem _
              (mul_smul_sub_mem_pow_succ hresidue σ hker k _ hpowm) ihm
        have hzpow : ∀ z : ℤ, σ ^ z • x - x ∈ maximalIdeal A ^ (k + 1) := by
          intro z
          have hcard_pos : (0 : ℤ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
          let r : ℤ := z % (Fintype.card G : ℤ)
          have hr_nonneg : 0 ≤ r := Int.emod_nonneg z hcard_pos.ne'
          have hmod : σ ^ z = σ ^ r.toNat := by
            conv_lhs => rw [← Int.mul_ediv_add_emod z (Fintype.card G : ℤ)]
            rw [zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, one_mul]
            conv_rhs => rw [← zpow_natCast, Int.toNat_of_nonneg hr_nonneg]
          rw [hmod]
          exact hstep r.toNat
        rw [← hn]
        have hneg_mem := Submodule.neg_mem _ (hzpow n)
        simpa [neg_sub] using hneg_mem
      have hprod_mem : (Fintype.card H : A) * x ∈ maximalIdeal A ^ (k + 1) := by
        rw [hcard_x]
        exact Ideal.sum_mem _ fun h _ ↦ hsub_pow h
      have hunit_mul := Ideal.mul_mem_left _ ((hH_unit.unit⁻¹ : Aˣ) : A) hprod_mem
      rw [← mul_assoc] at hunit_mul
      have hinv : ((hH_unit.unit⁻¹ : Aˣ) : A) * (Fintype.card H : A) = 1 :=
        Units.inv_mul hH_unit.unit
      rwa [hinv, one_mul] at hunit_mul
  rw [← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  exact hT_all

/-- **Tame inertia ideal vs. cotangent rank** (README §0.2). For a Noetherian local ring
`(A, 𝔪, k)` with a finite group `G` acting trivially on `k` and `|G|` invertible in `k`, the
inertia ideal `I_σ = (σ(a) - a : a ∈ A)` is principal (allowing zero) if and only if `1 - σ` on
`𝔪 / 𝔪²` has rank at most one. -/
theorem tameInertiaIdeal_cotangent [IsNoetherianRing A] [Fintype G]
    (htame : IsUnit (Fintype.card G : ResidueField A))
    (hresidue : ∀ (g : G) (a : A), residue A (g • a) = residue A a)
    (σ : G) :
    (Ideal.span (Set.range fun a : A => σ • a - a)).IsPrincipal ↔
      Module.finrank (ResidueField A)
        (LinearMap.range (LinearMap.id - cotangentRepresentation A G hresidue σ)) ≤ 1 := by
  let ρ := cotangentRepresentation A G hresidue
  let f : CotangentSpace A →ₗ[ResidueField A] CotangentSpace A := LinearMap.id - ρ σ
  let Iσ : Ideal A := Ideal.span (Set.range fun a : A ↦ σ • a - a)
  constructor
  · rintro ⟨y, hy⟩
    have hy_mem : y ∈ maximalIdeal A := by
      have hyI : y ∈ Iσ := by
        change y ∈ Ideal.span (Set.range fun a : A ↦ σ • a - a)
        rw [hy]
        exact Ideal.subset_span (Set.mem_singleton y)
      refine (Ideal.span_le.mpr ?_) hyI
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, ← residue_eq_zero_iff, map_sub, hresidue, sub_self]
    have hle : LinearMap.range f ≤ Submodule.span (ResidueField A)
        {(maximalIdeal A).toCotangent ⟨y, hy_mem⟩} := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨x, rfl⟩ := (maximalIdeal A).toCotangent_surjective v
      have hxI : (x : A) - σ • (x : A) ∈ Iσ := by
        rw [← neg_sub]
        exact Iσ.neg_mem (Ideal.subset_span ⟨(x : A), rfl⟩)
      change (x : A) - σ • (x : A) ∈ Ideal.span (Set.range fun a : A ↦ σ • a - a) at hxI
      rw [hy] at hxI
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hxI
      have hfeq : f ((maximalIdeal A).toCotangent x) =
          residue A c • (maximalIdeal A).toCotangent ⟨y, hy_mem⟩ := by
        change (maximalIdeal A).toCotangent x -
            ρ σ ((maximalIdeal A).toCotangent x) =
          residue A c • (maximalIdeal A).toCotangent ⟨y, hy_mem⟩
        rw [cotangentRepresentation_toCotangent, ← map_sub, ← ResidueField.algebraMap_eq,
          algebraMap_smul, ← map_smul, Ideal.toCotangent_eq]
        have hsub : ((x : A) - σ • (x : A)) - c * y = 0 := by
          rw [hc, mul_comm, sub_self]
        change ((x : A) - σ • (x : A)) - c * y ∈ maximalIdeal A ^ 2
        rw [hsub]
        exact zero_mem _
      rw [hfeq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    refine (Submodule.finrank_mono hle).trans ?_
    by_cases h0 : (maximalIdeal A).toCotangent ⟨y, hy_mem⟩ = 0
    · rw [h0, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton h0]
  · intro hfin
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfin with h0 | h1
    · have hker : σ ∈ ρ.ker := by
        rw [MonoidHom.mem_ker]
        ext v
        have hfv : f v = 0 := by
          have hv : f v ∈ LinearMap.range f := LinearMap.mem_range_self f v
          rw [Submodule.finrank_eq_zero.mp h0] at hv
          exact hv
        exact (sub_eq_zero.mp (by simpa [f] using hfv)).symm
      have hbot : Iσ = ⊥ := by
        rw [eq_bot_iff, Ideal.span_le]
        rintro _ ⟨a, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_bot]
        change σ • a - a = 0
        rw [smul_eq_self_of_mem_ker_cotangentRepresentation htame hresidue hker a, sub_self]
      change Iσ.IsPrincipal
      rw [hbot]
      exact ⟨0, by simp⟩
    · have hne : LinearMap.range f ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at h1
        omega
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨w₀, rfl⟩ := hv₀_mem
      obtain ⟨x₀, rfl⟩ := (maximalIdeal A).toCotangent_surjective w₀
      have hz₀_mem : (x₀ : A) - σ • (x₀ : A) ∈ maximalIdeal A := by
        rw [← residue_eq_zero_iff, map_sub, hresidue, sub_self]
      let z₀ : maximalIdeal A := ⟨(x₀ : A) - σ • (x₀ : A), hz₀_mem⟩
      have hv₀_eq :
          f ((maximalIdeal A).toCotangent x₀) = (maximalIdeal A).toCotangent z₀ := by
        change (maximalIdeal A).toCotangent x₀ -
            ρ σ ((maximalIdeal A).toCotangent x₀) =
          (maximalIdeal A).toCotangent z₀
        rw [cotangentRepresentation_toCotangent, ← map_sub]
        rfl
      have hspan_range : LinearMap.range f =
          Submodule.span (ResidueField A) {(maximalIdeal A).toCotangent z₀} := by
        refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
        · rw [Submodule.span_le]
          rintro _ rfl
          rw [← hv₀_eq]
          exact LinearMap.mem_range_self f _
        · rw [h1, finrank_span_singleton (hv₀_eq ▸ hv₀_ne)]
      let y : A := σ • (z₀ : A) - (z₀ : A)
      have hy_mem : y ∈ Iσ := Ideal.subset_span ⟨(z₀ : A), rfl⟩
      let H := Subgroup.zpowers σ
      have hH_unit : IsUnit (Fintype.card H : A) :=
        isUnit_card_subgroup (isUnit_card_of_residue htame)
      let P := reynoldsLinearMap hH_unit
      have hH_range : ∀ h : H, ∀ v : CotangentSpace A,
          v - ρ (h : G) v ∈ LinearMap.range f := by
        let K : Subgroup H :=
          { carrier := {h : H | ∀ v : CotangentSpace A, v - ρ (h : G) v ∈ LinearMap.range f}
            one_mem' := fun v ↦ by simp
            mul_mem' := fun {h₁ h₂} hh₁ hh₂ v ↦ by
              have hcomm : Commute (σ : G) (h₁ : G) := by
                obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h₁.property
                rw [← hn]
                exact Commute.zpow_right rfl n
              have hid : v - ρ ((h₁ * h₂ : H) : G) v =
                  (v - ρ (h₁ : G) v) + ρ (h₁ : G) (v - ρ (h₂ : G) v) := by
                simp only [Subgroup.coe_mul, map_mul, mul_apply_eq_comp, map_sub]
                abel
              rw [hid]
              refine Submodule.add_mem _ (hh₁ v) ?_
              obtain ⟨u, hu⟩ := hh₂ v
              rw [← hu]
              refine ⟨ρ (h₁ : G) u, ?_⟩
              dsimp only [f]
              simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
              congr 1
              rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hcomm.eq]
            inv_mem' := fun {h} hh v ↦ by
              have hcomm : Commute (σ : G) (h : G) := by
                obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
                rw [← hn]
                exact Commute.zpow_right rfl n
              have hcomm_inv : Commute (σ : G) ((h⁻¹ : H) : G) := hcomm.inv_right
              have hid : v - ρ ((h⁻¹ : H) : G) v =
                  -ρ ((h⁻¹ : H) : G) (v - ρ (h : G) v) := by
                simp only [Subgroup.coe_inv, map_sub, ← mul_apply_eq_comp, ← map_mul,
                  inv_mul_cancel, map_one, one_apply_eq_self]
                abel
              rw [hid]
              refine Submodule.neg_mem _ ?_
              obtain ⟨u, hu⟩ := hh v
              rw [← hu]
              refine ⟨ρ ((h⁻¹ : H) : G) u, ?_⟩
              dsimp only [f]
              simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
              congr 1
              rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
                hcomm_inv.eq] }
        have hK_top : K = ⊤ := by
          rw [eq_top_iff]
          intro h _
          have hh : h ∈ Subgroup.zpowers ⟨σ, Subgroup.mem_zpowers σ⟩ := by
            obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
            exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext hn⟩
          refine Subgroup.zpowers_le.mpr ?_ hh
          intro v
          exact LinearMap.mem_range_self f v
        intro h v
        exact (hK_top ▸ Subgroup.mem_top h : h ∈ K) v
      have hI_le : Iσ ≤ Ideal.span {y} ⊔ maximalIdeal A * Iσ := by
        rw [Ideal.span_le]
        rintro _ ⟨a, rfl⟩
        rw [SetLike.mem_coe]
        let x : A := a - (P a : A)
        have hPa_fix : σ • (P a : A) = (P a : A) :=
          (P a).property ⟨σ, Subgroup.mem_zpowers σ⟩
        have hx_mem : x ∈ maximalIdeal A := by
          rw [← residue_eq_zero_iff, map_sub]
          have hres_P : residue A (P a : A) = residue A a := by
            change residue A (reynoldsLinearMap hH_unit a : A) = residue A a
            rw [coe_reynoldsLinearMap, map_mul, map_sum]
            have hsmul : ∀ h : H, residue A (h • a) = residue A a :=
              fun h ↦ hresidue (h : G) a
            have hsum : ∑ h : H, residue A (h • a) =
                (Fintype.card H : ResidueField A) * residue A a := by
              simp_rw [hsmul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [hsum, ← mul_assoc, ← map_natCast (residue A), ← map_mul]
            have hmul : ((hH_unit.unit⁻¹ : Aˣ) : A) * (Fintype.card H : A) = 1 :=
              Units.inv_mul hH_unit.unit
            rw [hmul, map_one, one_mul]
          rw [hres_P, sub_self]
        let x' : A := x - (P x : A)
        have hPx_fix : σ • (P x : A) = (P x : A) :=
          (P x).property ⟨σ, Subgroup.mem_zpowers σ⟩
        have hx'_mem : x' ∈ maximalIdeal A := by
          have hPx_mem : (P x : A) ∈ maximalIdeal A := by
            change ((reynoldsLinearMap hH_unit x : FixedPoints.subring A H) : A) ∈ maximalIdeal A
            rw [← residue_eq_zero_iff, coe_reynoldsLinearMap, map_mul, map_sum]
            have hsum : ∑ h : H, residue A (h • x) = 0 := by
              refine Finset.sum_eq_zero fun h _ ↦ ?_
              have hx0 : residue A (h • x) = residue A x := hresidue (h : G) x
              rw [hx0, (residue_eq_zero_iff x).mpr hx_mem]
            rw [hsum, mul_zero]
          exact Ideal.sub_mem _ hx_mem hPx_mem
        have hcot_x' : (maximalIdeal A).toCotangent ⟨x', hx'_mem⟩ ∈ LinearMap.range f := by
          have hsum_x' : x' = ((hH_unit.unit⁻¹ : Aˣ) : A) * ∑ h : H, (x - (h : G) • x) := by
            change x - ((hH_unit.unit⁻¹ : Aˣ) : A) * ∑ h : H, (h : G) • x =
              ((hH_unit.unit⁻¹ : Aˣ) : A) * ∑ h : H, (x - (h : G) • x)
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_sub, ← mul_assoc]
            have hmul : ((hH_unit.unit⁻¹ : Aˣ) : A) * (Fintype.card H : A) = 1 :=
              Units.inv_mul hH_unit.unit
            rw [hmul, one_mul]
          have hsum_mem : ∑ h : H, (x - (h : G) • x) ∈ maximalIdeal A :=
            Ideal.sum_mem _ fun h _ ↦ by
              rw [← residue_eq_zero_iff, map_sub, hresidue, sub_self]
          have hx'_eq : (maximalIdeal A).toCotangent ⟨x', hx'_mem⟩ =
              residue A ((hH_unit.unit⁻¹ : Aˣ) : A) •
                ∑ h : H, ((maximalIdeal A).toCotangent ⟨x, hx_mem⟩ -
                  ρ (h : G) ((maximalIdeal A).toCotangent ⟨x, hx_mem⟩)) := by
            have hterm (h : H) : (maximalIdeal A).toCotangent ⟨x, hx_mem⟩ -
                ρ (h : G) ((maximalIdeal A).toCotangent ⟨x, hx_mem⟩) =
                (maximalIdeal A).toCotangent ⟨x - (h : G) • x, by
                  rw [← residue_eq_zero_iff, map_sub, hresidue, sub_self]⟩ := by
              rw [cotangentRepresentation_toCotangent, ← map_sub]
              rfl
            have hsum_val : (∑ h : H, ((maximalIdeal A).toCotangent ⟨x, hx_mem⟩ -
                ρ (h : G) ((maximalIdeal A).toCotangent ⟨x, hx_mem⟩))) =
                (maximalIdeal A).toCotangent ⟨∑ h : H, (x - (h : G) • x), hsum_mem⟩ := by
              rw [Finset.sum_congr rfl fun h _ ↦ hterm h, ← map_sum]
              congr 1
              ext
              simp
            rw [hsum_val, ← ResidueField.algebraMap_eq, algebraMap_smul, ← map_smul,
              Ideal.toCotangent_eq]
            have hzero :
                x' - ((hH_unit.unit⁻¹ : Aˣ) : A) * ∑ h : H, (x - (h : G) • x) = 0 :=
              sub_eq_zero.mpr hsum_x'
            change x' - ((hH_unit.unit⁻¹ : Aˣ) : A) * ∑ h : H, (x - (h : G) • x) ∈
              maximalIdeal A ^ 2
            rw [hzero]
            exact zero_mem _
          rw [hx'_eq]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun h _ ↦ hH_range h _)
        rw [hspan_range, Submodule.mem_span_singleton] at hcot_x'
        obtain ⟨c₀, hc₀⟩ := hcot_x'
        obtain ⟨c₁, rfl⟩ := residue_surjective c₀
        let c : A := (P c₁ : A)
        have hc_fix : σ • c = c := (P c₁).property ⟨σ, Subgroup.mem_zpowers σ⟩
        have hc_res : residue A c = residue A c₁ := by
          change residue A (reynoldsLinearMap hH_unit c₁ : A) = residue A c₁
          rw [coe_reynoldsLinearMap, map_mul, map_sum]
          have hsmul : ∀ h : H, residue A (h • c₁) = residue A c₁ :=
            fun h ↦ hresidue (h : G) c₁
          have hsum : ∑ h : H, residue A (h • c₁) =
              (Fintype.card H : ResidueField A) * residue A c₁ := by
            simp_rw [hsmul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [hsum, ← mul_assoc, ← map_natCast (residue A), ← map_mul]
          have hmul : ((hH_unit.unit⁻¹ : Aˣ) : A) * (Fintype.card H : A) = 1 :=
            Units.inv_mul hH_unit.unit
          rw [hmul, map_one, one_mul]
        let w : A := x' - c * (z₀ : A)
        have hw_sq : w ∈ maximalIdeal A ^ 2 := by
          have hc₀' : residue A c • (maximalIdeal A).toCotangent z₀ =
              (maximalIdeal A).toCotangent ⟨x', hx'_mem⟩ := by
            rwa [hc_res]
          rw [← ResidueField.algebraMap_eq, algebraMap_smul, ← map_smul] at hc₀'
          rw [Ideal.toCotangent_eq] at hc₀'
          change c * (z₀ : A) - x' ∈ maximalIdeal A ^ 2 at hc₀'
          simpa [w] using neg_mem hc₀'
        have hsmul_w : σ • w - w ∈ maximalIdeal A * Iσ := by
          rw [pow_two] at hw_sq
          refine Submodule.mul_induction_on hw_sq ?_ ?_
          · intro u hu v hv
            have hid :
                σ • (u * v) - u * v = (σ • u) * (σ • v - v) + (σ • u - u) * v := by
              rw [smul_mul']; ring
            rw [hid]
            have hsu : σ • u ∈ maximalIdeal A := by
              rwa [← residue_eq_zero_iff, hresidue, residue_eq_zero_iff]
            refine Ideal.add_mem _ (Ideal.mul_mem_mul hsu (Ideal.subset_span ⟨v, rfl⟩)) ?_
            rw [mul_comm (σ • u - u) v]
            exact Ideal.mul_mem_mul hv (Ideal.subset_span ⟨u, rfl⟩)
          · intro u v hu hv
            rw [smul_add, add_sub_add_comm]
            exact Ideal.add_mem _ hu hv
        have heq_a : σ • a - a = c * y + (σ • w - w) := by
          have ha_eq : a = (P a : A) + (P x : A) + c * (z₀ : A) + w := by
            simp [x, x', w]
          conv_lhs => rw [ha_eq]
          simp only [smul_add, smul_mul', hPa_fix, hPx_fix, hc_fix]
          change _ = c * (σ • (z₀ : A) - (z₀ : A)) + (σ • w - w)
          ring
        dsimp only
        rw [heq_a]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨c, mul_comm c y⟩))
          (Submodule.mem_sup_right hsmul_w)
      have hle_y : Iσ ≤ Ideal.span {y} :=
        Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian Iσ)
          (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge hI_le
      exact ⟨y, le_antisymm hle_y (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem))⟩

end CotangentInertia

end TauCeti
