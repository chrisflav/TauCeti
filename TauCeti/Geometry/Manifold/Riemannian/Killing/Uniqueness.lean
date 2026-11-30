/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Uniqueness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.LinearAlgebra.Matrix.Involution

/-!
# Uniqueness and dimension bound for Killing vector fields

A Killing vector field on a preconnected boundaryless Riemannian manifold `M` is uniquely
determined by its value and Levi-Civita covariant derivative at a single point `x₀ : M`: if both
`X x₀ = 0` and `(∇X) x₀ = 0`, then `X = 0` everywhere.

The proof uses the fact that a Killing field restricts to a Jacobi field along every geodesic
(`TauCeti.Manifold.IsKillingField.isJacobiFieldOn`). The zero locus of `(X, ∇X)` is closed by
continuity of `X` and `∇X`, and open because on any normal neighbourhood of a point where
`(X, ∇X)` vanishes, `X` vanishes along every radial geodesic by Jacobi-field uniqueness and hence
vanishes on the whole neighbourhood, forcing `∇X = 0` there as well.

Because `∇X` is skew-adjoint with respect to the Riemannian metric (`IsKillingField`), the linear
map sending a Killing field to `(X x₀, ∇X x₀)` embeds the vector space `killingFieldSpace I M` of
Killing fields into `T_{x₀} M × so(T_{x₀} M)`, giving the sharp classical bound
`dim (killingFieldSpace I M) ≤ n (n + 1) / 2` where `n = dim M`.

## Main definitions and results

* `TauCeti.Manifold.IsKillingField.eq_zero_of_eq_zero_of_leviCivitaConnection_eq_zero`: a Killing
  field on a preconnected manifold whose value and covariant derivative vanish at a point vanishes
  everywhere.
* `TauCeti.Manifold.IsKillingField.eq_of_eq_of_leviCivitaConnection_eq`: two Killing fields with
  the same value and covariant derivative at a point agree everywhere.
* `TauCeti.Manifold.killingFieldSpace`: the real vector space of Killing vector fields on `M`.
* `TauCeti.Manifold.finiteDimensional_killingFieldSpace` and
  `TauCeti.Manifold.finrank_killingFieldSpace_le`: on a preconnected boundaryless manifold of
  dimension `n`, the space of Killing fields has finite dimension at most `n (n + 1) / 2`.

## References

* P. Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171 (2016), Chapter 8.
* S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer, 1972, Ch. I, §3.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The zero locus of a continuous section of a real normed vector bundle is closed, without
assuming the total space is Hausdorff. -/
private theorem isClosed_setOf_section_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {σ : Π x : M, V x}
    (hσ : Continuous fun x : M ↦ TotalSpace.mk' F x (σ x)) :
    IsClosed {x : M | σ x = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  set e := trivializationAt F V x₀
  have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x₀
  have hcont : ContinuousOn (fun y ↦ (e ⟨y, σ y⟩).snd) e.baseSet :=
    continuous_snd.comp_continuousOn <| e.continuousOn_toFun.comp hσ.continuousOn fun y hy ↦ by
      simpa only [e.mem_source] using hy
  refine ⟨e.baseSet ∩ (fun y ↦ (e ⟨y, σ y⟩).snd) ⁻¹' {0}ᶜ, fun y ⟨hy, hny⟩ hy0 ↦ ?_,
    hcont.isOpen_inter_preimage e.open_baseSet isOpen_compl_singleton, hmem, ?_⟩
  · have hzero : (e ⟨y, σ y⟩).snd = 0 := by
      rw [← congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hy) (σ y),
        ← congrFun (e.continuousLinearMapAt_apply ℝ y) (σ y), hy0, map_zero]
    exact hny hzero
  · intro hzero
    apply hx₀
    have hclm : e.continuousLinearMapAt ℝ x₀ (σ x₀) = 0 := by
      rw [congrFun (e.continuousLinearMapAt_apply ℝ x₀) (σ x₀),
        congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hmem) (σ x₀)]
      exact hzero
    have h0 : σ x₀ = 0 := by
      simpa only [e.symmL_continuousLinearMapAt (R := ℝ) hmem, map_zero] using
        congrArg (e.symmL ℝ x₀) hclm
    exact h0

section Uniqueness

variable [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Killing fields are determined by 1-jets at one point.** A Killing field on a preconnected
boundaryless Riemannian manifold whose value and Levi-Civita covariant derivative vanish at one
point vanishes everywhere. -/
theorem IsKillingField.eq_zero_of_eq_zero_of_leviCivitaConnection_eq_zero [PreconnectedSpace M]
    {X : Π x : M, TangentSpace I x} (hX : IsKillingField I X) {x₀ : M} (hx₀ : X x₀ = 0)
    (hDx₀ : leviCivitaConnection I M X x₀ = 0) : X = 0 := by
  set S : Set M := {y : M | X y = 0 ∧ leviCivitaConnection I M X y = 0}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {y : M | X y = 0} :=
      isClosed_setOf_section_eq_zero hX.contMDiff.continuous
    have h2 : IsClosed {y : M | leviCivitaConnection I M X y = 0} :=
      isClosed_setOf_section_eq_zero
        ((leviCivitaConnection I M).contMDiff_covariantDerivative
          (n := ∞) (by simpa using hX.contMDiff)).continuous
    exact h1.inter h2
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro p ⟨hp, hDp⟩
    obtain ⟨r, -, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
    refine ⟨riemannianExp I M p '' Metric.ball 0 r, fun q hq ↦ ?_, hU.isOpen_image,
      hU.self_mem_image⟩
    have hX_zero (y : M) (hy : y ∈ riemannianExp I M p '' Metric.ball 0 r) : X y = 0 := by
      set v := riemannianLog I M p (Metric.ball 0 r) y
      have hv : v ∈ Metric.ball (0 : TangentSpace I p) r := riemannianLog_mem hy
      let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
      have hγ : IsGeodesicCurveOn I γ (Icc 0 1) := hU.isGeodesicCurveOn_riemannianExp_smul_Icc hv
      have hJ : IsJacobiFieldOn I γ (fun t ↦ X (γ t)) (Icc 0 1) := hX.isJacobiFieldOn hγ
      have h0 : 0 ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 : 1 ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hγ0 : γ 0 = p := by
        dsimp [γ]
        rw [zero_smul, riemannianExp_zero]
      have hγ1 : γ 1 = y := by
        dsimp [γ]
        rw [one_smul, riemannianExp_riemannianLog hy]
      have hD0 : alongCurveWithin (leviCivitaConnection I M) γ (fun t ↦ X (γ t)) (Icc 0 1) 0 =
          0 := by
        rw [CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin
          (leviCivitaConnection I M) γ X ((uniqueDiffOn_Icc zero_lt_one) 0 h0)
          (hγ.mdifferentiableOn 0 h0) (hX.contMDiff.mdifferentiableAt (by simp))]
        have hDp0 : ∀ q, q = p → leviCivitaConnection I M X q = 0 := by
          rintro q rfl; exact hDp
        rw [hDp0 (γ 0) hγ0, zero_apply]
      have hX0 : X (γ 0) = 0 := by
        have h : ∀ q, q = p → X q = 0 := by rintro q rfl; exact hp
        exact h (γ 0) hγ0
      have heq := hJ.eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero isPreconnected_Icc h0 hX0 hD0 h1
      have h : ∀ z, z = y → X z = 0 → X y = 0 := by rintro z rfl hz; exact hz
      exact h (γ 1) hγ1 heq
    refine ⟨hX_zero q hq, (leviCivitaConnection I M).apply_eq_zero_of_notMem_closure fun hcl ↦ ?_⟩
    obtain ⟨y, hyW, hyne⟩ := mem_closure_iff.1 hcl _ hU.isOpen_image hq
    exact hyne (hX_zero y hyW)
  have hS_univ : S = univ :=
    isClopen_iff.1 ⟨hS_closed, hS_open⟩ |>.resolve_left
      (Set.Nonempty.ne_empty ⟨x₀, hx₀, hDx₀⟩)
  ext y
  exact (eq_univ_iff_forall.1 hS_univ y).1

/-- **Uniqueness of Killing fields.** Two Killing fields on a preconnected boundaryless Riemannian
manifold that have the same value and Levi-Civita covariant derivative at one point agree
everywhere. -/
theorem IsKillingField.eq_of_eq_of_leviCivitaConnection_eq [PreconnectedSpace M]
    {X Y : Π x : M, TangentSpace I x} (hX : IsKillingField I X) (hY : IsKillingField I Y)
    {x₀ : M} (hx₀ : X x₀ = Y x₀)
    (hDx₀ : leviCivitaConnection I M X x₀ = leviCivitaConnection I M Y x₀) : X = Y := by
  have hdiff : IsKillingField I (X + (-1 : ℝ) • Y) := hX.add (hY.const_smul (-1))
  have h0 : (X + (-1 : ℝ) • Y) x₀ = 0 := by simp [hx₀]
  have hD0 : leviCivitaConnection I M (X + (-1 : ℝ) • Y) x₀ = 0 := by
    have hXdiff := hX.contMDiff.mdifferentiableAt (x := x₀) (by simp)
    have hYdiff := (hY.contMDiff.const_smul_section (a := (-1 : ℝ))).mdifferentiableAt
      (x := x₀) (by simp)
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hXdiff hYdiff,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
        (hY.contMDiff.mdifferentiableAt (by simp)), hDx₀, neg_one_smul, add_neg_cancel]
  have hzero := hdiff.eq_zero_of_eq_zero_of_leviCivitaConnection_eq_zero h0 hD0
  ext x
  have hx := congrFun hzero x
  simp only [Pi.add_apply, Pi.zero_apply, neg_one_smul] at hx
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hx)

end Uniqueness

section Space

variable (I M) in
/-- The real vector space of Killing vector fields on `M`. -/
def killingFieldSpace : Submodule ℝ (Π x : M, TangentSpace I x) where
  carrier := {X | IsKillingField I X}
  zero_mem' := isKillingField_zero
  add_mem' hX hY := hX.add hY
  smul_mem' c _ hX := hX.const_smul c

@[simp]
theorem mem_killingFieldSpace (X : Π x : M, TangentSpace I x) :
    X ∈ killingFieldSpace I M ↔ IsKillingField I X :=
  Iff.rfl

@[ext]
theorem killingFieldSpace_ext {X Y : killingFieldSpace I M} (h : ∀ x : M, X.val x = Y.val x) :
    X = Y :=
  Subtype.ext (funext h)

variable [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The 1-jet linear map sending a Killing field to `(X x₀, ∇X x₀)` as an element of
`T_{x₀} M × so(T_{x₀} M)`, expressed in the standard orthonormal basis at `x₀`. -/
private def killingInitialData (x₀ : M) :
    killingFieldSpace I M →ₗ[ℝ]
      TangentSpace I x₀ ×
        skewAdjointMatricesSubmodule
          (1 : Matrix (Fin (Module.finrank ℝ (TangentSpace I x₀)))
            (Fin (Module.finrank ℝ (TangentSpace I x₀))) ℝ) where
  toFun X :=
    let b := (stdOrthonormalBasis ℝ (TangentSpace I x₀)).toBasis
    (X.val x₀,
      ⟨LinearMap.toMatrix b b (leviCivitaConnection I M X.val x₀).toLinearMap, by
        rw [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint,
          Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul]
        ext i j
        rw [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix_apply,
          LinearMap.toMatrix_apply, (stdOrthonormalBasis ℝ (TangentSpace I x₀)).coe_toBasis,
          (stdOrthonormalBasis ℝ (TangentSpace I x₀)).coe_toBasis_repr_apply,
          (stdOrthonormalBasis ℝ (TangentSpace I x₀)).coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
        have hskew := X.property.inner_covariantDerivative_eq_neg
          (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x₀
          (stdOrthonormalBasis ℝ (TangentSpace I x₀) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x₀) j)
        simp only [ContinuousLinearMap.coe_coe, real_inner_comm] at hskew ⊢
        linarith⟩)
  map_add' X Y := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      have hXdiff := X.property.contMDiff.mdifferentiableAt (x := x₀) (by simp)
      have hYdiff := Y.property.contMDiff.mdifferentiableAt (x := x₀) (by simp)
      change LinearMap.toMatrix _ _ (leviCivitaConnection I M (X.val + Y.val) x₀).toLinearMap =
        LinearMap.toMatrix _ _ (leviCivitaConnection I M X.val x₀).toLinearMap +
          LinearMap.toMatrix _ _ (leviCivitaConnection I M Y.val x₀).toLinearMap
      rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hXdiff hYdiff,
        ContinuousLinearMap.toLinearMap_add, map_add]
  map_smul' c X := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      have hXdiff := X.property.contMDiff.mdifferentiableAt (x := x₀) (by simp)
      change LinearMap.toMatrix _ _ (leviCivitaConnection I M (c • X.val) x₀).toLinearMap =
        c • LinearMap.toMatrix _ _ (leviCivitaConnection I M X.val x₀).toLinearMap
      rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hXdiff,
        ContinuousLinearMap.toLinearMap_smul, map_smul]

private theorem killingInitialData_injective [PreconnectedSpace M] (x₀ : M) :
    Function.Injective (killingInitialData (I := I) x₀) := by
  intro X Y hXY
  have hx₀ : X.val x₀ = Y.val x₀ := congrArg Prod.fst hXY
  have hmat : LinearMap.toMatrix
      ((stdOrthonormalBasis ℝ (TangentSpace I x₀)).toBasis)
      ((stdOrthonormalBasis ℝ (TangentSpace I x₀)).toBasis)
      (leviCivitaConnection I M X.val x₀).toLinearMap =
      LinearMap.toMatrix
        ((stdOrthonormalBasis ℝ (TangentSpace I x₀)).toBasis)
        ((stdOrthonormalBasis ℝ (TangentSpace I x₀)).toBasis)
        (leviCivitaConnection I M Y.val x₀).toLinearMap :=
    congrArg (fun p ↦ p.snd.val) hXY
  have hD : leviCivitaConnection I M X.val x₀ = leviCivitaConnection I M Y.val x₀ :=
    ContinuousLinearMap.coe_injective
      ((LinearMap.toMatrix ((stdOrthonormalBasis ℝ (TangentSpace I x₀)).toBasis)
        ((stdOrthonormalBasis ℝ (TangentSpace I x₀)).toBasis)).injective hmat)
  exact Subtype.ext (X.property.eq_of_eq_of_leviCivitaConnection_eq Y.property hx₀ hD)

/-- The space of Killing fields on a preconnected boundaryless Riemannian manifold is
finite-dimensional. -/
instance finiteDimensional_killingFieldSpace [PreconnectedSpace M] :
    FiniteDimensional ℝ (killingFieldSpace I M) := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · have : Subsingleton (killingFieldSpace I M) :=
      ⟨fun X Y ↦ killingFieldSpace_ext fun x ↦ (IsEmpty.false x).elim⟩
    infer_instance
  · exact FiniteDimensional.of_injective (killingInitialData (I := I) x₀)
      (killingInitialData_injective x₀)

/-- **Dimension bound for Killing fields.** On a preconnected boundaryless Riemannian manifold of
dimension `n`, the space of Killing fields has dimension at most `n (n + 1) / 2`. -/
theorem finrank_killingFieldSpace_le [PreconnectedSpace M] :
    Module.finrank ℝ (killingFieldSpace I M) ≤
      Module.finrank ℝ E * (Module.finrank ℝ E + 1) / 2 := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · have : Subsingleton (killingFieldSpace I M) :=
      ⟨fun X Y ↦ killingFieldSpace_ext fun x ↦ (IsEmpty.false x).elim⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  · have hfin := LinearMap.finrank_le_finrank_of_injective
      (killingInitialData_injective (I := I) x₀)
    have hskew := Matrix.finrank_skewAdjointMatricesSubmodule_le_choose_two
      (n := Fin (Module.finrank ℝ (TangentSpace I x₀))) (K := ℝ) (C := 1)
      Matrix.transpose_one isUnit_one
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace x₀] at hskew
    rw [Module.finrank_prod, TauCeti.finrank_tangentSpace x₀] at hfin
    have hchoose : Module.finrank ℝ E + (Module.finrank ℝ E).choose 2 =
        Module.finrank ℝ E * (Module.finrank ℝ E + 1) / 2 := by
      have h := Nat.choose_succ_succ (Module.finrank ℝ E) 1
      rw [Nat.choose_one_right, Nat.choose_two_right] at h
      simpa [Nat.succ_eq_add_one, mul_comm] using h.symm
    omega

end Space

end TauCeti.Manifold
