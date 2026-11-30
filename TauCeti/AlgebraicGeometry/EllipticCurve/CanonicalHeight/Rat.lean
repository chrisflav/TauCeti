/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.TensorProduct
import Mathlib.Algebra.Module.TransferInstance
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.Localization.TensorProduct

/-!
# The rational extension of the canonical height and Néron–Tate pairing

Over an elliptic curve `W`, the canonical height `canonicalHeightQuadratic W` is a `ℤ`-quadratic
map on `W.Point` with values in the real vector space `ℝ`. Because `2` is invertible in `ℚ` and `ℝ`
carries a compatible `ℚ`-vector space structure, `QuadraticMap.liftBaseChange` extends it uniquely
to a `ℚ`-quadratic map `canonicalHeightRat W : QuadraticMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ` satisfying
`canonicalHeightRat W (q ⊗ₜ[ℤ] P) = (q : ℝ) ^ 2 * P.canonicalHeight`. In particular, for a nonzero
integer `m`, `canonicalHeightRat W ((m : ℚ)⁻¹ ⊗ₜ[ℤ] P) = P.canonicalHeight / (m : ℝ) ^ 2`.

Torsion points already die in `ℚ ⊗[ℤ] W.Point`, and every element of `ℚ ⊗[ℤ] W.Point` is a
single elementary tensor `(n : ℚ)⁻¹ ⊗ₜ[ℤ] P` with `n ≠ 0`. Consequently `canonicalHeightRat W` is
nonnegative unconditionally, and under `[Northcott (Point.canonicalHeight (W := W))]` it is
positive definite (`posDef_canonicalHeightRat`), vanishing only at `0`.

The associated `ℚ`-bilinear form `neronTatePairingRat W` agrees with the scalar extension
`(neronTatePairing W).liftBaseChange ℚ` of the integral Néron–Tate pairing and is left-separating
under Northcott finiteness. Finally, we equip the point-first tensor product `W.Point ⊗[ℤ] ℚ`
with the transported `ℚ`-module structure along `TensorProduct.comm ℤ W.Point ℚ`
(`instModuleRatPointTensor`) and record the resulting `ℚ`-linear equivalence `pointTensorRatEquiv`.

## Main definitions

* `WeierstrassCurve.Affine.canonicalHeightRat`: the unique `ℚ`-quadratic extension of
  `Point.canonicalHeight` to `ℚ ⊗[ℤ] W.Point`.
* `WeierstrassCurve.Affine.neronTatePairingRat`: the associated `ℚ`-bilinear Néron–Tate pairing on
  `ℚ ⊗[ℤ] W.Point`.
* `WeierstrassCurve.Affine.instModuleRatPointTensor`: the transported `ℚ`-vector space structure on
  `W.Point ⊗[ℤ] ℚ`.
* `WeierstrassCurve.Affine.pointTensorRatEquiv`: the `ℚ`-linear equivalence
  `W.Point ⊗[ℤ] ℚ ≃ₗ[ℚ] ℚ ⊗[ℤ] W.Point`.

## Main results

* `WeierstrassCurve.Affine.canonicalHeightRat_tmul`:
  `canonicalHeightRat W (q ⊗ₜ[ℤ] P) = (q : ℝ) ^ 2 * P.canonicalHeight`.
* `WeierstrassCurve.Affine.canonicalHeightRat_exists_unique`: existence and uniqueness of the
  rational quadratic extension characterized by its values on `(1 : ℚ) ⊗ₜ[ℤ] P`.
* `WeierstrassCurve.Affine.canonicalHeightRat_nonneg`: nonnegativity of `canonicalHeightRat W`.
* `WeierstrassCurve.Affine.canonicalHeightRat_eq_zero_iff` and
  `WeierstrassCurve.Affine.posDef_canonicalHeightRat`: positive definiteness under Northcott
  finiteness.
* `WeierstrassCurve.Affine.neronTatePairingRat_eq_liftBaseChange`: compatibility with the scalar
  extension of `neronTatePairing W`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VIII.9.
* [L. Cai, J. Shu, and Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*][cai2014], §1.
-/

public section

open Height
open scoped TensorProduct

namespace WeierstrassCurve.Affine

section CanonicalHeight

variable {F : Type*} [Field F] {W : Affine F} [AdmissibleAbsValues F] [DecidableEq F]

/-! ### The rational canonical height -/

variable (W) in
/-- **The rational extension of the canonical height** to `ℚ ⊗[ℤ] W.Point` as a `ℚ`-quadratic map
with real values. -/
noncomputable def canonicalHeightRat [W.toAffine.IsElliptic] :
    QuadraticMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ :=
  (canonicalHeightQuadratic W).liftBaseChange ℚ

/-- Evaluating `canonicalHeightRat` on an elementary tensor `q ⊗ₜ[ℤ] P` scales `P.canonicalHeight`
by `(q : ℝ) ^ 2`. -/
@[simp]
theorem canonicalHeightRat_tmul [W.toAffine.IsElliptic] (q : ℚ) (P : W.Point) :
    canonicalHeightRat W (q ⊗ₜ[ℤ] P) = (q : ℝ) ^ 2 * P.canonicalHeight := by
  rw [canonicalHeightRat, QuadraticMap.liftBaseChange_tmul, canonicalHeightQuadratic_apply,
    Rat.smul_def, Rat.cast_mul, sq]

/-- On unit pure tensors `(1 : ℚ) ⊗ₜ[ℤ] P`, `canonicalHeightRat` recovers `P.canonicalHeight`. -/
theorem canonicalHeightRat_one_tmul [W.toAffine.IsElliptic] (P : W.Point) :
    canonicalHeightRat W ((1 : ℚ) ⊗ₜ[ℤ] P) = P.canonicalHeight := by
  simp

/-- Dividing a point by an integer denominator `m` divides its rational canonical height by `m²`. -/
theorem canonicalHeightRat_inv_intCast_tmul [W.toAffine.IsElliptic] (m : ℤ) (P : W.Point) :
    canonicalHeightRat W ((m : ℚ)⁻¹ ⊗ₜ[ℤ] P) = P.canonicalHeight / (m : ℝ) ^ 2 := by
  simp [inv_pow, div_eq_inv_mul]

/-- Uniqueness of the rational extension: a `ℚ`-quadratic map on `ℚ ⊗[ℤ] W.Point` equals
`canonicalHeightRat W` if and only if it agrees with `Point.canonicalHeight` on all unit pure
tensors `(1 : ℚ) ⊗ₜ[ℤ] P`. -/
theorem eq_canonicalHeightRat_iff [W.toAffine.IsElliptic]
    (q : QuadraticMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ) :
    q = canonicalHeightRat W ↔ ∀ P : W.Point, q ((1 : ℚ) ⊗ₜ[ℤ] P) = P.canonicalHeight :=
  (QuadraticMap.eq_liftBaseChange_iff (canonicalHeightQuadratic W) q).trans <|
    forall_congr' fun P ↦ by simp

variable (W) in
/-- **Existence and uniqueness of the rational canonical height**: there is a unique
`ℚ`-quadratic map `ℚ ⊗[ℤ] W.Point → ℝ` whose value on `(1 : ℚ) ⊗ₜ[ℤ] P` is `P.canonicalHeight`. -/
theorem canonicalHeightRat_exists_unique [W.toAffine.IsElliptic] :
    ∃! q : QuadraticMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ,
      ∀ P : W.Point, q ((1 : ℚ) ⊗ₜ[ℤ] P) = P.canonicalHeight :=
  ⟨canonicalHeightRat W, canonicalHeightRat_one_tmul,
    fun _ h ↦ (eq_canonicalHeightRat_iff _).mpr h⟩

/-- The rational canonical height is non-negative everywhere on `ℚ ⊗[ℤ] W.Point`. -/
theorem canonicalHeightRat_nonneg [W.toAffine.IsElliptic] (x : ℚ ⊗[ℤ] W.Point) :
    0 ≤ canonicalHeightRat W x := by
  obtain ⟨n, P, -, rfl⟩ := TensorProduct.exists_eq_inv_natCast_tmul x
  simp only [canonicalHeightRat_tmul]
  exact mul_nonneg (sq_nonneg _) P.canonicalHeight_nonneg

/-- Under Northcott finiteness, the rational canonical height vanishes only at `0` (torsion points
having already become zero in `ℚ ⊗[ℤ] W.Point`). -/
@[simp]
theorem canonicalHeightRat_eq_zero_iff [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))] (x : ℚ ⊗[ℤ] W.Point) :
    canonicalHeightRat W x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  obtain ⟨n, P, hn, rfl⟩ := TensorProduct.exists_eq_inv_natCast_tmul x
  have hcast : (((n : ℚ)⁻¹ : ℚ) : ℝ) ^ 2 ≠ 0 := by
    simp [Nat.cast_ne_zero.mpr hn]
  rw [canonicalHeightRat_tmul, mul_eq_zero] at hx
  have hP : P.canonicalHeight = 0 := hx.resolve_left hcast
  have htor : IsOfFinAddOrder P := (Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder P).mp hP
  exact TauCeti.tmul_eq_zero_of_isOfFinAddOrder ((n : ℚ)⁻¹) htor

variable (W) in
/-- Under Northcott finiteness, the rational canonical height is positive definite on
`ℚ ⊗[ℤ] W.Point`. -/
theorem posDef_canonicalHeightRat [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))] :
    (canonicalHeightRat W).PosDef :=
  QuadraticMap.posDef_of_nonneg canonicalHeightRat_nonneg
    fun x hx ↦ (canonicalHeightRat_eq_zero_iff x).mp hx

/-- Under Northcott finiteness, the rational canonical height is strictly positive away from
zero. -/
theorem canonicalHeightRat_pos_iff [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))] (x : ℚ ⊗[ℤ] W.Point) :
    0 < canonicalHeightRat W x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by simp [hx] at h, fun hx ↦ posDef_canonicalHeightRat W x hx⟩

/-! ### The rational Néron–Tate pairing -/

variable (W) in
/-- **The rational Néron–Tate pairing** on `ℚ ⊗[ℤ] W.Point`, the `ℚ`-bilinear form associated with
`canonicalHeightRat W`. -/
noncomputable def neronTatePairingRat [W.toAffine.IsElliptic] :
    LinearMap.BilinMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ :=
  QuadraticMap.associated (canonicalHeightRat W)

/-- The rational Néron–Tate pairing is the halved polar form of `canonicalHeightRat`. -/
theorem neronTatePairingRat_apply [W.toAffine.IsElliptic] (x y : ℚ ⊗[ℤ] W.Point) :
    neronTatePairingRat W x y =
      (canonicalHeightRat W (x + y) - canonicalHeightRat W x - canonicalHeightRat W y) / 2 := by
  simp [neronTatePairingRat, QuadraticMap.associated_apply, Rat.smul_def, div_eq_inv_mul]

/-- The rational Néron–Tate pairing is the scalar extension of the integral Néron–Tate pairing
`neronTatePairing W`. -/
theorem neronTatePairingRat_eq_liftBaseChange [W.toAffine.IsElliptic] :
    neronTatePairingRat W = (neronTatePairing W).liftBaseChange ℚ := by
  refine LinearMap.BilinMap.liftBaseChange_ext fun P Q ↦ ?_
  rw [neronTatePairingRat_apply, ← TensorProduct.tmul_add, canonicalHeightRat_one_tmul,
    canonicalHeightRat_one_tmul, canonicalHeightRat_one_tmul, ← neronTatePairing_apply,
    LinearMap.BilinMap.liftBaseChange_one_tmul]

/-- On the diagonal, the rational Néron–Tate pairing recovers `canonicalHeightRat`. -/
@[simp]
theorem neronTatePairingRat_self [W.toAffine.IsElliptic] (x : ℚ ⊗[ℤ] W.Point) :
    neronTatePairingRat W x x = canonicalHeightRat W x :=
  QuadraticMap.associated_eq_self_apply ℚ (canonicalHeightRat W) x

/-- Evaluating `neronTatePairingRat` on pure tensors pulls out the product of the rational
scalars. -/
@[simp]
theorem neronTatePairingRat_tmul [W.toAffine.IsElliptic]
    (q₁ q₂ : ℚ) (P Q : W.Point) :
    neronTatePairingRat W (q₁ ⊗ₜ[ℤ] P) (q₂ ⊗ₜ[ℤ] Q) =
      (q₁ : ℝ) * (q₂ : ℝ) * neronTatePairing W P Q := by
  rw [neronTatePairingRat_eq_liftBaseChange, LinearMap.BilinMap.liftBaseChange_tmul,
    Rat.smul_def, Rat.cast_mul]

/-- On unit pure tensors, `neronTatePairingRat` recovers `neronTatePairing`. -/
theorem neronTatePairingRat_one_tmul [W.toAffine.IsElliptic] (P Q : W.Point) :
    neronTatePairingRat W ((1 : ℚ) ⊗ₜ[ℤ] P) ((1 : ℚ) ⊗ₜ[ℤ] Q) = neronTatePairing W P Q := by
  simp

/-- Symmetry of the rational Néron–Tate pairing. -/
theorem neronTatePairingRat_comm [W.toAffine.IsElliptic] (x y : ℚ ⊗[ℤ] W.Point) :
    neronTatePairingRat W x y = neronTatePairingRat W y x :=
  QuadraticMap.associated_isSymm ℚ (canonicalHeightRat W) x y

/-- Symmetry of the rational Néron–Tate pairing as an equality of bilinear maps. -/
@[simp]
theorem neronTatePairingRat_flip [W.toAffine.IsElliptic] :
    (neronTatePairingRat W).flip = neronTatePairingRat W :=
  QuadraticMap.associated_flip ℚ (canonicalHeightRat W)

/-- Uniqueness of the rational Néron–Tate pairing: a `ℚ`-bilinear map on `ℚ ⊗[ℤ] W.Point` equals
`neronTatePairingRat W` if and only if it agrees with `neronTatePairing W` on unit pure tensors. -/
theorem eq_neronTatePairingRat_iff [W.toAffine.IsElliptic]
    (B : LinearMap.BilinMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ) :
    B = neronTatePairingRat W ↔
      ∀ P Q : W.Point, B ((1 : ℚ) ⊗ₜ[ℤ] P) ((1 : ℚ) ⊗ₜ[ℤ] Q) = neronTatePairing W P Q := by
  rw [neronTatePairingRat_eq_liftBaseChange, LinearMap.BilinMap.eq_liftBaseChange_iff]

variable (W) in
/-- Under Northcott finiteness, the rational Néron–Tate pairing is left-separating (and hence
nondegenerate by symmetry). -/
theorem separatingLeft_neronTatePairingRat [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))] :
    (neronTatePairingRat W).SeparatingLeft :=
  fun x hx ↦ (canonicalHeightRat_eq_zero_iff x).mp (by rw [← neronTatePairingRat_self, hx x])

end CanonicalHeight

/-! ### Point-first convention `W.Point ⊗[ℤ] ℚ` -/

section PointTensor

variable {F : Type*} [Field F] {W : Affine F} [DecidableEq F]

/-- **Transported `ℚ`-module structure on `W.Point ⊗[ℤ] ℚ`**, pulled back along
`TensorProduct.comm ℤ W.Point ℚ` from Mathlib's `TensorProduct.leftModule` on `ℚ ⊗[ℤ] W.Point`. -/
noncomputable scoped instance instModuleRatPointTensor : Module ℚ (W.Point ⊗[ℤ] ℚ) :=
  (TensorProduct.comm ℤ W.Point ℚ).toAddEquiv.module ℚ

/-- Compatibility of the transported `ℚ`-action on `W.Point ⊗[ℤ] ℚ` with its `ℤ`-module
structure. -/
scoped instance instIsScalarTowerRatPointTensor : IsScalarTower ℤ ℚ (W.Point ⊗[ℤ] ℚ) :=
  (TensorProduct.comm ℤ W.Point ℚ).isScalarTower ℚ

variable (W) in
/-- **Identification between the point-first and scalar-first rational Mordell–Weil spaces**:
`W.Point ⊗[ℤ] ℚ ≃ₗ[ℚ] ℚ ⊗[ℤ] W.Point` with respect to `instModuleRatPointTensor`. -/
noncomputable def pointTensorRatEquiv : W.Point ⊗[ℤ] ℚ ≃ₗ[ℚ] ℚ ⊗[ℤ] W.Point :=
  (TensorProduct.comm ℤ W.Point ℚ).toAddEquiv.linearEquiv ℚ

/-- `pointTensorRatEquiv` swaps pure tensors `P ⊗ₜ[ℤ] q` to `q ⊗ₜ[ℤ] P`. -/
@[simp]
theorem pointTensorRatEquiv_tmul (P : W.Point) (q : ℚ) :
    pointTensorRatEquiv W (P ⊗ₜ[ℤ] q) = q ⊗ₜ[ℤ] P := by
  simp [pointTensorRatEquiv]

/-- The inverse of `pointTensorRatEquiv` swaps pure tensors `q ⊗ₜ[ℤ] P` to `P ⊗ₜ[ℤ] q`. -/
@[simp]
theorem pointTensorRatEquiv_symm_tmul (q : ℚ) (P : W.Point) :
    (pointTensorRatEquiv W).symm (q ⊗ₜ[ℤ] P) = P ⊗ₜ[ℤ] q := by
  simp [pointTensorRatEquiv]

/-- The transported `ℚ`-scalar action on `W.Point ⊗[ℤ] ℚ` multiplies the rational tensor
factor. -/
@[simp]
theorem pointTensorRat_smul_tmul (r q : ℚ) (P : W.Point) :
    r • (P ⊗ₜ[ℤ] q) = P ⊗ₜ[ℤ] (r * q) := by
  apply (pointTensorRatEquiv W).injective
  rw [map_smul, pointTensorRatEquiv_tmul, pointTensorRatEquiv_tmul, TensorProduct.smul_tmul',
    smul_eq_mul]

end PointTensor

end WeierstrassCurve.Affine
