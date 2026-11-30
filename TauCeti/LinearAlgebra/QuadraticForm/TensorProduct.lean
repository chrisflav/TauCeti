/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct.Isometries
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.End.InvertibleTwo
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Tensor products and quadratic forms

This file shows that tensor products preserve isometric equivalences and equivalence of quadratic
forms, including Mathlib's heterobasic tensor products whose left factor is a form over an
`R`-algebra `A`. It complements Mathlib's tensor product of quadratic-form isometries.
It also characterizes the pullback of a quadratic map to a scalar extension by its values
on pure tensors with first factor one, and constructs `QuadraticMap.liftBaseChange A Q` extending
a `QuadraticMap R M N` taking values in an `A`-module `N` to `QuadraticMap A (A ⊗[R] M) N`
without requiring `2` to be invertible in the base ring `R`.

## Main definitions

* `QuadraticMap.liftBaseChange`: extends a `QuadraticMap R M N` with values in an `A`-module `N`
  to `QuadraticMap A (A ⊗[R] M) N`, assuming `2` is invertible in `A`.
* `QuadraticMap.IsometryEquiv.tmul`: the tensor product of two isometric equivalences.
* `QuadraticMap.Equivalent.tmul`: tensor products preserve equivalence of quadratic forms.
* `QuadraticForm.smul_tmul`: scaling the left form scales the tensor product.
* `QuadraticMap.rankOneTensorIsometry`: tensoring with `a • sq` scales the other form by `a`.
* `QuadraticForm.IsometryEquiv.tmulProd`: tensor product distributes over orthogonal product.
-/

public section

namespace TauCeti

open scoped TensorProduct
open QuadraticMap

/-- Pullback along the base-change equivalence is determined by the values on `1 ⊗ₜ x`. -/
theorem _root_.IsBaseChange.eq_comp_quadraticMap_iff
    {R A M U D : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid U] [Module R U] [Module A U]
    [IsScalarTower R A U] [AddCancelCommMonoid D] [Module A D]
    {f : M →ₗ[R] U} (hf : IsBaseChange A f) (q : QuadraticMap A U D)
    (q' : QuadraticMap A (A ⊗[R] M) D) :
    q' = q.comp hf.equiv.toLinearMap ↔ ∀ x : M, q' (1 ⊗ₜ[R] x) = q (f x) := by
  have apply_tmul (x : M) : (q.comp hf.equiv.toLinearMap) (1 ⊗ₜ[R] x) = q (f x) := by simp
  simp only [← apply_tmul]
  exact ⟨fun h x ↦ DFunLike.congr_fun h _,
    QuadraticMap.ext_of_span_range_eq_top _ (TensorProduct.isBaseChange R M A).span_range_eq_top⟩

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Scaling the left form scales the tensor product of two quadratic forms. -/
@[simp]
theorem _root_.QuadraticForm.smul_tmul
    {A M₁ M₂ : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [Module A M₁]
    [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module R M₂]
    (a : A) (Q₁ : QuadraticForm A M₁) (Q₂ : QuadraticForm R M₂) :
    QuadraticForm.tmul (a • Q₁) Q₂ = a • QuadraticForm.tmul Q₁ Q₂ := by
  rw [← map_smul, TensorProduct.smul_tmul']

/-- Tensoring a form with the quadratic line `a • sq` is isometric to scaling by `a`.
The isometry is the left unit equivalence of the tensor product. -/
def _root_.QuadraticMap.rankOneTensorIsometry
    {V : Type*} [AddCommGroup V] [Module R V] (Q : QuadraticForm R V) (a : R) :
    (QuadraticForm.tmul (a • (QuadraticMap.sq : QuadraticForm R R)) Q).IsometryEquiv (a • Q) where
  toLinearEquiv := TensorProduct.lid R V
  map_app' x := by simp

/-- The rank-one tensor isometry sends a pure tensor to scalar multiplication. -/
@[simp]
theorem _root_.QuadraticMap.rankOneTensorIsometry_tmul
    {V : Type*} [AddCommGroup V] [Module R V] (Q : QuadraticForm R V) (a r : R) (v : V) :
    rankOneTensorIsometry Q a (r ⊗ₜ[R] v) = r • v :=
  TensorProduct.lid_tmul v r

/-- The inverse rank-one tensor isometry sends a vector to its unit pure tensor. -/
@[simp]
theorem _root_.QuadraticMap.rankOneTensorIsometry_symm_apply
    {V : Type*} [AddCommGroup V] [Module R V] (Q : QuadraticForm R V) (a : R) (v : V) :
    (rankOneTensorIsometry Q a).symm v = (1 : R) ⊗ₜ[R] v :=
  TensorProduct.lid_symm_apply v

/-- Tensor product of isometric equivalences of quadratic forms. As for `QuadraticForm.tmul`, the
left factors may be forms over an `R`-algebra `A`. -/
def _root_.QuadraticMap.IsometryEquiv.tmul
    {A M₁ M₂ N₁ N₂ : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {Q₁ : QuadraticForm A M₁} {Q₂ : QuadraticForm A M₂}
    {S₁ : QuadraticForm R N₁} {S₂ : QuadraticForm R N₂}
    (e : Q₁.IsometryEquiv Q₂) (f : S₁.IsometryEquiv S₂) :
    (Q₁.tmul S₁).IsometryEquiv (Q₂.tmul S₂) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.congr e.toLinearEquiv f.toLinearEquiv
  map_app' x := by
    let : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    have h : (Q₂.tmul S₂).comp
        (TensorProduct.AlgebraTensorModule.congr e.toLinearEquiv f.toLinearEquiv).toLinearMap =
          Q₁.tmul S₁ := by
      refine (associated_rightInverse A).injective ?_
      ext m n m' n'
      simp [QuadraticForm.associated_tmul, associated_apply, ← map_add, IsometryEquiv.map_app]
    exact congr($h x)

/-- The tensor product of two isometric equivalences acts componentwise on pure tensors. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.tmul_tmul
    {A M₁ M₂ N₁ N₂ : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {Q₁ : QuadraticForm A M₁} {Q₂ : QuadraticForm A M₂}
    {S₁ : QuadraticForm R N₁} {S₂ : QuadraticForm R N₂}
    (e : Q₁.IsometryEquiv Q₂) (f : S₁.IsometryEquiv S₂) (x : M₁) (y : N₁) :
    e.tmul f (x ⊗ₜ[R] y) = e x ⊗ₜ[R] f y :=
  TensorProduct.AlgebraTensorModule.congr_tmul e.toLinearEquiv f.toLinearEquiv x y

/-- Tensor product preserves equivalence of quadratic forms. -/
theorem _root_.QuadraticMap.Equivalent.tmul
    {A M₁ M₂ N₁ N₂ : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {Q₁ : QuadraticForm A M₁} {Q₂ : QuadraticForm A M₂}
    {S₁ : QuadraticForm R N₁} {S₂ : QuadraticForm R N₂}
    (hQ : Q₁.Equivalent Q₂) (hS : S₁.Equivalent S₂) :
    (Q₁.tmul S₁).Equivalent (Q₂.tmul S₂) :=
  Nonempty.map2 QuadraticMap.IsometryEquiv.tmul hQ hS

/-- Tensor product distributes over the orthogonal product of quadratic forms. -/
def _root_.QuadraticForm.IsometryEquiv.tmulProd
    {A M N P : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (Q : QuadraticForm A M) (S : QuadraticForm R N) (T : QuadraticForm R P) :
    (Q.tmul (S.prod T)).IsometryEquiv ((Q.tmul S).prod (Q.tmul T)) where
  toLinearEquiv := TensorProduct.prodRight R A M N P
  map_app' x := by
    let : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    have h : ((Q.tmul S).prod (Q.tmul T)).comp
        (TensorProduct.prodRight R A M N P).toLinearMap = Q.tmul (S.prod T) := by
      refine (associated_rightInverse A).injective ?_
      ext <;> simp [QuadraticMap.associated_prod, QuadraticForm.associated_tmul]
    exact congr($h x)

/-- The distributivity isometry acts on a pure tensor by projecting its product-valued
factor. -/
@[simp]
theorem _root_.QuadraticForm.IsometryEquiv.tmulProd_tmul
    {A M N P : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (Q : QuadraticForm A M) (S : QuadraticForm R N) (T : QuadraticForm R P)
    (m : M) (np : N × P) :
    QuadraticForm.IsometryEquiv.tmulProd Q S T (m ⊗ₜ[R] np) =
      (m ⊗ₜ[R] np.1, m ⊗ₜ[R] np.2) :=
  TensorProduct.prodRight_tmul R A M N P m np

/-- The inverse distributivity isometry combines a pair of pure tensors with the same first
factor into a pure tensor with product-valued second factor. -/
@[simp]
theorem _root_.QuadraticForm.IsometryEquiv.tmulProd_symm_tmul
    {A M N P : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (Q : QuadraticForm A M) (S : QuadraticForm R N) (T : QuadraticForm R P)
    (m : M) (n : N) (p : P) :
    (QuadraticForm.IsometryEquiv.tmulProd Q S T).symm (m ⊗ₜ[R] n, m ⊗ₜ[R] p) =
      m ⊗ₜ[R] (n, p) :=
  TensorProduct.prodRight_symm_tmul R A M N P m n p

end TauCeti

namespace QuadraticMap

open scoped TensorProduct

section LiftBaseChange

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A] [Invertible (2 : A)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]

variable (A) in
/-- **Scalar extension of a quadratic map with values in an `A`-module**: extends
`Q : QuadraticMap R M N` to `QuadraticMap A (A ⊗[R] M) N`, taking `a ⊗ₜ[R] m` to `(a * a) • Q m`,
assuming `2` is invertible in `A` (without requiring `2` to be invertible in `R`). -/
def liftBaseChange (Q : QuadraticMap R M N) : QuadraticMap A (A ⊗[R] M) N :=
  ⅟(2 : A) • (Q.polarBilin.liftBaseChange A).toQuadraticMap

/-- Evaluating `liftBaseChange` on a pure tensor multiplies by the square of the scalar. -/
@[simp]
theorem liftBaseChange_tmul (Q : QuadraticMap R M N) (a : A) (m : M) :
    Q.liftBaseChange A (a ⊗ₜ[R] m) = (a * a) • Q m := by
  simp only [liftBaseChange, smul_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinMap.liftBaseChange_tmul, polarBilin_apply_apply, polar_self]
  rw [← Nat.cast_smul_eq_nsmul A 2, Nat.cast_ofNat, smul_comm (a * a) (2 : A), ← smul_assoc,
    smul_eq_mul, invOf_mul_self, one_smul]

/-- On unit pure tensors `1 ⊗ₜ m`, `liftBaseChange` recovers the original quadratic map. -/
theorem liftBaseChange_one_tmul (Q : QuadraticMap R M N) (m : M) :
    Q.liftBaseChange A ((1 : A) ⊗ₜ[R] m) = Q m := by
  simp

/-- Uniqueness of `liftBaseChange`: an `A`-quadratic map on `A ⊗[R] M` equals `Q.liftBaseChange A`
if and only if it agrees with `Q` on unit pure tensors `1 ⊗ₜ m`. -/
theorem eq_liftBaseChange_iff (Q : QuadraticMap R M N) (Q' : QuadraticMap A (A ⊗[R] M) N) :
    Q' = Q.liftBaseChange A ↔ ∀ m : M, Q' ((1 : A) ⊗ₜ[R] m) = Q m :=
  ⟨fun h m ↦ by simp [h], fun h ↦ _root_.baseChange_ext fun m ↦ by simp [h]⟩

/-- There is a unique `A`-quadratic map on `A ⊗[R] M` with values in `N` agreeing with `Q` on unit
pure tensors `1 ⊗ₜ m`. -/
theorem exists_unique_liftBaseChange (Q : QuadraticMap R M N) :
    ∃! Q' : QuadraticMap A (A ⊗[R] M) N, ∀ m : M, Q' ((1 : A) ⊗ₜ[R] m) = Q m :=
  ⟨Q.liftBaseChange A, Q.liftBaseChange_one_tmul, fun _ h ↦ (Q.eq_liftBaseChange_iff _).mpr h⟩

/-- The polar bilinear form of `liftBaseChange` is the bilinear `liftBaseChange` of the polar
form. -/
@[simp]
theorem polarBilin_liftBaseChange (Q : QuadraticMap R M N) :
    (Q.liftBaseChange A).polarBilin = Q.polarBilin.liftBaseChange A := by
  refine LinearMap.BilinMap.liftBaseChange_ext fun m₁ m₂ ↦ ?_
  simp [polar, ← TensorProduct.tmul_add]

/-- Scalar extension preserves the zero quadratic map. -/
@[simp]
theorem liftBaseChange_zero :
    (0 : QuadraticMap R M N).liftBaseChange A = 0 :=
  ((eq_liftBaseChange_iff (0 : QuadraticMap R M N) _).2 fun _ ↦ rfl).symm

/-- Scalar extension is additive in the quadratic map. -/
@[simp]
theorem liftBaseChange_add (Q₁ Q₂ : QuadraticMap R M N) :
    (Q₁ + Q₂).liftBaseChange A = Q₁.liftBaseChange A + Q₂.liftBaseChange A :=
  ((eq_liftBaseChange_iff (Q₁ + Q₂) _).2 fun _ ↦ by simp).symm

/-- Scalar extension commutes with negation. -/
@[simp]
theorem liftBaseChange_neg (Q : QuadraticMap R M N) :
    (-Q).liftBaseChange A = -Q.liftBaseChange A :=
  ((eq_liftBaseChange_iff (-Q) _).2 fun _ ↦ by simp).symm

/-- Scalar extension commutes with subtraction. -/
@[simp]
theorem liftBaseChange_sub (Q₁ Q₂ : QuadraticMap R M N) :
    (Q₁ - Q₂).liftBaseChange A = Q₁.liftBaseChange A - Q₂.liftBaseChange A :=
  ((eq_liftBaseChange_iff (Q₁ - Q₂) _).2 fun _ ↦ by simp).symm

/-- Scalar extension commutes with scaling by a commuting monoid action on the codomain. -/
theorem liftBaseChange_smul {S : Type*} [Monoid S] [DistribMulAction S N]
    [SMulCommClass S R N] [SMulCommClass S A N] (c : S) (Q : QuadraticMap R M N) :
    (c • Q).liftBaseChange A = c • Q.liftBaseChange A :=
  ((eq_liftBaseChange_iff (c • Q) _).2 fun _ ↦ by simp).symm

/-- Scalar extension commutes with precomposition by an `R`-linear map. -/
theorem liftBaseChange_comp {M' : Type*} [AddCommGroup M'] [Module R M']
    (Q : QuadraticMap R M N) (f : M' →ₗ[R] M) :
    (Q.comp f).liftBaseChange A = (Q.liftBaseChange A).comp (f.baseChange A) :=
  ((eq_liftBaseChange_iff (Q.comp f) _).2 fun _ ↦ by simp).symm

/-- Scalar extension of the associated bilinear map of `Q` is the associated bilinear map of
`Q.liftBaseChange A`. -/
theorem liftBaseChange_associatedHom {S : Type*} [CommSemiring S] [Algebra S R]
    [Module S N] [IsScalarTower S R N] [Invertible (2 : Module.End R N)]
    (Q : QuadraticMap R M N) :
    (QuadraticMap.associatedHom S Q).liftBaseChange A =
      QuadraticMap.associated (Q.liftBaseChange A) := by
  refine LinearMap.BilinMap.liftBaseChange_ext fun m₁ m₂ ↦ ?_
  simp [QuadraticMap.associated_apply, Module.End.smul_def,
    TauCeti.invOf_two_moduleEnd_apply A, ← TensorProduct.tmul_add]

end LiftBaseChange

end QuadraticMap

