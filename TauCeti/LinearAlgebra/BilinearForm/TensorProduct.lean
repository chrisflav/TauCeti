/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Tensor products of bilinear maps and scalar extension

Tensoring a symmetric bilinear form over a commutative `R`-algebra `A` with an alternating
form over `R` gives an alternating form over `A` (`LinearMap.BilinForm.IsSymm.tmul_isAlt`).

When an `R`-bilinear map `B : LinearMap.BilinMap R M N` takes values in a module `N` that already
carries a compatible `A`-module structure, `LinearMap.BilinMap.liftBaseChange A B` extends `B`
to an `A`-bilinear map on `A ⊗[R] M` with values in `N`, characterized by agreement on pure
tensors `1 ⊗ₜ[R] m`. Unlike `LinearMap.BilinMap.baseChange`, the values stay in `N` instead of
moving to `A ⊗[R] N`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N]

/-- The tensor product of a symmetric form and an alternating form is alternating. -/
theorem IsSymm.tmul_isAlt {B : BilinForm A M} {C : BilinForm R N}
    (hB : B.IsSymm) (hC : C.IsAlt) : (B.tmul C).IsAlt := by
  have hskew : B.tmul C + (B.tmul C).flip = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro x₁ x₂
    apply TensorProduct.AlgebraTensorModule.ext
    intro y₁ y₂
    have halt := congr($(hC.add_flip_eq_zero) x₂ y₂)
    simp only [LinearMap.add_apply, BilinForm.flip_apply, LinearMap.zero_apply] at halt
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply,
      BilinForm.tensorDistrib_tmul]
    rw [hB.eq y₁ x₁, ← add_smul, halt, zero_smul]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [hC n]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, zero_add, add_zero]
    simpa using congr($hskew y x)

end LinearMap.BilinForm

namespace LinearMap.BilinMap

open LinearMap (BilinMap)
open scoped TensorProduct

section LiftBaseChange

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module A N]
  [IsScalarTower R A N]

variable (A) in
/-- **Scalar extension of a bilinear map with values in an `A`-module**: extends
`B : M →ₗ[R] M →ₗ[R] N` to an `A`-bilinear map on `A ⊗[R] M` with values in `N`, acting on pure
tensors by `(a₁ ⊗ₜ m₁, a₂ ⊗ₜ m₂) ↦ (a₁ * a₂) • B m₁ m₂`. -/
def liftBaseChange (B : BilinMap R M N) : BilinMap A (A ⊗[R] M) N :=
  (B.baseChange A).compr₂ ((LinearMap.id : N →ₗ[R] N).liftBaseChange A)

/-- Evaluating `liftBaseChange` on pure tensors multiplies the scalar coefficients. -/
@[simp]
theorem liftBaseChange_tmul (B : BilinMap R M N) (a₁ a₂ : A) (m₁ m₂ : M) :
    B.liftBaseChange A (a₁ ⊗ₜ[R] m₁) (a₂ ⊗ₜ[R] m₂) = (a₁ * a₂) • B m₁ m₂ := by
  simp [liftBaseChange]

/-- On unit pure tensors `1 ⊗ₜ m`, `liftBaseChange` recovers the original bilinear map. -/
theorem liftBaseChange_one_tmul (B : BilinMap R M N) (m₁ m₂ : M) :
    B.liftBaseChange A ((1 : A) ⊗ₜ[R] m₁) ((1 : A) ⊗ₜ[R] m₂) = B m₁ m₂ := by
  simp

/-- Two `A`-bilinear maps on `A ⊗[R] M` with values in `N` agree as soon as they agree on all
pairs `(1 ⊗ₜ m₁, 1 ⊗ₜ m₂)`. -/
theorem liftBaseChange_ext ⦃B₁ B₂ : BilinMap A (A ⊗[R] M) N⦄
    (h : ∀ m₁ m₂ : M,
      B₁ ((1 : A) ⊗ₜ[R] m₁) ((1 : A) ⊗ₜ[R] m₂) =
        B₂ ((1 : A) ⊗ₜ[R] m₁) ((1 : A) ⊗ₜ[R] m₂)) :
    B₁ = B₂ := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a₁ m₁
  apply TensorProduct.AlgebraTensorModule.ext
  intro a₂ m₂
  rw [← mul_one a₁, ← mul_one a₂, ← smul_eq_mul, ← smul_eq_mul,
    ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    LinearMap.map_smul, LinearMap.map_smul₂, LinearMap.map_smul, LinearMap.map_smul₂, h]

/-- Uniqueness of `liftBaseChange`: an `A`-bilinear map on `A ⊗[R] M` equals `B.liftBaseChange A`
if and only if it agrees with `B` on unit pure tensors. -/
theorem eq_liftBaseChange_iff (B : BilinMap R M N) (B' : BilinMap A (A ⊗[R] M) N) :
    B' = B.liftBaseChange A ↔
      ∀ m₁ m₂ : M, B' ((1 : A) ⊗ₜ[R] m₁) ((1 : A) ⊗ₜ[R] m₂) = B m₁ m₂ :=
  ⟨fun h m₁ m₂ ↦ by simp [h], fun h ↦ liftBaseChange_ext fun m₁ m₂ ↦ by simp [h]⟩

/-- Scalar extension preserves the zero bilinear map. -/
@[simp]
theorem liftBaseChange_zero :
    (0 : BilinMap R M N).liftBaseChange A = 0 :=
  liftBaseChange_ext fun _ _ ↦ by simp

/-- Scalar extension is additive in the bilinear map. -/
@[simp]
theorem liftBaseChange_add (B₁ B₂ : BilinMap R M N) :
    (B₁ + B₂).liftBaseChange A = B₁.liftBaseChange A + B₂.liftBaseChange A :=
  liftBaseChange_ext fun _ _ ↦ by simp

/-- Scalar extension commutes with flipping arguments. -/
@[simp]
theorem liftBaseChange_flip (B : BilinMap R M N) :
    BilinMap.liftBaseChange A B.flip = (B.liftBaseChange A).flip :=
  liftBaseChange_ext fun _ _ ↦ by simp

/-- Scalar extension commutes with precomposing both arguments by an `R`-linear map. -/
theorem liftBaseChange_compl₁₂ {M' : Type*} [AddCommMonoid M'] [Module R M']
    (B : BilinMap R M N) (f₁ f₂ : M' →ₗ[R] M) :
    BilinMap.liftBaseChange A (B.compl₁₂ f₁ f₂) =
      (B.liftBaseChange A).compl₁₂ (f₁.baseChange A) (f₂.baseChange A) :=
  liftBaseChange_ext fun _ _ ↦ by simp

/-- Scalar extension commutes with scaling by a commuting monoid action on the codomain. -/
theorem liftBaseChange_smul {S : Type*} [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] [SMulCommClass A S N]
    (c : S) (B : BilinMap R M N) :
    (c • B).liftBaseChange A = c • B.liftBaseChange A :=
  liftBaseChange_ext fun _ _ ↦ by simp

end LiftBaseChange

section Ring

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]

/-- Scalar extension commutes with negation. -/
@[simp]
theorem liftBaseChange_neg (B : BilinMap R M N) :
    (-B).liftBaseChange A = -B.liftBaseChange A :=
  liftBaseChange_ext fun _ _ ↦ by simp

/-- Scalar extension commutes with subtraction. -/
@[simp]
theorem liftBaseChange_sub (B₁ B₂ : BilinMap R M N) :
    (B₁ - B₂).liftBaseChange A = B₁.liftBaseChange A - B₂.liftBaseChange A :=
  liftBaseChange_ext fun _ _ ↦ by simp

end Ring

end LinearMap.BilinMap
