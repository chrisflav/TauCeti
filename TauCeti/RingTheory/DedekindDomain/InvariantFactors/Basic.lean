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
public import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Existence
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.RingTheory.DedekindDomain.InvariantFactors.Local
import TauCeti.RingTheory.DedekindDomain.PseudoBasis
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.Divisibility
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv

/-!
# Invariant factors of lattices over Dedekind domains

Let `R` be a Dedekind domain with fraction field `K`, and let `V` be a finite-dimensional
`K`-vector space. Given two full `R`-lattices `M` and `N` in `V`,
`Submodule.exists_common_pseudoBasis` produces a common pseudo-basis `(b, 𝔞, 𝔟)` with
`M = ⊕ 𝔞ᵢ bᵢ`, `N = ⊕ 𝔟ᵢ bᵢ`, and `Antitone (fun i ↦ 𝔟 i * (𝔞 i)⁻¹)`.

The ratios `𝔡ᵢ = 𝔟ᵢ 𝔞ᵢ⁻¹` are uniquely determined by `(M, N)`
(`Submodule.latticeInvariantFactors_eq_of_common_pseudoBasis`) and are called the
*invariant factors* of `N` relative to `M` (`Submodule.latticeInvariantFactors`). When `N ≤ M`,
the invariant factors are integral ideals `Dᵢ` with `D₀ ∣ D₁ ∣ ⋯ ∣ Dₙ₋₁` and `M ⧸ N ≃ ∏ᵢ R ⧸ Dᵢ`
(`Submodule.nonempty_quotient_linearEquiv_pi_quotient_invariantFactors`).

## Main definitions

* `Submodule.latticeInvariantFactors`: the uniquely determined invariant factors
  `𝔡 : Fin (finrank K V) → FractionalIdeal R⁰ K` of a full lattice `N` relative to a full
  lattice `M`, ordered so that `𝔡 0 ∣ 𝔡 1 ∣ ⋯` (equivalently `Antitone 𝔡`).

## Main results

* `Submodule.exists_common_pseudoBasis_latticeInvariantFactors`: existence of a common pseudo-basis
  realizing `Submodule.latticeInvariantFactors`.
* `Submodule.latticeInvariantFactors_eq_of_common_pseudoBasis`: **uniqueness of invariant factors**.
* `Submodule.latticeInvariantFactors_antitone` and
  `Submodule.exists_coeIdeal_mul_eq_latticeInvariantFactors`: the divisibility chain `𝔡ᵢ ∣ 𝔡ⱼ` for
  `i ≤ j`.
* `Submodule.latticeInvariantFactors_self`, `Submodule.latticeInvariantFactors_eq_one_iff`,
  `Submodule.latticeInvariantFactors_le_one_iff`, `Submodule.latticeInvariantFactors_swap`,
  `Submodule.latticeInvariantFactors_smul_right`, `Submodule.latticeInvariantFactors_smul_left`,
  `Submodule.latticeInvariantFactors_map`: basic properties of the invariant factors.
* `Submodule.nonempty_quotient_linearEquiv_pi_quotient_invariantFactors`: for nested full lattices
  `N ≤ M`, `M ⧸ N` is isomorphic to `∏ i, R ⧸ D i` where `D i` are the invariant factors as
  integral ideals.
-/

public section

open Module Submodule IsDedekindDomain
open scoped nonZeroDivisors Pointwise

namespace Submodule

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

variable (K) in
/-- **Invariant factors** of a full lattice `N` relative to a full lattice `M`: the uniquely
determined nonincreasing tuple `𝔡 : Fin (finrank K V) → FractionalIdeal R⁰ K` of nonzero
fractional ideals (corresponding to the divisibility chain `𝔡 0 ∣ 𝔡 1 ∣ ⋯`) realized as
`𝔟 i * (𝔞 i)⁻¹` in any common pseudo-basis `(b, 𝔞, 𝔟)` of `M` and `N`. -/
noncomputable def latticeInvariantFactors (M N : Submodule R V)
    [M.IsFullLattice K] [N.IsFullLattice K] : Fin (finrank K V) → FractionalIdeal R⁰ K :=
  fun i ↦
    let h := exists_common_pseudoBasis (R := R) (K := K) M N
    h.choose_spec.choose_spec.choose i * (h.choose_spec.choose i)⁻¹

/-- There exists a common pseudo-basis `(b, 𝔞, 𝔟)` of `M` and `N` realizing
`Submodule.latticeInvariantFactors`. -/
theorem exists_common_pseudoBasis_latticeInvariantFactors
    (M N : Submodule R V) [M.IsFullLattice K] [N.IsFullLattice K] :
    ∃ (b : Basis (Fin (finrank K V)) K V) (𝔞 𝔟 : Fin (finrank K V) → FractionalIdeal R⁰ K),
      (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, 𝔟 i ≠ 0) ∧
      (fun i ↦ 𝔟 i * (𝔞 i)⁻¹) = M.latticeInvariantFactors K N ∧
      (∀ x, x ∈ M ↔ ∀ i, b.repr x i ∈ (𝔞 i : Submodule R K)) ∧
      (∀ x, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔟 i : Submodule R K)) := by
  let h := exists_common_pseudoBasis (R := R) (K := K) M N
  obtain ⟨h𝔞, h𝔟, _, hM, hN⟩ := h.choose_spec.choose_spec.choose_spec
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h𝔞, h𝔟, rfl, hM, hN⟩

/-- **Uniqueness of invariant factors.** Any common pseudo-basis `(b, 𝔞, 𝔟)` of `M` and `N` whose
ratios `𝔟 i * (𝔞 i)⁻¹` are antitone has ratios equal to `M.latticeInvariantFactors K N`. -/
theorem latticeInvariantFactors_eq_of_common_pseudoBasis
    {M N : Submodule R V} [M.IsFullLattice K] [N.IsFullLattice K]
    (b : Basis (Fin (finrank K V)) K V) (𝔞 𝔟 : Fin (finrank K V) → FractionalIdeal R⁰ K)
    (h𝔞 : ∀ i, 𝔞 i ≠ 0) (h𝔟 : ∀ i, 𝔟 i ≠ 0)
    (hanti : Antitone (fun i ↦ 𝔟 i * (𝔞 i)⁻¹))
    (hM : ∀ x : V, x ∈ M ↔ ∀ i, b.repr x i ∈ (𝔞 i : Submodule R K))
    (hN : ∀ x : V, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔟 i : Submodule R K)) :
    (fun i ↦ 𝔟 i * (𝔞 i)⁻¹) = M.latticeInvariantFactors K N := by
  let h := exists_common_pseudoBasis (R := R) (K := K) M N
  obtain ⟨h𝔞₀, h𝔟₀, hanti₀, hM₀, hN₀⟩ := h.choose_spec.choose_spec.choose_spec
  exact invariantFactors_eq_of_common_pseudoBasis b 𝔞 𝔟 h𝔞 h𝔟 hanti hM hN
    h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
    h𝔞₀ h𝔟₀ hanti₀ hM₀ hN₀

/-- Every invariant factor of two full lattices is nonzero. -/
theorem latticeInvariantFactors_ne_zero (M N : Submodule R V)
    [M.IsFullLattice K] [N.IsFullLattice K] (i : Fin (finrank K V)) :
    M.latticeInvariantFactors K N i ≠ 0 := by
  obtain ⟨_, 𝔞, 𝔟, h𝔞, h𝔟, heq, _, _⟩ :=
    exists_common_pseudoBasis_latticeInvariantFactors (K := K) M N
  rw [← heq]
  exact mul_ne_zero (h𝔟 i) (inv_ne_zero (h𝔞 i))

/-- The invariant factors of `N` relative to `M` are antitone (`𝔡 j ≤ 𝔡 i` for `i ≤ j`, i.e.,
`𝔡 i ∣ 𝔡 j`). -/
theorem latticeInvariantFactors_antitone (M N : Submodule R V)
    [M.IsFullLattice K] [N.IsFullLattice K] :
    Antitone (M.latticeInvariantFactors K N) :=
  (exists_common_pseudoBasis (R := R) (K := K) M N).choose_spec.choose_spec.choose_spec.2.2.1

/-- For `i ≤ j`, the `i`-th invariant factor divides the `j`-th invariant factor via an integral
ideal cofactor. -/
theorem exists_coeIdeal_mul_eq_latticeInvariantFactors (M N : Submodule R V)
    [M.IsFullLattice K] [N.IsFullLattice K] {i j : Fin (finrank K V)} (hij : i ≤ j) :
    ∃ C : Ideal R, M.latticeInvariantFactors K N j =
      M.latticeInvariantFactors K N i * (C : FractionalIdeal R⁰ K) :=
  (FractionalIdeal.le_iff_exists_coeIdeal_mul
    (Ne.isUnit (latticeInvariantFactors_ne_zero M N i))).mp
    (latticeInvariantFactors_antitone M N hij)

/-- The invariant factors of a full lattice relative to itself are all `1`. -/
@[simp]
theorem latticeInvariantFactors_self (M : Submodule R V) [M.IsFullLattice K] :
    M.latticeInvariantFactors K M = fun _ ↦ 1 := by
  have := Module.Finite.of_isFullLattice (A := K) M
  obtain ⟨b, J, hJ, hM⟩ := Submodule.exists_pseudoBasis (R := R) (K := K) (ι := Fin (finrank K V)) M
    (IsLattice.fg K M) (IsFullLattice.span_eq_top (A := K) (M := M)) (by simp)
  have hM' (x : V) : x ∈ M ↔ ∀ i, b.repr x i ∈ ((J i : FractionalIdeal R⁰ K) : Submodule R K) := by
    simpa only [FractionalIdeal.coeToSubmodule_coeIdeal] using hM x
  have h := latticeInvariantFactors_eq_of_common_pseudoBasis (K := K) (M := M) (N := M)
    b (fun i ↦ (J i : FractionalIdeal R⁰ K)) (fun i ↦ (J i : FractionalIdeal R⁰ K))
    (fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i))
    (fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i))
    (fun i j _ ↦ by
      dsimp only
      rw [mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr (hJ j)),
        mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i))])
    hM' hM'
  rw [← h]
  ext i : 1
  exact mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i))

/-- Two full lattices coincide if and only if all their invariant factors equal `1`. -/
theorem latticeInvariantFactors_eq_one_iff (M N : Submodule R V)
    [M.IsFullLattice K] [N.IsFullLattice K] :
    M.latticeInvariantFactors K N = (fun _ ↦ 1) ↔ M = N := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨b, 𝔞, 𝔟, h𝔞, _, heq, hM, hN⟩ :=
      exists_common_pseudoBasis_latticeInvariantFactors (K := K) M N
    have h𝔟𝔞 (i : Fin (finrank K V)) : 𝔟 i = 𝔞 i := by
      have hi := congrFun (heq.trans h) i
      simpa [mul_assoc, inv_mul_cancel₀ (h𝔞 i)] using congrArg (· * 𝔞 i) hi
    ext x
    simp [hM, hN, h𝔟𝔞]
  · rintro rfl
    exact latticeInvariantFactors_self M

/-- A full lattice `N` is contained in `M` if and only if every invariant factor of `N` relative to
`M` is integral (i.e., `≤ 1`). -/
theorem latticeInvariantFactors_le_one_iff (M N : Submodule R V)
    [M.IsFullLattice K] [N.IsFullLattice K] :
    (∀ i, M.latticeInvariantFactors K N i ≤ 1) ↔ N ≤ M := by
  obtain ⟨b, 𝔞, 𝔟, h𝔞, _, heq, hM, hN⟩ :=
    exists_common_pseudoBasis_latticeInvariantFactors (K := K) M N
  rw [← heq]
  constructor
  · intro h x hx
    rw [hM]
    rw [hN] at hx
    intro i
    have h𝔟le : 𝔟 i ≤ 𝔞 i := by
      calc
        𝔟 i = (𝔟 i * (𝔞 i)⁻¹) * 𝔞 i := by rw [mul_assoc, inv_mul_cancel₀ (h𝔞 i), mul_one]
        _ ≤ 1 * 𝔞 i := by gcongr; exact h i
        _ = 𝔞 i := one_mul _
    exact h𝔟le (hx i)
  · intro hNM i
    have h𝔟le : 𝔟 i ≤ 𝔞 i := fun c hc ↦ by
      have hcb : c • b i ∈ N := (hN _).mpr fun j ↦ by
        classical
        rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
        split_ifs with h
        · exact h ▸ hc
        · exact zero_mem _
      have hmem := (hM _).mp (hNM hcb) i
      simpa using hmem
    calc
      𝔟 i * (𝔞 i)⁻¹ ≤ 𝔞 i * (𝔞 i)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (h𝔞 i)

/-- Swapping `M` and `N` reverses and inverts the invariant factors. -/
theorem latticeInvariantFactors_swap (M N : Submodule R V)
    [M.IsFullLattice K] [N.IsFullLattice K] :
    N.latticeInvariantFactors K M = fun i ↦ (M.latticeInvariantFactors K N (Fin.rev i))⁻¹ := by
  obtain ⟨b, 𝔞, 𝔟, h𝔞, h𝔟, heq, hM, hN⟩ :=
    exists_common_pseudoBasis_latticeInvariantFactors (K := K) M N
  have hM' (x : V) :
      x ∈ M ↔ ∀ i, (b.reindex Fin.revPerm).repr x i ∈ (𝔞 (Fin.rev i) : Submodule R K) := by
    rw [hM]
    simp only [Module.Basis.repr_reindex_apply]
    exact Fin.revPerm.surjective.forall
  have hN' (x : V) :
      x ∈ N ↔ ∀ i, (b.reindex Fin.revPerm).repr x i ∈ (𝔟 (Fin.rev i) : Submodule R K) := by
    rw [hN]
    simp only [Module.Basis.repr_reindex_apply]
    exact Fin.revPerm.surjective.forall
  have hanti : Antitone (fun i ↦ 𝔞 (Fin.rev i) * (𝔟 (Fin.rev i))⁻¹) := by
    intro i j hij
    have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
    have hle := latticeInvariantFactors_antitone M N hrev
    rw [← heq] at hle
    have hne_j : 𝔟 (Fin.rev j) * (𝔞 (Fin.rev j))⁻¹ ≠ 0 :=
      mul_ne_zero (h𝔟 _) (inv_ne_zero (h𝔞 _))
    have hne_i : 𝔟 (Fin.rev i) * (𝔞 (Fin.rev i))⁻¹ ≠ 0 :=
      mul_ne_zero (h𝔟 _) (inv_ne_zero (h𝔞 _))
    have hinv : (𝔟 (Fin.rev j) * (𝔞 (Fin.rev j))⁻¹)⁻¹ ≤
        (𝔟 (Fin.rev i) * (𝔞 (Fin.rev i))⁻¹)⁻¹ := by
      calc
        (𝔟 (Fin.rev j) * (𝔞 (Fin.rev j))⁻¹)⁻¹
            = (𝔟 (Fin.rev j) * (𝔞 (Fin.rev j))⁻¹)⁻¹ *
                ((𝔟 (Fin.rev i) * (𝔞 (Fin.rev i))⁻¹) *
                  (𝔟 (Fin.rev i) * (𝔞 (Fin.rev i))⁻¹)⁻¹) := by
          rw [mul_inv_cancel₀ hne_i, mul_one]
        _ ≤ (𝔟 (Fin.rev j) * (𝔞 (Fin.rev j))⁻¹)⁻¹ *
                ((𝔟 (Fin.rev j) * (𝔞 (Fin.rev j))⁻¹) *
                  (𝔟 (Fin.rev i) * (𝔞 (Fin.rev i))⁻¹)⁻¹) := by gcongr
        _ = (𝔟 (Fin.rev i) * (𝔞 (Fin.rev i))⁻¹)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hne_j, one_mul]
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv] at hinv
    exact hinv
  have hswap := latticeInvariantFactors_eq_of_common_pseudoBasis (K := K) (M := N) (N := M)
    (b.reindex Fin.revPerm) (𝔟 ∘ Fin.rev) (𝔞 ∘ Fin.rev)
    (fun i ↦ h𝔟 _) (fun i ↦ h𝔞 _) hanti hN' hM'
  rw [← hswap]
  ext i : 1
  have h_eq := congrFun heq (Fin.rev i)
  rw [← h_eq, mul_inv_rev, inv_inv]
  rfl

/-- Scaling the second lattice by `c : Kˣ` multiplies every invariant factor by `(c)`. -/
theorem latticeInvariantFactors_smul_right (M N : Submodule R V)
    [M.IsFullLattice K] [N.IsFullLattice K] (c : Kˣ) :
    M.latticeInvariantFactors K (c • N) =
      fun i ↦ FractionalIdeal.spanSingleton R⁰ (c : K) * M.latticeInvariantFactors K N i := by
  obtain ⟨b, 𝔞, 𝔟, h𝔞, h𝔟, heq, hM, hN⟩ :=
    exists_common_pseudoBasis_latticeInvariantFactors (K := K) M N
  let 𝔟' : Fin (finrank K V) → FractionalIdeal R⁰ K :=
    fun i ↦ FractionalIdeal.spanSingleton R⁰ (c : K) * 𝔟 i
  have h𝔟' (i : Fin (finrank K V)) : 𝔟' i ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr c.ne_zero) (h𝔟 i)
  have hanti : Antitone (fun i ↦ 𝔟' i * (𝔞 i)⁻¹) := fun i j hij ↦ by
    simp only [𝔟', mul_assoc]
    have hle := latticeInvariantFactors_antitone M N hij
    rw [← heq] at hle
    exact mul_le_mul_right hle _
  have hN' (x : V) : x ∈ (c • N : Submodule R V) ↔ ∀ i, b.repr x i ∈ (𝔟' i : Submodule R K) := by
    have hx_iff : x ∈ (c • N : Submodule R V) ↔ (c⁻¹ : K) • x ∈ N := by
      rw [Units.smul_def c N, Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨(c⁻¹ : K) • x, hx, ?_⟩⟩
      · have hyx' : y = (c⁻¹ : K) • x := by
          have := congrArg ((c⁻¹ : K) • ·) hyx
          simpa only [inv_smul_smul₀ c.ne_zero] using this
        exact hyx' ▸ hy
      · simp [smul_inv_smul₀ c.ne_zero]
    rw [hx_iff, hN]
    refine forall_congr' fun i ↦ ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h
      have h' : (c : K) * ((c⁻¹ : K) * b.repr x i) ∈ (𝔟' i : Submodule R K) :=
        FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ (c : K)) h
      simpa only [← mul_assoc, mul_inv_cancel₀ c.ne_zero, one_mul] using h'
    · intro h
      have h' : (c⁻¹ : K) * b.repr x i ∈
          ((FractionalIdeal.spanSingleton R⁰ (c⁻¹ : K) * 𝔟' i :
            FractionalIdeal R⁰ K) : Submodule R K) :=
        FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ (c⁻¹ : K)) h
      simpa only [𝔟', ← mul_assoc, ← map_mul, inv_mul_cancel₀ c.ne_zero, map_one,
        one_mul] using h'
  have h := latticeInvariantFactors_eq_of_common_pseudoBasis (K := K) (M := M) (N := c • N)
    b 𝔞 𝔟' h𝔞 h𝔟' hanti hM hN'
  rw [← h, ← heq]
  ext i : 1
  simp [𝔟', mul_assoc]

/-- Scaling the first lattice by `c : Kˣ` multiplies every invariant factor by `(c⁻¹)`. -/
theorem latticeInvariantFactors_smul_left (M N : Submodule R V)
    [M.IsFullLattice K] [N.IsFullLattice K] (c : Kˣ) :
    (c • M).latticeInvariantFactors K N =
      fun i ↦ FractionalIdeal.spanSingleton R⁰ (c⁻¹ : K) * M.latticeInvariantFactors K N i := by
  rw [latticeInvariantFactors_swap N (c • M), latticeInvariantFactors_smul_right N M c,
    latticeInvariantFactors_swap M N]
  ext i : 1
  dsimp only
  rw [Fin.rev_rev, mul_inv_rev, inv_inv, ← FractionalIdeal.spanSingleton_inv, mul_comm]

/-- Transporting both lattices by the same `K`-linear equivalence preserves their invariant
factors. -/
@[simp]
theorem latticeInvariantFactors_map {W : Type*} [AddCommGroup W] [Module R W] [Module K W]
    [IsScalarTower R K W] (M N : Submodule R V) [M.IsFullLattice K] [N.IsFullLattice K]
    (f : V ≃ₗ[K] W) :
    letI := isFullLattice_map M f.toLinearMap f.surjective
    letI := isFullLattice_map N f.toLinearMap f.surjective
    (M.map (f.toLinearMap.restrictScalars R)).latticeInvariantFactors K
        (N.map (f.toLinearMap.restrictScalars R)) =
      M.latticeInvariantFactors K N ∘ finCongr f.finrank_eq.symm := by
  have := isFullLattice_map M f.toLinearMap f.surjective
  have := isFullLattice_map N f.toLinearMap f.surjective
  obtain ⟨b, 𝔞, 𝔟, h𝔞, h𝔟, heq, hM, hN⟩ :=
    exists_common_pseudoBasis_latticeInvariantFactors (K := K) M N
  let e := finCongr f.finrank_eq.symm
  let bf : Basis (Fin (finrank K W)) K W := (b.map f).reindex e.symm
  have hbf_repr (y : W) (i : Fin (finrank K W)) : bf.repr y i = b.repr (f.symm y) (e i) := by
    simp [bf, e]
  have hM' (y : W) : y ∈ M.map (f.toLinearMap.restrictScalars R) ↔
      ∀ i, bf.repr y i ∈ (𝔞 (e i) : Submodule R K) := by
    have hy : y ∈ M.map (f.toLinearMap.restrictScalars R) ↔ f.symm y ∈ M :=
      ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
       fun hy ↦ ⟨f.symm y, hy, by simp⟩⟩
    rw [hy, hM]
    simp_rw [hbf_repr]
    exact e.surjective.forall
  have hN' (y : W) : y ∈ N.map (f.toLinearMap.restrictScalars R) ↔
      ∀ i, bf.repr y i ∈ (𝔟 (e i) : Submodule R K) := by
    have hy : y ∈ N.map (f.toLinearMap.restrictScalars R) ↔ f.symm y ∈ N :=
      ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
       fun hy ↦ ⟨f.symm y, hy, by simp⟩⟩
    rw [hy, hN]
    simp_rw [hbf_repr]
    exact e.surjective.forall
  have hanti : Antitone (fun i ↦ 𝔟 (e i) * (𝔞 (e i))⁻¹) := by
    intro i j hij
    have he_ij : e i ≤ e j := by
      rw [Fin.le_def]
      exact Fin.le_def.mp hij
    have hle := latticeInvariantFactors_antitone M N he_ij
    simpa [← heq] using hle
  have hmap := latticeInvariantFactors_eq_of_common_pseudoBasis (K := K)
    (M := M.map (f.toLinearMap.restrictScalars R))
    (N := N.map (f.toLinearMap.restrictScalars R))
    bf (𝔞 ∘ e) (𝔟 ∘ e) (fun i ↦ h𝔞 (e i)) (fun i ↦ h𝔟 (e i)) hanti hM' hN'
  rw [← hmap, ← heq]
  rfl

/-- For nonzero fractional ideals `𝔞` and `𝔟 = D * 𝔞` with `D ≠ ⊥`, the quotient `𝔞 ⧸ (𝔟 ∩ 𝔞)` is
`R`-linearly isomorphic to `R ⧸ D`. -/
private theorem nonempty_quotient_linearEquiv_of_coeIdeal_mul
    (𝔞 𝔟 : FractionalIdeal R⁰ K) (D : Ideal R) (h𝔞 : 𝔞 ≠ 0) (hD : D ≠ ⊥)
    (h𝔟 : 𝔟 = (D : FractionalIdeal R⁰ K) * 𝔞) :
    Nonempty (((𝔞 : Submodule R K) ⧸
      ((𝔟 : Submodule R K).comap (𝔞 : Submodule R K).subtype)) ≃ₗ[R] R ⧸ D) := by
  obtain ⟨a, ha, I', hI', hcop⟩ :=
    FractionalIdeal.exists_coeIdeal_eq_spanSingleton_mul_and_sup_eq_top
      (Ne.isUnit h𝔞).unit (Ideal.finite_setOfPred_isMaximal_and_le_of_ne_bot hD)
  rw [IsUnit.unit_spec] at hI'
  let eA : (𝔞 : Submodule R K) ≃ₗ[R] (I' : Submodule R R) :=
    (FractionalIdeal.spanSingletonMulEquiv (IsRegular.of_ne_zero ha).left 𝔞).trans <|
      (LinearEquiv.ofEq _ _ (congrArg _ hI'.symm)).trans <|
        FractionalIdeal.coeIdealEquiv I'
  have hcop' : IsCoprime I' D := Ideal.isCoprime_iff_sup_eq.mpr hcop
  have hmul_inf : D * I' = I' ⊓ D := by
    rw [mul_comm, Ideal.mul_eq_inf_of_isCoprime hcop']
  have hsub : ((𝔟 : Submodule R K).comap (𝔞 : Submodule R K).subtype).map eA.toLinearMap =
      Submodule.comap (I' : Submodule R R).subtype (I' : Submodule R R) ⊓
        Submodule.comap (I' : Submodule R R).subtype (D : Submodule R R) := by
    rw [← Submodule.comap_inf]
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      LinearEquiv.coe_coe, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨x, hx⟩, hx𝔟, hxy⟩
      have hax : algebraMap R K y = a * x := by
        have h := congrArg (fun z : I' ↦ algebraMap R K (z : R)) hxy
        simp only [eA, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
          FractionalIdeal.algebraMap_coeIdealEquiv_apply,
          FractionalIdeal.coe_spanSingletonMulEquiv_apply] at h
        exact h.symm
      have hay_mem : algebraMap R K y ∈
          ((FractionalIdeal.spanSingleton R⁰ a * 𝔟 : FractionalIdeal R⁰ K) : Submodule R K) :=
        hax ▸ FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ a) hx𝔟
      have h𝔟_scaled : FractionalIdeal.spanSingleton R⁰ a * 𝔟 =
          ((I' ⊓ D : Ideal R) : FractionalIdeal R⁰ K) := by
        rw [h𝔟, mul_left_comm, ← hI', ← FractionalIdeal.coeIdeal_mul, hmul_inf]
      rw [h𝔟_scaled, FractionalIdeal.coeToSubmodule_coeIdeal,
        IsLocalization.mem_coeSubmodule] at hay_mem
      obtain ⟨y', hy', hy'y⟩ := hay_mem
      rw [← IsFractionRing.injective R K hy'y]
      exact hy'
    · intro ⟨hyI', hyD⟩
      let x : K := a⁻¹ * algebraMap R K y
      have hay_mem : algebraMap R K y ∈ ((I' ⊓ D : Ideal R) : FractionalIdeal R⁰ K) :=
        (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, ⟨hyI', hyD⟩, rfl⟩
      have h𝔟_scaled : FractionalIdeal.spanSingleton R⁰ a * 𝔟 =
          ((I' ⊓ D : Ideal R) : FractionalIdeal R⁰ K) := by
        rw [h𝔟, mul_left_comm, ← hI', ← FractionalIdeal.coeIdeal_mul, hmul_inf]
      have hx𝔟 : x ∈ (𝔟 : Submodule R K) := by
        rw [← h𝔟_scaled] at hay_mem
        have hx_mem : x ∈ ((FractionalIdeal.spanSingleton R⁰ a⁻¹ *
            (FractionalIdeal.spanSingleton R⁰ a * 𝔟) :
              FractionalIdeal R⁰ K) : Submodule R K) :=
          FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ a⁻¹) hay_mem
        simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] using hx_mem
      have hx𝔞 : x ∈ (𝔞 : Submodule R K) := by
        have hyI'_frac : algebraMap R K y ∈ (I' : FractionalIdeal R⁰ K) :=
          (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, hyI', rfl⟩
        rw [hI'] at hyI'_frac
        have hx_mem : x ∈ ((FractionalIdeal.spanSingleton R⁰ a⁻¹ *
            (FractionalIdeal.spanSingleton R⁰ a * 𝔞) :
              FractionalIdeal R⁰ K) : Submodule R K) :=
          FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ a⁻¹) hyI'_frac
        simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] using hx_mem
      refine ⟨⟨x, hx𝔞⟩, hx𝔟, Subtype.ext ?_⟩
      apply IsFractionRing.injective R K
      change algebraMap R K (eA ⟨x, hx𝔞⟩ : R) = algebraMap R K y
      simp only [eA, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
        FractionalIdeal.algebraMap_coeIdealEquiv_apply,
        FractionalIdeal.coe_spanSingletonMulEquiv_apply, x]
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  let eQ₁ := Submodule.Quotient.equiv _ _ eA hsub
  let eQ₂ := LinearMap.quotientInfEquivSupQuotient (I' : Submodule R R) (D : Submodule R R)
  let eSup : (↥(I' ⊔ D : Ideal R)) ≃ₗ[R] R :=
    (LinearEquiv.ofEq (I' ⊔ D : Submodule R R) ⊤ hcop).trans Submodule.topEquiv
  have hsup_sub :
      (Submodule.comap ((I' ⊔ D : Ideal R) : Submodule R R).subtype (D : Submodule R R)).map
          eSup.toLinearMap =
        (D : Submodule R R) := by
    ext r
    simp [eSup]
  let eQ₃ :
      (↥(I' ⊔ D : Ideal R) ⧸
        Submodule.comap ((I' ⊔ D : Ideal R) : Submodule R R).subtype (D : Submodule R R)) ≃ₗ[R]
        R ⧸ D :=
    Submodule.Quotient.equiv _ _ eSup hsup_sub
  exact ⟨(eQ₁.trans eQ₂).trans eQ₃⟩

/-- Coordinate-wise quotient map from `M` to `∏ i, 𝔞 i ⧸ (𝔟 i ∩ 𝔞 i)` for a pseudo-basis
`(b, 𝔞)` of `M`. -/
private noncomputable def coordQuotMap
    {ι : Type*}
    (M : Submodule R V) (b : Module.Basis ι K V)
    (𝔞 𝔟 : ι → FractionalIdeal R⁰ K)
    (hM : ∀ x : V, x ∈ M ↔ ∀ i, b.repr x i ∈ (𝔞 i : FractionalIdeal R⁰ K)) :
    M →ₗ[R] (i : ι) → (𝔞 i : Submodule R K) ⧸
      ((𝔟 i : Submodule R K).comap (𝔞 i : Submodule R K).subtype) where
  toFun x i := Submodule.Quotient.mk
    ⟨b.repr x i, FractionalIdeal.mem_coeToSubmodule.mpr ((hM x).mp x.property i)⟩
  map_add' x y := by
    ext i
    rw [Pi.add_apply, ← Submodule.Quotient.mk_add]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp only [Submodule.coe_add, map_add, Finsupp.coe_add, Pi.add_apply]
  map_smul' r x := by
    ext i
    rw [RingHom.id_apply, Pi.smul_apply, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    dsimp only
    rw [SetLike.val_smul, SetLike.val_smul, ← algebraMap_smul K r (x : V), map_smul,
      Finsupp.coe_smul, Pi.smul_apply, algebraMap_smul]

omit [IsDedekindDomain R] [IsFractionRing R K] in
/-- Given a common pseudo-basis `(b, 𝔞, 𝔟)` for nested lattices `N ≤ M`, the quotient `M ⧸ N` is
`R`-linearly isomorphic to `∏ i, 𝔞 i ⧸ (𝔟 i ∩ 𝔞 i)`. -/
private theorem nonempty_quotient_linearEquiv_pi_quotient
    {ι : Type*} [Finite ι]
    (M N : Submodule R V) (b : Module.Basis ι K V)
    (𝔞 𝔟 : ι → FractionalIdeal R⁰ K)
    (hM : ∀ x : V, x ∈ M ↔ ∀ i, b.repr x i ∈ (𝔞 i : FractionalIdeal R⁰ K))
    (hN : ∀ x : V, x ∈ N ↔ ∀ i, b.repr x i ∈ (𝔟 i : FractionalIdeal R⁰ K)) :
    Nonempty ((M ⧸ N.comap M.subtype) ≃ₗ[R]
      (i : ι) → (𝔞 i : Submodule R K) ⧸
        ((𝔟 i : Submodule R K).comap (𝔞 i : Submodule R K).subtype)) := by
  cases nonempty_fintype ι
  classical
  let φ := coordQuotMap M b 𝔞 𝔟 hM
  have hφ_ker_iff (x : M) : φ x = 0 ↔ x ∈ N.comap M.subtype := by
    rw [funext_iff, Submodule.mem_comap, Submodule.subtype_apply, hN]
    refine forall_congr' fun i ↦ ?_
    rw [Pi.zero_apply]
    change Submodule.Quotient.mk
      (⟨b.repr x i, FractionalIdeal.mem_coeToSubmodule.mpr ((hM x).mp x.property i)⟩ :
        (𝔞 i : Submodule R K)) = 0 ↔ b.repr x i ∈ 𝔟 i
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      FractionalIdeal.mem_coeToSubmodule]
  have hwelldef (x y : M) (h : (Submodule.quotientRel (N.comap M.subtype)) x y) :
      φ x = φ y := by
    rw [Submodule.quotientRel_def] at h
    calc
      φ x = φ ((x - y) + y) := by rw [sub_add_cancel]
      _ = φ (x - y) + φ y := φ.map_add (x - y) y
      _ = 0 + φ y := by rw [(hφ_ker_iff (x - y)).mpr h]
      _ = φ y := funext fun i ↦ zero_add (φ y i)
  let ψ : (M ⧸ N.comap M.subtype) →ₗ[R] (i : ι) → (𝔞 i : Submodule R K) ⧸
      ((𝔟 i : Submodule R K).comap (𝔞 i : Submodule R K).subtype) :=
    { toFun := Quotient.lift φ hwelldef
      map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun a b' ↦ φ.map_add a b'
      map_smul' := fun r x ↦ Quotient.inductionOn x fun a ↦ φ.map_smul r a }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.Quotient.mk_eq_zero]
      exact (hφ_ker_iff x).mp hq
  have hψ_surj : Function.Surjective ψ := by
    intro q
    choose c hc using fun i ↦ Submodule.Quotient.mk_surjective _ (q i)
    have hcoord (i : ι) : b.repr (∑ j, (c j : K) • b j) i = c i := by
      rw [map_sum, Finset.sum_apply']
      simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hxM : (∑ j, (c j : K) • b j) ∈ M := (hM _).mpr fun i ↦ by
      rw [hcoord i]
      exact FractionalIdeal.mem_coeToSubmodule.mp (c i).property
    refine ⟨Submodule.Quotient.mk ⟨_, hxM⟩, funext fun i ↦ ?_⟩
    rw [← hc i]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hcoord i))
  exact ⟨LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩⟩

/-- **Quotient decomposition for nested lattices.** If `N ≤ M` are full `R`-lattices in `V`, then
the invariant factors of `N` relative to `M` are nonzero integral ideals `D 0 ∣ D 1 ∣ ⋯`
satisfying `M ⧸ N ≃ₗ[R] ∏ i, R ⧸ D i`. -/
theorem nonempty_quotient_linearEquiv_pi_quotient_invariantFactors
    (M N : Submodule R V) [M.IsFullLattice K] [N.IsFullLattice K] (hNM : N ≤ M) :
    ∃ D : Fin (finrank K V) → Ideal R,
      (∀ i, D i ≠ ⊥) ∧
      (∀ ⦃i j : Fin (finrank K V)⦄, i ≤ j → D i ∣ D j) ∧
      (∀ i, (D i : FractionalIdeal R⁰ K) = M.latticeInvariantFactors K N i) ∧
      Nonempty ((M ⧸ N.comap M.subtype) ≃ₗ[R] (i : Fin (finrank K V)) → R ⧸ D i) := by
  have hle : ∀ i, M.latticeInvariantFactors K N i ≤ 1 :=
    (latticeInvariantFactors_le_one_iff M N).mpr hNM
  choose D hD_coe using fun i ↦ FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hle i)
  have hD_ne (i : Fin (finrank K V)) : D i ≠ ⊥ := by
    intro h
    apply latticeInvariantFactors_ne_zero M N i
    rw [← hD_coe i, h, FractionalIdeal.coeIdeal_bot]
  have hD_dvd ⦃i j : Fin (finrank K V)⦄ (hij : i ≤ j) : D i ∣ D j := by
    obtain ⟨C, hC⟩ := exists_coeIdeal_mul_eq_latticeInvariantFactors M N hij
    refine ⟨C, FractionalIdeal.coeIdeal_injective' (S := R⁰) (P := K) le_rfl ?_⟩
    dsimp only
    rw [FractionalIdeal.coeIdeal_mul, hD_coe i, hD_coe j, hC]
  obtain ⟨b, 𝔞, 𝔟, h𝔞, _, heq, hM, hN⟩ :=
    exists_common_pseudoBasis_latticeInvariantFactors (K := K) M N
  have h𝔟_eq (i : Fin (finrank K V)) :
      𝔟 i = (D i : FractionalIdeal R⁰ K) * 𝔞 i := by
    have hi := congrFun heq i
    rw [← hD_coe i] at hi
    calc
      𝔟 i = (𝔟 i * (𝔞 i)⁻¹) * 𝔞 i := by rw [mul_assoc, inv_mul_cancel₀ (h𝔞 i), mul_one]
      _ = (D i : FractionalIdeal R⁰ K) * 𝔞 i := by rw [hi]
  obtain ⟨e₁⟩ := nonempty_quotient_linearEquiv_pi_quotient M N b 𝔞 𝔟 hM hN
  have he_i (i : Fin (finrank K V)) :
      Nonempty (((𝔞 i : Submodule R K) ⧸
        ((𝔟 i : Submodule R K).comap (𝔞 i : Submodule R K).subtype)) ≃ₗ[R] R ⧸ D i) :=
    nonempty_quotient_linearEquiv_of_coeIdeal_mul (𝔞 i) (𝔟 i) (D i) (h𝔞 i) (hD_ne i) (h𝔟_eq i)
  exact ⟨D, hD_ne, hD_dvd, hD_coe,
    ⟨e₁.trans (LinearEquiv.piCongrRight fun i ↦ Classical.choice (he_i i))⟩⟩

end Submodule
