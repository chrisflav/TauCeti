/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Generation
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Joint smoothness from weak Whitney continuity (Bochner–Montgomery theorem)

Let `G` be a finite-dimensional real Lie group acting on a smooth boundaryless manifold `M`
(modelled on a complete locally compact normed space) by smooth diffeomorphisms, such that the
induced map `G → C^∞⟮I, M; I, M⟯` is continuous for the manifold weak Whitney `C^∞` topology.
Then the action `G × M → M` is jointly smooth (`ContMDiffSMul.of_continuous_manifoldWeakWhitney`).

This is the Bochner–Montgomery theorem: for a Lie group acting on a manifold by smooth maps,
weak Whitney continuity (or equivalently, for compact-open/Whitney topologies on transformation
groups such as compact isometry groups) upgrades pointwise smoothness of each transformation to
joint smoothness of the action.

## Proof outline

1. **One-parameter case (`contMDiff_of_continuous_weakWhitney_oneParameter`).** For a continuous
   additive family `f : ℝ → C^∞⟮I, M; I, M⟯` with `f 0 = id` and `f (s + t) = f s ∘ f t`, we prove
   joint `C^k` regularity by induction on `k : ℕ`. Time-translation reduces `(t₀, x₀)` to
   `(0, x₀)`. In a chart `φ` at `x₀`, writing `F u w = φ (f u (φ.symm w))` on `(-η, η) × V₀`,
   the outer inductive hypothesis gives `F` is `C^k` jointly, while weak Whitney continuity gives
   joint continuity of every spatial jet `D_w^m F u w`. Averaging over `[0, δ]` gives a smooth map
   `A w = (1 / δ) ∫_0^δ F u w du` whose differential at `w₀ = φ x₀` is close to the identity,
   hence invertible with smooth local inverse `A⁻¹`. Since `A (F t w) = (1 / δ) ∫_t^{t+δ} F u w du`,
   an inner induction on `r : ℕ` proves `B_m (t, w) = ∫_t^{t+δ} D_w^m F u w du` is `C^r`
   whenever `r + m ≤ k + 1`: the `w`-partial is `B_{m+1}` (by differentiation under the integral
   and the inner inductive hypothesis), and the `t`-partial is
   `D_w^m F (t + δ, w) - D_w^m F (t, w)` (by the fundamental theorem of calculus and the outer
   inductive hypothesis). At `m = 0, r = k + 1`, composing with `A⁻¹` gives
   `F = A⁻¹ ∘ (δ⁻¹ • B₀)` is `C^{k+1}` near `(0, w₀)`.
2. **Lie group reduction (`ContMDiffSMul.of_continuous_manifoldWeakWhitney`).** Applying the
   one-parameter theorem to `t ↦ lieExp (t • v i)` for a basis `v` of the Lie algebra and taking
   a finite product in the group shows `(t, x) ↦ lieExpProd v t • x` is jointly smooth. Since
   `lieExpProd v` is a local diffeomorphism at `0`, `(g, x) ↦ g • x` is jointly smooth near
   `(1, x₀)`, and left-translation extends this to every `(g₀, x₀)`.

## References

* S. Bochner and D. Montgomery, *Groups of differentiable and real or complex analytic
  transformations*, Ann. of Math. (2) 46 (1945), 685–694.
* D. Montgomery and L. Zippin, *Topological Transformation Groups*, Interscience, 1955, Chapter V.
-/

public section

open Bundle Filter Function Manifold MeasureTheory Set Topology
open scoped ContDiff Interval Manifold TauCeti.ManifoldWeakWhitney

noncomputable section

namespace TauCeti

section OneParameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The uniform probability measure on `Set.Icc (0 : ℝ) 1` obtained from Lebesgue measure. -/
private def unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val

private theorem unitIntervalMeasure_univ : unitIntervalMeasure Set.univ = 1 := by
  rw [unitIntervalMeasure,
    (MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply,
    Set.image_univ, Subtype.range_coe, Measure.restrict_apply measurableSet_Icc,
    inter_self, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private theorem isFiniteMeasure_unitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_univ]; exact ENNReal.one_lt_top⟩

private theorem intervalIntegral_zero_one_eq_unitIntervalMeasure {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (h : ℝ → G) :
    ∫ y in (0 : ℝ)..1, h y = ∫ y : Set.Icc (0 : ℝ) 1, h y ∂unitIntervalMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have hsub := integral_subtype_comap (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) h
  rw [Measure.restrict_restrict measurableSet_Icc, inter_self] at hsub
  exact hsub.symm

/-- Inductive step for a single continuous one-parameter family of diffeomorphisms in a chart at a
fixed point `x₀`: if the action is jointly `C^k`, then it is `C^(k + 1)` at `(0, x₀)`. -/
private theorem contMDiffAt_zero_succ_of_continuous_weakWhitney_oneParameter
    (f : ℝ → C^∞⟮I, M; I, M⟯) (hf_cont : Continuous f) (hf₀ : f 0 = ContMDiffMap.id)
    (hf_add : ∀ s t x, f (s + t) x = f s (f t x)) (k : ℕ)
    (hIH : ContMDiff (𝓘(ℝ, ℝ).prod I) I k (fun p : ℝ × M ↦ f p.1 p.2)) (x₀ : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I (k + 1 : ℕ) (fun p : ℝ × M ↦ f p.1 p.2) (0, x₀) := by
  let : IsFiniteMeasure unitIntervalMeasure := isFiniteMeasure_unitIntervalMeasure
  set φ := extChartAt I x₀
  set w₀ : E := φ x₀
  have hw₀T : w₀ ∈ φ.target := mem_extChartAt_target x₀
  -- Local coordinate representative `F u w = φ (f u (φ.symm w))`.
  let F : ℝ → E → E := fun u w ↦ φ (f u (φ.symm w))
  -- Choose `η > 0` and an open `V₀ ⊆ φ.target` around `w₀` so `f u (φ.symm w) ∈ φ.source`.
  have hvis₀ : f 0 (φ.symm w₀) ∈ φ.source := by
    rw [hf₀]
    change φ.symm w₀ ∈ φ.source
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source x₀
  have hmem_nhds : ∀ᶠ p : ℝ × E in 𝓝 (0, w₀),
      p.2 ∈ φ.target ∧ f p.1 (φ.symm p.2) ∈ φ.source := by
    have htgt : ∀ᶠ p : ℝ × E in 𝓝 (0, w₀), p.2 ∈ φ.target :=
      continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds hw₀T)
    have hcont_eval : Tendsto (fun p : ℝ × E ↦ (f p.1, p.2)) (𝓝 (0, w₀))
        (𝓝 (f 0) ×ˢ 𝓝[φ.target] w₀) :=
      ((hf_cont.tendsto 0).comp continuousAt_fst.tendsto).prodMk
        (tendsto_nhdsWithin_iff.2 ⟨continuousAt_snd.tendsto, htgt⟩)
    have hsrc : ∀ᶠ p : ℝ × E in 𝓝 (0, w₀), f p.1 (φ.symm p.2) ∈ φ.source :=
      hcont_eval.eventually (ContMDiffMap.eventually_mem_extChartAt_source hw₀T hvis₀)
    exact htgt.and hsrc
  obtain ⟨Uη, V₀, hUηo, h0Uη, hV₀o, hw₀V₀, hUηV₀⟩ := mem_nhds_prod_iff'.1 hmem_nhds
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.1 hUηo 0 h0Uη
  have hU_mem (u : ℝ) (hu : u ∈ Set.Ioo (-η) η) (w : E) (hw : w ∈ V₀) :
      w ∈ φ.target ∧ f u (φ.symm w) ∈ φ.source := by
    refine hUηV₀ (Set.mk_mem_prod (hη_ball ?_) hw)
    simpa [Metric.mem_ball, dist_zero_right, abs_lt] using hu
  have hV₀_tgt : V₀ ⊆ φ.target := fun w hw ↦ (hU_mem 0 ⟨neg_lt_zero.2 hη_pos, hη_pos⟩ w hw).1
  -- On `Ioo (-η) η ×ˢ V₀`: `F u` is `C^∞` on `V₀`, spatial jets are jointly continuous,
  -- and `uncurry F` is `C^k` by the inductive hypothesis.
  have hF_slice (u : ℝ) (hu : u ∈ Set.Ioo (-η) η) : ContDiffOn ℝ ∞ (F u) V₀ := by
    intro w hw
    have hwT : w ∈ φ.target := hV₀_tgt hw
    have hsrc : f u (φ.symm w) ∈ φ.source := (hU_mem u hu w hw).2
    have hc1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (φ.symm) w :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hwT)
    have hc2 : ContMDiffAt I I ∞ (f u) (φ.symm w) := (f u).contMDiff.contMDiffAt
    have hc3 : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (f u (φ.symm w)) :=
      contMDiffAt_extChartAt' (x := x₀) (by rwa [extChartAt_source] at hsrc)
    have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F u) w :=
      hc3.comp w (hc2.comp w hc1)
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
  have hF_jets (m : ℕ) : ContinuousOn
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ m (F p.1) p.2) (Set.Ioo (-η) η ×ˢ V₀) := by
    intro ⟨u₀, w₀'⟩ ⟨hu₀, hw₀'⟩
    have hw₀'T : w₀' ∈ φ.target := hV₀_tgt hw₀'
    have hsrc₀' : f u₀ (φ.symm w₀') ∈ φ.source := (hU_mem u₀ hu₀ w₀' hw₀').2
    have hcont_pair : Tendsto (fun p : ℝ × E ↦ (f p.1, p.2))
        (𝓝[(Set.Ioo (-η) η ×ˢ V₀)] (u₀, w₀')) (𝓝 (f u₀) ×ˢ 𝓝[φ.target] w₀') := by
      refine Tendsto.prodMk ?_ ?_
      · exact (hf_cont.tendsto u₀).comp (continuous_fst.tendsto _ |>.mono_left nhdsWithin_le_nhds)
      · exact tendsto_nhdsWithin_iff.2 ⟨continuous_snd.tendsto _ |>.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun p hp ↦ hV₀_tgt hp.2⟩
    have hjet := (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt hw₀'T hsrc₀'
      (m := m) (by simp)).comp hcont_pair
    change Tendsto (fun p : ℝ × E ↦ iteratedFDeriv ℝ m (F p.1) p.2)
      (𝓝[(Set.Ioo (-η) η ×ˢ V₀)] (u₀, w₀')) (𝓝 (iteratedFDeriv ℝ m (F u₀) w₀'))
    rw [← iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target x₀) hw₀'T]
    refine hjet.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ⟨u, w⟩ ⟨_, hw⟩
    simp only [Function.comp_apply]
    rw [iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target x₀) (hV₀_tgt hw)]
    rfl
  have hF_unc : ContDiffOn ℝ k (Function.uncurry F) (Set.Ioo (-η) η ×ˢ V₀) := by
    rw [← contMDiffOn_iff_contDiffOn]
    intro ⟨u, w⟩ ⟨hu, hw⟩
    have hwT : w ∈ φ.target := hV₀_tgt hw
    have hsrc : f u (φ.symm w) ∈ φ.source := (hU_mem u hu w hw).2
    have hc1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × E ↦ (p.1, φ.symm p.2)) (u, w) :=
      contMDiffAt_fst.prodMk (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hwT)).comp (u, w) contMDiffAt_snd)
    have hc2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I k (fun p : ℝ × M ↦ f p.1 p.2) (u, φ.symm w) :=
      hIH (u, φ.symm w)
    have hc3 : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (f u (φ.symm w)) :=
      contMDiffAt_extChartAt' (x := x₀) (by rwa [extChartAt_source] at hsrc)
    have hc1' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) k
        (fun p : ℝ × E ↦ (p.1, φ.symm p.2)) (u, w) :=
      hc1.of_le (WithTop.coe_le_coe.2 (le_top : (k : ℕ∞) ≤ ⊤))
    have hc3' : ContMDiffAt I 𝓘(ℝ, E) k φ (f u (φ.symm w)) :=
      hc3.of_le (WithTop.coe_le_coe.2 (le_top : (k : ℕ∞) ≤ ⊤))
    have hc12 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I k
        (fun p : ℝ × E ↦ f p.1 (φ.symm p.2)) (u, w) :=
      hc2.comp_of_eq hc1' rfl
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) k (Function.uncurry F) (u, w) :=
      hc3'.comp_of_eq hc12 rfl
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcomp.contMDiffWithinAt
  -- Pick `δ ∈ (0, η / 2)` so that on `[0, δ]`, `‖fderiv ℝ (F u) w₀ - id‖ ≤ 1 / 4`.
  have hD1_at0 : fderiv ℝ (F 0) w₀ = ContinuousLinearMap.id ℝ E := by
    have heq : F 0 =ᶠ[𝓝 w₀] id := by
      filter_upwards [hV₀o.mem_nhds hw₀V₀] with w hw
      change φ (f 0 (φ.symm w)) = w
      rw [hf₀]
      exact φ.right_inv (hV₀_tgt hw)
    simpa [fderiv_id] using heq.fderiv_eq (𝕜 := ℝ)
  have hD1_cont : ContinuousWithinAt (fun p : ℝ × E ↦ fderiv ℝ (F p.1) p.2)
      (Set.Ioo (-η) η ×ˢ V₀) (0, w₀) := by
    have h1 := ((continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn
      (hF_jets 1)) (0, w₀) ⟨⟨neg_lt_zero.2 hη_pos, hη_pos⟩, hw₀V₀⟩
    refine h1.congr ?_ ?_
    · intro p _
      simp [TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one]
    · simp [TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one]
  have hD1_ball : ∀ᶠ u : ℝ in 𝓝 0,
      u ∈ Set.Ioo (-η) η ∧ ‖fderiv ℝ (F u) w₀ - ContinuousLinearMap.id ℝ E‖ < 1 / 4 := by
    have hsub := (isOpen_Ioo.prod hV₀o).mem_nhds
      (show (0, w₀) ∈ Set.Ioo (-η) η ×ˢ V₀ from ⟨⟨neg_lt_zero.2 hη_pos, hη_pos⟩, hw₀V₀⟩)
    have hnorm_nh : {p : ℝ × E | ‖fderiv ℝ (F p.1) p.2 - ContinuousLinearMap.id ℝ E‖ < 1 / 4} ∈
        𝓝[(Set.Ioo (-η) η ×ˢ V₀)] (0, w₀) := by
      have hball : Metric.ball (fderiv ℝ (F (0, w₀).1) (0, w₀).2) (1 / 4) ∈
          𝓝 (fderiv ℝ (F (0, w₀).1) (0, w₀).2) :=
        Metric.isOpen_ball.mem_nhds (by simp)
      filter_upwards [hD1_cont.tendsto hball] with p hp
      rw [show fderiv ℝ (F (0, w₀).1) (0, w₀).2 = ContinuousLinearMap.id ℝ E from hD1_at0] at hp
      simpa [Metric.mem_ball, dist_eq_norm] using hp
    rw [nhdsWithin_eq_nhds.2 hsub] at hnorm_nh
    exact (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually
      (inter_mem hsub hnorm_nh)).mono fun u ⟨hu₁, hu₂⟩ ↦ ⟨hu₁.1, hu₂⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := Metric.mem_nhds_iff.1 hD1_ball
  set δ : ℝ := min (δ₀ / 2) (η / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by positivity)
  have hδ_lt_η2 : δ < η / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hδ_Icc (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      δ * y ∈ Set.Ioo (-η) η ∧ ‖fderiv ℝ (F (δ * y)) w₀ - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 4 := by
    have hmem : δ * y ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hδ_pos.le hy.1)]
      calc δ * y ≤ δ * 1 := mul_le_mul_of_nonneg_left hy.2 hδ_pos.le
        _ = δ := mul_one δ
        _ ≤ δ₀ / 2 := min_le_left _ _
        _ < δ₀ := half_lt_self hδ₀_pos
    exact ⟨(hδ₀_prop hmem).1, (hδ₀_prop hmem).2.le⟩
  -- Average map `A w = ∫ y : Icc 0 1, F (δ * y) w ∂unitIntervalMeasure` on `V₀`.
  let A : E → E := fun w ↦ ∫ y : Set.Icc (0 : ℝ) 1, F (δ * y) w ∂unitIntervalMeasure
  have hA_slice (y : Set.Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (fun w ↦ F (δ * y) w) V₀ :=
    hF_slice (δ * y) (hδ_Icc y y.property).1
  have hA_jets (m : ℕ) : ContinuousOn
      (fun p : Set.Icc (0 : ℝ) 1 × E ↦ iteratedFDeriv ℝ m (F (δ * p.1)) p.2) (univ ×ˢ V₀) := by
    have hmap : Continuous (fun p : Set.Icc (0 : ℝ) 1 × E ↦ (δ * (p.1 : ℝ), p.2)) :=
      (continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd
    exact (hF_jets m).comp hmap.continuousOn fun p hp ↦ ⟨(hδ_Icc p.1 p.1.property).1, hp.2⟩
  have hA_smooth : ContDiffOn ℝ ∞ A V₀ :=
    contDiffOn_integral_of_continuous_jets hV₀o hA_slice hA_jets
  have hA_fderiv : HasFDerivAt A
      (∫ y : Set.Icc (0 : ℝ) 1, fderiv ℝ (fun w ↦ F (δ * y) w) w₀ ∂unitIntervalMeasure) w₀ := by
    have hcontF : ContinuousOn (fun p : E × Set.Icc (0 : ℝ) 1 ↦ F (δ * p.2) p.1) (V₀ ×ˢ univ) := by
      have h0 := (TauCeti.continuousOn_iteratedFDeriv_zero_partial_iff (𝕜 := ℝ) (E := E) (P := ℝ)
        (W := V₀ ×ˢ Set.Ioo (-η) η) (F := fun q : E × ℝ ↦ F q.2 q.1)).1
        ((hF_jets 0).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
      exact h0.comp ((continuous_fst.prodMk (continuous_const.mul (continuous_subtypeVal.comp
        continuous_snd))).continuousOn) fun p hp ↦ ⟨hp.1, (hδ_Icc p.2 p.2.property).1⟩
    have hcontD : ContinuousOn
        (fun p : E × Set.Icc (0 : ℝ) 1 ↦ fderiv ℝ (fun w ↦ F (δ * p.2) w) p.1) (V₀ ×ˢ univ) := by
      have h1 := (hA_jets 1).comp (continuous_swap.continuousOn (s := V₀ ×ˢ univ))
        fun p hp ↦ ⟨mem_univ _, hp.1⟩
      exact ((continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn h1).congr
        fun p _ ↦ by simp [TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one]
    simpa only [one_smul] using hasFDerivAt_integral_smul_of_continuousOn_fderiv
      (g := fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (integrable_const 1) hV₀o hcontF
      (fun y ↦ (hA_slice y).differentiableOn (by simp)) hcontD hw₀V₀
  -- Show `fderiv ℝ A w₀` is invertible via `‖fderiv ℝ A w₀ - 1‖ ≤ 1 / 4 < 1`.
  have hA_norm : ‖fderiv ℝ A w₀ - (1 : E →L[ℝ] E)‖ < 1 := by
    rw [hA_fderiv.fderiv]
    have hunit_id : (1 : E →L[ℝ] E) =
        ∫ _ : Set.Icc (0 : ℝ) 1, (1 : E →L[ℝ] E) ∂unitIntervalMeasure := by
      rw [integral_const, MeasureTheory.measureReal_def, unitIntervalMeasure_univ,
        ENNReal.toReal_one, one_smul]
    have hsub : (∫ y : Set.Icc (0 : ℝ) 1, fderiv ℝ (F (δ * y)) w₀ ∂unitIntervalMeasure) -
        (1 : E →L[ℝ] E) =
        ∫ y : Set.Icc (0 : ℝ) 1,
          (fderiv ℝ (F (δ * y)) w₀ - ContinuousLinearMap.id ℝ E) ∂unitIntervalMeasure := by
      rw [hunit_id, ← integral_sub]
      · simp [ContinuousLinearMap.one_def]
      · exact Continuous.integrable_of_hasCompactSupport
          (((continuousMultilinearCurryFin1 ℝ E E).continuous.comp
            ((hA_jets 1).comp_continuous (continuous_id.prodMk continuous_const)
              fun y ↦ ⟨mem_univ y, hw₀V₀⟩)).congr fun y ↦ by
            dsimp only [w₀]
            simp [TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one])
          (HasCompactSupport.of_compactSpace _)
      · exact integrable_const _
    rw [hsub]
    have hle : ‖∫ y : Set.Icc (0 : ℝ) 1,
        (fderiv ℝ (F (δ * y)) w₀ - ContinuousLinearMap.id ℝ E) ∂unitIntervalMeasure‖ ≤
        ∫ _ : Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) ∂unitIntervalMeasure := by
      refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun y ↦ ?_)
      exact (hδ_Icc y y.property).2
    have hconst : ∫ _ : Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) ∂unitIntervalMeasure = 1 / 4 := by
      rw [integral_const, MeasureTheory.measureReal_def, unitIntervalMeasure_univ,
        ENNReal.toReal_one, smul_eq_mul, one_mul]
    linarith
  obtain ⟨uA, huA⟩ := isUnit_one_sub_of_norm_lt_one (by simpa [norm_sub_rev] using hA_norm)
  set A' : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E uA
  have hA_hasDeriv : HasFDerivAt A (A' : E →L[ℝ] E) w₀ := by
    have hEq : (A' : E →L[ℝ] E) = fderiv ℝ A w₀ := by
      ext v
      have := congrArg (fun T : E →L[ℝ] E ↦ T v) huA
      simpa [A'] using this
    exact hA_fderiv.congr_fderiv (hEq.trans hA_fderiv.fderiv).symm
  have hA_contDiff : ContDiffAt ℝ ∞ A w₀ := hA_smooth.contDiffAt (hV₀o.mem_nhds hw₀V₀)
  let A_inv : E → E := hA_contDiff.localInverse hA_hasDeriv (by simp)
  have hA_inv_smooth : ContDiffAt ℝ ∞ A_inv (A w₀) :=
    hA_contDiff.to_localInverse hA_hasDeriv (by simp)
  have hA_inv_left : ∀ᶠ w in 𝓝 w₀, A_inv (A w) = w :=
    (hA_contDiff.hasStrictFDerivAt hA_hasDeriv (by simp)).eventually_left_inverse
  -- Choose `ε ∈ (0, δ]` with `ε + δ < η` and open `W₀ ⊆ V₀` around `w₀` where `A_inv (A (F t w))`
  -- equals `F t w`.
  set ε : ℝ := min δ ((η - δ) / 2)
  have hε_pos : 0 < ε := lt_min hδ_pos (by linarith)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_add_δ : ε + δ < η := by
    have : ε ≤ (η - δ) / 2 := min_le_right _ _
    linarith
  have hU₀_mem : ∀ᶠ p : ℝ × E in 𝓝 (0, w₀),
      p.1 ∈ Set.Ioo (-ε) ε ∧ p.2 ∈ V₀ ∧ F p.1 p.2 ∈ V₀ ∧ A_inv (A (F p.1 p.2)) = F p.1 p.2 := by
    have hF_cont0 : ContinuousOn (Function.uncurry F) (Set.Ioo (-η) η ×ˢ V₀) := hF_unc.continuousOn
    have hF_at0 : ContinuousAt (Function.uncurry F) (0, w₀) :=
      hF_cont0.continuousAt ((isOpen_Ioo.prod hV₀o).mem_nhds
        ⟨⟨neg_lt_zero.2 hη_pos, hη_pos⟩, hw₀V₀⟩)
    have hF0 : F 0 w₀ = w₀ := by
      change φ (f 0 (φ.symm w₀)) = w₀
      rw [hf₀]
      exact φ.right_inv hw₀T
    have h1 : ∀ᶠ p : ℝ × E in 𝓝 (0, w₀), p.1 ∈ Set.Ioo (-ε) ε :=
      continuous_fst.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hε_pos, hε_pos⟩)
    have h2 : ∀ᶠ p : ℝ × E in 𝓝 (0, w₀), p.2 ∈ V₀ :=
      continuous_snd.continuousAt.preimage_mem_nhds (hV₀o.mem_nhds hw₀V₀)
    have h3 : ∀ᶠ p : ℝ × E in 𝓝 (0, w₀), F p.1 p.2 ∈ V₀ :=
      hF_at0.preimage_mem_nhds (by simpa [hF0] using hV₀o.mem_nhds hw₀V₀)
    have h4 : ∀ᶠ p : ℝ × E in 𝓝 (0, w₀), A_inv (A (F p.1 p.2)) = F p.1 p.2 := by
      have ht := hF_at0.tendsto
      change Tendsto (fun p : ℝ × E ↦ F p.1 p.2) (𝓝 (0, w₀)) (𝓝 (F 0 w₀)) at ht
      rw [hF0] at ht
      exact ht.eventually hA_inv_left
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨Uε, W₀, hUεo, h0Uε, hW₀o, hw₀W₀, hUεW₀⟩ := mem_nhds_prod_iff'.1 hU₀_mem
  obtain ⟨ε', hε'_pos, hε'_ball⟩ := Metric.isOpen_iff.1 hUεo 0 h0Uε
  set ε₁ : ℝ := min ε ε'
  have hε₁_pos : 0 < ε₁ := lt_min hε_pos hε'_pos
  set U : Set (ℝ × E) := Set.Ioo (-ε₁) ε₁ ×ˢ W₀
  have hUo : IsOpen U := isOpen_Ioo.prod hW₀o
  have h0w₀U : (0, w₀) ∈ U := ⟨⟨neg_lt_zero.2 hε₁_pos, hε₁_pos⟩, hw₀W₀⟩
  have hU_prop {t : ℝ} {w : E} (htw : (t, w) ∈ U) :
      t ∈ Set.Ioo (-ε) ε ∧ w ∈ V₀ ∧ F t w ∈ V₀ ∧ A_inv (A (F t w)) = F t w := by
    refine hUεW₀ ⟨hε'_ball ?_, htw.2⟩
    simpa [Metric.mem_ball, dist_zero_right, abs_lt] using
      ⟨(neg_le_neg (min_le_right ε ε')).trans_lt htw.1.1, htw.1.2.trans_le (min_le_right ε ε')⟩
  have hshift_mem {t s : ℝ} (ht : t ∈ Set.Ioo (-ε₁) ε₁) (hs : s ∈ Set.Icc (0 : ℝ) δ) :
      t + s ∈ Set.Ioo (-η) η := by
    have ht' : t ∈ Set.Ioo (-ε) ε :=
      ⟨(neg_le_neg (min_le_left ε ε')).trans_lt ht.1, ht.2.trans_le (min_le_left ε ε')⟩
    constructor <;> linarith [ht'.1, ht'.2, hs.1, hs.2, hε_le_δ, hε_add_δ]
  -- Define `g m u w := iteratedFDeriv ℝ m (F u) w` and `B m (t, w) := ∫ u in t..(t + δ), g m u w`.
  let g (m : ℕ) (u : ℝ) (w : E) : E [×m]→L[ℝ] E := iteratedFDeriv ℝ m (F u) w
  let B (m : ℕ) (p : ℝ × E) : E [×m]→L[ℝ] E := ∫ u in p.1..(p.1 + δ), g m u p.2
  -- Relate `B m (t, w)` to `δ • ∫ y : Icc 0 1, g m (t + δ * y) w ∂unitIntervalMeasure`.
  have hB_eq_avg (m : ℕ) (t : ℝ) (w : E) :
      B m (t, w) = δ • ∫ y : Set.Icc (0 : ℝ) 1, g m (t + δ * y) w ∂unitIntervalMeasure := by
    rw [← intervalIntegral_zero_one_eq_unitIntervalMeasure (fun y ↦ g m (t + δ * y) w),
      intervalIntegral.smul_integral_comp_mul_left (fun s ↦ g m (t + s) w) δ, mul_zero, mul_one,
      intervalIntegral.integral_comp_add_left (fun u ↦ g m u w) t, add_zero]
  -- Prove by inner induction on `r` that `B m` is `C^r` on `U` whenever `r + m ≤ k + 1`.
  have hB_smooth : ∀ (r m : ℕ), r + m ≤ k + 1 → ContDiffOn ℝ r (B m) U := by
    intro r
    induction r with
    | zero =>
      intro m _
      norm_cast
      rw [contDiffOn_zero]
      intro ⟨t₀, w₀'⟩ htw
      have hopenW : IsOpen {q : (ℝ × E) × ℝ | q.1.1 + δ * q.2 ∈ Set.Ioo (-η) η ∧ q.1.2 ∈ V₀} :=
        (isOpen_Ioo.prod hV₀o).preimage
          ((continuous_fst.comp continuous_fst |>.add
            (continuous_const.mul continuous_snd)).prodMk (continuous_snd.comp continuous_fst))
      have hFcont : ContinuousOn (fun q : (ℝ × E) × ℝ ↦ g m (q.1.1 + δ * q.2) q.1.2)
          {q : (ℝ × E) × ℝ | q.1.1 + δ * q.2 ∈ Set.Ioo (-η) η ∧ q.1.2 ∈ V₀} :=
        (hF_jets m).comp
          ((continuous_fst.comp continuous_fst |>.add
            (continuous_const.mul continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst)).continuousOn
          fun _ hq ↦ hq
      have hcontAt := continuousAt_integral_smul_of_continuousOn (μ := unitIntervalMeasure)
        (g := fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (integrable_const 1) continuous_subtypeVal
        hopenW hFcont (x₀ := (t₀, w₀')) fun y ↦
          ⟨hshift_mem htw.1 ⟨mul_nonneg hδ_pos.le y.property.1,
            mul_le_of_le_one_right hδ_pos.le y.property.2⟩, (hU_prop htw).2.1⟩
      have hcontB : ContinuousAt (B m) (t₀, w₀') := by
        refine ((continuousAt_const (y := δ)).smul hcontAt).congr (Eventually.of_forall fun p ↦ ?_)
        simpa [one_smul] using (hB_eq_avg m p.1 p.2).symm
      exact hcontB.continuousWithinAt
    | succ r ih =>
      intro m hrm
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hUo]
      -- Partial derivative wrt `t` and wrt `w` exist on `U` and are `C^r` on `U`.
      let d_t : ℝ × E → ℝ →L[ℝ] (E [×m]→L[ℝ] E) := fun p ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight (g m (p.1 + δ) p.2 - g m p.1 p.2)
      let d_w : ℝ × E → E →L[ℝ] (E [×m]→L[ℝ] E) := fun p ↦ (B (m + 1) p).curryLeft
      have hhasDeriv_t {p₀ : ℝ × E} (hp₀ : p₀ ∈ U) :
          HasFDerivAt (fun t ↦ B m (t, p₀.2)) (d_t p₀) p₀.1 := by
        have hcont_t : ContinuousOn (fun u : ℝ ↦ g m u p₀.2) (Set.Ioo (-η) η) := by
          refine (hF_jets m).comp (continuous_id.prodMk continuous_const).continuousOn fun u hu ↦ ?_
          exact ⟨hu, (hU_prop hp₀).2.1⟩
        have hIoo_mem (u : ℝ) (hu : u ∈ Set.Ioo (-η) η) :
            ContinuousAt (fun s : ℝ ↦ g m s p₀.2) u :=
          hcont_t.continuousAt (isOpen_Ioo.mem_nhds hu)
        have hInt (a b : ℝ) (ha : a ∈ Set.Ioo (-η) η) (hb : b ∈ Set.Ioo (-η) η) :
            IntervalIntegrable (fun u ↦ g m u p₀.2) volume a b :=
          (hcont_t.mono (Set.ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable
        have h0_mem : (0 : ℝ) ∈ Set.Ioo (-η) η := ⟨neg_lt_zero.2 hη_pos, hη_pos⟩
        have hp₀_mem : p₀.1 ∈ Set.Ioo (-η) η := by
          simpa using hshift_mem hp₀.1 ⟨le_rfl, hδ_pos.le⟩
        have hp₀δ_mem : p₀.1 + δ ∈ Set.Ioo (-η) η := hshift_mem hp₀.1 ⟨hδ_pos.le, le_rfl⟩
        have hderiv1 := intervalIntegral.integral_hasDerivAt_right
            (hInt 0 p₀.1 h0_mem hp₀_mem)
            (hcont_t.stronglyMeasurableAtFilter isOpen_Ioo p₀.1 hp₀_mem)
            (hIoo_mem p₀.1 hp₀_mem)
        have hderiv2 := by
          have hd := intervalIntegral.integral_hasDerivAt_right
            (hInt 0 (p₀.1 + δ) h0_mem hp₀δ_mem)
            (hcont_t.stronglyMeasurableAtFilter isOpen_Ioo (p₀.1 + δ) hp₀δ_mem)
            (hIoo_mem (p₀.1 + δ) hp₀δ_mem)
          exact hd.scomp p₀.1 ((hasDerivAt_id' p₀.1).add_const δ)
        have hsub_raw := hderiv2.sub hderiv1
        have hsub_deriv := hsub_raw.congr_deriv
          (show (1 : ℝ) • g m (p₀.1 + δ) p₀.2 - g m p₀.1 p₀.2 =
            g m (p₀.1 + δ) p₀.2 - g m p₀.1 p₀.2 by rw [one_smul])
        have hsub := hsub_deriv.congr_of_eventuallyEq (f₁ := fun t ↦ B m (t, p₀.2))
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp₀.1) fun t ht ↦ by
            have ht_mem : t ∈ Set.Ioo (-η) η := by simpa using hshift_mem ht ⟨le_rfl, hδ_pos.le⟩
            have htδ_mem : t + δ ∈ Set.Ioo (-η) η := hshift_mem ht ⟨hδ_pos.le, le_rfl⟩
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (hInt 0 t h0_mem ht_mem) (hInt t (t + δ) ht_mem htδ_mem)
            dsimp only [B, Function.comp_apply, Pi.sub_apply]
            rw [← hadj, add_sub_cancel_left])
        exact hsub.hasFDerivAt.congr_fderiv (by ext x; simp [d_t])
      have hhasDeriv_w {p₀ : ℝ × E} (hp₀ : p₀ ∈ U) :
          HasFDerivAt (fun w ↦ B m (p₀.1, w)) (d_w p₀) p₀.2 := by
        have hopen_V₀ : IsOpen V₀ := hV₀o
        have hcont_g : ContinuousOn
            (fun q : E × Set.Icc (0 : ℝ) 1 ↦ g m (p₀.1 + δ * q.2) q.1) (V₀ ×ˢ univ) := by
          refine (hF_jets m).comp
            ((continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp
              continuous_snd))).prodMk continuous_fst).continuousOn fun q hq ↦ ?_
          exact ⟨hshift_mem hp₀.1 ⟨mul_nonneg hδ_pos.le q.2.property.1,
            mul_le_of_le_one_right hδ_pos.le q.2.property.2⟩, hq.1⟩
        have hdiff_g (y : Set.Icc (0 : ℝ) 1) :
            DifferentiableOn ℝ (fun w ↦ g m (p₀.1 + δ * y) w) V₀ := by
          intro w hw
          have hs : ContDiffAt ℝ ∞ (F (p₀.1 + δ * y)) w :=
            (hF_slice _ (hshift_mem hp₀.1 ⟨mul_nonneg hδ_pos.le y.property.1,
              mul_le_of_le_one_right hδ_pos.le y.property.2⟩)).contDiffAt (hV₀o.mem_nhds hw)
          exact (hs.differentiableAt_iteratedFDeriv
            (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m))).differentiableWithinAt
        have hcont_Dg : ContinuousOn
            (fun q : E × Set.Icc (0 : ℝ) 1 ↦
              fderiv ℝ (fun w ↦ g m (p₀.1 + δ * q.2) w) q.1) (V₀ ×ˢ univ) := by
          have hcont_g1 : ContinuousOn
              (fun q : E × Set.Icc (0 : ℝ) 1 ↦
                (g (m + 1) (p₀.1 + δ * q.2) q.1).curryLeft) (V₀ ×ˢ univ) := by
            let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) E)
            have h1 := (hF_jets (m + 1)).comp
              (((continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp
                continuous_snd))).prodMk continuous_fst).continuousOn (s := V₀ ×ˢ univ))
                fun (q : E × Set.Icc (0 : ℝ) 1) hq ↦ ⟨hshift_mem hp₀.1
                  ⟨mul_nonneg hδ_pos.le q.2.property.1,
                   mul_le_of_le_one_right hδ_pos.le q.2.property.2⟩, hq.1⟩
            exact (C.continuous.comp_continuousOn h1).congr fun q _ ↦ by
              ext v w; simp [C, g, δ]
          refine hcont_g1.congr fun q hq ↦ ?_
          have hs : ContDiffAt ℝ ∞ (F (p₀.1 + δ * q.2)) q.1 :=
            (hF_slice _ (hshift_mem hp₀.1 ⟨mul_nonneg hδ_pos.le q.2.property.1,
              mul_le_of_le_one_right hδ_pos.le q.2.property.2⟩)).contDiffAt (hV₀o.mem_nhds hq.1)
          have hfd := (hs.differentiableAt_iteratedFDeriv
            (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m))).hasFDerivAt
          exact hfd.fderiv.symm.trans (by
            ext v w
            simp [g, iteratedFDeriv_succ_eq_comp_left])
        have hder := hasFDerivAt_integral_smul_of_continuousOn_fderiv (μ := unitIntervalMeasure)
          (g := fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (integrable_const 1) hopen_V₀
          hcont_g hdiff_g hcont_Dg (hU_prop hp₀).2.1
        have hder_scaled := (hder.const_smul δ).congr_of_eventuallyEq
          (f₁ := fun w ↦ B m (p₀.1, w))
          (Eventually.of_forall fun w ↦ by simp [hB_eq_avg])
        refine hder_scaled.congr_fderiv ?_
        let L : @LinearIsometry ℝ ℝ Field.toSemifield.toSemiring Field.toSemifield.toSemiring
            (RingHom.id ℝ) (E [×m + 1]→L[ℝ] E) (E →L[ℝ] E [×m]→L[ℝ] E)
            NormedAddCommGroup.toSeminormedAddCommGroup
            NormedAddCommGroup.toSeminormedAddCommGroup
            NormedSpace.toModule NormedSpace.toModule :=
          { toLinearMap :=
              (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) E).toLinearMap
            norm_map' := fun x ↦ by
              change ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) E) x‖ = ‖x‖
              exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) E).norm_map x }
        have hcomm := LinearIsometry.integral_comp_comm (μ := unitIntervalMeasure) L
          (fun y : Set.Icc (0 : ℝ) 1 ↦ g (m + 1) (p₀.1 + δ * y) p₀.2)
        have hpt : (fun y : Set.Icc (0 : ℝ) 1 ↦
            (1 : ℝ) • fderiv ℝ (fun w ↦ g m (p₀.1 + δ * y) w) p₀.2) =
            fun (y : Set.Icc (0 : ℝ) 1) ↦ L (g (m + 1) (p₀.1 + δ * y) p₀.2) := by
          ext y v w
          simp [one_smul, L, g, iteratedFDeriv_succ_eq_comp_left]
        rw [hpt, hcomm]
        ext v w
        simp [d_w, hB_eq_avg, L]
      -- Regularity of `d_t` and `d_w` on `U`.
      have hd_w_smooth : ContDiffOn ℝ r d_w U := by
        have hBm1 : ContDiffOn ℝ r (B (m + 1)) U := ih (m + 1) (by omega)
        let C := (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (m + 1) ↦ E) E).toContinuousLinearEquiv
        refine (C.contDiff.comp_contDiffOn hBm1).congr fun p _ ↦ ?_
        ext v w
        simp [d_w, C]
      have hg_smooth_box : ContDiffOn ℝ r
          (fun q : ℝ × E ↦ g m q.1 q.2) (Set.Ioo (-η) η ×ˢ V₀) := by
        have hF_swap : ContDiffOn ℝ k (fun q : E × ℝ ↦ F q.2 q.1) (V₀ ×ˢ Set.Ioo (-η) η) :=
          hF_unc.comp ((contDiff_snd.prodMk contDiff_fst).contDiffOn (s := V₀ ×ˢ Set.Ioo (-η) η))
            fun _ hq ↦ ⟨hq.2, hq.1⟩
        have hpart := hF_swap.contDiffOn_iteratedFDeriv_partial (hV₀o.prod isOpen_Ioo)
          (m := (r : WithTop ℕ∞)) (k := m) (by norm_cast; omega)
        exact (hpart.comp
          ((contDiff_snd.prodMk contDiff_fst).contDiffOn (s := Set.Ioo (-η) η ×ˢ V₀))
          fun _ hq ↦ ⟨hq.2, hq.1⟩).congr fun _ _ ↦ rfl
      have hd_t_smooth : ContDiffOn ℝ r d_t U := by
        have hg1 : ContDiffOn ℝ r (fun p : ℝ × E ↦ g m p.1 p.2) U :=
          hg_smooth_box.mono fun p hp ↦
            ⟨by simpa using hshift_mem hp.1 ⟨le_rfl, hδ_pos.le⟩, (hU_prop hp).2.1⟩
        have hg2 : ContDiffOn ℝ r (fun p : ℝ × E ↦ g m (p.1 + δ) p.2) U :=
          hg_smooth_box.comp
            (((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn (s := U))
            fun p hp ↦ ⟨hshift_mem hp.1 ⟨hδ_pos.le, le_rfl⟩, (hU_prop hp).2.1⟩
        have hdiff_sub : ContDiffOn ℝ r (fun p : ℝ × E ↦ g m (p.1 + δ) p.2 - g m p.1 p.2) U :=
          hg2.sub hg1
        exact contDiffOn_const.smulRight hdiff_sub
      -- Combine `t` and `w` derivatives at every `p₀ ∈ U`.
      have hhasStrict (p₀ : ℝ × E) (hp₀ : p₀ ∈ U) :
          HasFDerivAt (B m) ((d_t p₀).coprod (d_w p₀)) p₀ := by
        have hp_t : ∀ᶠ v in 𝓝 p₀, HasFDerivAt (fun t ↦ B m (t, v.2)) (d_t v) v.1 :=
          eventually_of_mem (hUo.mem_nhds hp₀) fun v hv ↦ hhasDeriv_t hv
        have hp_w : ∀ᶠ v in 𝓝 p₀, HasFDerivAt (fun w ↦ B m (v.1, w)) (d_w v) v.2 :=
          eventually_of_mem (hUo.mem_nhds hp₀) fun v hv ↦ hhasDeriv_w hv
        have hc_t : ContinuousAt d_t p₀ :=
          hd_t_smooth.continuousOn.continuousAt (hUo.mem_nhds hp₀)
        have hc_w : ContinuousAt d_w p₀ :=
          hd_w_smooth.continuousOn.continuousAt (hUo.mem_nhds hp₀)
        exact (hasStrictFDerivAt_uncurry_coprod (f := fun t w ↦ B m (t, w))
          (f₁ := fun t w ↦ d_t (t, w)) (f₂ := fun t w ↦ d_w (t, w))
          hp_t hp_w hc_t hc_w).hasFDerivAt
      have hcoprod_smooth : ContDiffOn ℝ r (fun p : ℝ × E ↦ (d_t p).coprod (d_w p)) U := by
        have h_eq : (fun p : ℝ × E ↦ (d_t p).coprod (d_w p)) =
            fun p ↦ (d_t p).comp (ContinuousLinearMap.fst ℝ ℝ E) +
              (d_w p).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
          funext p
          exact ContinuousLinearMap.ext fun v ↦ by simp
        rw [h_eq]
        exact (hd_t_smooth.clm_comp contDiffOn_const).add (hd_w_smooth.clm_comp contDiffOn_const)
      refine ⟨fun p hp ↦ (hhasStrict p hp).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h WithTop.coe_ne_top,
        hcoprod_smooth.congr fun p hp ↦ (hhasStrict p hp).fderiv⟩
  -- Recover `F = A_inv ∘ (δ⁻¹ • ev₀ ∘ B₀)` as `C^(k + 1)` on `U`.
  have hB0_smooth : ContDiffOn ℝ (k + 1 : ℕ) (B 0) U := hB_smooth (k + 1) 0 (by omega)
  let avgF : ℝ × E → E := fun p ↦ δ⁻¹ • (continuousMultilinearCurryFin0 ℝ E E) (B 0 p)
  have havgF_smooth : ContDiffOn ℝ (k + 1 : ℕ) avgF U :=
    ((continuousMultilinearCurryFin0 ℝ E E).contDiff.comp_contDiffOn hB0_smooth).const_smul δ⁻¹
  have havgF_eq (t : ℝ) (w : E) (htw : (t, w) ∈ U) : avgF (t, w) = A (F t w) := by
    have hgroup (y : Set.Icc (0 : ℝ) 1) : F (δ * y) (F t w) = F (t + δ * y) w := by
      have hftw : f t (φ.symm w) ∈ φ.source :=
        (hU_mem t (by simpa using hshift_mem htw.1 ⟨le_rfl, hδ_pos.le⟩) w (hU_prop htw).2.1).2
      simp only [F, φ.left_inv hftw, ← hf_add, add_comm (δ * (y : ℝ)) t]
    simp only [A, hgroup]
    have hcomm := (continuousMultilinearCurryFin0 ℝ E E).toLinearIsometry.intervalIntegral_comp_comm
      (μ := volume) (a := t) (b := t + δ) (fun u ↦ g 0 u w)
    have hg0 : (fun u ↦ (continuousMultilinearCurryFin0 ℝ E E).toLinearIsometry (g 0 u w)) =
        fun u ↦ F u w := by
      ext u; simp [g]
    have hchange : ∫ u in t..(t + δ), F u w =
        δ • ∫ y : Set.Icc (0 : ℝ) 1, F (t + δ * y) w ∂unitIntervalMeasure := by
      rw [← intervalIntegral_zero_one_eq_unitIntervalMeasure (fun y ↦ F (t + δ * y) w),
        intervalIntegral.smul_integral_comp_mul_left (fun s ↦ F (t + s) w) δ, mul_zero, mul_one,
        intervalIntegral.integral_comp_add_left (fun u ↦ F u w) t, add_zero]
    dsimp only [avgF, B]
    change δ⁻¹ • (continuousMultilinearCurryFin0 ℝ E E).toLinearIsometry
        (∫ u in t..t + δ, g 0 u w) =
      ∫ y : Set.Icc (0 : ℝ) 1, F (t + δ * y) w ∂unitIntervalMeasure
    rw [← hcomm, hg0, hchange, smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul]
  have hF0 : F 0 w₀ = w₀ := by
    change φ (f 0 (φ.symm w₀)) = w₀
    rw [hf₀]
    exact φ.right_inv hw₀T
  have havgF_contAt : ContDiffAt ℝ (k + 1 : ℕ) avgF (0, w₀) :=
    havgF_smooth.contDiffAt (hUo.mem_nhds h0w₀U)
  have hcomp_inv : ContDiffAt ℝ (k + 1 : ℕ) (A_inv ∘ avgF) (0, w₀) := by
    have hAinv_at : ContDiffAt ℝ (k + 1 : ℕ) A_inv (avgF (0, w₀)) := by
      rw [havgF_eq 0 w₀ h0w₀U, hF0]
      exact hA_inv_smooth.of_le (WithTop.coe_le_coe.2 le_top)
    exact hAinv_at.comp (0, w₀) havgF_contAt
  have hev_F : Function.uncurry F =ᶠ[𝓝 (0, w₀)] A_inv ∘ avgF := by
    filter_upwards [hUo.mem_nhds h0w₀U] with ⟨t, w⟩ htw
    simp only [Function.uncurry_apply_pair, Function.comp_apply, havgF_eq t w htw,
      (hU_prop htw).2.2.2]
  have hF_at_0w₀ : ContDiffAt ℝ (k + 1 : ℕ) (Function.uncurry F) (0, w₀) :=
    hcomp_inv.congr_of_eventuallyEq hev_F
  -- Transfer `C^(k + 1)` regularity from `(0, w₀)` in charts to `(0, x₀)` on `ℝ × M`.
  have hF_mdiff : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (k + 1 : ℕ)
      (Function.uncurry F) (0, w₀) := by
    have hcd := contMDiffAt_iff_contDiffAt.2 hF_at_0w₀
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcd
    exact hcd
  have hchart_fwd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (k + 1 : ℕ)
      (fun p : ℝ × M ↦ (p.1, φ p.2)) (0, x₀) :=
    ((contMDiffAt_fst (n := ∞)).prodMk ((contMDiffAt_extChartAt : ContMDiffAt I 𝓘(ℝ, E) ∞ φ x₀).comp
      (0, x₀) (contMDiffAt_snd (n := ∞)))).of_le (WithTop.coe_le_coe.2 le_top)
  have hchart_inv : ContMDiffAt 𝓘(ℝ, E) I (k + 1 : ℕ) φ.symm (Function.uncurry F (0, φ x₀)) := by
    change ContMDiffAt 𝓘(ℝ, E) I (k + 1 : ℕ) φ.symm (F 0 w₀)
    rw [hF0]
    exact ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hw₀T)).of_le (WithTop.coe_le_coe.2 le_top)
  have htotal := hchart_inv.comp (0, x₀) (hF_mdiff.comp (0, x₀) hchart_fwd)
  have hev_M : (fun p : ℝ × M ↦ f p.1 p.2) =ᶠ[𝓝 (0, x₀)]
      fun p : ℝ × M ↦ φ.symm (Function.uncurry F (p.1, φ p.2)) := by
    have hcont_f : ContinuousAt (fun p : ℝ × M ↦ f p.1 p.2) (0, x₀) :=
      ContMDiffMap.continuous_eval_manifoldWeakWhitney.continuousAt.comp
        ((hf_cont.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
    have hsrc_M : ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), p.2 ∈ φ.source :=
      continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds x₀)
    have hfsrc_M : ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), f p.1 p.2 ∈ φ.source := by
      refine hcont_f.preimage_mem_nhds ?_
      change φ.source ∈ 𝓝 (f 0 x₀)
      rw [hf₀]
      exact extChartAt_source_mem_nhds x₀
    filter_upwards [hsrc_M, hfsrc_M] with ⟨t, x⟩ hx hfx
    simp only [Function.uncurry_apply_pair, F, φ.left_inv hx, φ.left_inv hfx]
  exact htotal.congr_of_eventuallyEq hev_M

/-- **Bochner–Montgomery theorem for a one-parameter family.** If `f : ℝ → C^∞⟮I, M; I, M⟯` is a
continuous additive family (with `f 0 = id` and `f (s + t) x = f s (f t x)`) in the manifold weak
Whitney `C^∞` topology on a smooth boundaryless manifold modelled on a complete locally compact
normed space, then `(t, x) ↦ f t x` is jointly `C^∞`. -/
theorem contMDiff_of_continuous_weakWhitney_oneParameter
    (f : ℝ → C^∞⟮I, M; I, M⟯) (hf_cont : Continuous f) (hf₀ : f 0 = ContMDiffMap.id)
    (hf_add : ∀ s t x, f (s + t) x = f s (f t x)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ f p.1 p.2) := by
  rw [contMDiff_infty]
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contMDiff_zero_iff]
    exact ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      ((hf_cont.comp continuous_fst).prodMk continuous_snd)
  | succ k ih =>
    intro ⟨t₀, x₀⟩
    have h0 := contMDiffAt_zero_succ_of_continuous_weakWhitney_oneParameter
      f hf_cont hf₀ hf_add k ih (f t₀ x₀)
    have hsub : (fun p : ℝ × M ↦ f p.1 p.2) =
        fun p : ℝ × M ↦ f (p.1 - t₀) (f t₀ p.2) := by
      ext ⟨t, x⟩
      rw [← hf_add, sub_add_cancel]
    rw [hsub]
    have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (k + 1 : ℕ)
        (fun p : ℝ × M ↦ (p.1 - t₀, f t₀ p.2)) (t₀, x₀) :=
      (contMDiffAt_fst.sub contMDiffAt_const).prodMk
        (((f t₀).contMDiff.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt.comp
          (t₀, x₀) contMDiffAt_snd)
    exact h0.comp_of_eq hmap (by simp [sub_self])

end OneParameter

section LieGroup

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffConstSMul I ∞ G M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Bochner–Montgomery theorem.** Let a finite-dimensional real Lie group `G` act on a smooth
boundaryless manifold `M` (modelled on a complete locally compact normed space) by smooth maps.
If `g ↦ (x ↦ g • x)` is continuous into `C^∞⟮I, M; I, M⟯` equipped with the manifold weak Whitney
`C^∞` topology, then the action `G × M → M` is jointly smooth (`ContMDiffSMul IG I ∞ G M`). -/
theorem ContMDiffSMul.of_continuous_manifoldWeakWhitney
    (hg : Continuous (Y := C^∞⟮I, M; I, M⟯) fun g : G ↦
      ⟨fun x : M ↦ g • x, ContMDiffConstSMul.contMDiff_const_smul g⟩) :
    ContMDiffSMul IG I ∞ G M := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let f : G → C^∞⟮I, M; I, M⟯ := fun g ↦
    ⟨fun x : M ↦ g • x, ContMDiffConstSMul.contMDiff_const_smul g⟩
  -- Every one-parameter subgroup acts jointly smoothly.
  have honeParam (X : LeftInvariantDerivation IG G) :
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ lieExp (p.1 • X) • p.2) :=
    contMDiff_of_continuous_weakWhitney_oneParameter
      (fun t ↦ f (lieExp (t • X)))
      (hg.comp (by
        simpa only [oneParameterSubgroup_apply] using
          (contMDiff_oneParameterSubgroup (I := IG) X).continuous))
      (by
        ext x
        simp [f, lieExp_zero, one_smul]
        rfl)
      (fun s t x ↦ by
        have hmul : lieExp ((s + t) • X) = lieExp (s • X) * lieExp (t • X) := by
          rw [← oneParameterSubgroup_apply, ofAdd_add s t,
            map_mul (oneParameterSubgroup X) (Multiplicative.ofAdd s) (Multiplicative.ofAdd t),
            oneParameterSubgroup_apply, oneParameterSubgroup_apply]
        change lieExp ((s + t) • X) • x = lieExp (s • X) • lieExp (t • X) • x
        rw [hmul, mul_smul])
  -- Finite products of one-parameter subgroups act jointly smoothly.
  have : FiniteDimensional ℝ (LeftInvariantDerivation IG G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let d := Module.finrank ℝ (LeftInvariantDerivation IG G)
  let v : Module.Basis (Fin d) ℝ (LeftInvariantDerivation IG G) :=
    Module.finBasis ℝ (LeftInvariantDerivation IG G)
  have hlist (is : List (Fin d)) : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) I ∞
      (fun p : (Fin d → ℝ) × M ↦ ((is.map fun i ↦ lieExp (p.1 i • v i)).prod) • p.2) := by
    induction is with
    | nil =>
      simpa only [List.map_nil, List.prod_nil, one_smul] using
        (contMDiff_snd : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) I ∞ Prod.snd)
    | cons i is ih =>
      simp only [List.map_cons, List.prod_cons, mul_smul]
      have hproj : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : (Fin d → ℝ) × M ↦
            (p.1 i, ((is.map fun j ↦ lieExp (p.1 j • v j)).prod) • p.2)) :=
        ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).contMDiff.comp contMDiff_fst).prodMk ih
      exact (honeParam (v i)).comp hproj
  have hprod : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) I ∞
      (fun p : (Fin d → ℝ) × M ↦ lieExpProd v p.1 • p.2) := by
    simpa only [lieExpProd] using hlist (List.finRange d)
  -- Coordinates of the second kind are a local diffeomorphism at `0 ∈ Fin d → ℝ`.
  have hdim : d = Module.finrank ℝ EG :=
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := IG) (G := G)
      ).toLinearEquiv.finrank_eq
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℝ) IG ∞ (lieExpProd v) 0 :=
    isLocalDiffeomorphAt_lieExpProd v.linearIndependent hdim
  -- Joint smoothness at `(1, x₀)`.
  have h_one (x₀ : M) : ContMDiffAt (IG.prod I) I ∞ (fun p : G × M ↦ p.1 • p.2) (1, x₀) := by
    have hinv_smooth : ContMDiffAt IG 𝓘(ℝ, Fin d → ℝ) ∞ (hloc.localInverse) 1 := by
      have h0 := hloc.contMDiffAt_localInverse
      rwa [lieExpProd_zero] at h0
    have hloc_eq : ∀ᶠ p : G × M in 𝓝 (1, x₀),
        p.1 • p.2 = lieExpProd v (hloc.localInverse p.1) • p.2 := by
      have hev := hloc.localInverse_eventuallyEq_right
      rw [lieExpProd_zero] at hev
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hev] with ⟨g, x⟩ hg_eq
      exact congrArg (· • x) hg_eq.symm
    have hcomp : ContMDiffAt (IG.prod I) I ∞
        (fun p : G × M ↦ lieExpProd v (hloc.localInverse p.1) • p.2) (1, x₀) :=
      (hprod.contMDiffAt (x := (hloc.localInverse 1, x₀))).comp_of_eq
        ((hinv_smooth.comp (1, x₀) contMDiffAt_fst).prodMk contMDiffAt_snd) rfl
    exact hcomp.congr_of_eventuallyEq hloc_eq
  -- Left-translate from `(1, x₀)` to any `(g₀, x₀)`.
  refine ⟨fun ⟨g₀, x₀⟩ ↦ ?_⟩
  have htrans : (fun p : G × M ↦ p.1 • p.2) = fun p : G × M ↦ g₀ • ((g₀⁻¹ * p.1) • p.2) := by
    ext ⟨g, x⟩
    rw [← mul_smul, mul_inv_cancel_left]
  rw [htrans]
  have hL : ContMDiffAt I I ∞ (fun y : M ↦ g₀ • y) ((g₀⁻¹ * g₀) • x₀) :=
    (ContMDiffConstSMul.contMDiff_const_smul g₀).contMDiffAt
  have hpair : ContMDiffAt (IG.prod I) (IG.prod I) ∞
      (fun p : G × M ↦ (g₀⁻¹ * p.1, p.2)) (g₀, x₀) :=
    ((contMDiff_mul_left (a := g₀⁻¹) (g₀)).comp (g₀, x₀) contMDiffAt_fst).prodMk contMDiffAt_snd
  exact hL.comp (g₀, x₀) ((h_one x₀).comp_of_eq hpair (by simp))

end LieGroup

end TauCeti
