/- Reading edition
Proves local determinant nonvanishing and existence of local holomorphic roots of a
function, then glues them into a covering manifold carrying a global root.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.B.BranchedRootCoverConstruction

set_option autoImplicit false

open Filter Topology Set

namespace ProjectiveVarieties2.OperatorModel
namespace rootCoveringExists
variable {n a : ℕ} {Z : KahlerManifold n} {Γ : Z.M → ℂ}

theorem nz (hP : powerFunctionLocalFacts) (h : IsCoverDatum a Z Γ) {c : ComplexChart n Z.M} (hc : IsHolomorphicChart c) {x : Z.M} (hx : x ∈ c.source) :
    (toMatrix5 (toP c (c x))).det ≠ 0 := fun h0 =>
  ((hP n a Z Γ h).1 c x hc hx).2.1 (by rw [valid4, h0, zero_pow h.1.ne', zero_mul])

theorem exists_local_root_continuous (hP : powerFunctionLocalFacts) (h : IsCoverDatum a Z Γ) {c : ComplexChart n Z.M} (hc : IsHolomorphicChart c) {x : Z.M} (hx : x ∈ c.source) {ζ : ℂ}
    (hζ : ζ ^ a = Γ x) : ∃ (V : Set Z.M) (s : Z.M → ℂ), IsOpen V ∧ x ∈ V ∧ s x = ζ ∧ (∀ x', s x' ^ a = Γ x') ∧
      (∀ x' ∈ V, ContinuousAt (fun x'' => (toMatrix5 (toP (chartAt (E n) x') (chartAt (E n) x' x''))).det * s x'') x') ∧
      IsHolomorphicNear (chartDensity s c) (c x) := by
  classical
  have L := (hP n a Z Γ h).1
  obtain ⟨r, hRZero, hRDiff, hRPow⟩ := (L c x hc hx).2.2.2 ((toMatrix5 (toP c (c x))).det * ζ)
    (by rw [mul_pow, hζ, valid4, c.left_inv hx])
  have rh' : ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ r z := hRDiff
  have hsrc : ∀ᶠ x' in 𝓝 x, x' ∈ c.source := c.open_source.mem_nhds hx
  have hNear : ∀ᶠ x' in 𝓝 x, x' ∈ c.source ∧ DifferentiableAt ℂ r (c x') ∧ r (c x') ^ a = valid4 a Γ c (c x') :=
    hsrc.and ((c.continuousAt hx).eventually (rh'.and hRPow))
  obtain ⟨V, hV, hVo, hVx⟩ := eventually_nhds_iff.1 hNear
  choose ρ hρ using fun x' => IsAlgClosed.exists_pow_nat_eq (Γ x') h.1
  obtain ⟨s, hs1, hsSpec⟩ : ∃ s : Z.M → ℂ, (∀ x' ∈ V, s x' = r (c x') / (toMatrix5 (toP c (c x'))).det) ∧
      ∀ x', x' ∉ V → s x' = ρ x' :=
    ⟨fun x' => if x' ∈ V then r (c x') / (toMatrix5 (toP c (c x'))).det else ρ x', fun x' h' => if_pos h',
      fun x' h' => if_neg h'⟩
  have hs : ∀ x' ∈ V, (toMatrix5 (toP c (c x'))).det * s x' = r (c x') := fun x' h' => by
    rw [hs1 x' h', mul_comm]; exact div_mul_cancel₀ _ (nz hP h hc (hV x' h').1)
  refine ⟨V, s, hVo, hVx, mul_left_cancel₀ (nz hP h hc hx) ((hs x hVx).trans hRZero), fun x' => ?_, fun x' h' => ?_, ?_⟩
  · by_cases h' : x' ∈ V
    · refine mul_left_cancel₀ (pow_ne_zero a (nz hP h hc (hV x' h').1)) ?_
      rw [← mul_pow, hs x' h', (hV x' h').2.2, valid4, c.left_inv (hV x' h').1]
    · rw [hsSpec x' h', hρ]
  · obtain ⟨c', hc', hx', e⟩ : ∃ c' : ComplexChart n Z.M, IsHolomorphicChart c' ∧ x' ∈ c'.source ∧ chartAt (E n) x' = c' :=
      ⟨_, Z.holomorphic x', mem_chart_source _ x', rfl⟩
    rw [e]
    have h0 : ∀ᶠ z in 𝓝 (c' x'), DifferentiableAt ℂ (fun y => (toMatrix5 (translateWitt c' c y)).det) z :=
      ((L c' x' hc' hx').2.2.1 c hc (hV x' h').1).2
    have h1 : ContinuousAt (fun x'' => r (c x'')) x' :=
      ContinuousAt.comp (g := r) (hV x' h').2.1.continuousAt (c.continuousAt (hV x' h').1)
    have h2 : ContinuousAt (fun x'' => (toMatrix5 (translateWitt c' c (c' x''))).det) x' :=
      ContinuousAt.comp (g := fun y => (toMatrix5 (translateWitt c' c y)).det) h0.self_of_nhds.continuousAt (c'.continuousAt hx')
    have h3 : ContinuousAt (fun x'' => r (c x'') * (toMatrix5 (translateWitt c' c (c' x''))).det) x' := h1.mul h2
    refine h3.congr ?_
    filter_upwards [hVo.mem_nhds h', c'.open_source.mem_nhds hx'] with x'' h4 h5
    rw [((L c' x'' hc' h5).2.2.1 c hc (hV x'' h4).1).1, ← hs x'' h4]; ring
  · have h1 : ∀ᶠ z in 𝓝 (c x), chartDensity s c z = r z := by
      have h0 : V ∈ 𝓝 (c.symm (c x)) := by rw [c.left_inv hx]; exact hVo.mem_nhds hVx
      have h2 : ∀ᶠ z in 𝓝 (c x), c.symm z ∈ V := (c.continuousAt_symm (c.map_source hx)).preimage_mem_nhds h0
      filter_upwards [h2, c.open_target.mem_nhds (c.map_source hx)] with z h3 h4
      have h5 := hs _ h3
      rw [c.right_inv h4] at h5
      exact h5
    show ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ (chartDensity s c) z
    filter_upwards [rh', h1.eventually_nhds] with z h2 h3
    exact h2.congr_of_eventuallyEq h3

theorem exists_cyclic_cover {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (E n) Y] (π : Y → Z.M)
    (Ω : Y → ℂ) (e : Y → OpenPartialHomeomorph Y Z.M) (e1 : ∀ y, ⇑(e y) = π) (e2 : ∀ y, y ∈ (e y).source)
    (hChartInv2 : ∀ y x, π ((e y).symm x) = x)
    (hChartDensity : ∀ y, IsHolomorphicNear (chartDensity (Ω ∘ (e y).symm) (chartAt (E n) (π y))) (chartAt (E n) (π y) (π y)))
    (hch : ∀ y : Y, chartAt (E n) y = (e y).trans (chartAt (E n) (π y))) (h : IsCoverDatum a Z Γ)
    (hPow12 : ∀ y, Ω y ^ a = Γ (π y)) (hbij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ) :
    ∃ (Y : KahlerManifold n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), IsCyclicCover a Z Γ Y π Ω := by
  have hap : ∀ y (c : ComplexChart n Z.M) y', (e y).trans c y' = c (π y') := fun y c y' => by
    show c (e y y') = c (π y')
    rw [e1]
  have hsrc : ∀ y (c : ComplexChart n Z.M) y', y' ∈ ((e y).trans c).source ↔ y' ∈ (e y).source ∧ π y' ∈ c.source :=
    fun y c y' => by rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
  have hsy : ∀ y (c : ComplexChart n Z.M) z, π (((e y).trans c).symm z) = c.symm z := fun y c z => hChartInv2 y (c.symm z)
  have hcomp : ∀ y y' (c c' : ComplexChart n Z.M), ⇑((e y').trans c') ∘ ⇑((e y).trans c).symm = ⇑c' ∘ ⇑c.symm :=
    fun y y' c c' => funext fun z => by rw [Function.comp_apply, hap, hsy, Function.comp_apply]
  have hToPTrans : ∀ y (c : ComplexChart n Z.M) z, toP ((e y).trans c : ComplexChart n Y) z = toP c z := fun y c z => by
    unfold toP translateWitt
    rw [hch, hcomp, hsy]
  have hHolomorphic : ∀ y (c : ComplexChart n Z.M), IsHolomorphicChart c → IsHolomorphicChart ((e y).trans c : ComplexChart n Y) := fun y c hc hy2 y' hy' => by
    rw [hch] at hy' ⊢
    rw [hcomp, hcomp, hap, hap]
    exact hc (π hy2) (π y') ⟨((hsrc _ _ _).1 hy'.1).2, ((hsrc _ _ _).1 hy'.2).2⟩
  have holomorphic : ∀ y : Y, IsHolomorphicChart (chartAt (E n) y) := fun y => by rw [hch]; exact hHolomorphic y _ (Z.holomorphic (π y))
  have distancePotential : ∀ y : Y, ∃ (c : ComplexChart n Y) (θ : E n → Fin n → ℂ), IsHolomorphicChart c ∧ y ∈ c.source ∧
      IsLocalKahlerPrimitive (chartMetric (fun y => Z.g (π y)) c) θ (c y) := fun y => by
    obtain ⟨c, θ, h1, h2, h3⟩ := Z.distancePotential (π y)
    refine ⟨(e y).trans c, θ, hHolomorphic y c h1, (hsrc _ _ _).2 ⟨e2 y, h2⟩, ?_⟩
    have h4 : chartMetric (fun y => Z.g (π y)) ((e y).trans c : ComplexChart n Y) = chartMetric Z.g c := funext fun z => by
      unfold chartMetric
      rw [hToPTrans]
      exact congrArg (fun x => pull (toP c z) (Z.g x)) (hsy y c z)
    rw [h4, hap]; exact h3
  have top : IsLocallyHolomorphic (n := n) Ω := fun y => by
    refine ⟨(e y).trans (chartAt (E n) (π y)), hHolomorphic y _ (Z.holomorphic (π y)), (hsrc _ _ _).2 ⟨e2 y, mem_chart_source _ _⟩, ?_⟩
    have h4 : chartDensity Ω ((e y).trans (chartAt (E n) (π y)) : ComplexChart n Y) =
        chartDensity (Ω ∘ (e y).symm) (chartAt (E n) (π y)) := funext fun z => by
      unfold chartDensity
      rw [hToPTrans]
      rfl
    rw [h4, hap]; exact hChartDensity y
  have up : ∀ y y' : Y, y' ∈ (chartAt (E n) y).source →
      π y' ∈ (chartAt (E n) (π y)).source ∧ chartAt (E n) y y' = chartAt (E n) (π y) (π y') := fun y y' hy' => by
    rw [hch] at hy' ⊢
    exact ⟨((hsrc _ _ _).1 hy').2, hap _ _ _⟩
  exact ⟨{ M := Y, holomorphic := holomorphic, g := fun y => Z.g (π y), pos := fun y => Z.pos _, distancePotential := distancePotential }, π, Ω,
    ⟨h, up, fun _ => rfl, top, hPow12, hbij⟩⟩

end rootCoveringExists

theorem root_covering_exists : ChartAnalysisLaws → powerFunctionLocalFacts → CyclicCoversExist := by
  intro _ hP n a Z Γ h
  obtain ⟨Y, t, π, Ω, h2, hc, hPow12, hbij, he⟩ := rootCoveringExists.exists_root_cover h.1 Γ (fun x => (h.2 x).1)
    (fun x x' => (toMatrix5 (toP (chartAt (E n) x) (chartAt (E n) x x'))).det)
    (fun x => Eventually.mono (chart_source_mem_nhds (E n) x) fun x' hx' => rootCoveringExists.nz hP h (Z.holomorphic x) hx')
    (fun x s => IsHolomorphicNear (chartDensity s (chartAt (E n) x)) (chartAt (E n) x x))
    (fun x ζ hζ => rootCoveringExists.exists_local_root_continuous hP h (Z.holomorphic x) (mem_chart_source _ x) hζ)
  choose e e1 e2 hChartInv2 hChartDensity using he
  letI ch : ChartedSpace (E n) Y :=
    { atlas := range fun y => (e y).trans (chartAt (E n) (π y))
      chartAt := fun y => (e y).trans (chartAt (E n) (π y))
      mem_chart_source := fun y => by
        rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
        exact ⟨e2 y, mem_chart_source _ _⟩
      chart_mem_atlas := fun y => mem_range_self y }
  exact rootCoveringExists.exists_cyclic_cover π Ω e e1 e2 hChartInv2 hChartDensity (fun _ => rfl) h hPow12 hbij

end ProjectiveVarieties2.OperatorModel
