/- Reading edition
Proves basic lemmas on charts pulled back along a homeomorphism and on pulled-back
sections, then combines them to show models transfer along suitably smooth homeomorphisms
with preserved pairing.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.L.LocalIntegralComparisonByCover

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel
namespace harmonicTransfer
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Z₀ Z : KahlerManifold n}

theorem pullChart_apply (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexChart n Z.M) (x : Z₀.M) : pullbackChart Φ c x = c (Φ x) := rfl

theorem mem_pullChart_source {Φ : Z₀.M ≃ₜ Z.M} {c : ComplexChart n Z.M} {x : Z₀.M} : x ∈ (pullbackChart Φ c).source ↔ Φ x ∈ c.source := by
  simp [pullbackChart]

theorem pullChart_target (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexChart n Z.M) : (pullbackChart Φ c).target = c.target := by
  simp [pullbackChart]

theorem transition_pullback_charts_eq (Φ : Z₀.M ≃ₜ Z.M) (c c' : ComplexChart n Z.M) (y : E n) : translateWitt (pullbackChart Φ c) (pullbackChart Φ c') y = translateWitt c c' y := by
  have e : (pullbackChart Φ c') ∘ (pullbackChart Φ c).symm = c' ∘ c.symm := by
    funext z
    change c' (Φ (Φ.symm (c.symm z))) = c' (c.symm z)
    rw [Φ.apply_symm_apply]
  unfold translateWitt
  rw [e]

theorem pullChart_image_preimage (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexChart n Z.M) (B : Set Z.M) : pullbackChart Φ c '' (Φ ⁻¹' B) = c '' B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ x, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Φ.symm z, ?_, ?_⟩
    · rw [Set.mem_preimage, Φ.apply_symm_apply]
      exact hz
    · rw [pullChart_apply, Φ.apply_symm_apply]

def pullbackSection (G : FormFiberModel n V) (Φ : Z₀.M ≃ₜ Z.M) (u : Z.M → V) (x : Z₀.M) : V :=
  G.Γ (fromChartDeriv (pullbackChart Φ (chartAt (E n) (Φ x))) (pullbackChart Φ (chartAt (E n) (Φ x)) x)) (u (Φ x))

theorem exists_finite_compact_chart_cover (H : ChartAnalysisLaws) (Z : KahlerManifold n) : ∃ (m : ℕ) (c : Fin m → ComplexChart n Z.M) (A : Fin m → Set (E n)),
    (∀ l, IsOrientedSmoothChart (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) ∧ ∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l := by
  obtain ⟨m, c, A, χ, hp⟩ : ∃ (m : ℕ) (c : Fin m → ComplexChart n Z.M) (A : Fin m → Set (E n)) (χ : Fin m → E n → ℝ),
      IsSquarePartitionOfUnity Z c A χ := by
    obtain ⟨m, x, A, χ, hp, -⟩ := H.SmoothBump.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
      fun x => ⟨Z.holomorphic x, mem_chart_source _ _, univ_mem⟩
    exact ⟨m, _, A, χ, hp⟩
  refine ⟨m, c, A, fun l => ⟨((H.D1 n Z).1 _ (hp.holomorphic l)).1, (hp.test l).1, hp.sub l⟩, fun z => ?_⟩
  by_contra hn
  have e : ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) z = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hz : z ∈ (c l).source
    · have h0 : χ l (c l z) = 0 := (hp.test l).2.2 _ fun hA => hn ⟨l, hz, hA⟩
      rw [Set.indicator_of_mem hz, h0]
      norm_num
    · exact Set.indicator_of_notMem hz _
  exact zero_ne_one (e.symm.trans (hp.sum z))

variable [FiniteDimensional ℂ V]

theorem rep_pullSection_eq (H : ChartAnalysisLaws) (G : FormFiberModel n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : PullbackChartsSmooth Φ) (u : Z.M → V) {c : ComplexChart n Z.M} (hc : IsOrientedSmoothChart c)
    {y : E n} (hy : y ∈ c.target) : G.rep (pullbackSection G Φ u) (pullbackChart Φ c) y = G.rep u c y := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, Φ x ∈ c.source ∧ y = c (Φ x) :=
    ⟨Φ.symm (c.symm y), by rw [Φ.apply_symm_apply]; exact c.map_target hy, by rw [Φ.apply_symm_apply, c.right_inv hy]⟩
  have h1 : IsOrientedSmoothChart (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.holomorphic (Φ x))).1
  have b := ((H.seriesInput n Z₀ Z Φ).1 hΦ).2
  have m1 : x ∈ (pullbackChart Φ (chartAt (E n) (Φ x))).source := mem_pullChart_source.2 (mem_chart_source _ _)
  have e1 := (((H.D2 n V G Z₀).1 (pullbackSection G Φ u) x).2 _ (b c hc) (mem_pullChart_source.2 hx)).2 _ (hΦ (Φ x)) m1
  have e2 := (((H.D2 n V G Z).1 u (Φ x)).2 c hc hx).2 _ h1 (mem_chart_source _ _)
  have hRepEq : G.rep (pullbackSection G Φ u) (pullbackChart Φ (chartAt (E n) (Φ x))) (pullbackChart Φ (chartAt (E n) (Φ x)) x) = u (Φ x) := by
    have i := ((H.D1 n Z₀).2.2.1 _ (hΦ (Φ x)) _ ((pullbackChart Φ (chartAt (E n) (Φ x))).map_source m1)).2.1
    have g := H.G2 n V G
    unfold FormFiberModel.rep
    rw [(pullbackChart Φ (chartAt (E n) (Φ x))).left_inv m1]
    unfold pullbackSection
    change (G.Γ _ * G.Γ _) (u (Φ x)) = _
    rw [← g.2.1, i, g.1]
    rfl
  rw [hRepEq, transition_pullback_charts_eq, pullChart_apply] at e1
  rw [e1, e2, ((H.D2 n V G Z).1 u (Φ x)).1]

theorem smooth_rep_pullSection (H : ChartAnalysisLaws) (G : FormFiberModel n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : PullbackChartsSmooth Φ) {u : Z.M → V} (hu : IsLocallySmoothRep (G.rep u)) :
    IsLocallySmoothRep (G.rep (pullbackSection G Φ u)) := by
  refine (H.D2 n V G Z₀).2.1 _ fun x => ⟨pullbackChart Φ (chartAt (E n) (Φ x)), hΦ _, mem_pullChart_source.2 (mem_chart_source _ _), ?_⟩
  have h1 : IsOrientedSmoothChart (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.holomorphic (Φ x))).1
  have hy : chartAt (E n) (Φ x) (Φ x) ∈ (chartAt (E n) (Φ x)).target := mem_chart_target _ _
  rw [pullChart_apply]
  refine (((H.D2 n V G Z).2.2.1 u hu).2 _ h1 _ hy).1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E n) (Φ x)).open_target.mem_nhds hy] with y hy' using rep_pullSection_eq H G hΦ u h1 hy'

theorem exists_pullback_preserving_pairing (H : ChartAnalysisLaws) (G : FormFiberModel n V) (K₀ : SectionHilbertModel G Z₀) (K : SectionHilbertModel G Z) (Φ : Z₀.M ≃ₜ Z.M) (hΦ : PullbackChartsSmooth Φ) :
    ∃ e, SectionsTransport K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v := by
  have hRepProp : ∀ s, IsLocallySmoothRep (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have hRep : ∀ s, IsLocallySmoothRep (G.rep (K₀.ι s)) := fun s => (K₀.range _).1 ⟨s, rfl⟩
  have b := ((H.seriesInput n Z₀ Z Φ).1 hΦ).2
  choose f hf using fun s => (K₀.range _).2 (smooth_rep_pullSection H G hΦ (hRepProp s))
  have r : ∀ s (c : ComplexChart n Z.M), IsOrientedSmoothChart c → ∀ y ∈ c.target, G.rep (K₀.ι (f s)) (pullbackChart Φ c) y = G.rep (K.ι s) c y :=
    fun s c hc y hy => by rw [hf]; exact rep_pullSection_eq H G hΦ _ hc hy
  have fa : ∀ s t, f (s + t) = f s + f t := fun s t => K₀.inj (by
    rw [map_add K₀.ι, hf, hf, hf, map_add K.ι]
    funext x
    simp only [pullbackSection, Pi.add_apply, map_add])
  have fs : ∀ (a : ℂ) s, f (a • s) = a • f s := fun a s => K₀.inj (by
    rw [map_smul K₀.ι, hf, hf, map_smul K.ι]
    funext x
    simp only [pullbackSection, Pi.smul_apply, map_smul])
  obtain ⟨m, c, A, hA, hAProp⟩ := exists_finite_compact_chart_cover H Z
  obtain ⟨C, hC⟩ := (H.PointwiseNormEstimates n V G Z₀ K₀).2.2.2.1 m (fun l => pullbackChart Φ (c l)) A
    (fun l => ⟨b _ (hA l).1, (hA l).2.1, (hA l).2.2.trans (pullChart_target Φ (c l)).ge⟩)
    fun x => (hAProp (Φ x)).imp fun l h => ⟨mem_pullChart_source.2 h.1, h.2⟩
  choose D hDNonneg12 hD using fun l => (H.PointwiseNormEstimates n V G Z K).2.2.1 (c l) (A l) (hA l).1 (hA l).2.1 (hA l).2.2
  have hfBound : ∀ s, ‖f s‖ ≤ Real.sqrt (|C| * ∑ l, D l) * ‖s‖ := fun s => by
    refine le_sqrt_mul_of_sq_le_sum (norm_nonneg s) (fun l => integral_nonneg fun y => sq_nonneg _) hDNonneg12 (hC (f s)) fun l => ?_
    refine le_of_eq_of_le (setIntegral_congr_of_open_superset (c l).open_target (hA l).2.2 fun y hy => ?_) (hD l s).1
    exact congrArg (fun w => ‖w‖ ^ 2) (r s (c l) (hA l).1 y hy)
  refine ⟨LinearMap.mkContinuous ⟨⟨f, fa⟩, fs⟩ _ hfBound, fun c hc s y hy => r s c hc y hy, fun u v => ?_⟩
  change K₀.P.Q (f u) (f v) = K.P.Q u v
  have p₀ := (H.CompactUniformBounds n V G Z₀).1 _ _ (hRep (f u)) (hRep (f v))
  have p := (H.CompactUniformBounds n V G Z).1 _ _ (hRepProp u) (hRepProp v)
  have v₀ := K₀.exists_measure_of_chart_densities.1
  have v₁ := K.exists_measure_of_chart_densities.1
  refine ((H.PointwiseActionOperators n V G Z₀ K₀).2.2.2.2.2.2.2.1 _ _).trans (Eq.trans ?_ ((H.PointwiseActionOperators n V G Z K).2.2.2.2.2.2.2.1 _ _).symm)
  refine integral_eq_of_local_setIntegral_eq K₀.μ K.μ Φ Φ.continuous (fun l => (c l).source) (fun l => (c l).open_source)
    (fun z => (hAProp z).imp fun l h => h.1) p₀.1 p.1 fun l B hB hB2 => ?_
  refine (p₀.2 _ K₀.exists_measure_of_chart_densities (pullbackChart Φ (c l)) (b _ (hA l).1) (Φ ⁻¹' B) (fun x hx => mem_pullChart_source.2 (hB hx)) (Φ.continuous.measurable hB2)).trans
    (Eq.trans ?_ (p.2 _ K.exists_measure_of_chart_densities (c l) (hA l).1 B hB hB2).symm)
  rw [pullChart_image_preimage]
  refine setIntegral_congr_of_open_superset (c l).open_target ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (c l).map_source (hB hz)
  · rw [r u _ (hA l).1 y hy, r v _ (hA l).1 y hy]

end harmonicTransfer

theorem modelPullback_of_hypotheses : ChartAnalysisLaws → TransportIsometryExists := fun H _ _ _ _ _ G _ K _ K₀ Φ hΦ => harmonicTransfer.exists_pullback_preserving_pairing H G K₀ K Φ hΦ

end ProjectiveVarieties2.OperatorModel
