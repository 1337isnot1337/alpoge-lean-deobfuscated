/- Reading edition
Constructs local holomorphic extensions of square-integrable holomorphic functions across
the zero set of a holomorphic function, glues local extensions from a dense subset onto an
open set, and combines them to prove global extension.
-/

import P.GeometricBounds.S.SquareIntegrableRemovableSingularity
import P.GeometricBounds.C.CircleAverageHolomorphy

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace L2RemovableSingularity

variable {n : ℕ} {O : Set (ComplexVec n)} {h f : ComplexVec n → ℂ}

theorem exists_local_l2_extension (hk : Hyperbolic2.holomorphicMeanValueAndMontel) (hO : IsOpen O) (hh : DifferentiableOn ℂ h O)
    (hf : DifferentiableOn ℂ f {z ∈ O | h z ≠ 0}) (hint : ∫⁻ z in {z ∈ O | h z ≠ 0}, ‖f z‖ₑ ^ 2 < ⊤) {ξ : ComplexVec n}
    (hξ : ξ ∈ O) (hNonzero : ∃ᶠ z in 𝓝 ξ, h z ≠ 0) :
    ∃ ρ > (0 : ℝ), ∃ g, DifferentiableOn ℂ g (ball ξ ρ) ∧ EqOn g f (ball ξ ρ ∩ {z ∈ O | h z ≠ 0}) := by
  classical
  obtain ⟨v, ρ, hρ, hDisk⟩ := exists_good_direction hO hh hξ hNonzero
  set S : Set (ComplexVec n) := {z ∈ O | h z ≠ 0} with hS4
  have hS : IsOpen S := hh.continuousOn.isOpen_inter_preimage hO isOpen_ne
  have hg := differentiable_on_circle_average_translate hk hS hf (ξ := ξ) (v := v) (ρ := ρ) fun z hz t ht =>
    ⟨(hDisk z hz).1 t (sphere_subset_ball one_lt_two ht), (hDisk z hz).2 t ht⟩
  refine ⟨ρ, hρ, _, hg, ?_⟩
  have hF : Measurable (S.piecewise f 0) :=
    hf.continuousOn.measurable_piecewise continuousOn_const hS.measurableSet
  have hG : Measurable fun z => ‖S.piecewise f 0 z‖ₑ ^ 2 := hF.enorm.pow_const 2
  have hfin : ∫⁻ z, ‖S.piecewise f 0 z‖ₑ ^ 2 < ⊤ := by
    rw [← lintegral_indicator hS.measurableSet] at hint
    refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hint
    by_cases hz : z ∈ S <;> simp [hz]
  have hU : IsOpen (ball ξ ρ ∩ S) := isOpen_ball.inter hS
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU (hg.continuousOn.mono inter_subset_left)
    (hf.continuousOn.mono inter_subset_right)
  filter_upwards [ae_restrict_mem hU.measurableSet,
    ae_restrict_of_ae (ae_lintegral_line_finite hG hfin v 2)] with z hz hz'
  have hzProp := hDisk z (ball_subset_closedBall hz.1)
  have hη : DifferentiableOn ℂ (fun t : ℂ => h (z + t • v)) (ball 0 2) := hh.comp (by fun_prop) hzProp.1
  have hT : IsOpen {t ∈ ball (0 : ℂ) 2 | h (z + t • v) ≠ 0} :=
    hη.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
  have := circleAverage_eq_center_of_sq_integrable hk (φ := fun t : ℂ => f (z + t • v)) hη hzProp.2 (by simpa using hz.2.2)
    (hf.comp (by fun_prop) fun t ht => ⟨hzProp.1 t ht.1, ht.2⟩) (by
      refine lt_of_le_of_lt ?_ hz'
      refine le_trans (setLIntegral_congr_fun hT.measurableSet fun t ht => ?_).le
        (lintegral_mono_set fun t ht => ht.1)
      rw [piecewise_eq_of_mem S f 0 ⟨hzProp.1 t ht.1, ht.2⟩])
  simpa using this

theorem glue_local_holomorphic_extensions {S : Set (ComplexVec n)} (hO : IsOpen O) (hS : S ⊆ O) (hd : O ⊆ closure S)
    (hl : ∀ ξ ∈ O, ∃ ρ > (0 : ℝ), ∃ g, DifferentiableOn ℂ g (ball ξ ρ) ∧ EqOn g f (ball ξ ρ ∩ S)) :
    ∃ g, DifferentiableOn ℂ g O ∧ EqOn g f S := by
  choose! ρ hρ g hg hgf using hl
  have key : ∀ ξ ∈ O, ∀ ζ ∈ O ∩ ball ξ (ρ ξ), limUnder (𝓝[S] ζ) f = g ξ ζ := by
    intro ξ hξ ζ hζ
    have := mem_closure_iff_nhdsWithin_neBot.1 (hd hζ.1)
    have hb := isOpen_ball.mem_nhds hζ.2
    refine Tendsto.limUnder_eq
      ((((hg ξ hξ).continuousOn.continuousAt hb).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with z h1 h2 using hgf ξ hξ ⟨h1, h2⟩
  refine ⟨fun ζ => limUnder (𝓝[S] ζ) f, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · refine (((hg ξ hξ).differentiableAt (ball_mem_nhds ξ (hρ ξ hξ))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO.mem_nhds hξ, ball_mem_nhds ξ (hρ ξ hξ)] with ζ h1 h2 using key ξ hξ ζ ⟨h1, h2⟩
  · have hm := mem_ball_self (x := ξ) (hρ ξ (hS hξ))
    exact (key ξ (hS hξ) ξ ⟨hS hξ, hm⟩).trans (hgf ξ (hS hξ) ⟨hm, hξ⟩)

end L2RemovableSingularity

theorem l2_removable_singularity : L2ExtensionFromCounting := by
  intro hk n O h f hO hh hd hf hint
  refine L2RemovableSingularity.glue_local_holomorphic_extensions hO (fun z hz => hz.1) hd fun ξ hξ => ?_
  obtain ⟨r, hr, hfin⟩ := hint ξ hξ
  have he : {z ∈ ball ξ r ∩ O | h z ≠ 0} = ball ξ r ∩ {z ∈ O | h z ≠ 0} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, and_assoc]
  obtain ⟨ρ, hρ, g, hg, hgf⟩ := L2RemovableSingularity.exists_local_l2_extension hk.holomorphicDiscAlgebra (isOpen_ball.inter hO)
    (hh.mono inter_subset_right) (f := f) (he ▸ hf.mono inter_subset_right) (he ▸ hfin) ⟨mem_ball_self hr, hξ⟩
    ((mem_closure_iff_frequently.1 (hd hξ)).mono fun z hz => hz.2)
  refine ⟨min ρ r, lt_min hρ hr, g, hg.mono (ball_subset_ball (min_le_left _ _)), fun z hz => hgf ?_⟩
  exact ⟨ball_subset_ball (min_le_left _ _) hz.1, ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2.1⟩, hz.2.2⟩

end ArithmeticCore.MilnorWood2.ChartCover2
