/- Reading edition
Shows continuity of a cover's auxiliary map, finds small tubes around the zero set of an
affine function inside a neighbourhood, and bounds π·ε² against ten-thirds of ε² to
assemble a measure estimate.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace tube_measure_bound

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

theorem continuous_sum_norm_sq2 {m : ℕ} : Continuous fun z : ComplexVec m => normSq2 z := by
  unfold normSq2
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

theorem continuous_alpha_of_continuous_proj {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {m : ℕ}
    (C : MeasuredChart Y m) (hp : Continuous C.p) : Continuous C.α := by
  show Continuous fun x => Real.log (1 + normSq2 (C.p x))
  refine Continuous.log (continuous_const.add (continuous_sum_norm_sq2.comp hp)) fun x => ?_
  have : 0 ≤ normSq2 (C.p x) := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem exists_pos_sublevel_subset_of_zero_set_subset {m : ℕ} (a : ComplexVec (m + 1)) (B N Ω : Set (ComplexVec (m + 1)))
    (hK : IsCompact (closure B)) (hBaseC : closure B ⊆ Ω) (hN : IsOpen N)
    (hZeroMem15 : ∀ z ∈ Ω, affineGraphEquation a z = 0 → z ∈ N) (hcont : Continuous (affineGraphEquation a)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ B ∩ {z | ‖affineGraphEquation a z‖ < ε} ⊆ N := by
  have hK' : IsCompact (closure B \ N) := hK.diff hN
  rcases (closure B \ N).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun z hz => ?_⟩
    by_contra hzNotMem9
    have hz' : z ∈ closure B \ N := ⟨subset_closure hz.1, hzNotMem9⟩
    rw [h] at hz'
    exact hz'
  · obtain ⟨z0, hz0Mem, hz0Min⟩ := hK'.exists_isMinOn h hcont.norm.continuousOn
    have hpos : 0 < ‖affineGraphEquation a z0‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hz0Mem.2 (hZeroMem15 z0 (hBaseC hz0Mem.1) h0)
    refine ⟨min ‖affineGraphEquation a z0‖ 1, lt_min hpos one_pos, min_le_right _ _, fun z hz => ?_⟩
    by_contra hzNotMem9
    have hm : ‖affineGraphEquation a z0‖ ≤ ‖affineGraphEquation a z‖ :=
      isMinOn_iff.mp hz0Min z ⟨subset_closure hz.1, hzNotMem9⟩
    have hlt : ‖affineGraphEquation a z‖ < ‖affineGraphEquation a z0‖ := lt_of_lt_of_le hz.2 (min_le_left _ _)
    exact absurd hm (not_le.mpr hlt)

theorem pi_sq_mul_three_le_ten (ε : ℝ) :
    ENNReal.ofReal (Real.pi * ε ^ 2) * 3 ≤ ENNReal.ofReal (ε ^ 2) * 10 := by
  have h1 : ENNReal.ofReal (Real.pi * ε ^ 2 * 3) = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 := by
    rw [ENNReal.ofReal_mul (p := Real.pi * ε ^ 2) (q := 3) (by positivity), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (ε ^ 2 * 10) = ENNReal.ofReal (ε ^ 2) * 10 := by
    rw [ENNReal.ofReal_mul (p := ε ^ 2) (q := 10) (by positivity), ENNReal.ofReal_ofNat]
  rw [← h1, ← h2]
  apply ENNReal.ofReal_le_ofReal
  have hπ : Real.pi < 10 / 3 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  nlinarith [hπ, sq_nonneg ε]

theorem uniform_extension_estimate : DeriveRelativelyCompactExtension := by
  intro hGerm hSmooth _ movesTo_of_imaginary_part hExists12
  obtain ⟨c, hc⟩ := hExists12
  refine ⟨10 * c, ?_⟩
  intro n Y _ _ C a B φ f M hC hB hBc hBaseC hφ hf hM
  have hCGood : C.ChartProperties := hGerm.germ (n + 1) Y C hC
  have hSubBase : B ⊆ C.base := subset_closure.trans hBaseC
  have hφc : ContinuousOn φ C.domain4 := (hCGood.smooth ℝ φ hφ.1).1
  have hContSum : ContinuousOn (φ + C.α) C.domain4 :=
    hφc.add (continuous_alpha_of_continuous_proj C hC.cont).continuousOn
  obtain ⟨N, g, hOpenInter, hScalarAux, hRestrict14, hg, hgf, hLastSpec⟩ := movesTo_of_imaginary_part n Y C a (φ + C.α) f hC hContSum hf
  have hell : Continuous (affineGraphEquation a) :=
    continuous_iff_continuousAt.2 fun z => ((hSmooth n a).1 z).1.continuousAt
  obtain ⟨ε, hε, hEpsProp, hSSub⟩ := exists_pos_sublevel_subset_of_zero_set_subset a B N C.base hBc hBaseC hOpenInter hRestrict14 hell
  set S := B ∩ {z | ‖affineGraphEquation a z‖ < ε} with hS
  have hSo : IsOpen S := hB.1.inter (isOpen_lt hell.norm continuous_const)
  have hSSubBase : S ⊆ C.base := hSSub.trans hScalarAux
  have hCB : (C.restrict2 B).Good := hCGood.restrict B hB.1 hSubBase
  have hCS : (C.restrict2 S).Good := hCGood.restrict S hSo hSSubBase
  have hRestrictN : (C.restrict2 N).Good := hCGood.restrict N hOpenInter hScalarAux
  have hGerm5 : (C.restrict2 N).ChartProperties := hGerm.germ (n + 1) Y (C.restrict2 N) hRestrictN
  have hMass3 : (C.restrict2 S).CoverMeasureFacts := hGerm.mass (n + 1) Y (C.restrict2 S) hCS
  have hgCont : ContinuousOn g (C.restrict2 N).domain4 :=
    (hGerm5.smooth ℂ g (hGerm5.holomorphic_criterion g hg).1).1
  have hwc : ContinuousOn (wt g (φ + C.α)) (C.restrict2 S).domain4 := by
    have hsub : (C.restrict2 S).domain4 ⊆ (C.restrict2 N).domain4 := fun x hx => hSSub hx
    have hDomainSub : (C.restrict2 S).domain4 ⊆ C.domain4 := fun x hx => hSSubBase hx
    unfold wt
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((hgCont.mono hsub).norm.pow 2).mul (hContSum.mono hDomainSub).neg.rexp)
  have hIntegralBound : ∫⁻ x in (C.restrict2 B).p ⁻¹' ((C.restrict2 B).base ∩ {z | ‖affineGraphEquation a z‖ < ε}),
      wt g (φ + (C.restrict2 B).α) x ∂(C.restrict2 B).μ ≤
        ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by
    have := hC.borel
    have hMeasurable : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
    have hμ : ((C.restrict2 B).μ).restrict
        ((C.restrict2 B).p ⁻¹' ((C.restrict2 B).base ∩ {z | ‖affineGraphEquation a z‖ < ε})) =
          (C.restrict2 S).μ := by
      show (C.μ.restrict (C.p ⁻¹' B)).restrict (C.p ⁻¹' S) = C.μ.restrict (C.p ⁻¹' S)
      rw [Measure.restrict_restrict hMeasurable, inter_eq_left.2 (preimage_mono inter_subset_left)]
    rw [hμ]
    refine (hMass3.fibre _ hwc).trans_le ?_
    calc ∫⁻ ξ in (C.restrict2 S).base, ∑' x : (C.restrict2 S).p ⁻¹' {ξ}, wt g (φ + C.α) x
        ≤ ∫⁻ ξ in S, 3 * ∑' x : C.p ⁻¹' {affineGraph a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          setLIntegral_mono' hSo.measurableSet fun ξ hξ => hLastSpec ξ (hSSub hξ)
      _ ≤ ∫⁻ ξ in {z | ‖affineGraphEquation a z‖ < ε},
            3 * ∑' x : C.p ⁻¹' {affineGraph a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          lintegral_mono_set inter_subset_right
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) *
            ∫⁻ η, 3 * ∑' x : C.p ⁻¹' {affineGraph a η}, wt f (φ + C.α) x :=
          (hSmooth n a).2.2 (fun η => 3 * ∑' x : C.p ⁻¹' {affineGraph a η}, wt f (φ + C.α) x) ε
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * C.sliceMass a (wt f (φ + C.α))) :=
          congrArg (fun t => ENNReal.ofReal (Real.pi * ε ^ 2) * t)
            (lintegral_const_mul' 3 _ (by norm_num))
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * M) := by gcongr
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 * M := by ring
      _ ≤ ENNReal.ofReal (ε ^ 2) * 10 * M := mul_le_mul_of_nonneg_right (pi_sq_mul_three_le_ten ε) zero_le
      _ = ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  have hPhiRestrict : (C.restrict2 B).IsSmoothPlurisubharmonic φ :=
    ⟨fun x hx => hφ.1 x (hSubBase hx), fun x hx v => hφ.2 x (hSubBase hx) v⟩
  have hgRestrict : ((C.restrict2 B).restrict2 ((C.restrict2 B).base ∩ {z | ‖affineGraphEquation a z‖ < ε})).IsRegularAlong g :=
    fun x hx => hg x (hSSub hx)
  obtain ⟨F, hF, hFg, hFSpec11⟩ :=
    hc n Y (C.restrict2 B) a φ g ε (10 * M) hCB hB hPhiRestrict hε hEpsProp hgRestrict hIntegralBound
  refine ⟨F, hF, fun x hxB hx0 => (hFg x hxB hx0).trans (hgf x (hSubBase hxB) hx0), ?_⟩
  calc ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ
      = ∫⁻ x, wt F (φ + 2 • (C.restrict2 B).α) x ∂(C.restrict2 B).μ := rfl
    _ ≤ c * ENNReal.ofReal (1 + normSq2 a) * ((10 * M : ℝ≥0) : ℝ≥0∞) := hFSpec11
    _ = ((10 * c : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + normSq2 a) * M := by push_cast; ring

end tube_measure_bound

theorem tube_measure_bound : DeriveRelativelyCompactExtension := by
  exact _root_.ArithmeticCore.MilnorWood2.TensorValuationExtension.tube_measure_bound.uniform_extension_estimate

end ArithmeticCore.MilnorWood2.TensorValuationExtension
