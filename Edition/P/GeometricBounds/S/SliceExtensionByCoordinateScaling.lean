/- Reading edition
Rescales coordinates transverse to a fixed first coordinate, obtains uniform weighted
extension bounds, and uses limiting mass estimates to derive the slice extension result.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

namespace slice_extension_of_independent

def scaleCoordinates3 {m : ℕ} (d : Fin m → ℝ) (ξ : ComplexVec m) : ComplexVec m := fun i => (d i : ℂ) * ξ i

lemma inv_scale_scale {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : ComplexVec m) :
    scaleCoordinates3 d⁻¹ (scaleCoordinates3 d ξ) = ξ := by
  funext i; simp [scaleCoordinates3, hd i]

lemma scale_inv_scale {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : ComplexVec m) :
    scaleCoordinates3 d (scaleCoordinates3 d⁻¹ ξ) = ξ := by
  funext i; simp [scaleCoordinates3, hd i]

lemma differentiable_scale {m : ℕ} (d : Fin m → ℝ) : Differentiable ℂ (scaleCoordinates3 d) :=
  differentiable_pi.2 fun i => (differentiable_const _).mul (differentiable_apply i)

def scaleLinearMap {m : ℕ} (d : Fin m → ℝ) : ComplexVec m →ₗ[ℝ] ComplexVec m :=
  LinearMap.pi fun i => (d i • LinearMap.id).comp (LinearMap.proj i)

lemma scaleLinearMap_apply {m : ℕ} (d : Fin m → ℝ) (ξ : ComplexVec m) : scaleLinearMap d ξ = scaleCoordinates3 d ξ := by
  funext i; simp [scaleLinearMap, scaleCoordinates3, Complex.real_smul]

def coordinateScalingHomeomorph {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, d i ≠ 0) : ComplexVec m ≃ₜ ComplexVec m where
  toFun := scaleCoordinates3 d
  invFun := scaleCoordinates3 d⁻¹
  left_inv := inv_scale_scale hd
  right_inv := scale_inv_scale hd
  continuous_toFun := (differentiable_scale d).continuous
  continuous_invFun := (differentiable_scale d⁻¹).continuous

def rescaleProjection {X : Type} {m : ℕ} (U : BranchedDomain X m) (d : Fin m → ℝ) : BranchedDomain X m :=
  ⟨U.Ω, fun x => scaleCoordinates3 d (U.p x),
    MvPolynomial.aeval (fun i => MvPolynomial.C ((d i)⁻¹ : ℂ) * MvPolynomial.X i) U.Δ⟩

def tailScaleFactors (n : ℕ) (δ : ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => δ

lemma tail_scale_ne_zero {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (i : Fin (n + 1)) : tailScaleFactors n δ i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [tailScaleFactors, hδ]

lemma eval_aeval_eq_eval3 {k m : ℕ} (g : Fin k → MvPolynomial (Fin m) ℂ) (P : MvPolynomial (Fin k) ℂ)
    (ξ : ComplexVec m) : MvPolynomial.eval ξ (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval ξ (g j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.eval_X]

lemma eval_scaled_discriminant {X : Type} {m : ℕ} (U : BranchedDomain X m) (d : Fin m → ℝ) (ξ : ComplexVec m) :
    MvPolynomial.eval ξ (rescaleProjection U d).Δ = MvPolynomial.eval (scaleCoordinates3 d⁻¹ ξ) U.Δ := by
  rw [rescaleProjection, eval_aeval_eq_eval3]
  refine congrArg (fun v => MvPolynomial.eval v U.Δ) ?_
  funext i
  simp [scaleCoordinates3]

lemma scaled_fiber_eq {X : Type} {m : ℕ} (U : BranchedDomain X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (ξ : ComplexVec m) : (rescaleProjection U d).stableLead ξ = U.stableLead (scaleCoordinates3 d⁻¹ ξ) := by
  ext x
  simp only [BranchedDomain.stableLead, rescaleProjection, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [← h, inv_scale_scale hd]
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [h, scale_inv_scale hd]

lemma finite_cover_scale {X : Type} [TopologicalSpace X] {m : ℕ} (U : BranchedDomain X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (hU : U.IsFiniteCover) : (rescaleProjection U d).IsFiniteCover := by
  obtain ⟨h0, h1, h2, h3⟩ := hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply h0
    apply MvPolynomial.funext
    intro η
    have := congrArg (MvPolynomial.eval (scaleCoordinates3 d η)) h
    rw [eval_scaled_discriminant, inv_scale_scale hd] at this
    simpa using this
  · intro x hx
    show MvPolynomial.eval (scaleCoordinates3 d (U.p x)) (rescaleProjection U d).Δ ≠ 0
    rw [eval_scaled_discriminant, inv_scale_scale hd]
    exact h1 x hx
  · have := h2.homeomorph_comp (coordinateScalingHomeomorph d hd)
    have hs : {ξ | MvPolynomial.eval ξ (rescaleProjection U d).Δ ≠ 0} =
        (coordinateScalingHomeomorph d hd).symm ⁻¹' {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, mem_preimage, eval_scaled_discriminant]
      rfl
    rw [hs]
    exact this
  · intro ξ
    rw [scaled_fiber_eq U hd]
    exact h3 _

lemma tail_scaled_slice_domain {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (t : ℂ) (δ : ℝ) :
    ((rescaleProjection U (tailScaleFactors n δ)).slice (Pi.single 0 t)).Ω = (U.slice (Pi.single 0 t)).Ω := by
  ext x
  simp [BranchedDomain.slice, rescaleProjection, scaleCoordinates3, tailScaleFactors, Fin.succ_ne_zero]

lemma tail_scaled_slice_proj {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (t : ℂ) (δ : ℝ) (x : X) :
    ((rescaleProjection U (tailScaleFactors n δ)).slice (Pi.single 0 t)).p x =
      scaleCoordinates3 (fun _ => δ) ((U.slice (Pi.single 0 t)).p x) := by
  funext i
  simp [BranchedDomain.slice, rescaleProjection, scaleCoordinates3, tailScaleFactors, Fin.tail]

lemma eval_slice_discriminant {X : Type} {n : ℕ} (V : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1)) (η : ComplexVec n) :
    MvPolynomial.eval η (V.slice a).Δ =
      MvPolynomial.eval (Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η) V.Δ := by
  simp only [BranchedDomain.slice]
  rw [eval_aeval_eq_eval3]
  refine congrArg (fun v => MvPolynomial.eval v V.Δ) ?_
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

lemma tail_scaled_slice_discriminant_ne_zero {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (t : ℂ) {δ : ℝ} (hδ : δ ≠ 0)
    (h : (U.slice (Pi.single 0 t)).Δ ≠ 0) : ((rescaleProjection U (tailScaleFactors n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := by
  intro h0
  apply h
  apply MvPolynomial.funext
  intro η
  have := congrArg (MvPolynomial.eval (scaleCoordinates3 (fun _ => δ) η)) h0
  rw [eval_slice_discriminant, eval_scaled_discriminant] at this
  rw [eval_slice_discriminant]
  simp only [map_zero] at this ⊢
  convert this using 3
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [scaleCoordinates3, tailScaleFactors, Fin.succ_ne_zero]
  · simp [scaleCoordinates3, tailScaleFactors, hδ]

lemma det_scaleLinearMap {m : ℕ} (d : Fin m → ℝ) : LinearMap.det (scaleLinearMap d) = ∏ i, d i ^ 2 := by
  unfold scaleLinearMap
  rw [LinearMap.det_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]

lemma holomorphic_of_scaled_projection {X : Type} [TopologicalSpace X] {m : ℕ} (V W : BranchedDomain X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (hDomEq : W.Ω = V.Ω) (hp : ∀ x, W.p x = scaleCoordinates3 d (V.p x)) {f : X → ℂ}
    (hf : V.IsRegularAlong f) : W.IsRegularAlong f := by
  intro O σ ⟨hO, hStable, hσ⟩
  have hS : V.IsLocalSection (scaleCoordinates3 d ⁻¹' O) (σ ∘ scaleCoordinates3 d) := by
    refine ⟨hO.preimage (differentiable_scale d).continuous,
      hStable.comp (differentiable_scale d).continuous.continuousOn (fun η hη => hη), fun η hη => ?_⟩
    obtain ⟨h1, h2⟩ := hσ _ hη
    refine ⟨hDomEq ▸ h1, ?_⟩
    rw [hp] at h2
    have h3 := congrArg (scaleCoordinates3 d⁻¹) h2
    simpa [Function.comp, inv_scale_scale hd] using h3
  have h := (hf _ _ hS).comp (differentiable_scale d⁻¹).differentiableOn
    (fun ξ hξ => by simpa [Set.mem_preimage, scale_inv_scale hd] using hξ)
  refine h.congr fun ξ _ => ?_
  simp [Function.comp, scale_inv_scale hd]

lemma mass_of_scaled_projection {X : Type} {m : ℕ} (V W : BranchedDomain X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (hDomEq : W.Ω = V.Ω) (hp : ∀ x, W.p x = scaleCoordinates3 d (V.p x)) (g : X → ℝ≥0∞) :
    W.mass2 g = ENNReal.ofReal |(LinearMap.det (scaleLinearMap d⁻¹))⁻¹| * V.mass2 g := by
  have hLeadScale : ∀ ξ, W.stableLead ξ = V.stableLead (scaleCoordinates3 d⁻¹ ξ) := by
    intro ξ; ext x
    simp only [BranchedDomain.stableLead, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hDomEq, hp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, inv_scale_scale hd]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, scale_inv_scale hd]⟩
  have hd' : ∀ i, (d⁻¹) i ≠ 0 := fun i => by simp [hd i]
  have hDetNeZero : LinearMap.det (scaleLinearMap d⁻¹) ≠ 0 := by
    rw [det_scaleLinearMap]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hd' i)
  set Φ : ComplexVec m → ℝ≥0∞ := fun η => ∑' x : V.stableLead η, g x with hΦ
  have h1 : W.mass2 g = ∫⁻ ξ, Φ (scaleCoordinates3 d⁻¹ ξ) := by
    unfold BranchedDomain.mass2; congr 1; funext ξ; rw [hLeadScale ξ]
  have h2 : ∫⁻ ξ, Φ (scaleCoordinates3 d⁻¹ ξ) =
      ∫⁻ η, Φ η ∂(Measure.map (coordinateScalingHomeomorph d⁻¹ hd').toMeasurableEquiv volume) :=
    (lintegral_map_equiv Φ (coordinateScalingHomeomorph d⁻¹ hd').toMeasurableEquiv).symm
  have h3 : Measure.map (coordinateScalingHomeomorph d⁻¹ hd').toMeasurableEquiv (volume : Measure (ComplexVec m)) =
      Measure.map (scaleLinearMap d⁻¹) volume := by
    congr 1
  rw [h1, h2, h3, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hDetNeZero, lintegral_smul_measure,
    smul_eq_mul]
  rfl

lemma det_inv_tail_scale (n : ℕ) (δ : ℝ) :
    LinearMap.det (scaleLinearMap (tailScaleFactors n δ)⁻¹) = LinearMap.det (scaleLinearMap (fun _ : Fin n => δ)⁻¹) := by
  rw [det_scaleLinearMap, det_scaleLinearMap, Fin.prod_univ_succ]
  simp [tailScaleFactors]

variable {X : Type} [TopologicalSpace X] {m : ℕ}

lemma mass_le_liminf_of_tendsto (l : BoxEstimates) {U : BranchedDomain X m} (hU : U.IsFiniteCover) (h : ℕ → X → ℝ≥0∞)
    (hc : ∀ j, ContinuousOn (h j) U.Ω) (H : X → ℝ≥0∞)
    (hH : ∀ x ∈ U.Ω, Tendsto (fun j => h j x) atTop (𝓝 (H x))) :
    U.mass2 H ≤ liminf (fun j => U.mass2 (h j)) atTop := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, -, hWeight26⟩ := hμ
  have hmeas : ∀ j, Measurable (U.Ω.domRestrict (h j)) := fun j => (hc j).domRestrict.measurable
  have hHeightEq : U.Ω.domRestrict H = fun x => liminf (fun j => h j x.1) atTop := by
    funext x; exact ((hH x.1 x.2).liminf_eq).symm
  have hMeasRestrict : Measurable (U.Ω.domRestrict H) := by
    rw [hHeightEq]; exact Measurable.liminf hmeas
  rw [(hWeight26 H hMeasRestrict).2]
  have hj : ∀ j, U.mass2 (h j) = ∫⁻ x, h j x.1 ∂μ := fun j => (hWeight26 _ (hmeas j)).2
  simp_rw [hj]
  have hLiminfEq : (fun x : U.Ω => H x.1) = fun x => liminf (fun j => h j x.1) atTop := hHeightEq
  rw [hLiminfEq]
  exact lintegral_liminf_le' fun j => (hmeas j).aemeasurable

lemma eq_zero_of_weighted_mass_zero (l : BoxEstimates) {U : BranchedDomain X m} (hU : U.IsFiniteCover) (G : X → ℂ) (w : X → ℝ)
    (hG : ContinuousOn G U.Ω) (hw : ContinuousOn w U.Ω) (hw0 : ∀ x ∈ U.Ω, 0 < w x)
    (h : U.mass2 (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) = 0) : ∀ x ∈ U.Ω, G x = 0 := by
  intro x hx
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, hpos, hWeight26⟩ := hμ
  have hContOn : ContinuousOn (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) U.Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hw)
  have hcont := hContOn.domRestrict
  rw [(hWeight26 _ hcont.measurable).2] at h
  have h0 := (lintegral_eq_zero_iff hcont.measurable).1 h
  have h1 := (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 h0
  have hx0 : ENNReal.ofReal (‖G x‖ ^ 2 * w x) = 0 := congrFun h1 ⟨x, hx⟩
  rw [ENNReal.ofReal_eq_zero] at hx0
  have hw1 := hw0 x hx
  have : ‖G x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖G x‖]
  have : ‖G x‖ = 0 := by nlinarith [norm_nonneg (G x)]
  exact norm_eq_zero.1 this

lemma mass_mono {Y : Type} {k : ℕ} (V : BranchedDomain Y k) {g g' : Y → ℝ≥0∞} (h : ∀ x ∈ V.Ω, g x ≤ g' x) :
    V.mass2 g ≤ V.mass2 g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

lemma mass_const_mul {Y : Type} {k : ℕ} (V : BranchedDomain Y k) (a : ℝ≥0∞) (ha : a ≠ ⊤) (g : Y → ℝ≥0∞) :
    V.mass2 (fun x => a * g x) = a * V.mass2 g := by
  unfold BranchedDomain.mass2
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' a _ ha

end slice_extension_of_independent

namespace slice_extension_of_independent

variable {X : Type} [TopologicalSpace X]

lemma det_coordinate_scaling_ne_zero {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) : LinearMap.det (scaleLinearMap d) ≠ 0 := by
  have h : scaleLinearMap d ∘ₗ scaleLinearMap d⁻¹ = LinearMap.id :=
    LinearMap.ext fun ξ => by simp [scaleLinearMap_apply, scale_inv_scale hd]
  intro h0
  have := congrArg LinearMap.det h
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this

lemma norm_sq_nonneg3 {k : ℕ} (v : ComplexVec k) : 0 ≤ normSq2 v := Finset.sum_nonneg fun _ _ => by positivity

lemma cover_alpha_of_coordinates (l : BoxEstimates) {k : ℕ} {U : BranchedDomain X k} (hU : U.IsFiniteCover) : U.IsLogSumOfSquares U.α := by
  refine ⟨k + 1, (Fin.cons (fun _ : X => (1 : ℂ)) (fun (i : Fin k) (x : X) => U.p x i) :
    Fin (k + 1) → X → ℂ), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (l.hData27 k X U hU).1 (MvPolynomial.C 1)
    · simpa using (l.hData27 k X U hU).1 (MvPolynomial.X j)
  · intro x _
    have h : ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (Fin.cons (fun _ : X => (1 : ℂ))
        (fun (i : Fin k) (x : X) => U.p x i) : Fin (k + 1) → X → ℂ) x = 1 + normSq2 (U.p x) := by
      simp [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2, Fin.sum_univ_succ]
    refine ⟨by rw [h]; linarith [norm_sq_nonneg3 (U.p x)], by rw [h]; rfl⟩

def rescaledWeight {n : ℕ} (δ : ℝ) (ξ : ComplexVec (n + 1)) : ℝ := ((1 + normSq2 (scaleCoordinates3 (tailScaleFactors n δ) ξ)) ^ 2)⁻¹

lemma continuous_tail_scale_coord (n : ℕ) (i : Fin (n + 1)) : Continuous fun δ : ℝ => tailScaleFactors n δ i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [tailScaleFactors] using continuous_const
  · simpa [tailScaleFactors] using continuous_id'

lemma continuous_scaled_weight (n : ℕ) : Continuous fun q : ℝ × ComplexVec (n + 1) => rescaledWeight q.1 q.2 := by
  unfold rescaledWeight normSq2 scaleCoordinates3
  refine Continuous.inv₀ ?_ (fun q => ?_)
  · refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).pow 2
    exact ((Complex.continuous_ofReal.comp ((continuous_tail_scale_coord n i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)).norm.pow 2
  · positivity

lemma scaled_weight_zero {n : ℕ} (ξ : ComplexVec (n + 1)) : rescaledWeight 0 ξ = ((1 + ‖ξ 0‖ ^ 2) ^ 2)⁻¹ := by
  unfold rescaledWeight normSq2 scaleCoordinates3
  simp [Fin.sum_univ_succ, tailScaleFactors]

lemma scaled_weight_one {n : ℕ} (ξ : ComplexVec (n + 1)) : rescaledWeight 1 ξ = ((1 + normSq2 ξ) ^ 2)⁻¹ := by
  have : scaleCoordinates3 (tailScaleFactors n 1) ξ = ξ := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [scaleCoordinates3, tailScaleFactors]
  rw [rescaledWeight, this]

lemma scaled_weight_one_le {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ξ : ComplexVec (n + 1)) : rescaledWeight 1 ξ ≤ rescaledWeight δ ξ := by
  rw [scaled_weight_one]; unfold rescaledWeight
  have hle : normSq2 (scaleCoordinates3 (tailScaleFactors n δ) ξ) ≤ normSq2 ξ := by
    unfold normSq2 scaleCoordinates3
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : |tailScaleFactors n δ i| ≤ 1 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [tailScaleFactors]
      · simp [tailScaleFactors, abs_of_nonneg h0, h1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have := sq_nonneg ‖ξ i‖
    have h2 : |tailScaleFactors n δ i| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (tailScaleFactors n δ i)]
    nlinarith
  have := norm_sq_nonneg3 (scaleCoordinates3 (tailScaleFactors n δ) ξ)
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma rescaled_weight_pos {n : ℕ} (δ : ℝ) (ξ : ComplexVec (n + 1)) : 0 < rescaledWeight δ ξ := by
  unfold rescaledWeight; have := norm_sq_nonneg3 (scaleCoordinates3 (tailScaleFactors n δ) ξ)
  positivity

lemma weight_zero_parameter_eq {Y : Type} {k : ℕ} (V : BranchedDomain Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ) (m : ℕ)
    (x : Y) : V.singularPolynomialWeight g 0 m x = ENNReal.ofReal (((1 + normSq2 (V.p x)) ^ m)⁻¹) := by
  unfold BranchedDomain.singularPolynomialWeight
  have := norm_sq_nonneg3 (V.p x)
  rw [neg_zero, ENNReal.rpow_zero, one_mul, ENNReal.ofReal_inv_of_pos (by positivity)]

lemma weight_zero_parameter_le_one {Y : Type} {k : ℕ} (V : BranchedDomain Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ)
    (m : ℕ) (x : Y) : V.singularPolynomialWeight g 0 m x ≤ 1 := by
  rw [weight_zero_parameter_eq]
  have := norm_sq_nonneg3 (V.p x)
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

lemma enorm_sq_mul_ofReal (z : ℂ) (w : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal w = ENNReal.ofReal (‖z‖ ^ 2 * w) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma exp_neg_two_mul_log {a : ℝ} (ha : 0 < a) : Real.exp (-(2 * Real.log a)) = (a ^ 2)⁻¹ := by
  rw [Real.exp_neg, show 2 * Real.log a = Real.log (a ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

lemma exists_uniform_rescaled_l2_extension (x : L2ExtensionFromSlice) {n : ℕ} {U : BranchedDomain X (n + 1)} (t : ℂ) (hU : U.IsFiniteCover)
    (hΔ : (U.slice (Pi.single 0 t)).Δ ≠ 0) (f : X → ℂ) (hf : f ∈ (U.slice (Pi.single 0 t)).bergmanSpaceWithPotential 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F, U.IsRegularAlong F ∧ (∀ x ∉ U.Ω, F x = 0) ∧
      EqOn F f (U.slice (Pi.single 0 t)).Ω ∧
      U.mass2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * rescaledWeight δ (U.p x))) ≤ K := by
  obtain ⟨C, hC⟩ := x n
  obtain ⟨hfh, hfSq, hfm⟩ := hf
  have hSliceMassFinite : (U.slice (Pi.single 0 t)).mass2 (fun x => ‖f x‖ₑ ^ 2) < ⊤ := by
    simpa using hfm
  refine ⟨C * ENNReal.ofReal (1 + normSq2 (Pi.single 0 t : ComplexVec (n + 1))) *
    (U.slice (Pi.single 0 t)).mass2 (fun x => ‖f x‖ₑ ^ 2), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hSliceMassFinite.ne
  intro δ hδ hδ1
  have hd : ∀ i, tailScaleFactors n δ i ≠ 0 := tail_scale_ne_zero hδ.ne'
  have hd' : ∀ _ : Fin n, δ ≠ 0 := fun _ => hδ.ne'
  have hVs : (rescaleProjection U (tailScaleFactors n δ)).IsFiniteCover := finite_cover_scale U hd hU
  have hSliceDeltaNe : ((rescaleProjection U (tailScaleFactors n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := tail_scaled_slice_discriminant_ne_zero U t hδ.ne' hΔ
  have hmem : f ∈ ((rescaleProjection U (tailScaleFactors n δ)).slice (Pi.single 0 t)).weightedBergmanSpace
      (((rescaleProjection U (tailScaleFactors n δ)).slice (Pi.single 0 t)).singularPolynomialWeight (fun i : Empty => i.elim) 0 1) := by
    refine ⟨holomorphic_of_scaled_projection _ _ hd' (tail_scaled_slice_domain U t δ) (tail_scaled_slice_proj U t δ) hfh, ?_, ?_⟩
    · intro x hx; exact hfSq x (by rwa [tail_scaled_slice_domain] at hx)
    · rw [mass_of_scaled_projection (U.slice (Pi.single 0 t)) _ hd' (tail_scaled_slice_domain U t δ) (tail_scaled_slice_proj U t δ)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (mass_mono _ fun x _ => ?_) hSliceMassFinite)
      calc ‖f x‖ₑ ^ 2 *
            ((rescaleProjection U (tailScaleFactors n δ)).slice (Pi.single 0 t)).singularPolynomialWeight (fun i : Empty => i.elim) 0 1 x
          ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact weight_zero_parameter_le_one _ _ _ _
        _ = ‖f x‖ₑ ^ 2 := mul_one _
  obtain ⟨F, hF, hOnSet2, hFBound⟩ := hC X (rescaleProjection U (tailScaleFactors n δ)) (Pi.single 0 t) Empty (fun i => i.elim) 0 1
    hVs hSliceDeltaNe (fun i => i.elim) le_rfl le_rfl f hmem
  refine ⟨F, ?_, hF.2.1, ?_, ?_⟩
  · exact holomorphic_of_scaled_projection (rescaleProjection U (tailScaleFactors n δ)) U (d := (tailScaleFactors n δ)⁻¹) (fun i => inv_ne_zero (hd i)) rfl
      (fun x => (inv_scale_scale hd _).symm) hF.1
  · intro x hx; exact hOnSet2 (by rwa [tail_scaled_slice_domain])
  · rw [mass_of_scaled_projection U (rescaleProjection U (tailScaleFactors n δ)) hd rfl (fun x => rfl),
      mass_of_scaled_projection (U.slice (Pi.single 0 t)) _ hd' (tail_scaled_slice_domain U t δ) (tail_scaled_slice_proj U t δ), det_inv_tail_scale] at hFBound
    have hDetFactorNe : ENNReal.ofReal |(LinearMap.det (scaleLinearMap (fun _ : Fin n => δ)⁻¹))⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero (det_coordinate_scaling_ne_zero fun i => inv_ne_zero (hd' i)))
    have hint : U.mass2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * rescaledWeight δ (U.p x))) =
        U.mass2 (fun x => ‖F x‖ₑ ^ 2 *
          (rescaleProjection U (tailScaleFactors n δ)).singularPolynomialWeight (fun i : Empty => i.elim) 0 (1 + 1) x) := by
      congr 1; funext x; rw [weight_zero_parameter_eq, enorm_sq_mul_ofReal]; rfl
    rw [hint]
    refine (ENNReal.mul_le_mul_iff_right hDetFactorNe ENNReal.ofReal_ne_top).1 (hFBound.trans ?_)
    rw [mul_left_comm]
    gcongr
    refine mass_mono _ fun x _ => ?_
    calc ‖f x‖ₑ ^ 2 * ((rescaleProjection U (tailScaleFactors n δ)).slice (Pi.single 0 t)).singularPolynomialWeight (fun i : Empty => i.elim) 0 1 x
        ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact weight_zero_parameter_le_one _ _ _ _
      _ = ‖f x‖ₑ ^ 2 := mul_one _


lemma weighted_extension_by_rescaling : SliceExtensionOfIndependentExtension := by
  intro l x n X _ U t hU hΔ f hf
  obtain ⟨K, hK, hKBound⟩ := exists_uniform_rescaled_l2_extension x t hU hΔ f hf
  have hδ : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  choose elems5 hCard hF0 hOnSet2 hFinite55 using fun k : ℕ => hKBound _ (hδ k).1 (hδ k).2
  have hpContinuous : ContinuousOn U.p U.Ω := (l.hAddition3 _ X U hU).1
  have hScaleContinuous : ∀ δ, ContinuousOn (fun x => rescaledWeight δ (U.p x)) U.Ω := fun δ =>
    ((continuous_scaled_weight n).comp (continuous_const.prodMk continuous_id)).comp_continuousOn hpContinuous
  let φ : X → ℝ := (2 : ℝ) • U.α
  have hPhiMem : U.IsAdmissibleFunction φ := Submodule.smul_mem _ _ (Submodule.subset_span (cover_alpha_of_coordinates l hU))
  obtain ⟨hfin, -⟩ := (l.chartAux _ X U hU).2 φ hPhiMem
  have hExpEq : ∀ x, Real.exp (-φ x) = rescaledWeight 1 (U.p x) := fun x => by
    have := norm_sq_nonneg3 (U.p x)
    rw [scaled_weight_one]
    exact exp_neg_two_mul_log (by positivity)
  have hWeightContinuous2 : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) U.Ω := by
    simp_rw [hExpEq]; exact ENNReal.continuous_ofReal.comp_continuousOn (hScaleContinuous 1)
  have hSpanSubset : ∀ v ∈ Submodule.span ℂ (U.bergmanSpaceWithPotential φ), v ∈ U.bergmanSpaceWithPotential φ := by
    intro v hvMem
    have h1 := (l.mass _ X U hU).2.1 _ hWeightContinuous2
    have h2 : v ∈ (Submodule.span ℂ (U.weightedBergmanSpace fun x => ENNReal.ofReal (Real.exp (-φ x))) :
      Set (X → ℂ)) := hvMem
    rw [h1] at h2; exact h2
  have hWeightedMassEq : ∀ F : X → ℂ, U.mass2 (fun x => ‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.mass2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * rescaledWeight 1 (U.p x))) := fun F => by
    congr 1; funext x; rw [hExpEq, enorm_sq_mul_ofReal]
  have hMassBound : ∀ (k : ℕ) (F : X → ℂ), U.mass2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * rescaledWeight 1 (U.p x))) ≤
      U.mass2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * rescaledWeight (1 / ((k : ℝ) + 1)) (U.p x))) := fun k F =>
    mass_mono _ fun x _ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (scaled_weight_one_le (hδ k).1.le (hδ k).2 _) (sq_nonneg _))
  have hModPMem : ∀ k, elems5 k ∈ Submodule.span ℂ (U.bergmanSpaceWithPotential φ) := fun k =>
    Submodule.subset_span ⟨hCard k, hF0 k, by
      rw [hWeightedMassEq]; exact lt_of_le_of_lt ((hMassBound k _).trans (hFinite55 k)) hK.lt_top⟩
  let B := Module.finBasis ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential φ))
  let G : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential φ))) → ℂ) → X → ℂ :=
    fun c x => ∑ i, c i * (B i : X → ℂ) x
  have hGCoe : ∀ c, G c = ((B.equivFun.symm c : Submodule.span ℂ (U.bergmanSpaceWithPotential φ)) : X → ℂ) := by
    intro c; funext x; simp [G, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  have hGMem : ∀ c, G c ∈ U.bergmanSpaceWithPotential φ := fun c => hGCoe c ▸ hSpanSubset _ (B.equivFun.symm c).2
  have hGCont : ∀ c, ContinuousOn (G c) U.Ω := fun c =>
    (l.hAddition3 _ X U hU).2.2.2.2.2.1 _ (hGMem c).1
  have hEvalCont : ∀ x, Continuous fun c => G c x := fun x =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hGMassCont : ∀ c δ, ContinuousOn (fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * rescaledWeight δ (U.p x))) U.Ω :=
    fun c δ => ENNReal.continuous_ofReal.comp_continuousOn (((hGCont c).norm.pow 2).mul (hScaleContinuous δ))
  let cF : ℕ → Fin (Module.finrank ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential φ))) → ℂ :=
    fun k => B.equivFun ⟨elems5 k, hModPMem k⟩
  have hGcF : ∀ k, G (cF k) = elems5 k := by intro k; rw [hGCoe]; simp [cF]
  let massFun : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential φ))) → ℂ) → ℝ≥0∞ :=
    fun c => U.mass2 fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * rescaledWeight 1 (U.p x))
  have hUniformBound9 : ∀ k, massFun (cF k) ≤ K := fun k => by
    simp only [massFun]; rw [hGcF]; exact (hMassBound k _).trans (hFinite55 k)
  have hRealSmul : ∀ (r : ℝ) c, massFun ((r : ℂ) • c) = ENNReal.ofReal (r ^ 2) * massFun c := by
    intro r c
    simp only [massFun]
    rw [← mass_const_mul _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have : G ((r : ℂ) • c) x = r * G c x := by
      simp only [G, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  have hGInj : ∀ c, (∀ x ∈ U.Ω, G c x = 0) → c = 0 := by
    intro c hc
    have h0 : G c = 0 := funext fun x => by
      by_cases hx : x ∈ U.Ω
      · exact hc x hx
      · exact (hGMem c).2.1 x hx
    rw [hGCoe] at h0
    have : B.equivFun.symm c = 0 := Subtype.ext h0
    have h3 := congrArg B.equivFun this
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
  have hSphereLower : ∃ lam > (0 : ℝ), ∀ u ∈ sphere (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.bergmanSpaceWithPotential φ))) → ℂ) 1, ENNReal.ofReal lam ≤ massFun u := by
    by_contra hcon
    push Not at hcon
    choose u hu hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨u0, hu0, ψ, hψ, hlim⟩ := (isCompact_sphere _ 1).tendsto_subseq hu
    have hIntegralBound5 := mass_le_liminf_of_tendsto l hU (fun j x => ENNReal.ofReal (‖G (u (ψ j)) x‖ ^ 2 * rescaledWeight 1 (U.p x)))
      (fun j => hGMassCont _ 1) (fun x => ENNReal.ofReal (‖G u0 x‖ ^ 2 * rescaledWeight 1 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((hEvalCont x).tendsto u0).comp hlim).norm.pow 2).mul_const _))
    have hz : massFun u0 = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (f := fun J : ℕ => ENNReal.ofReal (1 / ((J : ℝ) + 1)))
        (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) fun J => ?_
      refine hIntegralBound5.trans (Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_))
      filter_upwards [Filter.eventually_ge_atTop J] with j hj
      refine (hlt (ψ j)).le.trans (ENNReal.ofReal_le_ofReal ?_)
      have : (J : ℝ) ≤ ψ j := by exact_mod_cast hj.trans (hψ.id_le j)
      gcongr
    have h0 := hGInj u0 (eq_zero_of_weighted_mass_zero l hU (G u0) (fun x => rescaledWeight 1 (U.p x)) (hGCont u0) (hScaleContinuous 1)
      (fun x _ => rescaled_weight_pos _ _) hz)
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu0
    exact zero_ne_one hu0
  obtain ⟨lam, hLamPos, hPermAux2⟩ := hSphereLower
  have hBounded : ∀ k, cF k ∈ closedBall (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.bergmanSpaceWithPotential φ))) → ℂ) (Real.sqrt (K.toReal / lam)) := by
    intro k
    rw [mem_closedBall_zero_iff]
    by_cases h0 : cF k = 0
    · rw [h0, norm_zero]; exact Real.sqrt_nonneg _
    have hn : 0 < ‖cF k‖ := norm_pos_iff.2 h0
    have hu : ((‖cF k‖⁻¹ : ℝ) : ℂ) • cF k ∈ sphere (0 : Fin (Module.finrank ℂ
        (Submodule.span ℂ (U.bergmanSpaceWithPotential φ))) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ hn.ne']
    have h1 := (hPermAux2 _ hu).trans_eq (hRealSmul _ _)
    have h2 : ENNReal.ofReal lam ≤ ENNReal.ofReal (‖cF k‖⁻¹ ^ 2 * K.toReal) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]
      gcongr
      exact hUniformBound9 k
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [Real.le_sqrt' hn, le_div_iff₀ hLamPos]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖cF k‖)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul] at h3
    linarith
  obtain ⟨c0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hBounded
  refine ⟨G c0, ⟨(hGMem c0).1, (hGMem c0).2.1, ?_⟩, ?_⟩
  · have hScaleTendsto : ∀ ξ : ComplexVec (n + 1), Tendsto (fun j => rescaledWeight (1 / ((ψ j : ℝ) + 1)) ξ) atTop
        (𝓝 (rescaledWeight 0 ξ)) := fun ξ =>
      (((continuous_scaled_weight n).comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    have hIntegralBound5 := mass_le_liminf_of_tendsto l hU
      (fun j x => ENNReal.ofReal (‖G (cF (ψ j)) x‖ ^ 2 * rescaledWeight (1 / ((ψ j : ℝ) + 1)) (U.p x)))
      (fun j => hGMassCont _ _) (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * rescaledWeight 0 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((hEvalCont x).tendsto c0).comp hlim).norm.pow 2).mul (hScaleTendsto (U.p x))))
    have hle : U.mass2 (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * rescaledWeight 0 (U.p x))) ≤ K :=
      hIntegralBound5.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun j => by
        simp only [hGcF]; exact hFinite55 (ψ j)))
    refine lt_of_eq_of_lt ?_ (hle.trans_lt hK.lt_top)
    congr 1; funext x
    dsimp only
    rw [scaled_weight_zero, ← enorm_sq_mul_ofReal, exp_neg_two_mul_log (by positivity)]
  · intro x hx
    have h1 : Tendsto (fun j => G (cF (ψ j)) x) atTop (𝓝 (G c0 x)) :=
      ((hEvalCont x).tendsto c0).comp hlim
    have h2 : (fun j => G (cF (ψ j)) x) = fun _ => f x := funext fun j => by
      rw [hGcF]; exact hOnSet2 _ hx
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

end slice_extension_of_independent

theorem slice_extension_of_independent : SliceExtensionOfIndependentExtension := by
  open slice_extension_of_independent in exact weighted_extension_by_rescaling

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
