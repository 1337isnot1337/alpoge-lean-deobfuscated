/- Reading edition
Combines theta height estimates, normalization, nondegeneracy and rationality data into
theta model data, then into height upper bounds for abelian varieties, optionally together
with regular model existence and independence.
-/

module
public import P.AbelianHeights.L.LocalHeightBoundsAtLevel
public import P.AbelianHeights.A.AbelianHeightBoundAssembly
public import P.AbelianHeights.G.GaloisDiscriminantBound
public import P.AbelianHeights.R.RootDiscriminantBoundUnderRamification
public import P.AbelianHeights.T.TorsionHeightFromDiscriminant
public import P.AbelianHeights.R.RelativeHeightConductorBound
public import P.AbelianHeights.T.ThetaRealizationAnalyticCompatibility
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open NumberField Module

def ThetaNondegeneracyLevel (L : ℕ → ℕ) (δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < b g M ∧ thetaNullDetLowerBound g M (b g M) ∧ uniformDegreeBound g M hM (δ g M) ∧
      thetaCoordsSeparatePoints g M hM

theorem theta_height_bound_combine {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {C₂ : ℕ → ℕ → ℕ → ℝ} (h₁ : thetaHeightBoundWith M₁ C₁) (h₂ : ThetaModelHeightBound L C₂) :
    faltingsHeightBoundWith (fun g n => M₁ g n * L g) (fun g n M d => C₁ g n M d + ⌈C₂ g M d⌉₊) := by
  intro g n
  obtain ⟨hp₁, h₁'⟩ := h₁ g n
  obtain ⟨hp₂, h₂'⟩ := h₂ g
  refine ⟨Nat.mul_pos hp₁ hp₂, fun M hM hdvd d τ hτ K _ _ i y hd hy hζ hAux F _ _ ρ hρ m hm => ?_⟩
  have a₁ := h₁' M hM ((dvd_mul_right _ _).trans hdvd) d τ hτ K i y hd hy
  have a₂ := h₂' M hM ((dvd_mul_left _ _).trans hdvd) d τ hτ K i y hd hy hζ hAux F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hc := Nat.le_ceil (C₂ g M d)
  push_cast
  linarith

theorem has_theta_model_data_of_parts {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hP : HasQuarticRefNormalization L₁ N) (hT : ThetaNondegeneracyLevel L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → constantFunctionsRational g M hM) :
    HasThetaModelData (fun g => L₁ g * L₂ g * R g) N δ b := by
  intro g
  obtain ⟨hp₁, h₁⟩ := hP g
  obtain ⟨hp₂, h₂⟩ := hT g
  refine ⟨Nat.mul_pos (Nat.mul_pos hp₁ hp₂) (hR g), fun M hM hdvd => ?_⟩
  have d₁ : L₁ g ∣ M := (Dvd.intro (L₂ g * R g) (by ring)).trans hdvd
  have d₂ : L₂ g ∣ M := (Dvd.intro (L₁ g * R g) (by ring)).trans hdvd
  have d₃ : R g ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨hN, hGridEval⟩ := h₁ M hM d₁
  obtain ⟨hb, hSetAux, hScoreBound, hPairs⟩ := h₂ M hM d₂
  exact ⟨hN, hb, hGridEval, hSetAux, hC g M hM d₃, hScoreBound, hPairs⟩


theorem theta_model_height_bound_of_data {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hIn : HasThetaModelData L N δ b) :
    ThetaModelHeightBound (fun g => L g * L g) (thetaHeightConstant N δ b) :=
  combined_level_bound_of_algebraicity L L N δ b hIn (fun g => (hIn g).1) fun g M hM hd =>
    level_structure_transfer g M hM ((hIn g).2 M hM hd).2.2.2.2.1

theorem theta_height_with_model_data {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hθ : thetaHeightBoundWith M₁ C₁) (hIn : HasThetaModelData L N δ b) :
    faltingsHeightBoundWith (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈thetaHeightConstant N δ b g M d⌉₊) :=
  theta_height_bound_combine hθ (theta_model_height_bound_of_data hIn)

theorem height_upper_bound_of_model_data {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : thetaHeightBoundWith M₁ C₁)
    (hIn : HasThetaModelData L N δ b) (hD : TorsionFieldConstruction D) (hb : ThetaRatioFunctionExpansion)
    (hgen : FunctionsAreThetaRatios) (hBase61 : uniformizationHitsOpens) :
    HeightUpperBound2 (heightBoundConstant (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈thetaHeightConstant N δ b g M d⌉₊) D discriminantErrorTerm) := by
  have h₅ : integralElementsConstant := integral_mem_range_algebraMap
  have hDomain := affine_chart_criteria_reduction complex_affine_sections_domain
    (complex_affine_trdeg_reduction complex_affine_sections_domain function_field_trdeg_le_dim)
    (local_sections_invertible_derivative holomorphic_hasStrictFDeriv
      exists_section_detecting_tangent)
  have hDenseAux := chart_properties_of_parts hBase61 function_field_local_holomorphic
    (section_separation_holds hBase61)
    (uniformization_linear_relation (section_values_linear_independent hDomain))
  exact height_bound_assembly2 _ _ _ _ (theta_height_with_model_data hθ hIn) hD
    (theta_representation_assembly theta_differentiable_line thetaIdeal_isPrime
      baseCoord_not_mem_thetaIdeal hDenseAux hb hgen h₅)
    (relHeight_baseChange_of_parts rel_height_base_change_of_parts differential_model_base_change
      sum_embeddings_baseChange
      (finLogNormSum_baseChange finLogNorm_base_change_scale local_sum_base_change))
    discriminant_bound_instance h₅
    (assemble_theta_ideal_definition theta_differentiable_line thetaIdeal_homogeneous hDenseAux
      hb h₅)

theorem height_upper_bound_of_parts {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : thetaHeightBoundWith M₁ C₁)
    (hP : HasQuarticRefNormalization L₁ N) (hT : ThetaNondegeneracyLevel L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → constantFunctionsRational g M hM)
    (hD : TorsionFieldConstruction D) (hb : ThetaRatioFunctionExpansion) (hgen : FunctionsAreThetaRatios)
    (hBase61 : uniformizationHitsOpens) :
    HeightUpperBound2 (heightBoundConstant
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈thetaHeightConstant N δ b g M d⌉₊) D discriminantErrorTerm) :=
  height_upper_bound_of_model_data hθ (has_theta_model_data_of_parts hP hT hR hC) hD hb hgen hBase61

theorem torsion_field_height_bound {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : thetaHeightBoundWith M₁ C₁) (hA : TorsionFieldThetaConstruction D) :
    TorsionFieldHeightBound (fun g n => 8 * M₁ (8 * g) n) D
      (torsionHeightConstant C₁ D fun D _ => discriminantFactorialTerm D) :=
  torsion_field_height_bound_factorial torsion_height_from_discriminant root_discriminant_bound_holds hθ hA

def HeightBoundWithRegularModels (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  HeightUpperBound2 C ∧ existsRegularModelFiniteHeight ∧ regularModelHeightIndependent

theorem height_bound_with_regular_models {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ}
    (hθ : thetaHeightBoundWith M₁ C₁) (hP : HasQuarticRefNormalization L₁ N) (hT : ThetaNondegeneracyLevel L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → constantFunctionsRational g M hM)
    (hD : TorsionFieldConstruction D) (hb : ThetaRatioFunctionExpansion) (hgen : FunctionsAreThetaRatios)
    (hBase61 : uniformizationHitsOpens) (hMidInput : existsRegularModelFiniteHeight) (hLocalSpec17 : regularModelHeightIndependent) :
    HeightBoundWithRegularModels (heightBoundConstant
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈thetaHeightConstant N δ b g M d⌉₊) D discriminantErrorTerm) :=
  ⟨height_upper_bound_of_parts hθ hP hT hR hC hD hb hgen hBase61, hMidInput, hLocalSpec17⟩

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
