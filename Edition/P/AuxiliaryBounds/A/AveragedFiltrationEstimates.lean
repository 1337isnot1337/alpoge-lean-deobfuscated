/- Reading edition
For a nondegenerate pair of residue-valued maps and a measurable window set, establishes
finite degree, generic fibre identification, an exact squared norm, degree and averaged
Gram bounds, and a pairing estimate for the averaged filtration.
-/

module
public import P.AuxiliaryBounds.C.ConeWindowAveraging
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.C.ConeMixingProfilesAndEnergy
public import P.AuxiliaryBounds.P.ProjectiveFiltrationOfPairedCones
public import P.Auxiliary.M.MetricConeGramBasics
public import P.AuxiliaryBounds.T.TowerCutDecomposition
public import P.AuxiliaryBounds.T.TorusLogInnerIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.CutDecomposition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem averaged_filtration_hasFiniteDegree (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) : (averagedProjectiveFiltration S n N U m E₁ E₂).HasFiniteDegree2 := by
  unfold averagedProjectiveFiltration hEval6
  exact (projective_limit_condition p _ _).fin.smul _

theorem averaged_filtration_genericFiber (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (averagedProjectiveFiltration S n N U m E₁ E₂).eval2 (embed2 (K := PrimeFieldClosure p) p s) =
      pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have hCardNe2 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold averagedProjectiveFiltration
  rw [ProjectiveFiltration.eval_smul_of_ne_zero, filtration_generic_fiber_eq, cone_sum_window_eq_scaled S hW hU hUI hm hk hE s, smul_smul, inv_mul_cancel₀ hCardNe2, one_smul]

theorem norm_averaged_filtration_sq (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) :
    norm2 (averagedProjectiveFiltration S n N U m E₁ E₂) ^ 2 = (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  rw [← ProjectiveFiltration.normFromZero_genericFiber _ (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))), averaged_filtration_genericFiber S hW hU hUI hm hk hE,
    StepProfiles.norm_sq_partial_cone_eq S hU hUI hm hk hE]

theorem avg_gram_le_gram_averaged (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) (r : W.M.F) :
    (N.card : ℝ)⁻¹ * ∑ w ∈ N, pairing2 r (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) ≤ pairing2 (ProjectiveFiltration.constantLift _ r) (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  unfold averagedProjectiveFiltration
  rw [inner_smul_right2]
  have h := sum_gram_le_constant_lift N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) r
  have h' : ∑ w ∈ N, pairing2 r (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) =
      ∑ w ∈ N, pairing2 (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) r :=
    Finset.sum_congr rfl fun w _ => inner_comm _ _
  rw [h']
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem averaged_filtration_degree_le (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) : (averagedProjectiveFiltration S n N U m E₁ E₂).degree4 ≤ (1 - 2 * (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have third_joint_of_generation_and_bounds := StepProfiles.degree_projFiltration_eq_sum S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := StepProfiles.norm_sq_projFiltration_eq S hW hU hUI hm hk hE
  have hDegreeEq7 : (averagedProjectiveFiltration S n N U m E₁ E₂).degree4 = (N.card : ℝ)⁻¹ * (hEval6 N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v)).degree4 := by
    simp [averagedProjectiveFiltration, ProjectiveFiltration.degree4, ProjectiveFiltration.extended_degree_smul, ENNReal.toReal_mul]
  have hc : ∑ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) ((fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) v) (hEval6 N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v)) ≤
      ∑ _v ∈ N, (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U)) :=
    Finset.sum_le_sum fun v _ => StepProfiles.localPairing_projFiltration_eq S hW hU hUI hm hk hE v
  rw [Finset.sum_const, nsmul_eq_mul] at hc
  rw [hDegreeEq7, third_joint_of_generation_and_bounds, hn]
  calc (N.card : ℝ)⁻¹ * (∑ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) ((fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) v) (hEval6 N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v)) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (indicatorWeight U) (indicatorWeight U)))
      ≤ (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U))) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (indicatorWeight U) (indicatorWeight U))) := by
        gcongr
    _ = (1 - 2 * (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
        field_simp
        ring

theorem sum_localPairing_lower_bound (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U) - (1 - 2 * (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U) ≤
      ∑ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (θ v • pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) (averagedProjectiveFiltration S n N U m E₁ E₂) - (averagedProjectiveFiltration S n N U m E₁ E₂).degree4 := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have third_joint_of_generation_and_bounds := StepProfiles.degree_projFiltration_eq_sum S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := StepProfiles.norm_sq_projFiltration_eq S hW hU hUI hm hk hE
  have hDegreeEq7 : (averagedProjectiveFiltration S n N U m E₁ E₂).degree4 = (N.card : ℝ)⁻¹ * (hEval6 N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v)).degree4 := by
    simp [averagedProjectiveFiltration, ProjectiveFiltration.degree4, ProjectiveFiltration.extended_degree_smul, ENNReal.toReal_mul]
  have hcon : ∀ v, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (θ v • (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) v) (averagedProjectiveFiltration S n N U m E₁ E₂) =
      (N.card : ℝ)⁻¹ * ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (θ v • (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) v) (hEval6 N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v)) := by
    intro v
    unfold averagedProjectiveFiltration
    rw [ProjectiveFiltration.local_pairing_smul_right]
    push_cast
    rfl
  have key : ∀ v ∈ N, (θ v : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U))) -
      ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U)) - ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) ((fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) v) (hEval6 N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v))) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (θ v • (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) v) (hEval6 N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v)) := by
    intro v hWitness
    have hc := StepProfiles.localPairing_projFiltration_eq S hW hU hUI hm hk hE v
    have hThetaLeOne : (θ v : ℝ) ≤ 1 := by exact_mod_cast hθ v hWitness
    have hThetaNonneg : (0 : ℝ) ≤ θ v := (θ v).2
    have hFiltration := ProjectiveFiltration.local_pairing_concave (hEval6 N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v)) (embed2 (K := PrimeFieldClosure p) p v) 0 ((fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) v) (θ v) ⟨hThetaNonneg, hThetaLeOne⟩
    beta_reduce at hFiltration
    rw [ProjectiveFiltration.local_pairing_zero_left, MetricCone.MetricCone2.geodesic_zero_left _ (hθ v hWitness)] at hFiltration
    nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [hcon, ← Finset.mul_sum]
  rw [hDegreeEq7, third_joint_of_generation_and_bounds, hn]
  have e1 : (N.card : ℝ)⁻¹ * ((∑ v ∈ N, (θ v : ℝ)) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U)))) = (∑ v ∈ N, (θ v : ℝ)) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U)) := by
    field_simp
  have e2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U)))) - (N.card : ℝ)⁻¹ * ((N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (indicatorWeight U) (indicatorWeight U))) =
      (1 - 2 * (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
    field_simp
    ring
  have hm' := mul_le_mul_of_nonneg_left hsum hε
  nlinarith [e1, e2, hm']

theorem gram_profileCone_le_filtrationScore (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsDecreasingProfile n (a v))
    (hc : ∀ v, IsDecreasingProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < positiveWeightExcess N (a - c) m μ) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep (pair2 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s : OnePoint (ZMod p)) :
    pairing2 (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s)
             (pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
        (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂
          y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  classical
  have hCardNe2 : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hInvMul : (N.card : ℝ)⁻¹ * N.card = 1 := inv_mul_cancel₀ hCardNe2
  have hAux := StepProfiles.inv_card_le_one hk
  have hb := StepProfiles.isDecreasingProfile_step hU hUI hm 1 le_rfl (StepProfiles.prefixProfile_succ_apply (U := U) m)
  have he := StepProfiles.isDecreasingProfile_step hU hUI hm 0 zero_le (StepProfiles.prefixProfile_apply (U := U) m)
  have hBounds := StepProfiles.two_step_indicator_mono (StepProfiles.prefixProfile_apply (U := U) m) (StepProfiles.prefixProfile_succ_apply (U := U) m)
    le_rfl zero_le
  have hmeas := StepProfiles.torusConjugate_measurable_le hU hUI
  set κ := weightInner p (indicatorWeight U) (indicatorWeight U) with hκ
  have hFiltrationAll : ∀ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (min (ω v) 1 • pairedCone S n (prefixProfile (m + 1) (indicatorWeight U))
        (prefixProfile m (indicatorWeight U)) E₁ E₂ v) (averagedProjectiveFiltration S n N U m E₁ E₂) +
      ((∑ i ∈ Finset.range m, (weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) + weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (weightInner p (ZeroEstimates.cut2 p (a v m)) (indicatorWeight U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * weightInner p (ZeroEstimates.cut2 p (c v m)) (indicatorWeight U)) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (averagedProjectiveFiltration S n N U m E₁ E₂) := by
    intro v hWitness
    obtain ⟨ha', hc', hSum, hsa, hRest⟩ := layeredDigitSum_extract_window hU hUI hm (ha v) (hc v) (hac v) (hω v hWitness)
    set θ := min (ω v) 1 with hθ
    set a' := a v - θ • prefixProfile (m + 1) (indicatorWeight U) with haPrimeDef
    set c' := c v - θ • prefixProfile m (indicatorWeight U) with hcPrimeEq
    have hThetaLeOne : θ ≤ 1 := min_le_right _ _
    have hTheta2 : IsDecreasingProfile n (θ • prefixProfile (m + 1) (indicatorWeight U)) := isDecreasingProfile_smul_tower hU hUI hm hThetaLeOne
    have hThetaM : IsDecreasingProfile n (θ • prefixProfile m (indicatorWeight U)) := isDecreasingProfile_smul_tower hU hUI hm.le hThetaLeOne
    have hx : pairedCone S n (a v) (c v) E₁ E₂ v =
        θ • pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v ⊞₂ pairedCone S n a' c' E₁ E₂ v := by
      conv_lhs => rw [← hsa, ← hRest]
      rw [projectiveForm_add_profiles S hTheta2 ha' hThetaM hc' hE, pairCombination_smul S hb he θ hE]
    have hy0 : 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ (y v)) (averagedProjectiveFiltration S n N U m E₁ E₂) := by
      have h := avg_gram_le_gram_averaged S hW hU hUI hm hk hE (y v)
      have h0 : ∑ w ∈ N, pairing2 (y v) (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          rw [inner_comm]
          exact gram_eq_zero_of_indep hDataZ (polar_fixed_pairCombination S hb he hE w).1 (polar_fixed_pairCombination S hb he hE w).2 (hy v hWitness)
      rw [h0, mul_zero] at h
      exact h
    have hX := avg_gram_le_gram_averaged S hW hU hUI hm hk hE (pairedCone S n a' c' E₁ E₂ v)
    have hP := gram_projectiveForm_same S ha' hb hc' he hSum (fun i μ _ => hBounds i μ) hE v
    have hQ : ∀ w, w ≠ v → pairing2 (pairedCone S n a' c' E₁ E₂ v) (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) =
        blockMinGram p n a' (prefixProfile m (indicatorWeight U)) + blockMinGram p n c' (prefixProfile (m + 1) (indicatorWeight U)) :=
      fun w hw => gram_projectiveForm_distinct S ha' hb hc' he hSum (fun i μ _ => hBounds i μ) hE (Ne.symm hw)
    have hsum : ∑ w ∈ N, pairing2 (pairedCone S n a' c' E₁ E₂ v) (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) =
        (blockMinGram p n a' (prefixProfile (m + 1) (indicatorWeight U)) + blockMinGram p n c' (prefixProfile m (indicatorWeight U))) +
          ((N.card : ℝ) - 1) * (blockMinGram p n a' (prefixProfile m (indicatorWeight U)) + blockMinGram p n c' (prefixProfile (m + 1) (indicatorWeight U))) := by
      have hsplit : ∀ w ∈ N, pairing2 (pairedCone S n a' c' E₁ E₂ v) (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) =
          (blockMinGram p n a' (prefixProfile m (indicatorWeight U)) + blockMinGram p n c' (prefixProfile (m + 1) (indicatorWeight U))) +
            (if w = v then (blockMinGram p n a' (prefixProfile (m + 1) (indicatorWeight U)) + blockMinGram p n c' (prefixProfile m (indicatorWeight U))) -
              (blockMinGram p n a' (prefixProfile m (indicatorWeight U)) + blockMinGram p n c' (prefixProfile (m + 1) (indicatorWeight U))) else 0) := by
        intro w _
        by_cases hwv : w = v
        · subst hwv; rw [if_pos rfl, hP]; ring
        · rw [if_neg hwv, hQ w hwv, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' N v, if_pos hWitness]
      ring
    have hAOne := blockMinGram_tower_eq hUI hm a' 1 (StepProfiles.prefixProfile_succ_apply (U := U) m)
    have hAZero := blockMinGram_tower_eq hUI hm a' 0 (StepProfiles.prefixProfile_apply (U := U) m)
    have hCOne := blockMinGram_tower_eq hUI hm c' 1 (StepProfiles.prefixProfile_succ_apply (U := U) m)
    have hCZero := blockMinGram_tower_eq hUI hm c' 0 (StepProfiles.prefixProfile_apply (U := U) m)
    have hADecomp : ∀ i, a v i = (θ • prefixProfile (m + 1) (indicatorWeight U)) i + a' i := fun i => by
      conv_lhs => rw [← hsa]
      rfl
    have hCDecomp : ∀ i, c v i = (θ • prefixProfile m (indicatorWeight U)) i + c' i := fun i => by
      conv_lhs => rw [← hRest]
      rfl
    have hLogA : ∀ i, i ≤ m → weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) = weightInner p (ZeroEstimates.cut2 p (a' i)) (indicatorWeight U) + θ * κ := by
      intro i hi
      refine logInner_cut_decomp hU hUI (ha'.1 i) ⟨ha'.2.1.choose, fun μ => ha'.2.1.choose_spec i μ⟩ θ ?_
      rw [hADecomp i, Pi.smul_apply]
      unfold prefixProfile
      rw [if_pos (by omega)]
    have hLogC : ∀ i, i < m → weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U) = weightInner p (ZeroEstimates.cut2 p (c' i)) (indicatorWeight U) + θ * κ := by
      intro i hi
      refine logInner_cut_decomp hU hUI (hc'.1 i) ⟨hc'.2.1.choose, fun μ => hc'.2.1.choose_spec i μ⟩ θ ?_
      rw [hCDecomp i, Pi.smul_apply]
      unfold prefixProfile
      rw [if_pos hi]
    have hCm : c v m = c' m := by
      rw [hCDecomp m]
      simp [prefixProfile]
    have hSumA : ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (a' i)) (indicatorWeight U) =
        ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => hLogA i (Finset.mem_range.1 hi).le, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hSumC : ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (c' i)) (indicatorWeight U) =
        ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => hLogC i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hBase := hLogA m le_rfl
    rw [hCm] at *
    have h1 := ProjectiveFiltration.local_pairing_add_limit_le (averagedProjectiveFiltration S n N U m E₁ E₂) (embed2 (K := PrimeFieldClosure p) p v) (pairedCone S n (a v) (c v) E₁ E₂ v) (y v)
    have h2 := ProjectiveFiltration.local_pairing_add_limit_le (averagedProjectiveFiltration S n N U m E₁ E₂) (embed2 (K := PrimeFieldClosure p) p v)
      (θ • pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) (pairedCone S n a' c' E₁ E₂ v)
    rw [← hx] at h2
    rw [hsum, hAOne, hAZero, hCOne, hCZero, hSumA, hSumC] at hX
    rw [Finset.sum_add_distrib]
    push_cast at hX ⊢
    have key : (N.card : ℝ)⁻¹ * (((∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) - m * θ * κ) +
        1 * weightInner p (ZeroEstimates.cut2 p (a' m)) (indicatorWeight U) + (∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U) - m * θ * κ + 0 * weightInner p (ZeroEstimates.cut2 p (c' m)) (indicatorWeight U))) +
        ((N.card : ℝ) - 1) * ((∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) - m * θ * κ + 0 * weightInner p (ZeroEstimates.cut2 p (a' m)) (indicatorWeight U)) +
          (∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U) - m * θ * κ + 1 * weightInner p (ZeroEstimates.cut2 p (c' m)) (indicatorWeight U)))) =
        ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) + ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U) -
          2 * m * θ * κ + (N.card : ℝ)⁻¹ * (weightInner p (ZeroEstimates.cut2 p (a v m)) (indicatorWeight U) - θ * κ) +
          (1 - (N.card : ℝ)⁻¹) * weightInner p (ZeroEstimates.cut2 p (c' m)) (indicatorWeight U) := by
      rw [hBase]
      linear_combination (∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) +
        ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U) - 2 * m * θ * κ + weightInner p (ZeroEstimates.cut2 p (c' m)) (indicatorWeight U)) * hInvMul
    linarith
  have hMapFilt : ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => pairedCone S n (a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
        (c (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂
          y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (averagedProjectiveFiltration S n N U m E₁ E₂) =
      ∑ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (pairedCone S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (averagedProjectiveFiltration S n N U m E₁ E₂) -
        (averagedProjectiveFiltration S n N U m E₁ E₂).degree4 := by
    unfold ProjectiveFiltration.filtrationScore
    rw [Finset.sum_map]
    simp only [ImportedGap.invFun_projective_embedding]
  have hcon := sum_localPairing_lower_bound S hW hU hUI hm hk hE (fun v => min (ω v) 1) (fun v _ => min_le_right _ _)
  have hSumLe := Finset.sum_le_sum hFiltrationAll
  rw [Finset.sum_add_distrib] at hSumLe
  have hA := isDecreasingProfile_upperMix hW ha hc hac (N := N)
  have hC := isDecreasingProfile_lowerMix hW ha hc hac (N := N)
  have hCA : ∀ i, ∀ μ ∈ admissibleInterval p, lowerProjectiveProfile N a c i μ ≤ upperProjectiveProfile N a c i μ := fun i μ hμ => (lowerMix_upperMix_interlace hW ha hc hac i μ hμ).1
  have hComplementWeight := StepProfiles.isDecreasingProfile_step hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (StepProfiles.complementaryLayerProfile_apply (U := U) m _)
  have hInvCardWeight := StepProfiles.isDecreasingProfile_step hU hUI hm (N.card : ℝ≥0)⁻¹ hAux (StepProfiles.partialLayerProfile_apply (U := U) m _)
  have hWeightsCombined := StepProfiles.two_step_indicator_mono (StepProfiles.partialLayerProfile_apply (U := U) m (N.card : ℝ≥0)⁻¹) (StepProfiles.complementaryLayerProfile_apply (U := U) m _)
    le_rfl (StepProfiles.inv_card_le_one_sub hk)
  rw [gram_projectiveForm_same S hA hComplementWeight hC hInvCardWeight hCA (fun i μ _ => hWeightsCombined i μ) hE s,
    blockMinGram_tower_eq hUI hm _ _ (StepProfiles.complementaryLayerProfile_apply m _), blockMinGram_tower_eq hUI hm _ _ (StepProfiles.partialLayerProfile_apply m _), hMapFilt,
    NNReal.coe_sub hAux]
  have htA : ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (upperProjectiveProfile N a c i)) (indicatorWeight U) +
      ∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (lowerProjectiveProfile N a c i)) (indicatorWeight U) =
      ∑ v ∈ N, ∑ i ∈ Finset.range m, (weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) + weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => log_inner_upper_add_lower hW hU hUI ha hc hac i
  have hLogInnerSum : weightInner p (ZeroEstimates.cut2 p (upperProjectiveProfile N a c m)) (indicatorWeight U) + weightInner p (ZeroEstimates.cut2 p (lowerProjectiveProfile N a c m)) (indicatorWeight U) =
      ∑ v ∈ N, weightInner p (ZeroEstimates.cut2 p (a v m)) (indicatorWeight U) + ∑ v ∈ N, weightInner p (ZeroEstimates.cut2 p (c v m)) (indicatorWeight U) := by
    rw [log_inner_upper_add_lower (N := N) hW hU hUI ha hc hac m, Finset.sum_add_distrib]
  have hConstraint := log_inner_balance_identity hU hUI ha hc hac ω hω hg
  beta_reduce at hcon
  have hR : ∑ v ∈ N, ((∑ i ∈ Finset.range m, (weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) + weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (weightInner p (ZeroEstimates.cut2 p (a v m)) (indicatorWeight U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * weightInner p (ZeroEstimates.cut2 p (c v m)) (indicatorWeight U)) =
      (∑ v ∈ N, ∑ i ∈ Finset.range m, (weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) + weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, weightInner p (ZeroEstimates.cut2 p (a v m)) (indicatorWeight U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, weightInner p (ZeroEstimates.cut2 p (c v m)) (indicatorWeight U) := by
    rw [eq_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hR] at hSumLe
  have hfin : (∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (upperProjectiveProfile N a c i)) (indicatorWeight U) +
        (1 - (N.card : ℝ)⁻¹) * weightInner p (ZeroEstimates.cut2 p (upperProjectiveProfile N a c m)) (indicatorWeight U)) +
      (∑ i ∈ Finset.range m, weightInner p (ZeroEstimates.cut2 p (lowerProjectiveProfile N a c i)) (indicatorWeight U) +
        (N.card : ℝ)⁻¹ * weightInner p (ZeroEstimates.cut2 p (lowerProjectiveProfile N a c m)) (indicatorWeight U)) =
      ((∑ v ∈ N, ∑ i ∈ Finset.range m, (weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) + weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, weightInner p (ZeroEstimates.cut2 p (a v m)) (indicatorWeight U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, weightInner p (ZeroEstimates.cut2 p (c v m)) (indicatorWeight U)) +
      ((∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * κ - (1 - 2 * (N.card : ℝ)⁻¹) * κ) := by
    linear_combination htA + (1 / 2 : ℝ) * hLogInnerSum + (1 / 2 - (N.card : ℝ)⁻¹) * hConstraint
  push_cast
  linarith [hSumLe, hcon, hfin]


end ZeroEstimates.Cone
