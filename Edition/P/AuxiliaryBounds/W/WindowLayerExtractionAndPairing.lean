/- Reading edition
Extracts a scaled window contribution from interlacing digit profiles and establishes
distance and pairing estimates for the resulting framed combinations.
-/

module
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.L.LocalPairingConeInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.F.FrameGramBoundsForLayeredDigits
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit
public import P.AuxiliaryBounds.C.ConjugateBumpPerturbations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ConjugateBumpPerturbation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
    (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') : Uniform2 (pair2 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  refine Uniform2.of_same_fibres hE fun ω ω' => ?_
  constructor
  · intro h
    simp only [pair2, Prod.mk.injEq] at h ⊢
    simp [ratio_scalar_descends, Fin.sum_univ_two, h.1, h.2]
  · intro h
    simp only [pair2, ratio_scalar_descends, Fin.sum_univ_two, Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h ⊢
    have hx : g.mulVec ![E₁ ω, E₂ ω] = g.mulVec ![E₁ ω', E₂ ω'] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2]
    have h2 := congrArg (fun x => g⁻¹.mulVec x) hx
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec] at h2
    exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

theorem scaled_norm_sq_le_pairing_off_support (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) {v : OnePoint (ZMod p)} (hWitness : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * norm2 (averagedProjectiveFiltration S n N U m E₁ E₂) ^ 2 ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v)
        (θ • pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne θ 0 with rfl | hThetaNonneg22
  · simp [ProjectiveFiltration.local_pairing_zero_left]
  set u := pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with huEq
  set Φ' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂
    (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w) with hPhiAux
  set H := projectiveLimit p (N.map (embed2 (K := PrimeFieldClosure p) p)) Φ' with hHDef
  have hξ : averagedProjectiveFiltration S n N U m E₁ E₂ = (N.card : ℝ≥0)⁻¹ • H := rfl
  have hCardNeZero : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h2 : 2 ≤ (N.map (embed2 (K := PrimeFieldClosure p) p)).card := by rw [Finset.card_map]; omega
  have hs : embed2 (K := PrimeFieldClosure p) p v ∉ N.map (embed2 (K := PrimeFieldClosure p) p) := by
    rw [Finset.mem_map' ]; exact hWitness
  have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]
    exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ)
  have hCardSubLe : ((N.map (embed2 (K := PrimeFieldClosure p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [Finset.card_map]; linarith
  have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero hCardNeZero hThetaNonneg22
  have hct := gram_div_le_local_pairing p (N.map (embed2 (K := PrimeFieldClosure p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) hCardSubLe h0
    (averagedProjectiveFiltration S n N U m E₁ E₂)
  have hEvalEq : supportFiberLimit p (N.map (embed2 (K := PrimeFieldClosure p) p)) Φ' (embed2 (K := PrimeFieldClosure p) p v) =
      (N.card : ℝ≥0) • u := cone_sum_window_eq_scaled S hW hU hUI hm hk hE v
  have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
    rw [smul_smul, inv_div, div_mul_cancel₀ _ hCardNeZero]
  rw [hEvalEq, e1] at hct
  refine le_trans (le_of_eq ?_) hct
  rw [hξ, inner_smul_right2, inner_self, normOf_smul]
  have hCardPos : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hThetaPos : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr hThetaNonneg22
  push_cast
  field_simp
  ring

theorem dist_window_combination_le (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(weightInner p (indicatorWeight U) (indicatorWeight U)) := by
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hb := decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
  have hInvCardEstimate := decreasing_upperBump hW hU hUI hm (N.card : ℝ≥0)⁻¹
  have hEpsEstimate := decreasing_lowerBump hW hU hUI hm hε
  have hl := (nondegenerate_shear (p := p) hE v).1
  have h1 : Uniform2 (projectiveForm E₁ E₂ v) := Uniform2.of_pair_left hl
  have h2 : Uniform2 (projectiveCompanion E₁ E₂ v) := Uniform2.snd hl
  have hSelfIntegralNonneg : 0 ≤ weightInner p (indicatorWeight U) (indicatorWeight U) := integral_nonneg fun μ => by positivity
  have hε0 : (0 : ℝ) ≤ ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  have key : ∀ {x y : W.M.F}, dist x y ^ 2 = (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 * weightInner p (indicatorWeight U) (indicatorWeight U) →
      dist x y ≤ (N.card : ℝ)⁻¹ * √(weightInner p (indicatorWeight U) (indicatorWeight U)) := by
    intro x y h
    rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0]
    push_cast
    exact le_rfl
  unfold pairedCone component2
  refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
  have d1 := key (by rw [dist_sq_layered_digit_sum S hInvCardEstimate hb h1, distSq_upperBump_eq hUI hm hε])
  have d2 := key (by rw [dist_sq_layered_digit_sum S hEpsEstimate he h2, distSq_lowerBump_eq hUI hm])
  linarith


theorem layeredDigitSum_extract_window (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L')
    (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hThetaMulLeDiff : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L' =
      θ • pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v ⊞₂
        (layeredDigitSum S n (fun i μ => a i μ - θ * prefixProfile (m + 1) (indicatorWeight U) i μ) L ⊞₂
          layeredDigitSum S n (fun i μ => c i μ - θ * prefixProfile m (indicatorWeight U) i μ) L') := by
  classical
  have hJointEF := IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms hE hF
  have hL : Uniform2 L := Uniform2.of_pair_left hJointEF
  have hL' : Uniform2 L' := Uniform2.snd hJointEF
  have hi : Indep L L' := Uniform2.linear_independent_of_cover hJointEF
  have hb := decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ admissibleInterval p, prefixProfile m (indicatorWeight U) i μ ≤ prefixProfile (m + 1) (indicatorWeight U) i μ ∧
      prefixProfile (m + 1) (indicatorWeight U) (i + 1) μ ≤ prefixProfile m (indicatorWeight U) i μ := by
    intro i μ _
    simp only [prefixProfile]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := decreasing_upper_perturbed hW hU hUI hm ha hac hThetaMulLeDiff
  have hc' := decreasing_lower_perturbed hW hU hUI hm hc hac hThetaMulLeDiff
  have hThetaSmul : ∀ {j : ℕ}, IsDecreasingProfile n (prefixProfile j (indicatorWeight U)) → IsDecreasingProfile n (θ • prefixProfile j (indicatorWeight U)) := by
    intro j h
    obtain ⟨B, hB⟩ := h.2.1
    refine ⟨fun i => (h.1 i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2.2.1 i μ) zero_le
    · rw [Pi.smul_apply, h.2.2.2 i hi, _root_.smul_zero]
  have hEvalSmulB := hThetaSmul hb
  have hEvalSmulE := hThetaSmul he
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have hA : layeredDigitSum S n a L = layeredDigitSum S n (θ • prefixProfile (m + 1) (indicatorWeight U)) L ⊞₂
      layeredDigitSum S n (fun i μ => a i μ - θ * prefixProfile (m + 1) (indicatorWeight U) i μ) L := by
    rw [← weighted_sum_add S hEvalSmulB ha' hL]
    refine congrFun (layered_digit_sum_congr_on_window S fun i μ hμ => ?_) L
    show a i μ = θ * prefixProfile (m + 1) (indicatorWeight U) i μ + (a i μ - θ * prefixProfile (m + 1) (indicatorWeight U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [prefixProfile]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show indicatorWeight U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (hThetaMulLeDiff μ hμU).trans (tsub_le_self.trans (hanti μ (by omega : i ≤ m)))
      · rw [show indicatorWeight U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have hC : layeredDigitSum S n c L' = layeredDigitSum S n (θ • prefixProfile m (indicatorWeight U)) L' ⊞₂
      layeredDigitSum S n (fun i μ => c i μ - θ * prefixProfile m (indicatorWeight U) i μ) L' := by
    rw [← weighted_sum_add S hEvalSmulE hc' hL']
    refine congrFun (layered_digit_sum_congr_on_window S fun i μ hμ => ?_) L'
    show c i μ = θ * prefixProfile m (indicatorWeight U) i μ + (c i μ - θ * prefixProfile m (indicatorWeight U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [prefixProfile]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show indicatorWeight U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (hThetaMulLeDiff μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
      · rw [show indicatorWeight U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have fx := (S.generator_cone_flat_polar_and_fixed hL).2 _ (layered_digit_sum_mem_cone S hEvalSmulB (E := L))
  have fx' := (S.generator_cone_flat_polar_and_fixed hL).2 _ (layered_digit_sum_mem_cone S ha' (E := L))
  have hFixedL := (S.generator_cone_flat_polar_and_fixed hL).2 _ (layered_digit_sum_mem_cone S ha (E := L))
  have hFixedLAlt := (S.generator_cone_flat_polar_and_fixed hL').2 _ (layered_digit_sum_mem_cone S hEvalSmulE (E := L'))
  have hFixedC := (S.generator_cone_flat_polar_and_fixed hL').2 _ (layered_digit_sum_mem_cone S hc' (E := L'))
  rw [projective_eq_digit_sums_of_frame S hb he hint hE hF, smul_box, ← layeredDigitSum_smul S hb θ hL, ← layeredDigitSum_smul S he θ hL', hA, hC]
  rw [hA] at hFixedL
  exact (indep_product_formulas hi fx.1 fx'.1 hFixedL.1 fx.2 fx'.2 hFixedLAlt.2 hFixedC.2).2.2.symm

theorem residual_pairing_at_distinct_point (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L')
    (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hThetaMulLeDiff : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    blockMinGram p n a (prefixProfile m (indicatorWeight U)) + blockMinGram p n c (prefixProfile (m + 1) (indicatorWeight U)) - 2 * θ * m * weightInner p (indicatorWeight U) (indicatorWeight U) ≤
      pairing2 (layeredDigitSum S n (fun i μ => a i μ - θ * prefixProfile (m + 1) (indicatorWeight U) i μ) L ⊞₂
               layeredDigitSum S n (fun i μ => c i μ - θ * prefixProfile m (indicatorWeight U) i μ) L')
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) := by
  classical
  have hb := decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ admissibleInterval p, prefixProfile m (indicatorWeight U) i μ ≤ prefixProfile (m + 1) (indicatorWeight U) i μ ∧
      prefixProfile (m + 1) (indicatorWeight U) (i + 1) μ ≤ prefixProfile m (indicatorWeight U) i μ := by
    intro i μ _
    simp only [prefixProfile]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := decreasing_upper_perturbed hW hU hUI hm ha hac hThetaMulLeDiff
  have hc' := decreasing_lower_perturbed hW hU hUI hm hc hac hThetaMulLeDiff
  refine le_trans (le_of_eq ?_) (frame_gram_lower_bound S ha' hc' hb he hint hE hF w)
  have hSumEq := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => logInner_perturbed_sum_eq hW hU hUI hm ha hc hac hThetaMulLeDiff i
  have hs : ∑ i ∈ Finset.range n, (if i < m then 2 * (θ : ℝ) * weightInner p (indicatorWeight U) (indicatorWeight U) else 0) =
      2 * θ * m * weightInner p (indicatorWeight U) (indicatorWeight U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs] at hSumEq
  unfold blockMinGram
  exact hSumEq.symm

end ZeroEstimates.Cone.ConjugateBumpPerturbation
