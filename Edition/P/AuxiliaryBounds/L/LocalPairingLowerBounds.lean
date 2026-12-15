/- Reading edition
Collects integrability, Lipschitz and measurability facts for excess and mean profiles
under logarithmic measure, and combines them with Gram positivity to lower bound a local
pairing on window subsets.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.C.ConeFamilyGramComparison
public import P.AuxiliaryBounds.B.BlockMinGramLinearity
public import P.AuxiliaryBounds.M.MeasurablePiecewiseProfileRefinement
public import P.AuxiliaryBounds.C.ConePairingLowerBounds
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.C.ConeFibreInterpolationTransfer
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.AuxiliaryBounds.D.DyadicWindowApproximation
public import P.AuxiliaryBounds.P.PairingBoxLowerBoundExistence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.PairingLowerBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : SampleDomain → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : SampleDomain → ZMod (p ^ n)}


theorem integrable_logMeasure_of_bounded {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ, |f μ| ≤ C) :
    Integrable f (logMeasure p) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using hC μ)

theorem integrable_cut_of_bounded_on_window {f : ℝ → ℝ≥0} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ admissibleInterval p, (f μ : ℝ) ≤ C) :
    Integrable (fun μ => (ZeroEstimates.cut2 p f μ : ℝ)) (logMeasure p) := by
  refine integrable_logMeasure_of_bounded (p := p) (measurable_coe_nnreal_real.comp (hf.indicator measurableSet_admissibleWindow)) (max C 0)
    fun μ => ?_
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, NNReal.abs_eq]
    exact (hC μ hμ).trans (le_max_left _ _)
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

theorem measurable_torusConjugate {U : Set ℝ} (hU : MeasurableSet U) : Measurable (indicatorWeight U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem torusConjugate_le (hW : StandardWindowConventions) {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) (μ : ℝ) : (indicatorWeight U μ : ℝ) ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [indicatorWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (by linarith [h.1] : (0 : ℝ) ≤ μ)]
    exact h.2.le
  · simp [indicatorWeight, Set.indicator_of_notMem hμ]

theorem integrable_torusConjugate (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) :
    Integrable (fun μ => (indicatorWeight U μ : ℝ)) (logMeasure p) :=
  integrable_logMeasure_of_bounded (p := p) (measurable_coe_nnreal_real.comp (measurable_torusConjugate hU)) p fun μ => by
    rw [NNReal.abs_eq]; exact torusConjugate_le hW hUI μ

omit [Fact p.Prime] in
theorem torusConjugate_of_not_mem_window {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) {μ : ℝ} (hμ : μ ∉ admissibleInterval p) : indicatorWeight U μ = 0 := by
  have : μ ∉ U := fun h => hμ (hUI h)
  simp [indicatorWeight, Set.indicator_of_notMem this]

theorem abs_tsub_sub_tsub_le (x y x' y' : ℝ≥0) :
    |((x - y : ℝ≥0) : ℝ) - ((x' - y' : ℝ≥0) : ℝ)| ≤ |(x : ℝ) - x'| + |(y : ℝ) - y'| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  rcases le_total ((x : ℝ) - y) 0 with h1 | h1 <;> rcases le_total ((x' : ℝ) - y') 0 with h2 | h2 <;>
    simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
    cases abs_cases ((x : ℝ) - x') <;> cases abs_cases ((y : ℝ) - y') <;> cases abs_cases (((x : ℝ) - y) - (x' - y')) <;>
    first | (rw [abs_of_nonneg (by linarith)]; linarith) | (rw [abs_of_nonpos (by linarith)]; linarith) | linarith



theorem nondegenerate_pair_of_frame {L₁ L₂ : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L₁ L₂) (hE : Uniform2 (pair2 E₁ E₂)) :
    Uniform2 (pair2 L₁ L₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact DigitPartitions.nondegenerate_ratio_of_unit_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

omit [W.IsDense] in
theorem glue_isBounded {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : IsDecreasingProfile n (prefixProfile j γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold prefixProfile; split_ifs
    · exact hm
    · exact measurable_const
  · unfold prefixProfile; split_ifs
    · exact hB μ
    · simp
  · unfold prefixProfile; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · simp
    · exact le_rfl
  · unfold prefixProfile; funext μ; simp [show ¬ m < j by omega]

theorem smul_partition_eq_layered {L₁ : SampleDomain → ZMod (p ^ n)} (hW : StandardWindowConventions) (hL : Uniform2 L₁) (t : ℝ≥0) :
    t • partitionValue W L₁ = layeredDigitSum S n (prefixProfile n fun _ => t) L₁ := by
  have h1 := layered_digit_sum_unit_step S hW (le_refl n) hL
  have hCompLOneEq : reduce2 p n ∘ L₁ = L₁ := by funext ω; simp [reduce2]
  rw [hCompLOneEq] at h1
  have hs := layeredDigitSum_smul S (glue_isBounded (n := n) (γ := fun _ => (1 : ℝ≥0)) measurable_const
    ⟨1, fun _ => le_rfl⟩ le_rfl) t hL
  have he : t • prefixProfile n (fun _ => (1 : ℝ≥0)) = prefixProfile n (fun _ => t) := by
    funext i μ
    simp only [prefixProfile, Pi.smul_apply]
    split_ifs <;> simp
  rw [he] at hs
  rw [hs, ← h1]
  rfl

theorem mass_mul_le_gram_pair {φ : ℕ → ℝ → ℝ≥0} (hφ : IsDecreasingProfile n φ) (hE : Uniform2 (pair2 E₁ E₂))
    (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : SampleDomain → Δ'} (hZ' : Indep L Z') :
    t * mass2 p n φ ≤ pairing2 (t • partitionValue W (pair2 L Z')) (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [← projectiveForm_diag_const S hφ hE v, projective_eq_digit_sums_of_frame S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  have hLLPrimeNondeg := nondegenerate_pair_of_frame hF hE
  have h1 := inner_box_left_of_compatible (t • partitionValue W (pair2 L Z')) (layeredDigitSum S n φ L) (layeredDigitSum S n φ L')
  rw [inner_smul_left2, inner_smul_left2, gram_indep_pair_layered_sum_eq_mass S hφ hLLPrimeNondeg.of_pair_left hZ'] at h1
  have hu : FixedByFiniteCoordStabilizer (partitionValue W (pair2 L Z')) := (partitionElement_fixedByStabilizer (Loc.pair2 hZ'.1 hZ'.2.1)).fixed_by_finite_coord_stabilizer (Loc.pair2 hZ'.1 hZ'.2.1)
  have h2 := gram_layered_digit_sum_nonneg S hφ hLLPrimeNondeg.snd hu
  rw [inner_comm] at h2
  have ht : (0 : ℝ) ≤ t := t.2
  nlinarith

theorem logInner_const_conj {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) (t : ℝ≥0) :
    weightInner p (ZeroEstimates.cut2 p fun _ => t) (indicatorWeight U) = t * weightMass p (indicatorWeight U) := by
  unfold weightInner weightMass
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [ZeroEstimates.cut2, indicatorWeight, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [indicatorWeight, Set.indicator_of_notMem hμ]

theorem gram_smul_partition_nonneg {Δ' : Type} {Z' : SampleDomain → Δ'} (hZ' : Loc Z') (t : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e) (hE : Uniform2 (pair2 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ pairing2 (t • partitionValue W Z') (pairedCone S n b e E₁ E₂ w) := by
  have hl := (nondegenerate_shear (p := p) hE w).1
  have hu : FixedByFiniteCoordStabilizer (partitionValue W Z') := (partitionElement_fixedByStabilizer hZ').fixed_by_finite_coord_stabilizer hZ'
  have h1 := inner_box_left_of_compatible (t • partitionValue W Z') (layeredDigitSum S n b (projectiveForm E₁ E₂ w)) (layeredDigitSum S n e (projectiveCompanion E₁ E₂ w))
  have h2 := gram_layered_digit_sum_nonneg S hb hl.of_pair_left hu
  have h3 := gram_layered_digit_sum_nonneg S he hl.snd hu
  rw [inner_comm] at h2 h3
  rw [inner_smul_left2, inner_smul_left2] at h1
  have ht : (0 : ℝ) ≤ t := t.2
  have : 0 ≤ (t : ℝ) * pairing2 (partitionValue W Z') (layeredDigitSum S n b (projectiveForm E₁ E₂ w)) +
      t * pairing2 (partitionValue W Z') (layeredDigitSum S n e (projectiveCompanion E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem lower_bound_local_pairing (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (hWitness : v ∉ N) (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : SampleDomain → Δ'}
    (hZ' : Indep L Z') :
    m * (t * weightMass p (indicatorWeight U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * weightMass p (indicatorWeight U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (t • partitionValue W (pair2 L Z')) (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  have hLLPrimeNondeg := nondegenerate_pair_of_frame hF hE
  rw [(partitionElement_pair_of_indep hZ').1, smul_box, smul_partition_eq_layered S hW hLLPrimeNondeg.of_pair_left t]
  have hb := ProjectiveFiltration.local_pairing_add_limit_le (averagedProjectiveFiltration S n N U m E₁ E₂) (embed2 (K := PrimeFieldClosure p) p v)
    (layeredDigitSum S n (prefixProfile n fun _ => t) L) (t • partitionValue W Z')
  have hgb : ∃ B : ℝ≥0, ∀ μ, indicatorWeight U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [indicatorWeight, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUSubsetIcc hμ).2
    · simp [indicatorWeight, Set.indicator_of_notMem hμ]⟩
  have hg := avg_gram_le_gram_averaged S hW hU hUI hm hk hE (t • partitionValue W Z')
  have hpos : 0 ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, pairing2 (t • partitionValue W Z')
      (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    exact gram_smul_partition_nonneg S hZ'.2.1 t (glue_isBounded (measurable_torusConjugate hU) hgb (by omega))
      (glue_isBounded (measurable_torusConjugate hU) hgb (by omega)) hE w
  have hpb := local_pairing_ge_weight_prefix S hW hU hUI hlo hUSubsetIcc hm hk hE hWitness hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by rw [NNReal.coe_min, Real.coe_toNNReal _ hhi]; exact min_le_right _ _) (fun _ _ => min_le_left _ _)
  rw [logInner_const_conj hUI] at hpb
  linarith


theorem measurable_excessProfile {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Measurable (positiveWeightExcess N d m) := by
  unfold positiveWeightExcess
  refine Measurable.real_toNNReal ((Finset.measurable_sum _ fun w _ => ?_).sub (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((measurable_coe_nnreal_real.comp (hd w)).min measurable_id)).sub
    (measurable_coe_nnreal_real.comp (hd w))

omit [Fact p.Prime] in
theorem excessProfile_le_card_mul (hW : StandardWindowConventions) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ}
    (hμ : μ ∈ admissibleInterval p) : (positiveWeightExcess N d m μ : ℝ) ≤ N.card * p := by
  rw [hW.1 p] at hμ
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hμp : μ ≤ p := hμ.2.le
  unfold positiveWeightExcess
  rw [Real.coe_toNNReal']
  refine max_le ?_ (by positivity)
  have hs : ∑ w ∈ N, (2 * min (d w m μ : ℝ) μ - d w m μ) ≤ ∑ w ∈ N, (p : ℝ) :=
    Finset.sum_le_sum fun w _ => by
      have h1 := min_le_left (d w m μ : ℝ) μ
      have h2 := min_le_right (d w m μ : ℝ) μ
      linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

theorem excessProfile_lipschitz {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (hClosed4 : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(positiveWeightExcess N (a₁ - c₁) m μ : ℝ) - positiveWeightExcess N (a₂ - c₂) m μ| ≤ N.card * (2 * δ) := by
  refine (deficit_sub_le_sum (N := N) (a₁ - c₁) (a₂ - c₂) m μ).trans ?_
  have : ∑ v ∈ N, |((a₁ - c₁) v m μ : ℝ) - (a₂ - c₂) v m μ| ≤ ∑ v ∈ N, 2 * δ :=
    Finset.sum_le_sum fun v _ => by
      simp only [Pi.sub_apply]
      have := abs_tsub_sub_tsub_le (a₁ v m μ) (c₁ v m μ) (a₂ v m μ) (c₂ v m μ)
      linarith [(hClosed4 v).1, (hClosed4 v).2]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem meanProfile_lipschitz {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (hClosed4 : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(lowerProjectiveProfile N a₁ c₁ m μ : ℝ) - lowerProjectiveProfile N a₂ c₂ m μ| ≤ N.card * (2 * δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hClosed4 OnePoint.infty).1
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have hg := excessProfile_lipschitz (N := N) m μ hClosed4
    have hS : |((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) - ((∑ v ∈ N, (a₂ v m μ + c₂ v m μ) : ℝ≥0) : ℝ)| ≤
        N.card * (2 * δ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ v ∈ N, |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)| ≤ ∑ v ∈ N, 2 * δ :=
        Finset.sum_le_sum fun v _ => by
          have h1 := (hClosed4 v).1
          have h2 := (hClosed4 v).2
          calc |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)|
              = |((a₁ v m μ : ℝ) - a₂ v m μ) + (c₁ v m μ - c₂ v m μ)| := by ring_nf
            _ ≤ |(a₁ v m μ : ℝ) - a₂ v m μ| + |(c₁ v m μ : ℝ) - c₂ v m μ| := abs_add_le _ _
            _ ≤ 2 * δ := by linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have ht := abs_tsub_sub_tsub_le (∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) (positiveWeightExcess N (a₁ - c₁) m μ)
      (∑ v ∈ N, (a₂ v m μ + c₂ v m μ)) (positiveWeightExcess N (a₂ - c₂) m μ)
    rw [← sub_div, abs_div, abs_two]
    linarith
  · simp only [lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, abs_zero]
    positivity

theorem logIntegral_le_of_le_add {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {leftEnd gBound2 D : ℝ}
    (hCf : ∀ μ ∈ admissibleInterval p, (f μ : ℝ) ≤ leftEnd) (hCg : ∀ μ ∈ admissibleInterval p, (g μ : ℝ) ≤ gBound2) (hD : 0 ≤ D)
    (h : ∀ μ ∈ admissibleInterval p, (f μ : ℝ) ≤ g μ + D) :
    weightMass p (ZeroEstimates.cut2 p f) ≤ weightMass p (ZeroEstimates.cut2 p g) + D * (logMeasure p).real Set.univ := by
  unfold weightMass
  have hi := (integrable_cut_of_bounded_on_window hg hCg).add (integrable_const D)
  calc ∫ μ, (ZeroEstimates.cut2 p f μ : ℝ) ∂logMeasure p ≤ ∫ μ, ((ZeroEstimates.cut2 p g μ : ℝ) + D) ∂logMeasure p := by
        refine integral_mono (integrable_cut_of_bounded_on_window hf hCf) hi fun μ => ?_
        by_cases hμ : μ ∈ admissibleInterval p
        · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact h μ hμ
        · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, hD]
    _ = ∫ μ, (ZeroEstimates.cut2 p g μ : ℝ) ∂logMeasure p + D * (logMeasure p).real Set.univ := by
        rw [integral_add (integrable_cut_of_bounded_on_window hg hCg) (integrable_const D), integral_const, smul_eq_mul, mul_comm]

theorem logInner_min_le_of_le_add {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {leftEnd gBound2 D : ℝ}
    (hCf : ∀ μ ∈ admissibleInterval p, (f μ : ℝ) ≤ leftEnd) (hCg : ∀ μ ∈ admissibleInterval p, (g μ : ℝ) ≤ gBound2) (hD : 0 ≤ D)
    (h : ∀ μ ∈ admissibleInterval p, (f μ : ℝ) ≤ g μ + D) (t : ℝ≥0) :
    weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) ≤
      weightInner p (ZeroEstimates.cut2 p g) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) + D * t * (logMeasure p).real Set.univ := by
  unfold weightInner
  have hw : Measurable fun μ : ℝ => min t μ.toNNReal := measurable_const.min measurable_real_toNNReal
  have hwb : ∀ μ, (ZeroEstimates.cut2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) ≤ t := fun μ => by
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  have hTruncMeasurable : Measurable fun μ => (ZeroEstimates.cut2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) :=
    measurable_coe_nnreal_real.comp (hw.indicator measurableSet_admissibleWindow)
  have hMeasurableBound : ∀ {F : ℝ → ℝ≥0} (hF : Measurable F) {C : ℝ} (hC : ∀ μ ∈ admissibleInterval p, (F μ : ℝ) ≤ C),
      Integrable (fun μ => ((ZeroEstimates.cut2 p F μ * ZeroEstimates.cut2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ)) (logMeasure p) := by
    intro F hF C hC
    refine integrable_logMeasure_of_bounded (p := p) ?_ (max C 0 * t) fun μ => ?_
    · simp only [NNReal.coe_mul]
      exact (measurable_coe_nnreal_real.comp (hF.indicator measurableSet_admissibleWindow)).mul hTruncMeasurable
    · simp only [NNReal.coe_mul, abs_mul, NNReal.abs_eq]
      refine mul_le_mul ?_ (hwb μ) (by positivity) (by positivity)
      by_cases hμ : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact (hC μ hμ).trans (le_max_left _ _)
      · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  have hi := (hMeasurableBound hg hCg).add (integrable_const (D * t))
  calc ∫ μ, ((ZeroEstimates.cut2 p f μ * ZeroEstimates.cut2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) ∂logMeasure p
        ≤ ∫ μ, (((ZeroEstimates.cut2 p g μ * ZeroEstimates.cut2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) + D * t) ∂logMeasure p := by
        refine integral_mono (hMeasurableBound hf hCf) hi fun μ => ?_
        simp only [NNReal.coe_mul]
        have hw0 : (0 : ℝ) ≤ ZeroEstimates.cut2 p (fun μ : ℝ => min t μ.toNNReal) μ := NNReal.coe_nonneg _
        by_cases hμ : μ ∈ admissibleInterval p
        · have e1 : (ZeroEstimates.cut2 p f μ : ℝ) = f μ := by simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
          have e2 : (ZeroEstimates.cut2 p g μ : ℝ) = g μ := by simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
          rw [e1, e2]
          have := h μ hμ
          have := hwb μ
          nlinarith
        · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
          positivity
    _ = _ := by
        rw [integral_add (hMeasurableBound hg hCg) (integrable_const _), integral_const, smul_eq_mul]
        simp only [NNReal.coe_mul]
        ring



theorem meanProfile_measurable_bounded {a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, IsDecreasingProfile n (a₁ w))
    (hc : ∀ w, IsDecreasingProfile n (c₁ w)) (m : ℕ) :
    Measurable (lowerProjectiveProfile N a₁ c₁ m) ∧ ∃ C : ℝ, ∀ μ ∈ admissibleInterval p, (lowerProjectiveProfile N a₁ c₁ m μ : ℝ) ≤ C := by
  choose firstWeight hBa using fun w => (ha w).2.1
  choose GaloisTransferData hBc using fun w => (hc w).2.1
  have hg := measurable_excessProfile (N := N) (d := a₁ - c₁) m fun w => ((ha w).1 m).sub ((hc w).1 m)
  refine ⟨?_, ⟨∑ w ∈ N, ((firstWeight w : ℝ) + GaloisTransferData w), fun μ hμ => ?_⟩⟩
  · unfold lowerProjectiveProfile
    refine Measurable.indicator ?_ measurableSet_admissibleWindow
    have hs : Measurable fun μ => ∑ v ∈ N, (a₁ v m μ + c₁ v m μ) :=
      Finset.measurable_sum N fun w _ => ((ha w).1 m).add ((hc w).1 m)
    exact (hs.sub hg).div_const 2
  · simp only [lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have h1 : ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - positiveWeightExcess N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) ≤
        ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 tsub_le_self
    have h2 : ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) ≤ ∑ w ∈ N, ((firstWeight w : ℝ) + GaloisTransferData w) := by
      push_cast
      exact Finset.sum_le_sum fun w _ => add_le_add (NNReal.coe_le_coe.2 (hBa w m μ))
        (NNReal.coe_le_coe.2 (hBc w m μ))
    have h3 : (0 : ℝ) ≤ ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - positiveWeightExcess N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) :=
      NNReal.coe_nonneg _
    linarith


end ZeroEstimates.PairingLowerBounds
