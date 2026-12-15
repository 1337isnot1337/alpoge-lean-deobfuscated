/- Reading edition
Defines an averaged combination of pair combinations plus a scaled partition term. It
proves profile closure and stabilizer invariance, a splitting identity, and local pairing
bounds under frame conditions.
-/

module
public import P.AuxiliaryBounds.W.WindowLayerExtractionAndPairing
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.AuxiliaryBounds.R.RampProfilesAndGramLinearity
public import P.AuxiliaryBounds.C.CATZeroProjectiveLimitBounds
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.G.GaussianIndependenceCenteredIndicators

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.PairingAverages
open ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone.ConjugateBumpPerturbation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

omit [W.IsDense] in
theorem cut_torusConjugate {U : Set ℝ} (hUI : U ⊆ admissibleInterval p) : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [ZeroEstimates.cut2, indicatorWeight, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · by_cases hμ' : μ ∈ admissibleInterval p
    · simp [ZeroEstimates.cut2, indicatorWeight, Set.indicator_of_mem hμ', Set.indicator_of_notMem hμ]
    · simp [ZeroEstimates.cut2, indicatorWeight, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ]

theorem isDecreasingProfile_tower {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    IsDecreasingProfile n (prefixProfile n γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [prefixProfile]
    split_ifs
    exacts [hm, measurable_const]
  · simp only [prefixProfile]
    split_ifs
    exacts [hB μ, zero_le]
  · simp only [prefixProfile]
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · simp [prefixProfile, show ¬i < n by omega]

omit [W.IsDense] in
theorem determinedBy_of_frame {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') :
    determinedBy L (pair2 E₁ E₂) ∧ determinedBy L' (pair2 E₁ E₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  constructor <;> intro ω ω' h <;> simp only [pair2, Prod.mk.injEq] at h <;> simp [ratio_scalar_descends, Fin.sum_univ_two, h.1, h.2]

omit [W.IsDense] in
theorem logIntegral_smul {U : Set ℝ} (c : ℝ≥0) : weightMass p (c • indicatorWeight U) = c * weightMass p (indicatorWeight U) := by
  unfold weightMass
  rw [← integral_const_mul]
  congr 1

theorem gram_partition_pair_nonneg {Δ' : Type} {Z' : SampleDomain → Δ'} (hZ' : Loc Z') (c : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e) (hE : Uniform2 (pair2 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ pairing2 (c • partitionValue W Z') (pairedCone S n b e E₁ E₂ w) := by
  have hl := (nondegenerate_shear (p := p) hE w).1
  have hu : FixedByFiniteCoordStabilizer (partitionValue W Z') := (partitionElement_fixedByStabilizer hZ').fixed_by_finite_coord_stabilizer hZ'
  have h1 := inner_box_left_of_compatible (c • partitionValue W Z') (layeredDigitSum S n b (projectiveForm E₁ E₂ w)) (layeredDigitSum S n e (projectiveCompanion E₁ E₂ w))
  have h2 := gram_layered_digit_sum_nonneg S hb hl.of_pair_left hu
  have h3 := gram_layered_digit_sum_nonneg S he hl.snd hu
  rw [inner_comm] at h2 h3
  rw [inner_smul_left2, inner_smul_left2] at h1
  have hc : (0 : ℝ) ≤ c := c.2
  have : 0 ≤ (c : ℝ) * pairing2 (partitionValue W Z') (layeredDigitSum S n b (projectiveForm E₁ E₂ w)) +
      c * pairing2 (partitionValue W Z') (layeredDigitSum S n e (projectiveCompanion E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem constantLift_residue_prop {M : FiniteRankModel (PrimeFieldClosure p)} (u : M.F) : (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) u).HasFiniteDegree2 := by
  unfold ProjectiveFiltration.HasFiniteDegree2
  simp [ProjectiveFiltration.extendedDegree_constantLift]

theorem evenOdd_comp_eq (E : SampleDomain → ZMod (p ^ n)) : reduce2 p n ∘ E = E := by
  funext ω
  simp [reduce2]

theorem fixed_layeredDigitSum {a : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)} (ha : IsDecreasingProfile n a) (hE : Uniform2 E) :
    Invariant2 E (layeredDigitSum S n a E) := by
  have h := (layered_digit_sum_truncate S ha le_rfl hE).1
  rwa [evenOdd_comp_eq] at h

theorem fixed_pairCombination {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) : Invariant2 (pair2 E₁ E₂) (pairedCone S n a c E₁ E₂ v) := by
  have hl := (nondegenerate_shear (p := p) hE v).1
  have h1 : determinedBy (projectiveForm E₁ E₂ v) (pair2 E₁ E₂) := by
    intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    cases v with
    | infty => simp [projectiveForm, h.2]
    | coe s => simp [projectiveForm, h.1, h.2]
  have h2 : determinedBy (projectiveCompanion (p := p) E₁ E₂ v) (pair2 E₁ E₂) := by
    intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    cases v with
    | infty => simp [projectiveCompanion, h.1]
    | coe s => simp [projectiveCompanion, h.2]
  exact (stabilizer_fixed_closed_subcone _).1.box _ ((fixed_layeredDigitSum S ha hl.of_pair_left).mono h1) _ ((fixed_layeredDigitSum S hc hl.snd).mono h2)

theorem pairCombination_signedDigit_structure (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ}
    (hm : m < n) (hE : Uniform2 (pair2 E₁ E₂)) {I J : Finset CoordSlot} (hI : DependsOn (pair2 E₁ E₂) (I : Set CoordSlot))
    (hIJ : Disjoint I J) (w : OnePoint (ZMod p)) :
    Filtration2.CancelsOnSteps (SignedDigitExpansion.top W (SignedDigitExpansion.copySupport J)) (SignedDigitExpansion.neg2 W (SignedDigitExpansion.copySupport J))
      (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) := by
  have hb := decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
  apply SignedDigitExpansion.cancelsOnSteps_of_adapted
  rw [DigitPartitions.copySupport_adapted_iff]
  exact ((fixed_pairCombination S hb he hE w).supported_on_of_depends_on hI).agreeOff hIJ.symm

def averagedCombination (S : Scheme2 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (c : ℝ≥0) {M : ℕ} (Z : SampleDomain → Fin M → ZMod (p ^ n)) : FrobeniusProjectiveFiltration p W.M :=
  (N.card : ℝ≥0)⁻¹ • hEval6 N fun w =>
    pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w ⊞₂ c • partitionValue W Z

theorem averagedCombination_split (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) (c : ℝ≥0) {I J : Finset CoordSlot} {M : ℕ}
    {Z : SampleDomain → Fin M → ZMod (p ^ n)} (hZNondeg2 : Uniform2 Z) (hZCopySupport : (SignedDigitExpansion.copySupport J).Is Z) (hI : DependsOn (pair2 E₁ E₂) (I : Set CoordSlot))
    (hIJ : Disjoint I J) :
    averagedCombination S n N U m E₁ E₂ c Z = averagedProjectiveFiltration S n N U m E₁ E₂ ⊞₂ ProjectiveFiltration.constantLift _ (c • partitionValue W Z) := by
  classical
  have hCardNe2 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold averagedCombination averagedProjectiveFiltration hEval6
  rw [← hZCopySupport.top (W := W)]
  rw [projective_limit_add_cancelling_smul p (N.map (embed2 (K := PrimeFieldClosure p) p)) _ (SignedDigitExpansion.of_equiv2 (SignedDigitExpansion.copySupport J))
    (fun v _ => pairCombination_signedDigit_structure S hW hU hUI hm hE hI hIJ _) (fun _ => c)]
  rw [smul_box, Finset.sum_const, Finset.card_map, ← ProjectiveFiltration.constantLift_smul, smul_smul, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hCardNe2, one_mul]



theorem isDecreasingProfile_smul4 {f : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (hf : IsDecreasingProfile n f) : IsDecreasingProfile n (θ • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  refine ⟨fun i => (hm i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

theorem isDecreasingProfile_add3 {f g : ℕ → ℝ → ℝ≥0} (hf : IsDecreasingProfile n f) (hg : IsDecreasingProfile n g) : IsDecreasingProfile n (f + g) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hg
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  simp [hz i hi, hz' i hi]

omit [W.IsDense] in
theorem fixed_smul_partition2 (c : ℝ≥0) {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (hDataZ : Uniform2 Z) :
    Invariant2 Z (c • partitionValue W Z) :=
  (stabilizer_fixed_closed_subcone Z).1.smul c _ (partitionElement_equivariant.perm_apply_eq_of_fixes_torsion hDataZ)

theorem fixed_averagedCombination_fiber (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ}
    (hm : m < n) (hE : Uniform2 (pair2 E₁ E₂)) (c : ℝ≥0) {M : ℕ} {Z : SampleDomain → Fin M → ZMod (p ^ n)}
    (hT : Uniform2 (pair2 (pair2 E₁ E₂) Z)) (s' : OnePoint (PrimeFieldClosure p)) :
    Invariant2 (pair2 (pair2 E₁ E₂) Z) ((averagedCombination S n N U m E₁ E₂ c Z).eval2 s') := by
  classical
  have hNondeg34 : Uniform2 Z := (nondegenerate_pair_iff.1 hT).2.1
  have hb := decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
  have hPairDetermined : determinedBy (pair2 E₁ E₂) (pair2 (pair2 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.fst h
  have hZDetermined : determinedBy Z (pair2 (pair2 E₁ E₂) Z) := fun ω ω' h => congrArg Prod.snd h
  have hl : ∀ w, Invariant2 (pair2 (pair2 E₁ E₂) Z)
      (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w ⊞₂ c • partitionValue W Z) := by
    intro w
    have hWSpec := nondegenerate_shear (p := p) hE w
    have h1 : determinedBy (projectiveForm E₁ E₂ w) (pair2 (pair2 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.fst (hWSpec.2.1 ω ω' (hPairDetermined ω ω' h))
    have h2 : determinedBy (projectiveCompanion (p := p) E₁ E₂ w) (pair2 (pair2 E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.snd (hWSpec.2.1 ω ω' (hPairDetermined ω ω' h))
    have f1 := ((equivariant_polar_layered_digit_sum S hb).eqv.perm_apply_eq_of_fixes_torsion hWSpec.1.of_pair_left).mono h1
    have f2 := ((equivariant_polar_layered_digit_sum S he).eqv.perm_apply_eq_of_fixes_torsion hWSpec.1.snd).mono h2
    have hFixed : Invariant2 (pair2 (pair2 E₁ E₂) Z) (c • partitionValue W Z) :=
      ((fixed_smul_partition2 c hNondeg34)).mono hZDetermined
    unfold pairedCone component2
    exact (stabilizer_fixed_closed_subcone _).1.box _ ((stabilizer_fixed_closed_subcone _).1.box _ f1 _ f2) _ hFixed
  unfold averagedCombination hEval6
  rw [ProjectiveFiltration.eval_smul_of_ne_zero, generic_fiber_projective_limit]
  exact (stabilizer_fixed_closed_subcone _).1.smul _ _ (AuxiliaryTheory.CoordinateModels.TensorConstruction.fixed_by_stabilizer_support_fiber_limit (fun v _ => hl _) s')

theorem localPairing_bound_frame (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo hi : ℝ}
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {t θ : ℝ≥0}
    (hThetaMulHiEq : (θ : ℝ) * hi = t) {Δ : Type} {T : SampleDomain → Δ} (hT : Loc T) (hLDetermined : determinedBy L T) (hDeterminedByLPrime : determinedBy L' T)
    (η : FrobeniusProjectiveFiltration p W.M) (hη : ∀ s', Invariant2 T (η.eval2 s')) :
    ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v)
        (θ • pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) η ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (t • layeredDigitSum S n (prefixProfile n (U.indicator 1)) L ⊞₂
        θ • layeredDigitSum S n (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) L') η := by
  classical
  set ε : ℝ≥0 := (N.card : ℝ≥0)⁻¹ with hEpsDef
  have hCardNe2 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hEpsLe : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hε2 : ε ≤ 1 - ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub hEpsLe, hEpsDef, NNReal.coe_inv, NNReal.coe_natCast]
    have : (N.card : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hCardNe2
    push_cast
    linarith
  have hMainAux := decreasing_upperBump hW hU hUI hm ε
  have hEAuxBound := decreasing_lowerBump hW hU hUI hm hEpsLe
  have hint : ∀ i, ∀ μ ∈ admissibleInterval p, partialLayerProfile U m ε i μ ≤ complementaryLayerProfile U m ε i μ ∧
      complementaryLayerProfile U m ε (i + 1) μ ≤ partialLayerProfile U m ε i μ := by
    intro i μ _
    simp only [complementaryLayerProfile, partialLayerProfile]
    constructor <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first
      | exact le_rfl
      | exact zero_le
      | omega
      | exact mul_le_mul_of_nonneg_right hε2 zero_le
      | exact mul_le_of_le_one_left zero_le tsub_le_self
  have hJointEF := IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms hE hF
  have hL : Uniform2 L := Uniform2.of_pair_left hJointEF
  have hL' : Uniform2 L' := Uniform2.snd hJointEF
  have hIndepLL : Indep L L' := Uniform2.linear_independent_of_cover hJointEF
  have hIndicatorMeasurable : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hSumBound := isDecreasingProfile_tower (n := n) hIndicatorMeasurable h1b
  have hThetaMonic := isDecreasingProfile_smul4 θ hMainAux
  have hThetaAux := isDecreasingProfile_smul4 θ hEAuxBound
  have hTEval := isDecreasingProfile_smul4 t hSumBound
  have key : ∀ μ ∈ U, θ * μ.toNNReal ≤ t := by
    intro μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, ← hThetaMulHiEq]
    have hMuProp := (hUSubsetIcc hμ).2
    rcases le_total μ 0 with h | h
    · rw [Real.toNNReal_of_nonpos h]
      have : (0 : ℝ) ≤ θ * hi := by rw [hThetaMulHiEq]; exact t.2
      simpa using this
    · rw [Real.coe_toNNReal _ h]
      exact mul_le_mul_of_nonneg_left hMuProp θ.2
  have hle : ∀ i, ∀ μ ∈ admissibleInterval p, (θ • complementaryLayerProfile U m ε) i μ ≤ (t • prefixProfile n (U.indicator 1)) i μ := by
    intro i μ _
    simp only [Pi.smul_apply, smul_eq_mul, complementaryLayerProfile, prefixProfile]
    by_cases hμ : μ ∈ U
    · have hg : indicatorWeight U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      have hk' := key μ hμ
      split_ifs with h1 h2 h3 h4
      · simp only [hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]; exact hk'
      · omega
      · simp only [Pi.smul_apply, smul_eq_mul, hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        calc θ * ((1 - ε) * μ.toNNReal) ≤ θ * μ.toNNReal :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le tsub_le_self) zero_le
          _ ≤ t := hk'
      · omega
      · simp
      · simp
    · have hg : indicatorWeight U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp [hg]
  have hxR : EquivariantPolarFamily fun E => layeredDigitSum S n (θ • complementaryLayerProfile U m ε) E ⊞₂ layeredDigitSum S n (t • prefixProfile n (U.indicator 1)) E := by
    refine EquivariantPolarFamily.mk (Eqv.box (equivariant_polar_layered_digit_sum S hThetaMonic).eqv (equivariant_polar_layered_digit_sum S hTEval).eqv) fun E hE => ?_
    rw [← weighted_sum_add S hThetaMonic hTEval hE]
    exact (equivariant_polar_layered_digit_sum S (isDecreasingProfile_add3 hThetaMonic hTEval)).outputNode E hE
  rw [projective_eq_digit_sums_of_frame S hMainAux hEAuxBound hint hE hF, smul_box, ← layeredDigitSum_smul S hMainAux θ hL, ← layeredDigitSum_smul S hEAuxBound θ hL',
    ← layeredDigitSum_smul S hSumBound t hL]
  exact localPairing_add_le_of_le η _ hT hη hL hIndepLL hLDetermined hDeterminedByLPrime (equivariant_polar_layered_digit_sum S hThetaMonic) (equivariant_polar_layered_digit_sum S hTEval) hxR (weighted_sum_mono S hThetaMonic hTEval hle)
    (weighted_sum_mono S hTEval hTEval fun _ _ _ => le_rfl) ((equivariant_polar_layered_digit_sum S hThetaAux).outputNode L' hL') ((equivariant_polar_layered_digit_sum S hThetaAux).eqv.perm_apply_eq_of_fixes_torsion hL')

theorem localPairing_averaged_bound (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) {v : OnePoint (ZMod p)} (hWitness : v ∉ N)
    {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') (c t : ℝ≥0) {I J : Finset CoordSlot} {M : ℕ}
    {Z : SampleDomain → Fin M → ZMod (p ^ n)} (hNondeg34 : Uniform2 Z) (hZCopySupport : (SignedDigitExpansion.copySupport J).Is Z)
    (hI : DependsOn (pair2 E₁ E₂) (I : Set CoordSlot)) (hIJ : Disjoint I J) :
    ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (t • layeredDigitSum S n (prefixProfile n (U.indicator 1)) L) (averagedCombination S n N U m E₁ E₂ c Z) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (t • layeredDigitSum S n (prefixProfile n (U.indicator 1)) L) (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  classical
  have hCardNe2 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  set B := SignedDigitExpansion.copySupport J with hSumEq17
  set x := t • layeredDigitSum S n (prefixProfile n (U.indicator 1)) L with hxDef
  set ξ := averagedProjectiveFiltration S n N U m E₁ E₂ with hXiDef
  have hF' : averagedCombination S n N U m E₁ E₂ c Z = ξ ⊞₂ ProjectiveFiltration.constantLift _ (c • SignedDigitExpansion.top W B) := by
    rw [averagedCombination_split S hW hU hUI hm hk hE c hNondeg34 hZCopySupport hI hIJ, hZCopySupport.top (W := W)]
  have hXiEq : ξ = averagedCombination S n N U m E₁ E₂ c Z ⊞₂ ProjectiveFiltration.constantLift _ (c • SignedDigitExpansion.neg2 W B) := by
    have hSignedSpec := SignedDigitExpansion.of_equiv2 (W := W) B
    have hStepAll := fun w => pairCombination_signedDigit_structure S hW hU hUI hm hE hI hIJ (J := J) w
    have hCompEq : ∀ w, pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w =
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w ⊞₂ c • SignedDigitExpansion.top W B) ⊞₂
          c • SignedDigitExpansion.neg2 W B := fun w =>
      ((hSignedSpec.smul c).box_opposite_cancel (hSignedSpec.compatible_smul_pair (hStepAll w) c)).symm
    have hCancels2 : ∀ w, Filtration2.CancelsOnSteps (SignedDigitExpansion.neg2 W B) (SignedDigitExpansion.top W B)
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w ⊞₂ c • SignedDigitExpansion.top W B) := fun w =>
      (hSignedSpec.compatible_box (hStepAll w) (hSignedSpec.compatible_smul hSignedSpec.compatible_left c)).symm
    rw [hXiDef]
    unfold averagedCombination averagedProjectiveFiltration hEval6
    rw [← hZCopySupport.top (W := W)]
    conv_lhs => rw [show (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂
        (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) = fun v =>
        (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) ⊞₂
          c • SignedDigitExpansion.top W B) ⊞₂ (fun _ => c) v • SignedDigitExpansion.neg2 W B from funext fun v => hCompEq _]
    rw [projective_limit_add_cancelling_smul p (N.map (embed2 (K := PrimeFieldClosure p) p)) _ hSignedSpec.symm (fun v _ => hCancels2 _) (fun _ => c)]
    rw [smul_box, Finset.sum_const, Finset.card_map, ← ProjectiveFiltration.constantLift_smul, smul_smul, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hCardNe2, one_mul]
  have hfin : ξ.HasFiniteDegree2 := averaged_filtration_hasFiniteDegree S hW hU hUI hm hk hE
  have hValid : (averagedCombination S n N U m E₁ E₂ c Z).HasFiniteDegree2 := by
    rw [hF']
    exact hfin.box (constantLift_residue_prop _)
  have hD := LocalModels.ProjectiveFiltration.finiteDegree_box_and_score_le {embed2 (K := PrimeFieldClosure p) p v} (fun _ => x) hValid (constantLift_residue_prop (c • SignedDigitExpansion.neg2 W B))
  rw [← hXiEq] at hD
  have hD0 := LocalModels.ProjectiveFiltration.finiteDegree_box_and_score_le (∅ : Finset (OnePoint (PrimeFieldClosure p))) (fun _ => x) hfin (constantLift_residue_prop (c • SignedDigitExpansion.top W B))
  rw [← hF'] at hD0
  rw [ProjectiveFiltration.filtrationScore_constantLift] at hD hD0
  unfold ProjectiveFiltration.filtrationScore at hD hD0
  simp at hD hD0
  have hDependsOn : DependsOn L (I : Set CoordSlot) := by
    obtain ⟨g, hg, rfl, rfl, -⟩ := hF
    intro ω ω' h
    have h2 := hI h
    simp only [pair2, Prod.mk.injEq] at h2
    simp [ratio_scalar_descends, Fin.sum_univ_two, h2.1, h2.2]
  have hL : Uniform2 L := Uniform2.of_pair_left (IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms hE hF)
  have hIndicatorMeasurable : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := isDecreasingProfile_tower (n := n) hIndicatorMeasurable h1b
  have hoff : StepsDisjointGenerated W J (layeredDigitSum S n (prefixProfile n (U.indicator 1)) L) :=
    ((fixed_layeredDigitSum S hx hL).supported_on_of_depends_on hDependsOn).agreeOff hIJ.symm
  have hon : SupportedOn J (SignedDigitExpansion.neg2 W B) := DigitPartitions.copySupport_on_iff.1 (SignedDigitExpansion.on_top (W := W) B).2
  have h0 : pairing2 (SignedDigitExpansion.neg2 W B) (layeredDigitSum S n (prefixProfile n (U.indicator 1)) L) = 0 :=
    gram_eq_zero_of_polar_supported (SignedDigitExpansion.outputNode (W := W) B).2 hon hoff
  have hip : pairing2 x (c • SignedDigitExpansion.neg2 W B) = 0 := by
    rw [hxDef, inner_smul_right2, inner_smul_left2, inner_comm, h0]
    simp
  linarith

end ZeroEstimates.PairingAverages
