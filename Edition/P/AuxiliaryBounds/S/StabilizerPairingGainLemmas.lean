/- Reading edition
Shows fixed polar stabilizer-fixed sets are tangent realizations and proves pairing gain
and pairing decrease estimates when independent partition elements are added to box sums,
coordinate by coordinate or all together.
-/

module
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.A.AdaptedPathMassDefectOverField
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.AuxiliaryBounds.I.IndependentUpdatePairingBounds
public import P.AuxiliaryBounds.B.BusemannAdditivityForSplitVectors
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Cone
variable {h : LocalExpansionData L}

theorem zeroMoment_fixed_closed {Γ : Type} (Z : SampleDomain → Γ) : IsBoxCone {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 Z y}  where
  zero := ⟨DigitPartitionGeometry.zero_inFixedPolar, (stabilizer_fixed_closed_subcone Z).1.zero⟩
  smul a x hx := ⟨h.polar_weighted_box.2.2 a x hx.1, (stabilizer_fixed_closed_subcone Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨h.polar_weighted_box.2.1 x y hx.1 hy.1, (stabilizer_fixed_closed_subcone Z).1.box x hx.2 y hy.2⟩

theorem smul_partition_mem_zeroMoment_fixed {Γ Δ : Type} {T : SampleDomain → Γ} {Z : SampleDomain → Δ} (hT : Loc T) (hDataZ : determinedBy Z T) (c : ℝ≥0) :
    c • partitionValue h.W Z ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 T y} :=
  (zeroMoment_fixed_closed (h := h) T).smul c _ ⟨polar_partitionElement (hT.of_determined hDataZ), (partitionElement_fixedByStabilizer (hT.of_determined hDataZ)).mono hDataZ⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, SampleDomain → Γ α} {Θ : Type} {G : SampleDomain → Θ}

theorem sum_update_add_comm (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G) {x : σ → h.W.M.F}
    (hx : ∀ β, x β ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y}) {r : h.W.M.F} (hr : PrimeCoordinates.Invariant2 G r)
    (α : σ) {v u : h.W.M.F} (hWitness : v ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T α) y})
    (hu : u ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T α) y}) :
    (coneSum Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      coneSum Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  haveI := h.isDense
  set x₁ := Function.update x α v
  have hK : ∀ β, IsBoxCone {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y} := fun β => zeroMoment_fixed_closed (T β)
  have hN : ∀ β, ∀ z ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y}, InFixedPolar z ∧ PrimeCoordinates.Invariant2 (T β) z :=
    fun β z hz => hz
  have hx₁ : ∀ β, x₁ β ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using hWitness
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → h.W.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (indep_sum_with_extra_factor hT hJointIndep hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : coneSum Finset.univ x₂ = u := by
    rw [DigitPartitions.finsetBoxSum_eq_single (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have hFixTranspose : ∀ β (z : h.W.M.F), PrimeCoordinates.Invariant2 (T β) z → PrimeCoordinates.Invariant2 (fun ω α => T α ω) z :=
    fun β z hz => hz.mono fun ω ω' e => congrFun e β
  have hb : coneSum Finset.univ x₁ ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (fun ω α => T α ω) y} :=
    (zeroMoment_fixed_closed _).coneSum fun β _ => ⟨(hx₁ β).1, hFixTranspose β _ (hx₁ β).2⟩
  have e₃ := (indep_product_formulas hJointIndep hb.1 hu.1 (h.polar_weighted_box.2.1 _ _ hb.1 hu.1) hb.2 (hFixTranspose α u hu.2) hr
    (stabilizer_fixed_closed_subcone G).1.zero).2.2
  rw [box_zero, box_zero] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [e₄]
  congr 1
  funext β
  by_cases hb : β = α
  · subst hb; simp [x₁, x₂]
  · simp [x₁, x₂, hb, box_zero]

end Cone

section MixedSums
variable {h : LocalExpansionData L} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, SampleDomain → Γ α} {Θ : Type}
  {G : SampleDomain → Θ}

theorem hMemShift {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y}) {r : h.W.M.F}
    (hr : PrimeCoordinates.Invariant2 G r) (hr0 : InFixedPolar r) (α : σ) {VCodomain : Type} {V : SampleDomain → VCodomain} {v : h.W.M.F} (hNz2 : InFixedPolar v)
    (hVFixed : PrimeCoordinates.Invariant2 V v) :
    coneSum Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
  refine (zeroMoment_fixed_closed _).box _ ((zeroMoment_fixed_closed _).coneSum fun β _ => ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨hNz2, hVFixed.mono (Locality.fst_factors_through_pair _ _)⟩
    · simp only [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e => ?_⟩
      simp only [pair2, Prod.mk.injEq] at e
      exact congrFun e.2.1 ⟨β, hb⟩
  · intro ω ω' e
    simp only [pair2, Prod.mk.injEq] at e
    exact e.2.2

theorem pairing_gain_single_update (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y}) {r : h.W.M.F}
    (hr : PrimeCoordinates.Invariant2 G r) (hr0 : InFixedPolar r) {y : h.W.M.F} (hy : InFixedPolar y) (α : σ) {VCodomain SecondCodomain : Type}
    {V : SampleDomain → VCodomain} {Z : SampleDomain → SecondCodomain} {v : h.W.M.F} (hWitness : v ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T α) y})
    (hVFixed : PrimeCoordinates.Invariant2 V v) (hDataZ : Indep Z (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : determinedBy Z (T α)) (c : ℝ≥0) :
    (h.stageFactor p).b y ((h.stageFactor p).nu2 (coneSum Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * pairing2 y (partitionValue h.W Z) ≤
      (h.stageFactor p).b y ((h.stageFactor p).nu2
        (coneSum Finset.univ (Function.update x α (v ⊞₂ c • partitionValue h.W Z)) ⊞₂ r)) := by
  rw [← sum_update_add_comm hT hJointIndep hx hr α hWitness (smul_partition_mem_zeroMoment_fixed (hT.1 α) hZT c)]
  have hP := hMemShift hx hr hr0 α hWitness.1 hVFixed
  by_cases hc : c = 0
  · subst hc
    simp [box_zero]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((PartitionPath.F (Setoid.ker Z)).scale_transfer_props (c : ℝ)).IsAdapted2 := (partitionPath_isAdapted hDataZ.1).imp fun _ hq => hq.scale_transfer_props hc'
    have hF : h.W.F ((PartitionPath.F (Setoid.ker Z)).scale_transfer_props (c : ℝ)) = c • partitionValue h.W Z :=
      h.W.scale c _ hc (partitionPath_isAdapted hDataZ.1)
    have hu : PrimeCoordinates.Invariant2 Z (h.W.F ((PartitionPath.F (Setoid.ker Z)).scale_transfer_props (c : ℝ))) := by
      rw [hF]; exact (stabilizer_fixed_closed_subcone Z).1.smul c _ (partitionElement_fixedByStabilizer hDataZ.1)
    have hr' := pairing_add_gram_le hI p hDataZ hp hu hP.2 hP.1.mean2 hy.mean2
    rwa [hF, inner_smul_right2] at hr'

theorem dist_scaled_neg_top (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {Codomain2 : Type} {B : SignedDigitExpansion} {Y : SampleDomain → Codomain2} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((h.stageFactor p).nu2 (t • c • B.neg2 h.W)) ((h.stageFactor p).nu2 (t • c • B.top h.W)) =
      t * dist (c • B.neg2 h.W) (c • B.top h.W) := by
  have hL : Loc Y := hB.compare_of_coordinate_dependence
  have hn : (PartitionPath.move (↑B.g) (PartitionPath.negStep ⊤ B.I)).IsAdapted2 :=
    PartitionPath.IsAdapted2.move (⟨B.I, PartitionPath.supported_negative_step le_top⟩ : (PartitionPath.negStep ⊤ B.I).IsAdapted2) B.g.2
  have hNegEq : B.neg2 h.W = h.W.F (PartitionPath.move (↑B.g) (PartitionPath.negStep ⊤ B.I)) :=
    smul_F_of_adapted B.g ⟨B.I, PartitionPath.supported_negative_step le_top⟩
  have hTopEq : B.top h.W = h.W.F (PartitionPath.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, MetricCone.dist_smul_smul]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with hz | hz
    · subst hz; simp
    · subst hz; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ hq => hq.scale_transfer_props hk'
    have ht' := (partitionPath_isAdapted hL).imp fun _ hq => hq.scale_transfer_props hk'
    rw [hNegEq, hTopEq, ← h.W.scale _ _ hk hn, ← h.W.scale _ _ hk (partitionPath_isAdapted hL), hI p _ _ hn' ht',
      centered_of_first_moment_zero (h.W.degree_norm_embed hn').1, centered_of_first_moment_zero (h.W.degree_norm_embed ht').1,
      h.W.scale _ _ hk hn, h.W.scale _ _ hk (partitionPath_isAdapted hL), MetricCone.dist_smul_smul]
    push_cast
    ring

theorem pairing_le_single_update (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y}) {r : h.W.M.F}
    (hr : PrimeCoordinates.Invariant2 G r) (hr0 : InFixedPolar r) {y : h.W.M.F} (hy : InFixedPolar y) (α : σ) {VCodomain Codomain2 : Type} [Fintype Codomain2]
    {V : SampleDomain → VCodomain} {Y : SampleDomain → Codomain2} {v : h.W.M.F} (hWitness : v ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T α) y})
    (hVFixed : PrimeCoordinates.Invariant2 V v) (hYNondeg2 : Uniform2 Y) (hY : Indep Y (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hYDetermined : determinedBy Y (T α)) (hyV : PrimeCoordinates.Invariant2 (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (h.stageFactor p).b y ((h.stageFactor p).nu2
        (coneSum Finset.univ (Function.update x α (v ⊞₂ c • partitionValue h.W Y)) ⊞₂ r)) ≤
      (h.stageFactor p).b y ((h.stageFactor p).nu2 (coneSum Finset.univ (Function.update x α v) ⊞₂ r)) := by
  haveI := h.isDense
  rw [← sum_update_add_comm hT hJointIndep hx hr α hWitness (smul_partition_mem_zeroMoment_fixed (hT.1 α) hYDetermined c)]
  have hP := hMemShift hx hr hr0 α hWitness.1 hVFixed
  set P := coneSum Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, hBSpec⟩ := hYNondeg2.exists_representative_of_blocks hY
  have hTopEq : B.top h.W = partitionValue h.W Y := hB.top
  have hsum : c • B.neg2 h.W ⊞₂ c • B.top h.W = 0 := smul_box_eq_zero (DigitPartitions.neg_box_top2 B) c
  have hFixPair : ∀ z : h.W.M.F, PrimeCoordinates.Invariant2 (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      MetricCone.Orthogonal2 (c • B.neg2 h.W) (c • B.top h.W) z := fun z hz => by
    have hq := DigitPartitions.orthogonal_of_opposite_cancels_on_steps B.of_equiv2 (SignedDigitExpansion.cancelsOnSteps_of_adapted (hz.agreeOff hBSpec))
    unfold MetricCone.Orthogonal2 at hq ⊢
    rw [inner_smul_right2, inner_smul_right2]
    linear_combination (c : ℝ) * hq
  have hPAux := hFixPair P hP.2
  have hon : B.On2 (B.top h.W) := by
    rw [hTopEq]; exact (partitionElement_fixedByStabilizer hYNondeg2.1).on hB.ge
  have hRelSmul : MetricCone.Orthogonal2 (c • B.neg2 h.W) (c • B.top h.W) (c • B.top h.W) := by
    have hq := DigitPartitions.orthogonal_top_neg hon
    unfold MetricCone.Orthogonal2 at hq ⊢
    rw [inner_smul_smul, inner_smul_smul]
    linear_combination (c : ℝ) * c * hq
  have hTopMomentZero : (B.top h.W).mean2 = 0 := by rw [hTopEq]; exact (polar_partitionElement hYNondeg2.1).mean2
  have hNegMomentZero : (B.neg2 h.W).mean2 = 0 := by
    have hq := congrArg Filtration2.mean2 (DigitPartitions.neg_box_top2 (W := h.W) B)
    rw [Filtration2.degree_box, hTopMomentZero, Filtration2.first_moment_eq_zero2, add_zero] at hq
    exact hq
  have hSumMomentZero : (P ⊞₂ c • B.top h.W).mean2 = 0 := by
    rw [Filtration2.degree_box, Filtration2.degree_smul, hP.1.mean2, hTopMomentZero, mul_zero, add_zero]
  have hMomentAux := busemann_add_gram_le (h.stageFactor p) hSumMomentZero (by rw [Filtration2.degree_smul, hNegMomentZero, mul_zero])
    (by rw [Filtration2.degree_smul, hTopMomentZero, mul_zero]) hy.mean2 hsum (dist_scaled_neg_top hI p hB c) (Orthogonal2.box hsum hPAux hRelSmul)
  have e : P ⊞₂ c • B.top h.W ⊞₂ c • B.neg2 h.W = P := by
    rw [Orthogonal2.box_assoc2 hsum hPAux hRelSmul, box_comm (c • B.top h.W), hsum, box_zero]
  have hGramZero : pairing2 y (c • B.neg2 h.W) = 0 := by
    have hq := DigitPartitions.orthogonal_of_opposite_cancels_on_steps B.of_equiv2 (SignedDigitExpansion.cancelsOnSteps_of_adapted (hyV.agreeOff hBSpec))
    have h0 : pairing2 y (partitionValue h.W Y) = 0 := (gram_partition_pair_of_indep hY.symm hyV).2
    unfold MetricCone.Orthogonal2 at hq
    rw [hTopEq, h0, zero_add] at hq
    rw [inner_smul_right2, hq, mul_zero]
  rw [e, hGramZero, add_zero, hTopEq] at hMomentAux
  exact hMomentAux

theorem pairing_gain_sum_updates (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : PrimeCoordinates.Invariant2 G r) (hr0 : InFixedPolar r) {y : h.W.M.F} (hy : InFixedPolar y) {VCodomain SecondCodomain : σ → Type}
    {V : ∀ α, SampleDomain → VCodomain α} {Z : ∀ α, SampleDomain → SecondCodomain α} {x₀ : σ → h.W.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T α) y}) (hV : ∀ α, PrimeCoordinates.Invariant2 (V α) (x₀ α))
    (hDataZ : ∀ α, Indep (Z α) (pair2 (V α) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, determinedBy (Z α) (T α)) (c : σ → ℝ≥0) :
    (h.stageFactor p).b y ((h.stageFactor p).nu2 (coneSum Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * pairing2 y (partitionValue h.W (Z α)) ≤
      (h.stageFactor p).b y ((h.stageFactor p).nu2
        (coneSum Finset.univ (fun α => x₀ α ⊞₂ c α • partitionValue h.W (Z α)) ⊞₂ r)) := by
  refine telescoping_increment_bound (fun x => (h.stageFactor p).b y ((h.stageFactor p).nu2 (coneSum Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α hAlpha5
  set shiftedFamily3 : σ → h.W.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • partitionValue h.W (Z β) else x₀ β
  have hmem : ∀ β, shiftedFamily3 β ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [shiftedFamily3, hb, ↓reduceIte]
      exact (zeroMoment_fixed_closed _).box _ (hx₀ β) _ (smul_partition_mem_zeroMoment_fixed (hT.1 β) (hZT β) (c β))
    · simp only [shiftedFamily3, hb, ↓reduceIte]
      exact hx₀ β
  have hs := pairing_gain_single_update hI p hT hJointIndep hmem hr hr0 hy α (hx₀ α) (hV α) (hDataZ α) (hZT α) (c α)
  have e : Function.update shiftedFamily3 α (x₀ α) = shiftedFamily3 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [shiftedFamily3, hAlpha5]
    · simp [Function.update_of_ne hb]
  rw [e] at hs
  exact hs

theorem pairing_le_sum_updates (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : PrimeCoordinates.Invariant2 G r) (hr0 : InFixedPolar r) {y : h.W.M.F} (hy : InFixedPolar y) {VCodomain Codomain2 : σ → Type}
    [∀ α, Fintype (Codomain2 α)] {V : ∀ α, SampleDomain → VCodomain α} {Y : ∀ α, SampleDomain → Codomain2 α} {v : σ → h.W.M.F}
    (hWitness : ∀ α, v α ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T α) y}) (hV : ∀ α, PrimeCoordinates.Invariant2 (V α) (v α))
    (hYNondeg2 : ∀ α, Uniform2 (Y α)) (hY : ∀ α, Indep (Y α) (pair2 (V α) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hYDetermined : ∀ α, determinedBy (Y α) (T α))
    (hyV : ∀ α, PrimeCoordinates.Invariant2 (pair2 (V α) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (h.stageFactor p).b y ((h.stageFactor p).nu2
        (coneSum Finset.univ (fun α => v α ⊞₂ c α • partitionValue h.W (Y α)) ⊞₂ r)) ≤
      (h.stageFactor p).b y ((h.stageFactor p).nu2 (coneSum Finset.univ v ⊞₂ r)) := by
  have hs := telescoping_increment_bound (fun x => (h.stageFactor p).b y ((h.stageFactor p).nu2 (coneSum Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • partitionValue h.W (Y α)) v (fun _ => 0) ?_
  · simpa using hs
  intro S α hAlpha5
  set shiftedFamily3 : σ → h.W.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • partitionValue h.W (Y β)
  have hmem : ∀ β, shiftedFamily3 β ∈ {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [shiftedFamily3, hb, ↓reduceIte]
      exact hWitness β
    · simp only [shiftedFamily3, hb, ↓reduceIte]
      exact (zeroMoment_fixed_closed _).box _ (hWitness β) _ (smul_partition_mem_zeroMoment_fixed (hT.1 β) (hYDetermined β) (c β))
  have hk := pairing_le_single_update hI p hT hJointIndep hmem hr hr0 hy α (hWitness α) (hV α) (hYNondeg2 α) (hY α) (hYDetermined α) (hyV α) (c α)
  have e : Function.update shiftedFamily3 α (v α ⊞₂ c α • partitionValue h.W (Y α)) = shiftedFamily3 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [shiftedFamily3, hAlpha5]
    · simp [Function.update_of_ne hb]
  rw [e] at hk
  simpa using hk

omit [Fintype σ] [DecidableEq σ] in
theorem fixed_by_stabilizer_of_determined_by3 {CoordType : σ → Type} {X : ∀ α, SampleDomain → CoordType α} {y : h.W.M.F} (hy : PrimeCoordinates.Invariant2 (fun ω α => X α ω) y)
    (hDetermined12 : ∀ β, determinedBy (X β) (T β)) (α : σ) {VCodomain : Type} {V : SampleDomain → VCodomain} (hVDetermined3 : determinedBy (X α) V) :
    PrimeCoordinates.Invariant2 (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [pair2, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact hVDetermined3 ω ω' e.1
  · exact hDetermined12 β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end MixedSums

end ZeroEstimates.Field.Quantitative2
