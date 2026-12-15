/- Reading edition
Combines independence chaining, closure of zero-moment fixed sets, and a telescoping
increment lemma to bound pairings after adding independent partition elements to each
coordinate of a sum, in both directions.
-/

module

public import P.AuxiliaryBounds.A.AdaptedPathMassDefect
public import P.AuxiliaryBounds.B.BusemannAdditivityForSplitVectors
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

section Vars
variable {Γ Δ Θ : Type}

theorem determined_by_trans {Λ : Type} {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} {Z₃ : SampleDomain → Λ} (h : determinedBy Z₁ Z₂) (h' : determinedBy Z₂ Z₃) :
    determinedBy Z₁ Z₃ := fun ω ω' e => h ω ω' (h' ω ω' e)

theorem indep_pair_of_indep_chain {Z : SampleDomain → Γ} {B : SampleDomain → Δ} {D : SampleDomain → Θ} (h : Indep Z B) (h' : Indep (pair2 Z B) D) :
    Indep Z (pair2 B D) :=
  (Indep.box_assoc2 (Z₁ := D) (Z₂ := Z) (Z₃ := B) h'.symm h).2.mono (Locality.factors_through_self Z)
    fun ω ω' e => by
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.2, e.1⟩

theorem indep_coord_of_digit_index_ne {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] [Fintype Θ]
    {T : ∀ α, SampleDomain → Γ α} {G : SampleDomain → Θ} (h : Uniform2 (pair2 (fun ω α => T α ω) G)) (α : σ) :
    Indep (T α) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G) := by
  obtain ⟨hT, -, hJointIndep⟩ := nondegenerate_pair_iff.1 h
  have hs := Locality.nondegenerate_comp_equiv hT (Equiv.piSplitAt α Γ)
  have hs' : Uniform2 (pair2 (T α) fun ω (β : {β // β ≠ α}) => T β ω) := hs
  refine indep_pair_of_indep_chain (nondegenerate_pair_iff.1 hs').2.2 (hJointIndep.mono ?_ (Locality.factors_through_self G))
  intro ω ω' e
  simp only [pair2, Prod.mk.injEq]
  exact ⟨congrFun e α, funext fun β => congrFun e β⟩

end Vars

theorem pair_determinedBy_restrict_union {Γ Δ Θ : Type} {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} {Z : SampleDomain → Θ} (h₁ : determinedBy Z₁ Z) (h₂ : determinedBy Z₂ Z) :
    determinedBy (pair2 Z₁ Z₂) Z := fun ω ω' e => by
  simp only [pair2, Prod.mk.injEq]
  exact ⟨h₁ ω ω' e, h₂ ω ω' e⟩

section Cone
variable {A : ArithmeticModel}

theorem zeroMoment_fixed_closed {Γ : Type} (Z : SampleDomain → Γ) : IsBoxCone {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 Z y} where
  zero := ⟨Filtration2.first_moment_eq_zero2, (stabilizer_fixed_closed_subcone Z).1.zero⟩
  smul a x hx := ⟨by rw [Filtration2.degree_smul, hx.1, mul_zero], (stabilizer_fixed_closed_subcone Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨by rw [Filtration2.degree_box, hx.1, hy.1, add_zero], (stabilizer_fixed_closed_subcone Z).1.box x hx.2 y hy.2⟩

theorem smul_partition_mem_zeroMoment_fixed {Γ Δ : Type} {T : SampleDomain → Γ} {Z : SampleDomain → Δ} (hT : Loc T) (hDataZ : determinedBy Z T) (c : ℝ≥0) :
    c • partitionValue A.toEquivariantModel Z ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 T y} :=
  (zeroMoment_fixed_closed T).smul c _ ⟨(polar_partitionElement (hT.of_determined hDataZ)).mean2, (partitionElement_fixedByStabilizer (hT.of_determined hDataZ)).mono hDataZ⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, SampleDomain → Γ α} {Θ : Type} {G : SampleDomain → Θ}

theorem sum_update_add_comm (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G) {x : σ → A.M.F}
    (hx : ∀ β, x β ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y}) {r : A.M.F} (hr : PrimeCoordinates.Invariant2 G r)
    (α : σ) {v u : A.M.F} (hWitness : v ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) y})
    (hu : u ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) y}) :
    (coneSum Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      coneSum Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  set x₁ := Function.update x α v
  have hK : ∀ β, IsBoxCone {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y} := fun β => zeroMoment_fixed_closed (T β)
  have hN : ∀ β, ∀ z ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y}, InFixedPolar z ∧ PrimeCoordinates.Invariant2 (T β) z :=
    fun β z hz => ⟨polar_of_firstMoment_eq_zero hz.1, hz.2⟩
  have hx₁ : ∀ β, x₁ β ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using hWitness
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → A.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (indep_sum_with_extra_factor hT hJointIndep hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : coneSum Finset.univ x₂ = u := by
    rw [DigitPartitions.finsetBoxSum_eq_single (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have hFixedByFullFamily : ∀ β (z : A.M.F), PrimeCoordinates.Invariant2 (T β) z → PrimeCoordinates.Invariant2 (fun ω α => T α ω) z :=
    fun β z h => h.mono fun ω ω' e => congrFun e β
  have hb : coneSum Finset.univ x₁ ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (fun ω α => T α ω) y} :=
    (zeroMoment_fixed_closed _).coneSum fun β _ => ⟨(hx₁ β).1, hFixedByFullFamily β _ (hx₁ β).2⟩
  have e₃ := (indep_product_formulas hJointIndep (polar_of_firstMoment_eq_zero hb.1) (polar_of_firstMoment_eq_zero hu.1)
    (polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hb.1, hu.1, add_zero])) hb.2 (hFixedByFullFamily α u hu.2) hr (stabilizer_fixed_closed_subcone G).1.zero).2.2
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

theorem telescoping_increment_bound {σ : Type} [Fintype σ] [DecidableEq σ] {X : Type} (ψ : (σ → X) → ℝ) (x₀ x₁ : σ → X)
    (δ : σ → ℝ)
    (h : ∀ (S : Finset σ) (α : σ), α ∉ S → ψ (fun β => if β ∈ S then x₁ β else x₀ β) + δ α ≤
      ψ (Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α))) :
    ψ x₀ + ∑ α, δ α ≤ ψ x₁ := by
  have key : ∀ S : Finset σ, ψ x₀ + ∑ α ∈ S, δ α ≤ ψ (fun β => if β ∈ S then x₁ β else x₀ β) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S ha ih =>
      rw [Finset.sum_insert ha]
      have step := h S α ha
      have e : Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α) =
          fun β => if β ∈ insert α S then x₁ β else x₀ β := by
        funext β
        by_cases hb : β = α
        · subst hb; simp
        · simp [hb]
      rw [e] at step
      linarith
  simpa using key Finset.univ

section MixedSums
variable {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, SampleDomain → Γ α} {Θ : Type}
  {G : SampleDomain → Θ}

theorem hMemShift {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y}) {r : A.M.F}
    (hr : PrimeCoordinates.Invariant2 G r) (hr0 : r.mean2 = 0) (α : σ) {VCodomain : Type} {V : SampleDomain → VCodomain} {v : A.M.F} (hNz2 : v.mean2 = 0)
    (hVFixed : PrimeCoordinates.Invariant2 V v) :
    coneSum Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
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

theorem pairing_gain_single_update (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y}) {r : A.M.F}
    (hr : PrimeCoordinates.Invariant2 G r) (hr0 : r.mean2 = 0) {y : A.M.F} (hy : y.mean2 = 0) (α : σ) {VCodomain SecondCodomain : Type}
    {V : SampleDomain → VCodomain} {Z : SampleDomain → SecondCodomain} {v : A.M.F} (hWitness : v ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) y})
    (hVFixed : PrimeCoordinates.Invariant2 V v) (hDataZ : Indep Z (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : determinedBy Z (T α)) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu2 (coneSum Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * pairing2 y (partitionValue A.toEquivariantModel Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu2
        (coneSum Finset.univ (Function.update x α (v ⊞₂ c • partitionValue A.toEquivariantModel Z)) ⊞₂ r)) := by
  rw [← sum_update_add_comm hT hJointIndep hx hr α hWitness (smul_partition_mem_zeroMoment_fixed (hT.1 α) hZT c)]
  have hP := hMemShift hx hr hr0 α hWitness.1 hVFixed
  by_cases hc : c = 0
  · subst hc
    simp [box_zero]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((PartitionPath.F (Setoid.ker Z)).scale_transfer_props (c : ℝ)).IsAdapted2 := (partitionPath_isAdapted hDataZ.1).imp fun _ h => h.scale_transfer_props hc'
    have hF : A.F ((PartitionPath.F (Setoid.ker Z)).scale_transfer_props (c : ℝ)) = c • partitionValue A.toEquivariantModel Z :=
      A.toEquivariantModel.scale c _ hc (partitionPath_isAdapted hDataZ.1)
    have hu : PrimeCoordinates.Invariant2 Z (A.F ((PartitionPath.F (Setoid.ker Z)).scale_transfer_props (c : ℝ))) := by
      rw [hF]; exact (stabilizer_fixed_closed_subcone Z).1.smul c _ (partitionElement_fixedByStabilizer hDataZ.1)
    have h := pairing_add_gram_le hI ℓ hDataZ hp hu hP.2 hP.1 hy
    rwa [hF, inner_smul_right2] at h

theorem dist_scaled_neg_top (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {Codomain2 : Type} {B : SignedDigitExpansion} {Y : SampleDomain → Codomain2} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((A.pl ℓ).nu2 (t • c • B.neg2 A.toEquivariantModel)) ((A.pl ℓ).nu2 (t • c • B.top A.toEquivariantModel)) =
      t * dist (c • B.neg2 A.toEquivariantModel) (c • B.top A.toEquivariantModel) := by
  have hL : Loc Y := hB.compare_of_coordinate_dependence
  have hn : (PartitionPath.move (↑B.g) (PartitionPath.negStep ⊤ B.I)).IsAdapted2 :=
    PartitionPath.IsAdapted2.move (⟨B.I, PartitionPath.supported_negative_step le_top⟩ : (PartitionPath.negStep ⊤ B.I).IsAdapted2) B.g.2
  have hNegEqMovedPath : B.neg2 A.toEquivariantModel = A.F (PartitionPath.move (↑B.g) (PartitionPath.negStep ⊤ B.I)) :=
    smul_F_of_adapted B.g ⟨B.I, PartitionPath.supported_negative_step le_top⟩
  have hTopEq : B.top A.toEquivariantModel = A.F (PartitionPath.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, MetricCone.dist_smul_smul]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with h | h
    · subst h; simp
    · subst h; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ h => h.scale_transfer_props hk'
    have ht' := (partitionPath_isAdapted hL).imp fun _ h => h.scale_transfer_props hk'
    rw [hNegEqMovedPath, hTopEq, ← A.toEquivariantModel.scale _ _ hk hn, ← A.toEquivariantModel.scale _ _ hk (partitionPath_isAdapted hL), hI ℓ _ _ hn' ht',
      centered_of_first_moment_zero (A.toEquivariantModel.degree_norm_embed hn').1, centered_of_first_moment_zero (A.toEquivariantModel.degree_norm_embed ht').1,
      A.toEquivariantModel.scale _ _ hk hn, A.toEquivariantModel.scale _ _ hk (partitionPath_isAdapted hL), MetricCone.dist_smul_smul]
    push_cast
    ring

theorem pairing_le_single_update (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y}) {r : A.M.F}
    (hr : PrimeCoordinates.Invariant2 G r) (hr0 : r.mean2 = 0) {y : A.M.F} (hy : y.mean2 = 0) (α : σ) {VCodomain Codomain2 : Type} [Fintype Codomain2]
    {V : SampleDomain → VCodomain} {Y : SampleDomain → Codomain2} {v : A.M.F} (hWitness : v ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) y})
    (hVFixed : PrimeCoordinates.Invariant2 V v) (hYNondeg2 : Uniform2 Y) (hY : Indep Y (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hYDetermined : determinedBy Y (T α)) (hyV : PrimeCoordinates.Invariant2 (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu2
        (coneSum Finset.univ (Function.update x α (v ⊞₂ c • partitionValue A.toEquivariantModel Y)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu2 (coneSum Finset.univ (Function.update x α v) ⊞₂ r)) := by
  rw [← sum_update_add_comm hT hJointIndep hx hr α hWitness (smul_partition_mem_zeroMoment_fixed (hT.1 α) hYDetermined c)]
  have hP := hMemShift hx hr hr0 α hWitness.1 hVFixed
  set P := coneSum Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, hBProperty⟩ := hYNondeg2.exists_representative_of_blocks hY
  have hTopEq : B.top A.toEquivariantModel = partitionValue A.toEquivariantModel Y := hB.top
  have hsum : c • B.neg2 A.toEquivariantModel ⊞₂ c • B.top A.toEquivariantModel = 0 := smul_box_eq_zero (DigitPartitions.neg_box_top2 B) c
  have hFixedByNestedPair : ∀ z : A.M.F, PrimeCoordinates.Invariant2 (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      MetricCone.Orthogonal2 (c • B.neg2 A.toEquivariantModel) (c • B.top A.toEquivariantModel) z := fun z hz => by
    have h := DigitPartitions.orthogonal_of_opposite_cancels_on_steps B.of_equiv2 (SignedDigitExpansion.cancelsOnSteps_of_adapted (hz.agreeOff hBProperty))
    unfold MetricCone.Orthogonal2 at h ⊢
    rw [inner_smul_right2, inner_smul_right2]
    linear_combination (c : ℝ) * h
  have hPProperty := hFixedByNestedPair P hP.2
  have hon : B.On2 (B.top A.toEquivariantModel) := by
    rw [hTopEq]; exact (partitionElement_fixedByStabilizer hYNondeg2.1).on hB.ge
  have hScaledConeRelation : MetricCone.Orthogonal2 (c • B.neg2 A.toEquivariantModel) (c • B.top A.toEquivariantModel) (c • B.top A.toEquivariantModel) := by
    have h := DigitPartitions.orthogonal_top_neg hon
    unfold MetricCone.Orthogonal2 at h ⊢
    rw [inner_smul_smul, inner_smul_smul]
    linear_combination (c : ℝ) * c * h
  have hTopFirstMomentZero : (B.top A.toEquivariantModel).mean2 = 0 := by rw [hTopEq]; exact (polar_partitionElement hYNondeg2.1).mean2
  have hNegFirstMomentZero : (B.neg2 A.toEquivariantModel).mean2 = 0 := by
    have h := congrArg Filtration2.mean2 (DigitPartitions.neg_box_top2 (W := A.toEquivariantModel) B)
    rw [Filtration2.degree_box, hTopFirstMomentZero, Filtration2.first_moment_eq_zero2, add_zero] at h
    exact h
  have hSumFirstMomentZero : (P ⊞₂ c • B.top A.toEquivariantModel).mean2 = 0 := by
    rw [Filtration2.degree_box, Filtration2.degree_smul, hP.1, hTopFirstMomentZero, mul_zero, add_zero]
  have hDegreeZeroPair := busemann_add_gram_le (A.pl ℓ) hSumFirstMomentZero (by rw [Filtration2.degree_smul, hNegFirstMomentZero, mul_zero]) (by rw [Filtration2.degree_smul, hTopFirstMomentZero, mul_zero])
    hy hsum (dist_scaled_neg_top hI ℓ hB c) (Orthogonal2.box hsum hPProperty hScaledConeRelation)
  have e : P ⊞₂ c • B.top A.toEquivariantModel ⊞₂ c • B.neg2 A.toEquivariantModel = P := by
    rw [Orthogonal2.box_assoc2 hsum hPProperty hScaledConeRelation, box_comm (c • B.top A.toEquivariantModel), hsum, box_zero]
  have hGramScaledNegZero : pairing2 y (c • B.neg2 A.toEquivariantModel) = 0 := by
    have h := DigitPartitions.orthogonal_of_opposite_cancels_on_steps B.of_equiv2 (SignedDigitExpansion.cancelsOnSteps_of_adapted (hyV.agreeOff hBProperty))
    have h0 : pairing2 y (partitionValue A.toEquivariantModel Y) = 0 := (gram_partition_pair_of_indep hY.symm hyV).2
    unfold MetricCone.Orthogonal2 at h
    rw [hTopEq, h0, zero_add] at h
    rw [inner_smul_right2, h, mul_zero]
  rw [e, hGramScaledNegZero, add_zero, hTopEq] at hDegreeZeroPair
  exact hDegreeZeroPair

theorem pairing_gain_sum_updates (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : PrimeCoordinates.Invariant2 G r) (hr0 : r.mean2 = 0) {y : A.M.F} (hy : y.mean2 = 0) {VCodomain SecondCodomain : σ → Type}
    {V : ∀ α, SampleDomain → VCodomain α} {Z : ∀ α, SampleDomain → SecondCodomain α} {x₀ : σ → A.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) y}) (hV : ∀ α, PrimeCoordinates.Invariant2 (V α) (x₀ α))
    (hDataZ : ∀ α, Indep (Z α) (pair2 (V α) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, determinedBy (Z α) (T α)) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu2 (coneSum Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * pairing2 y (partitionValue A.toEquivariantModel (Z α)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu2
        (coneSum Finset.univ (fun α => x₀ α ⊞₂ c α • partitionValue A.toEquivariantModel (Z α)) ⊞₂ r)) := by
  refine telescoping_increment_bound (fun x => (A.pl ℓ).b y ((A.pl ℓ).nu2 (coneSum Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α hAlpha5
  set shiftedFamily3 : σ → A.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • partitionValue A.toEquivariantModel (Z β) else x₀ β
  have hmem : ∀ β, shiftedFamily3 β ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [shiftedFamily3, hb, ↓reduceIte]
      exact (zeroMoment_fixed_closed _).box _ (hx₀ β) _ (smul_partition_mem_zeroMoment_fixed (hT.1 β) (hZT β) (c β))
    · simp only [shiftedFamily3, hb, ↓reduceIte]
      exact hx₀ β
  have h := pairing_gain_single_update hI ℓ hT hJointIndep hmem hr hr0 hy α (hx₀ α) (hV α) (hDataZ α) (hZT α) (c α)
  have e : Function.update shiftedFamily3 α (x₀ α) = shiftedFamily3 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [shiftedFamily3, hAlpha5]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  exact h

theorem pairing_le_sum_updates (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) (hT : mutuallyIndep T) (hJointIndep : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : PrimeCoordinates.Invariant2 G r) (hr0 : r.mean2 = 0) {y : A.M.F} (hy : y.mean2 = 0) {VCodomain Codomain2 : σ → Type}
    [∀ α, Fintype (Codomain2 α)] {V : ∀ α, SampleDomain → VCodomain α} {Y : ∀ α, SampleDomain → Codomain2 α} {v : σ → A.M.F}
    (hWitness : ∀ α, v α ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) y}) (hV : ∀ α, PrimeCoordinates.Invariant2 (V α) (v α))
    (hYNondeg2 : ∀ α, Uniform2 (Y α)) (hY : ∀ α, Indep (Y α) (pair2 (V α) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hYDetermined : ∀ α, determinedBy (Y α) (T α))
    (hyV : ∀ α, PrimeCoordinates.Invariant2 (pair2 (V α) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu2
        (coneSum Finset.univ (fun α => v α ⊞₂ c α • partitionValue A.toEquivariantModel (Y α)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu2 (coneSum Finset.univ v ⊞₂ r)) := by
  have h := telescoping_increment_bound (fun x => (A.pl ℓ).b y ((A.pl ℓ).nu2 (coneSum Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • partitionValue A.toEquivariantModel (Y α)) v (fun _ => 0) ?_
  · simpa using h
  intro S α hAlpha5
  set shiftedFamily3 : σ → A.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • partitionValue A.toEquivariantModel (Y β)
  have hmem : ∀ β, shiftedFamily3 β ∈ {y : A.M.F | y.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [shiftedFamily3, hb, ↓reduceIte]
      exact hWitness β
    · simp only [shiftedFamily3, hb, ↓reduceIte]
      exact (zeroMoment_fixed_closed _).box _ (hWitness β) _ (smul_partition_mem_zeroMoment_fixed (hT.1 β) (hYDetermined β) (c β))
  have h := pairing_le_single_update hI ℓ hT hJointIndep hmem hr hr0 hy α (hWitness α) (hV α) (hYNondeg2 α) (hY α) (hYDetermined α) (hyV α) (c α)
  have e : Function.update shiftedFamily3 α (v α ⊞₂ c α • partitionValue A.toEquivariantModel (Y α)) = shiftedFamily3 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [shiftedFamily3, hAlpha5]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  simpa using h

omit [Fintype σ] [DecidableEq σ] in
theorem fixed_by_stabilizer_of_determined_by3 {CoordType : σ → Type} {X : ∀ α, SampleDomain → CoordType α} {y : A.M.F} (hy : PrimeCoordinates.Invariant2 (fun ω α => X α ω) y)
    (hDetermined12 : ∀ β, determinedBy (X β) (T β)) (α : σ) {VCodomain : Type} {V : SampleDomain → VCodomain} (hVDetermined3 : determinedBy (X α) V) :
    PrimeCoordinates.Invariant2 (pair2 V (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [pair2, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact hVDetermined3 ω ω' e.1
  · exact hDetermined12 β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end MixedSums

end ZeroEstimates
