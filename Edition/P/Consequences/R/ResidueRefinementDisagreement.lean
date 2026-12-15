/- Reading edition
Identifies the entropy drop from refining one prime level and derives a lower bound on
conditional copies disagreeing at the refined level.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.V.ValuationSubgroupsAndResidues
public import P.Consequences.S.SumProductStateRefinement
public import P.Consequences.T.TransferCostDropComparison
public import P.Consequences.C.ConditionalEntropyDetermination
public import P.Consequences.E.EntropyLawsAndCouplingMarginals
public import P.Consequences.P.ProductProbabilitySliceSelection

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ResidueRefinementDisagreement
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))

theorem residue_update_eq_iff3 (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P)
    (a a' : K) :
    localBallFamily P (Function.update n q (n q + 1)) a = localBallFamily P (Function.update n q (n q + 1)) a' ↔
      localBallFamily P n a = localBallFamily P n a' ∧ a - a' ∈ ValuationSubgroups.valuationSubgroup q (n q + 1) := by
  have hle : n ≤ Function.update n q (n q + 1) := by
    intro q'
    by_cases h : q' = q
    · subst h
      simp
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨SumProductStateRefinement.residue_eq_of_levels_le P hle h, ?_⟩
    have h' := congrFun h q
    rw [ValuationSubgroups.residue_apply_eq_iff_sub_mem q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, hx⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [ValuationSubgroups.residue_apply_eq_iff_sub_mem q' _ a a' hq']
      by_cases hEq107 : q' = q
      · subst hEq107
        simpa using hx
      · have h' := congrFun h q'
        rw [ValuationSubgroups.residue_apply_eq_iff_sub_mem q' _ a a' hq'] at h'
        simpa [Function.update_of_ne hEq107] using h'
    · simp [localBallFamily, hq']

theorem residue_sub_left_congr (n : HeightOneSpectrum (𝓞 K) → ℤ) (s : K) {a a' : K} (h : localBallFamily P n a = localBallFamily P n a') :
    localBallFamily P n (s - a) = localBallFamily P n (s - a') := by
  funext q
  by_cases hq : q ∈ P
  · rw [ValuationSubgroups.residue_apply_eq_iff_sub_mem q _ _ _ hq]
    have h' := congrFun h q
    rw [ValuationSubgroups.residue_apply_eq_iff_sub_mem q _ a a' hq] at h'
    have := (ValuationSubgroups.valuationSubgroup q (n q)).neg_mem h'
    simpa [sub_sub_sub_cancel_left] using this
  · simp [localBallFamily, hq]

abbrev nextResidue (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a : K) :
    K ⧸ ValuationSubgroups.valuationSubgroup q (n q + 1) :=
  QuotientAddGroup.mk a

theorem next_residue_eq_iff (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a a' : K) :
    nextResidue n q a = nextResidue n q a' ↔ a - a' ∈ ValuationSubgroups.valuationSubgroup q (n q + 1) := by
  rw [nextResidue, nextResidue, QuotientAddGroup.eq]
  constructor
  · intro h
    have := (ValuationSubgroups.valuationSubgroup q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this
  · intro h
    have := (ValuationSubgroups.valuationSubgroup q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this

theorem cond_entropy_drop_eq_next_residue {Ω β : Type} (hL : EntropyBasics) {μ : FiniteDistribution Ω} (hμ : μ.IsProbability)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (a : Ω → K) (Y₀ : Ω → β) :
    μ.condEntropy a (fun ω => (Y₀ ω, localBallFamily P n (a ω))) -
        μ.condEntropy a (fun ω => (Y₀ ω, localBallFamily P (Function.update n q (n q + 1)) (a ω))) =
      μ.condEntropy (fun ω => nextResidue n q (a ω)) (fun ω => (Y₀ ω, localBallFamily P n (a ω))) := by
  set x : Ω → K ⧸ ValuationSubgroups.valuationSubgroup q (n q + 1) := fun ω => nextResidue n q (a ω) with hx
  set Y : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (Y₀ ω, localBallFamily P n (a ω)) with hY
  set Y' : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun ω => (Y₀ ω, localBallFamily P (Function.update n q (n q + 1)) (a ω)) with hY'
  have h1 : μ.condEntropy a Y = μ.condEntropy (fun ω => (a ω, x ω)) Y := by
    refine ConditionalEntropyDetermination.cond_entropy_eq_of_mutual_given hL hμ a (fun ω => (a ω, x ω)) Y ?_ ?_
    · intro ω _ ω' _ h
      have ha : a ω = a ω' := (Prod.ext_iff.1 h).2
      simp only [hx, ha]
    · intro ω _ ω' _ h
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have h2 := (hL μ a Y x hμ).2.2.2.2.2
  have h3 : μ.condEntropy a (fun ω => (Y ω, x ω)) = μ.condEntropy a Y' := by
    refine ConditionalEntropyDetermination.cond_entropy_eq_of_mutual_condition hL hμ a _ Y' ?_ ?_
    · intro ω _ ω' _ h
      simp only [Prod.mk.injEq, hY, hx] at h
      simp only [hY', Prod.mk.injEq]
      exact ⟨h.1.1, (residue_update_eq_iff3 P n hq _ _).2 ⟨h.1.2, (next_residue_eq_iff n q _ _).1 h.2⟩⟩
    · intro ω _ ω' _ h
      simp only [hY', Prod.mk.injEq] at h
      have hr := (residue_update_eq_iff3 P n hq _ _).1 h.2
      simp only [hY, hx, Prod.mk.injEq]
      exact ⟨⟨h.1, hr.1⟩, (next_residue_eq_iff n q _ _).2 hr.2⟩
  linarith

theorem uniform_is_probability {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (FiniteDistribution.uniform2 s).IsProbability := by
  refine ⟨fun _ => by simp [FiniteDistribution.uniform2], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [FiniteDistribution.uniform2, this]

theorem prod_prob_fst {Ω₁ Ω₂ : Type} (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₂ : μ₂.IsProbability) (E : Ω₁ → Prop) :
    (μ₁.abelianProd μ₂).hProb2 (fun ω => E ω.1) = μ₁.hProb2 E := by
  rw [ProductProbabilitySlices.prod_prob_eq_sum_second_slices]
  dsimp only
  rw [← sum_mul, h₂.2, one_mul]

theorem prod_prob_snd2 {Ω₁ Ω₂ : Type} (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₁ : μ₁.IsProbability) (E : Ω₂ → Prop) :
    (μ₁.abelianProd μ₂).hProb2 (fun ω => E ω.2) = μ₂.hProb2 E := by
  rw [ProductProbabilitySlices.prod_prob_eq_sum_second_slices]
  unfold FiniteDistribution.hProb2
  rw [sum_filter]
  refine sum_congr rfl fun ω₂ _ => ?_
  by_cases h : E ω₂
  · simp only [h, filter_true_of_mem fun _ _ => trivial, ite_true]
    rw [h₁.2, mul_one]
  · simp [h]

theorem cond_entropy_eq_unit_pair {Ω α β : Type} (hL : EntropyBasics) {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) :
    μ.condEntropy X Y = μ.condEntropy X (fun ω => ((), Y ω)) :=
  ConditionalEntropyDetermination.cond_entropy_eq_of_mutual_condition hL hμ X Y _ (fun _ _ _ _ h => by rw [h])
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)

theorem pair_copy_disagreement_gt_kappa (hL : EntropyBasics) {ε κ κ' : ℝ} (hA : CopyEntropyBound ε κ) (A B C : Finset K) (σ : SumProductState K)
    (R₀ : ℕ) (hσ : σ.IsStuck P A B C ε κ' R₀) (hB : B.Nonempty) (hC : C.Nonempty) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) :
    κ < (((FiniteDistribution.uniform2 σ.A').abelianProd (FiniteDistribution.uniform2 B)).copyFiltration fun ω => (ω.1 + ω.2, localBallFamily P σ.n ω.1)).hProb2
      fun p => p.1.1 - p.2.1 ∉ ValuationSubgroups.valuationSubgroup q (σ.n q + 1) := by
  set n := σ.n
  set n' := Function.update n q (n q + 1)
  set μ₁ := FiniteDistribution.uniform2 σ.A'
  set μ₂ := FiniteDistribution.uniform2 B
  set L := FiniteDistribution.uniform2 (σ.A' ×ˢ B ×ˢ C)
  have h₁ : μ₁.IsProbability := uniform_is_probability hσ.1.2.1
  have h₂ : μ₂.IsProbability := uniform_is_probability hB
  have hProductMeasureValid : (μ₁.abelianProd μ₂).IsProbability := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    have := prod_prob_fst μ₁ μ₂ h₂ (fun _ => True)
    simp only [FiniteDistribution.hProb2, filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, h₁.2]
  have hLValid : L.IsProbability := uniform_is_probability (hσ.1.2.1.product (hB.product hC))
  set W : K × K → K × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (ω.1 + ω.2, localBallFamily P n ω.1) with hW
  set x : K → K ⧸ ValuationSubgroups.valuationSubgroup q (n q + 1) := nextResidue n q with hx
  have hlt := TransferCostDropComparison.scaled_drop_lt_cost_drop_increment P A B C σ ε κ' R₀ hσ hq
  have hFirstDifferenceEq : σ.transferCost P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : SumProductState K).transferCost P B C =
      (μ₁.abelianProd μ₂).condEntropy (fun ω => x ω.1) W := by
    have e₁ : L.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P n ω.1)) =
        (μ₁.abelianProd μ₂).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2, localBallFamily P n ω.1)) :=
      DistributionIdentities.cond_entropy_eq_of_same_joint_law _ _ _ _ _ _ fun E =>
        DistributionIdentities.uniform_triple_fst_snd_prob σ.A' B C hC fun selectedCoordinates => E (selectedCoordinates.1, (selectedCoordinates.1 + selectedCoordinates.2, localBallFamily P n selectedCoordinates.1))
    have e₂ : L.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBallFamily P n' ω.1)) =
        (μ₁.abelianProd μ₂).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2, localBallFamily P n' ω.1)) :=
      DistributionIdentities.cond_entropy_eq_of_same_joint_law _ _ _ _ _ _ fun E =>
        DistributionIdentities.uniform_triple_fst_snd_prob σ.A' B C hC fun selectedCoordinates => E (selectedCoordinates.1, (selectedCoordinates.1 + selectedCoordinates.2, localBallFamily P n' selectedCoordinates.1))
    have e₃ := cond_entropy_drop_eq_next_residue P hL hProductMeasureValid n hq (fun ω => ω.1) (fun ω => ω.1 + ω.2)
    simp only [SumProductState.transferCost, SumProductState.extendedGroupLaw]
    linarith
  have hSecondDifferenceEq : σ.distancePotential P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : SumProductState K).distancePotential P B C =
      μ₁.condEntropy x (localBallFamily P n) + μ₂.condEntropy x (localBallFamily P n) := by
    have ta : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.condEntropy (fun ω => ω.1) (fun ω => localBallFamily P m ω.1) = μ₁.condEntropy (fun a => a) (localBallFamily P m) :=
      fun m => DistributionIdentities.cond_entropy_eq_of_same_joint_law _ _ _ _ _ _ fun E => by
        rw [DistributionIdentities.uniform_triple_fst_snd_prob σ.A' B C hC fun selectedCoordinates => E (selectedCoordinates.1, localBallFamily P m selectedCoordinates.1)]
        exact prod_prob_fst μ₁ μ₂ h₂ fun a => E (a, localBallFamily P m a)
    have tb : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.condEntropy (fun ω => ω.2.1) (fun ω => localBallFamily P m ω.2.1) = μ₂.condEntropy (fun b => b) (localBallFamily P m) :=
      fun m => DistributionIdentities.cond_entropy_eq_of_same_joint_law _ _ _ _ _ _ fun E => by
        rw [DistributionIdentities.uniform_triple_fst_snd_prob σ.A' B C hC fun selectedCoordinates => E (selectedCoordinates.2, localBallFamily P m selectedCoordinates.2)]
        exact prod_prob_snd2 μ₁ μ₂ h₁ fun b => E (b, localBallFamily P m b)
    have hFirstLocalBound := cond_entropy_drop_eq_next_residue P hL h₁ n hq (fun a => a) (fun _ => ())
    have hSecondLocalBound := cond_entropy_drop_eq_next_residue P hL h₂ n hq (fun b => b) (fun _ => ())
    rw [← cond_entropy_eq_unit_pair hL h₁, ← cond_entropy_eq_unit_pair hL h₁, ← cond_entropy_eq_unit_pair hL h₁] at hFirstLocalBound
    rw [← cond_entropy_eq_unit_pair hL h₂, ← cond_entropy_eq_unit_pair hL h₂, ← cond_entropy_eq_unit_pair hL h₂] at hSecondLocalBound
    simp only [SumProductState.distancePotential, SumProductState.extendedGroupLaw]
    rw [ta n, ta n', tb n, tb n']
    linarith
  have hProductBallSum : (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (localBallFamily P n ω.1, localBallFamily P n ω.2, x ω.1 + x ω.2)) := by
    intro ω _ ω' _ h
    simp only [hW, Prod.mk.injEq] at h
    have hb : ω.2 = ω.1 + ω.2 - ω.1 := by ring
    have hb' : ω'.2 = ω'.1 + ω'.2 - ω'.1 := by ring
    have hr : localBallFamily P n ω.2 = localBallFamily P n ω'.2 := by
      rw [hb, hb', h.1]
      exact residue_sub_left_congr P n _ h.2
    have hs : x ω.1 + x ω.2 = x ω'.1 + x ω'.2 := by
      simp only [hx, nextResidue, ← QuotientAddGroup.mk_add, h.1]
    simp only [Prod.mk.injEq]
    exact ⟨h.2, hr, hs⟩
  have hNePredicateEq : (fun p : (K × K) × (K × K) => x p.1.1 ≠ x p.2.1) =
      fun p => p.1.1 - p.2.1 ∉ ValuationSubgroups.valuationSubgroup q (σ.n q + 1) :=
    funext fun p => propext (by rw [ne_eq, hx, next_residue_eq_iff])
  by_contra hle
  push Not at hle
  rw [← hNePredicateEq] at hle
  have hAdditiveBound := hA μ₁ μ₂ x (localBallFamily P n) x (localBallFamily P n) W h₁ h₂ hProductBallSum hle
  rw [← hFirstDifferenceEq, ← hSecondDifferenceEq] at hAdditiveBound
  linarith

end ArithmeticResults.SumProduct2.ResidueRefinementDisagreement
