/- Reading edition
Uses fibre probabilities to prove conditional entropy nonnegativity, monotonicity under
finer conditioning, the chain rule, and the logarithmic bound on entropy.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset Real
open scoped Classical

namespace FiniteDistribution
variable {Ω α β γ : Type}

private def fibreProb (μ : FiniteDistribution Ω) (X : Ω → α) (ω : Ω) : ℝ := μ.hProb2 fun ω' => X ω' = X ω

private lemma fibre_prob_eq_sum_ite (μ : FiniteDistribution Ω) (X : Ω → α) (ω : Ω) :
    fibreProb μ X ω = ∑ a ∈ μ.supp, if X a = X ω then μ.w a else 0 := by
  unfold fibreProb hProb2
  rw [Finset.sum_filter]

private lemma partition_entropy_eq_sum_neg_log_fibre_prob2 (μ : FiniteDistribution Ω) (X : Ω → α) :
    μ.partitionEntropy X = ∑ ω ∈ μ.supp, -(μ.w ω * log (fibreProb μ X ω)) := by
  unfold fibreProb
  rw [← Finset.sum_fiberwise_of_maps_to (t := μ.supp.image X) (g := X)
    (fun ω hω => Finset.mem_image_of_mem X hω)]
  unfold partitionEntropy
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      -(μ.w ω * log (μ.hProb2 fun ω' => X ω' = X ω)) =
        -(μ.w ω * log (μ.hProb2 fun ω' => X ω' = x)) := by
    intro ω hω
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, negMulLog, hProb2, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by ring

private lemma weight_le_fibre_prob (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) {ω : Ω} (hω : ω ∈ μ.supp) :
    μ.w ω ≤ fibreProb μ X ω :=
  Finset.single_le_sum (f := μ.w) (fun ω' _ => hμ.1 ω') (Finset.mem_filter.2 ⟨hω, rfl⟩)

private lemma prob_nonneg2 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.hProb2 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma fibre_prob_le_of_determines (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {X : Ω → α} {Y : Ω → β}
    (h : μ.IsDeterminedBy Y X) {ω : Ω} (hω : ω ∈ μ.supp) : fibreProb μ Y ω ≤ fibreProb μ X ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' hOmegaMem19 => ?_) fun ω' _ _ => hμ.1 ω'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hOmegaMem19
  exact Finset.mem_filter.2 ⟨h1, h ω' h1 ω hω h2⟩

private lemma partition_entropy_eq_of_fibres_iff_on_supp2 (μ : FiniteDistribution Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.partitionEntropy X = μ.partitionEntropy Y := by
  rw [partition_entropy_eq_sum_neg_log_fibre_prob2, partition_entropy_eq_sum_neg_log_fibre_prob2]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [fibreProb, hProb2]
  rw [Finset.filter_congr fun ω' hOmegaMem19 => h ω hω ω' hOmegaMem19]

private lemma sum_fibre_probs_eq_one (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) :
    ∑ x ∈ μ.supp.image X, μ.hProb2 (fun ω => X ω = x) = 1 := by
  unfold hProb2
  rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem X hω), hμ.2]

private lemma entropy_le_log_card_image (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) :
    μ.partitionEntropy X ≤ log #(μ.supp.image X) := by
  set t := μ.supp.image X
  have hSuppNonempty : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hμ.2
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hn : (0 : ℝ) < #t := by exact_mod_cast (hSuppNonempty.image X).card_pos
  have hj := concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / (#t : ℝ))
    (p := fun x => μ.hProb2 fun ω => X ω = x) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun x _ => Set.mem_Ici.2 (prob_nonneg2 μ hμ _))
  have hs : ∑ x ∈ t, μ.hProb2 (fun ω => X ω = x) = 1 := sum_fibre_probs_eq_one μ hμ X
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [hs, mul_one] at hj
  have hl : negMulLog (1 / (#t : ℝ)) = log #t / #t := by
    rw [negMulLog, one_div, log_inv]; ring
  rw [hl] at hj
  unfold partitionEntropy
  have := mul_le_mul_of_nonneg_left hj hn.le
  rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul, mul_div_cancel₀ _ hn.ne'] at this

private lemma cond_entropy_nonneg (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) :
    0 ≤ μ.condEntropy X Y := by
  rw [condEntropy, partition_entropy_eq_sum_neg_log_fibre_prob2, partition_entropy_eq_sum_neg_log_fibre_prob2, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun ω hω => ?_
  rcases (hμ.1 ω).eq_or_lt with h | h
  · rw [← h]; simp
  have h1 := h.trans_le (weight_le_fibre_prob μ hμ (fun ω => (X ω, Y ω)) hω)
  have h2 : fibreProb μ (fun ω => (X ω, Y ω)) ω ≤ fibreProb μ Y ω :=
    fibre_prob_le_of_determines μ hμ (fun _ _ _ _ e => congrArg Prod.snd e) hω
  have := mul_le_mul_of_nonneg_left (log_le_log h1 h2) h.le
  linarith

private lemma sum_normalized_fibre_weights_le_one (μ : FiniteDistribution Ω) (X : Ω → α) (x : α) :
    ∑ ω ∈ μ.supp with X ω = x, μ.w ω / fibreProb μ X ω ≤ 1 := by
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x), μ.w ω / fibreProb μ X ω =
      μ.w ω / μ.hProb2 fun ω' => X ω' = x := by
    intro ω hω
    unfold fibreProb
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  exact div_self_le_one (μ.hProb2 fun ω' => X ω' = x)

private lemma weighted_fibre_ratio_sum_le_one (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hDataZ : μ.IsDeterminedBy Z Y) :
    ∑ ω ∈ μ.supp, μ.w ω * (fibreProb μ (fun ω => (X ω, Y ω)) ω * fibreProb μ Z ω /
      (fibreProb μ Y ω * fibreProb μ (fun ω => (X ω, Z ω)) ω)) ≤ 1 := by
  have hWeightBound : ∀ ω ∈ μ.supp, μ.w ω * (fibreProb μ (fun ω => (X ω, Y ω)) ω * fibreProb μ Z ω /
      (fibreProb μ Y ω * fibreProb μ (fun ω => (X ω, Z ω)) ω)) =
      ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, if Y b = Y a then μ.w a / fibreProb μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / fibreProb μ (fun ω => (X ω, Z ω)) ω else 0) else 0 := by
    intro ω hω
    rw [fibre_prob_eq_sum_ite μ (fun ω => (X ω, Y ω)) ω, fibre_prob_eq_sum_ite μ Z ω, Finset.sum_mul_sum,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hc : X a = X ω ∧ Y a = Y ω ∧ Z b = Z ω
    · obtain ⟨hx, hy, hz⟩ := hc
      have hyb : Y b = Y a := (hDataZ b hb ω hω hz).trans hy.symm
      have hp : fibreProb μ Y ω = fibreProb μ Y a := by unfold fibreProb; rw [hy]
      rw [ite_eq_left (Prod.ext hx hy), ite_eq_left hz, ite_eq_left hyb, ite_eq_left (Prod.ext hx.symm hz.symm), hp]
      ring
    · have hL : ∀ c : ℝ, c = 0 → μ.w ω * (c / (fibreProb μ Y ω * fibreProb μ (fun ω => (X ω, Z ω)) ω)) = 0 :=
        fun c hc0 => by rw [hc0, zero_div, mul_zero]
      rw [hL _ (by
        by_cases h1 : (X a, Y a) = (X ω, Y ω)
        · have h2 : ¬ Z b = Z ω := fun h2 => hc ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul])]
      by_cases hyb : Y b = Y a
      · rw [ite_eq_left hyb, ite_eq_right (fun e => hc ⟨(congrArg Prod.fst e).symm,
          ((hDataZ ω hω b hb (congrArg Prod.snd e)).trans hyb).symm, (congrArg Prod.snd e).symm⟩), mul_zero]
      · rw [ite_eq_right hyb]
  rw [Finset.sum_congr rfl hWeightBound, Finset.sum_comm]
  calc ∑ a ∈ μ.supp, ∑ ω ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / fibreProb μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / fibreProb μ (fun ω => (X ω, Z ω)) ω else 0) else 0)
      = ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, ∑ ω ∈ μ.supp, (if Y b = Y a then μ.w a / fibreProb μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / fibreProb μ (fun ω => (X ω, Z ω)) ω else 0) else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / fibreProb μ Y a * μ.w b else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hyb : Y b = Y a
        · simp only [ite_eq_left hyb]
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          have hc : 0 ≤ μ.w a / fibreProb μ Y a * μ.w b :=
            mul_nonneg (div_nonneg (hμ.1 a) (prob_nonneg2 μ hμ _)) (hμ.1 b)
          have h2 := mul_le_mul_of_nonneg_left
            (sum_normalized_fibre_weights_le_one μ (fun ω => (X ω, Z ω)) (X a, Z b)) hc
          rw [mul_one] at h2
          convert h2
        · simp only [ite_eq_right hyb, Finset.sum_const_zero, le_refl]
    _ ≤ ∑ a ∈ μ.supp, μ.w a := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        change μ.w a / fibreProb μ Y a * fibreProb μ Y a ≤ μ.w a
        by_cases hp0 : fibreProb μ Y a = 0
        · rw [hp0, mul_zero]; exact hμ.1 a
        · rw [div_mul_cancel₀ _ hp0]
    _ = 1 := hμ.2

private lemma cond_entropy_le_of_refinement (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hDataZ : μ.IsDeterminedBy Z Y) : μ.condEntropy X Z ≤ μ.condEntropy X Y := by
  have hT := weighted_fibre_ratio_sum_le_one μ hμ X Y Z hDataZ
  have key : ∀ ω ∈ μ.supp, μ.w ω * (1 - fibreProb μ (fun ω => (X ω, Y ω)) ω * fibreProb μ Z ω /
      (fibreProb μ Y ω * fibreProb μ (fun ω => (X ω, Z ω)) ω)) ≤
      μ.w ω * (log (fibreProb μ Y ω) + log (fibreProb μ (fun ω => (X ω, Z ω)) ω) -
        log (fibreProb μ (fun ω => (X ω, Y ω)) ω) - log (fibreProb μ Z ω)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    have p1 := h.trans_le (weight_le_fibre_prob μ hμ (fun ω => (X ω, Y ω)) hω)
    have p2 := h.trans_le (weight_le_fibre_prob μ hμ Z hω)
    have hFibreY := h.trans_le (weight_le_fibre_prob μ hμ Y hω)
    have hFibreXZ := h.trans_le (weight_le_fibre_prob μ hμ (fun ω => (X ω, Z ω)) hω)
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have hu := one_sub_inv_le_log_of_pos (x := fibreProb μ Y ω * fibreProb μ (fun ω => (X ω, Z ω)) ω /
      (fibreProb μ (fun ω => (X ω, Y ω)) ω * fibreProb μ Z ω)) (by positivity)
    rw [log_div (by positivity) (by positivity), log_mul hFibreY.ne' hFibreXZ.ne', log_mul p1.ne' p2.ne', inv_div] at hu
    linarith
  rw [condEntropy, condEntropy, partition_entropy_eq_sum_neg_log_fibre_prob2, partition_entropy_eq_sum_neg_log_fibre_prob2, partition_entropy_eq_sum_neg_log_fibre_prob2, partition_entropy_eq_sum_neg_log_fibre_prob2]
  have hs := Finset.sum_le_sum key
  simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_neg_distrib]
  rw [hμ.2] at hs
  linarith

end FiniteDistribution

open FiniteDistribution in
theorem finite_entropy_laws : EntropyBasics := by
  intro Ω α β γ μ X Y Z hμ
  have hXY : μ.condEntropy X Y ≤ μ.partitionEntropy X := by
    have h := cond_entropy_le_of_refinement μ hμ X (fun _ => ()) Y (fun _ _ _ _ _ => rfl)
    have e1 : μ.partitionEntropy (fun ω => (X ω, ())) = μ.partitionEntropy X :=
      partition_entropy_eq_of_fibres_iff_on_supp2 μ fun ω _ ω' _ => by simp
    have e2 : μ.partitionEntropy (fun _ : Ω => ()) = 0 := by
      rw [partition_entropy_eq_sum_neg_log_fibre_prob2]
      refine Finset.sum_eq_zero fun ω _ => ?_
      have : fibreProb μ (fun _ : Ω => ()) ω = 1 := by
        unfold fibreProb hProb2
        simp [hμ.2]
      rw [this, log_one, mul_zero, neg_zero]
    simp only [condEntropy] at h ⊢
    rwa [e1, e2, sub_zero] at h
  refine ⟨cond_entropy_nonneg μ hμ X Y, hXY, entropy_le_log_card_image μ hμ X, cond_entropy_le_of_refinement μ hμ X Y Z, ?_, ?_⟩
  · intro h
    rw [condEntropy, sub_eq_zero]
    refine partition_entropy_eq_of_fibres_iff_on_supp2 μ fun ω hω ω' hOmegaMem19 => ⟨fun e => congrArg Prod.snd e, fun e => ?_⟩
    exact Prod.ext (h ω' hOmegaMem19 ω hω e) e
  · have e1 : μ.partitionEntropy (fun ω => ((X ω, Z ω), Y ω)) = μ.partitionEntropy (fun ω => (X ω, (Y ω, Z ω))) :=
      partition_entropy_eq_of_fibres_iff_on_supp2 μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    have e2 : μ.partitionEntropy (fun ω => (Z ω, Y ω)) = μ.partitionEntropy (fun ω => (Y ω, Z ω)) :=
      partition_entropy_eq_of_fibres_iff_on_supp2 μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    simp only [condEntropy, e1, e2]
    ring

end ArithmeticResults.SumProduct2
