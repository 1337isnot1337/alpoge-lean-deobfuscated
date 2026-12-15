/- Reading edition
Defines conditional point probabilities and a maximizing prediction, bounds probabilities
of alternative values, and identifies weighted conditional error with the probability of
misprediction.
-/

module
public import P.Consequences.F.FiniteConditionalCrossEntropy

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.FiniteDistribution.ConditionalMode
open Finset Real
open scoped Classical
variable {Ω α G : Type}

def conditionalProb (μ : FiniteDistribution Ω) (x : Ω → G) (al : Ω → α) (g : G) (a : α) : ℝ :=
  μ.hProb2 (fun ω => x ω = g ∧ al ω = a) / μ.hProb2 (fun ω => al ω = a)

def conditionalMode [Nonempty G] (μ : FiniteDistribution Ω) (x : Ω → G) (al : Ω → α) (a : α) : G :=
  if h : (μ.supp.image x).Nonempty then
    Classical.choose (Finset.exists_max_image _ (fun g => conditionalProb μ x al g a) h)
  else Classical.arbitrary G

def conditionalModeError [Nonempty G] (μ : FiniteDistribution Ω) (x : Ω → G) (al : Ω → α) (a : α) : ℝ :=
  1 - conditionalProb μ x al (conditionalMode μ x al a) a


theorem sum_joint_prob_le_marginal {μ : FiniteDistribution Ω} (hw : ∀ ω, 0 ≤ μ.w ω) (x : Ω → G) (al : Ω → α) (T : Finset G) (a : α) :
    ∑ g ∈ T, μ.hProb2 (fun ω => x ω = g ∧ al ω = a) ≤ μ.hProb2 (fun ω => al ω = a) := by
  have hMapEq12 : ∀ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), x ω ∈ T := by
    intro ω h; simp only [mem_filter] at h; exact h.2.2
  calc ∑ g ∈ T, μ.hProb2 (fun ω => x ω = g ∧ al ω = a)
      = ∑ g ∈ T, ∑ ω ∈ (μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T)).filter (fun ω => x ω = g), μ.w ω := by
        refine Finset.sum_congr rfl fun g hg => ?_
        unfold hProb2
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3, h2 ▸ hg⟩, h2⟩
        · rintro ⟨⟨h1, h3, _⟩, h2⟩; exact ⟨h1, h2, h3⟩
    _ = ∑ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), μ.w ω := Finset.sum_fiberwise_of_maps_to hMapEq12 _
    _ ≤ μ.hProb2 (fun ω => al ω = a) := by
        unfold hProb2
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω h; simp only [mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩

theorem prob_eq_sum_over_label_fibers (μ : FiniteDistribution Ω) (al : Ω → α) (E : Ω → Prop) :
    μ.hProb2 E = ∑ a ∈ μ.supp.image al, μ.hProb2 (fun ω => E ω ∧ al ω = a) := by
  have hMapEq12 : ∀ ω ∈ μ.supp.filter E, al ω ∈ μ.supp.image al := by
    intro ω h; simp only [mem_filter] at h; exact mem_image_of_mem al h.1
  unfold hProb2
  rw [← Finset.sum_fiberwise_of_maps_to hMapEq12 μ.w]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω; simp only [mem_filter]; tauto

variable [Nonempty G] (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (x : Ω → G) (al : Ω → α)
include hμ

omit [Nonempty G] in
theorem conditionalProb_mem_unit_interval (g : G) (a : α) : 0 ≤ conditionalProb μ x al g a ∧ conditionalProb μ x al g a ≤ 1 := by
  refine ⟨div_nonneg (CrossEntropy.prob_nonneg2 μ hμ.1 _) (CrossEntropy.prob_nonneg2 μ hμ.1 _), ?_⟩
  have := sum_joint_prob_le_marginal hμ.1 x al {g} a
  rw [Finset.sum_singleton] at this
  exact div_le_one_of_le₀ this (CrossEntropy.prob_nonneg2 μ hμ.1 _)

omit [Nonempty G] in
theorem sum_conditionalProb_le_one (T : Finset G) (a : α) : ∑ g ∈ T, conditionalProb μ x al g a ≤ 1 := by
  unfold conditionalProb
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_joint_prob_le_marginal hμ.1 x al T a) (CrossEntropy.prob_nonneg2 μ hμ.1 _)

omit [Nonempty G] in
theorem conditionalProb_pos_of_weight_pos {ω : Ω} (h : ω ∈ μ.supp) (hw : 0 < μ.w ω) : 0 < conditionalProb μ x al (x ω) (al ω) := by
  exact div_pos (lt_of_lt_of_le hw (CrossEntropy.weight_le_prob_of_mem μ hμ.1 h (E := fun ω' => x ω' = x ω ∧ al ω' = al ω) ⟨rfl, rfl⟩))
    (lt_of_lt_of_le hw (CrossEntropy.weight_le_prob_of_mem μ hμ.1 h (E := fun ω' => al ω' = al ω) rfl))

omit hμ in
theorem conditionalProb_le_one_sub_error {ω : Ω} (h : ω ∈ μ.supp) :
    conditionalProb μ x al (x ω) (al ω) ≤ 1 - conditionalModeError μ x al (al ω) := by
  have hImageNonempty : (μ.supp.image x).Nonempty := ⟨x ω, mem_image_of_mem x h⟩
  unfold conditionalModeError conditionalMode
  simp only [hImageNonempty, ↓reduceDIte, sub_sub_cancel]
  exact (Classical.choose_spec (Finset.exists_max_image _ (fun g => conditionalProb μ x al g (al ω)) hImageNonempty)).2 (x ω)
    (mem_image_of_mem x h)

theorem conditionalProb_le_error_of_ne_mode {ω : Ω} (hx : x ω ≠ conditionalMode μ x al (al ω)) :
    conditionalProb μ x al (x ω) (al ω) ≤ conditionalModeError μ x al (al ω) := by
  have := sum_conditionalProb_le_one μ hμ x al {x ω, conditionalMode μ x al (al ω)} (al ω)
  rw [Finset.sum_pair hx] at this
  unfold conditionalModeError
  linarith

theorem weighted_error_eq_mismatch_prob (S : α → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if S (al ω) then conditionalModeError μ x al (al ω) else 0) =
      μ.hProb2 (fun ω => S (al ω) ∧ x ω ≠ conditionalMode μ x al (al ω)) := by
  rw [CrossEntropy.sum_weight_mul_eq_sum_fibers μ al (fun a => if S a then conditionalModeError μ x al a else 0),
    prob_eq_sum_over_label_fibers μ al]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, ↓reduceIte]
    have hsplit : μ.hProb2 (fun ω => al ω = a) = μ.hProb2 (fun ω => x ω = conditionalMode μ x al a ∧ al ω = a) +
        μ.hProb2 (fun ω => (S (al ω) ∧ x ω ≠ conditionalMode μ x al (al ω)) ∧ al ω = a) := by
      unfold hProb2
      rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter fun ω => al ω = a)
        (fun ω => x ω = conditionalMode μ x al a)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨h1, ⟨hS, h2⟩, rfl⟩
        · rintro ⟨h1, ⟨_, h2⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, h2⟩
    have hm := CrossEntropy.prob_nonneg2 μ hμ.1 (fun ω => x ω = conditionalMode μ x al a ∧ al ω = a)
    have hr := CrossEntropy.prob_nonneg2 μ hμ.1 (fun ω => (S (al ω) ∧ x ω ≠ conditionalMode μ x al (al ω)) ∧ al ω = a)
    unfold conditionalModeError conditionalProb
    rcases eq_or_ne (μ.hProb2 fun ω => al ω = a) 0 with h0 | h0
    · rw [h0, zero_mul]; linarith
    · have : μ.hProb2 (fun ω => al ω = a) * (1 - μ.hProb2 (fun ω => x ω = conditionalMode μ x al a ∧ al ω = a) /
          μ.hProb2 (fun ω => al ω = a)) =
          μ.hProb2 (fun ω => al ω = a) - μ.hProb2 (fun ω => x ω = conditionalMode μ x al a ∧ al ω = a) := by
        field_simp
      linarith
  · simp only [hS, ↓reduceIte, mul_zero]
    unfold hProb2
    refine (Finset.sum_eq_zero fun ω h => ?_).symm
    simp only [mem_filter] at h
    exact absurd (h.2.2 ▸ h.2.1.1) hS
