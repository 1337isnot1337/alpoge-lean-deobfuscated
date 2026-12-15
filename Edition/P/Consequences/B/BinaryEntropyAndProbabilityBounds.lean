/- Reading edition
Expresses conditional event entropy as an average of binary entropies and compares binary
entropy with p − p log p to control event probabilities.
-/

module
public import P.Consequences.C.ConditionalIntegerTailDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.BinaryEntropyBounds
open Finset Real IntegerTailDefinitions
open scoped Classical

variable {Ω β : Type}

theorem prob_and_add_prob_not_and (μ : FiniteDistribution Ω) (E F : Ω → Prop) :
    μ.hProb2 (fun ω => E ω ∧ F ω) + μ.hProb2 (fun ω => ¬ E ω ∧ F ω) = μ.hProb2 F := by
  unfold FiniteDistribution.hProb2
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter F) E, Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext ω <;> simp [and_comm]

theorem entropy_event_pair_eq_sum (μ : FiniteDistribution Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.partitionEntropy (fun ω => (B ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLog (μ.hProb2 fun ω => B ω ∧ Y ω = y) + negMulLog (μ.hProb2 fun ω => ¬ B ω ∧ Y ω = y)) := by
  unfold FiniteDistribution.partitionEntropy
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product, Fintype.sum_Prop, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2 <;> (unfold FiniteDistribution.hProb2; congr 1; ext ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have : (μ.hProb2 fun ω => (B ω, Y ω) = p) = 0 := by
      unfold FiniteDistribution.hProb2
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hω.2]
      convert Finset.mem_image_of_mem (fun ω => (B ω, Y ω)) hω.1
    rw [this, negMulLog_zero]

theorem negMulLog_split_eq_mul_binEntropy (a m : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) :
    negMulLog a + negMulLog (m - a) - negMulLog m = m * binEntropy (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    subst this; rw [← hm]; simp
  · have h1 : m * (a / m) = a := by field_simp
    have key : ∀ p : ℝ, negMulLog (m * p) + negMulLog (m - m * p) - negMulLog m =
        m * (negMulLog p + negMulLog (1 - p)) := by
      intro p
      rw [show m - m * p = m * (1 - p) by ring, negMulLog_mul, negMulLog_mul]
      ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← key, h1]

theorem condEntropy_eq_sum_mul_binEntropy (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β) :
    μ.condEntropy B Y = ∑ y ∈ μ.supp.image Y, (μ.hProb2 fun ω => Y ω = y) *
      binEntropy ((μ.hProb2 fun ω => B ω ∧ Y ω = y) / μ.hProb2 fun ω => Y ω = y) := by
  unfold FiniteDistribution.condEntropy
  rw [entropy_event_pair_eq_sum]
  unfold FiniteDistribution.partitionEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit := prob_and_add_prob_not_and μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.hProb2 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.hProb2 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← negMulLog_split_eq_mul_binEntropy _ _ ha (by linarith)]
  have : (μ.hProb2 fun ω => ¬ B ω ∧ Y ω = y) = (μ.hProb2 fun ω => Y ω = y) - μ.hProb2 fun ω => B ω ∧ Y ω = y := by
    linarith
  rw [this]

theorem sum_prob_event_fibers (μ : FiniteDistribution Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.hProb2 (fun ω => E ω ∧ Y ω = y) = μ.hProb2 E := by
  unfold FiniteDistribution.hProb2
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.filter_filter]

theorem entropyGauge_eq_add_negMulLog (p : ℝ) : tailWeight p = p + negMulLog p := by
  simp only [tailWeight, negMulLog]; ring

theorem le_entropyGauge {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ≤ tailWeight p := by
  rw [entropyGauge_eq_add_negMulLog]; linarith [negMulLog_nonneg h0 h1]

theorem entropyGauge_le_one {p : ℝ} (h0 : 0 ≤ p) : tailWeight p ≤ 1 := by
  rw [entropyGauge_eq_add_negMulLog]; linarith [negMulLog_le_one_sub_self h0]

theorem concaveOn_entropyGauge : ConcaveOn ℝ (Set.Ici 0) tailWeight := by
  have : tailWeight = fun p => id p + negMulLog p := funext entropyGauge_eq_add_negMulLog
  rw [this]
  exact (concaveOn_id (convex_Ici 0)).add concaveOn_negMulLog

theorem entropyGauge_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    tailWeight x ≤ tailWeight y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · exact (entropyGauge_le_one hx).trans (by simp [tailWeight])
  · have hx1 : x < 1 := hxy.trans_lt hy1
    set t := (1 - y) / (1 - x) with ht
    have hTNonneg : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have hOneSubT : 0 ≤ 1 - t := by
      rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have hOneSubXNe : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
    have hConvexComb : t * x + (1 - t) * 1 = y := by
      rw [ht]; field_simp; ring
    have := concaveOn_entropyGauge.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) hTNonneg hOneSubT
      (by ring)
    simp only [smul_eq_mul] at this
    rw [hConvexComb] at this
    have h1 : tailWeight 1 = 1 := by simp [tailWeight]
    rw [h1] at this
    have := entropyGauge_le_one hx
    nlinarith

theorem binEntropy_le_entropyGauge {p : ℝ} (h1 : p ≤ 1) : binEntropy p ≤ tailWeight p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, entropyGauge_eq_add_negMulLog]
  linarith [negMulLog_le_one_sub_self (x := 1 - p) (by linarith)]

theorem binEntropy_le_gauge_disagreement {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ tailWeight (2 * p * (1 - p)) := by
  have hTwoPBound : 2 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  rcases le_total p (1 / 2) with hp | hp
  · exact (binEntropy_le_entropyGauge h1).trans
      (entropyGauge_mono h0 (by nlinarith) hTwoPBound)
  · rw [← binEntropy_one_sub]
    exact (binEntropy_le_entropyGauge (by linarith)).trans
      (entropyGauge_mono (by linarith) (by nlinarith) hTwoPBound)

theorem half_entropyGauge_le_binEntropy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    tailWeight p / 2 ≤ binEntropy p := by
  rcases eq_or_lt_of_le h0 with rfl | hp
  · simp [tailWeight]
  have hLogOneSub : Real.log (1 - p) ≤ -p := by linarith [Real.log_le_sub_one_of_pos (x := 1 - p) (by linarith)]
  have hLogNonpos : Real.log p ≤ 0 := Real.log_nonpos h0 (by linarith)
  have h3 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * -p := mul_le_mul_of_nonneg_left hLogOneSub (by linarith)
  have h4 : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hLogNonpos
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [tailWeight, negMulLog]
  nlinarith

theorem half_avg_gauge_le_condEntropy (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β)
    (hTail10 : ∀ y, 2 * μ.hProb2 (fun ω => B ω ∧ Y ω = y) ≤ μ.hProb2 fun ω => Y ω = y) :
    (∑ y ∈ μ.supp.image Y, (μ.hProb2 fun ω => Y ω = y) *
      tailWeight ((μ.hProb2 fun ω => B ω ∧ Y ω = y) / μ.hProb2 fun ω => Y ω = y)) / 2 ≤ μ.condEntropy B Y := by
  rw [condEntropy_eq_sum_mul_binEntropy μ hμ, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : 0 ≤ μ.hProb2 fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha : 0 ≤ μ.hProb2 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hq : (μ.hProb2 fun ω => B ω ∧ Y ω = y) / (μ.hProb2 fun ω => Y ω = y) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_iff₀ h]; linarith [hTail10 y]
  have := half_entropyGauge_le_binEntropy (div_nonneg ha hm) hq
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left this hm

theorem prob_le_twice_condEntropy (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β)
    (hTail10 : ∀ y, 2 * μ.hProb2 (fun ω => B ω ∧ Y ω = y) ≤ μ.hProb2 fun ω => Y ω = y) :
    μ.hProb2 B ≤ 2 * μ.condEntropy B Y := by
  have h := half_avg_gauge_le_condEntropy μ hμ B Y hTail10
  rw [← sum_prob_event_fibers μ B Y]
  have : ∑ y ∈ μ.supp.image Y, μ.hProb2 (fun ω => B ω ∧ Y ω = y) ≤
      ∑ y ∈ μ.supp.image Y, (μ.hProb2 fun ω => Y ω = y) *
        tailWeight ((μ.hProb2 fun ω => B ω ∧ Y ω = y) / μ.hProb2 fun ω => Y ω = y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hm : 0 ≤ μ.hProb2 fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have ha : 0 ≤ μ.hProb2 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hb : 0 ≤ μ.hProb2 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hs := prob_and_add_prob_not_and μ B (fun ω => Y ω = y)
    rcases eq_or_lt_of_le hm with h0 | h0
    · have : (μ.hProb2 fun ω => B ω ∧ Y ω = y) = 0 := by linarith
      rw [this, ← h0]; simp
    · have hq : (μ.hProb2 fun ω => B ω ∧ Y ω = y) / (μ.hProb2 fun ω => Y ω = y) ≤ 1 := by
        rw [div_le_one h0]; linarith
      have := mul_le_mul_of_nonneg_left (le_entropyGauge (div_nonneg ha hm) hq) hm
      rwa [mul_div_cancel₀ _ h0.ne'] at this
  linarith

end ArithmeticResults.SumProduct2.BinaryEntropyBounds
