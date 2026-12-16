/- Reading edition
Represents an indicator as a dyadic expansion with signed low and high digits, sums
admissible term assignments over many inputs, and verifies sum, smallness, dyadic
divisibility and norm properties of the resulting split gadget.
-/

module
public import P.Auxiliary.L.LowRankTensorDecompositions
import P.Auxiliary.D.DyadicMultipleClosureAndThresholdSums

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical RankLowerBound
open Fintype (card)
noncomputable section

structure SignedDigitExpansion (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev ExpansionTermIndex (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X StepIndex : Type} {J z : ℕ}
def SignedDigitExpansion.decodeEntry (B : SignedDigitExpansion X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def SignedDigitExpansion.term (B : SignedDigitExpansion X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : ExpansionTermIndex J z → LaurentPoly :=
  Sum.elim (fun j => (B.t j x : LaurentPoly) * mono i (1, -B.h j)) fun o =>
    o.elim (indicator2 (I x)) fun d => mono i (B.decodeEntry lo hi d.1 d.2 x)
def SignedDigitExpansion.Spec (B : SignedDigitExpansion X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (indicator2 (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma abs_numerator_le_pow {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  have h2 : (0 : ℚ) < 2 ^ acc := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) h2, one_mul] at h
  have h3 : (2 : ℚ) ^ lo ≤ 2 ^ z * 2 ^ acc := by
    rw [← pow_add, add_comm]; exact pow_le_pow_right₀ one_le_two hz
  have : |(E : ℚ)| ≤ 2 ^ z := le_of_mul_le_mul_right (h.trans h3) h2
  exact_mod_cast this

theorem exists_signed_digit_expansion {I : X → Prop} {_ : DecidablePred I} {Good : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : HasDyadicApproximation (fun x => if I x then 1 else 0) Good J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : SignedDigitExpansion X J z, (∀ j, Good (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, e, E, Z, h1, h2⟩ := h
  choose eDigits2 hEDigits using fun x => exists_signed_binary_expansion (abs_numerator_le_pow (h2 x).2.1 hz)
  choose zDigits2 hZDigits using fun x => exists_signed_binary_expansion (h2 x).2.2
  have hDigitSum : ∀ x, ∑ k : Fin (z + 1), ((eDigits2 x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = (E x : ℚ) / 2 ^ lo := by
    intro x; rw [hEDigits x]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
  have sZ : ∀ x, ∑ k : Fin (z + 1), ((zDigits2 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * (Z x : ℚ) := by
    intro x; rw [hZDigits x]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  refine ⟨⟨t, e, fun c k x => cond c (zDigits2 x k) (eDigits2 x k)⟩, fun j => (h1 j).1, fun j => (h1 j).2, fun x => ?_⟩
  dsimp only
  simp only [Bool.cond_false, Bool.cond_true, hDigitSum, sZ]
  refine ⟨?_, (h2 x).2.1⟩
  rw [← (h2 x).1]; by_cases hx : I x <;> simp [indicator2, hx]

def auxNode [Fintype StepIndex] (st : StepIndex → ExpansionTermIndex J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def admissibleTermAssignment [Fintype StepIndex] (κ : ℕ) (s : TriState) (st : StepIndex → ExpansionTermIndex J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ auxNode st 2 = 0 ∧ auxNode st 0 ≤ κ ∧ auxNode st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ auxNode st 2 = 0 ∧ auxNode st 0 ≤ κ ∧ κ < auxNode st 1)
      ((∀ b j, st b ≠ .inl j) ∧ auxNode st 1 = 0 ∧ κ < auxNode st 0)
def SignedDigitExpansion.evaluate [Fintype StepIndex] (B : SignedDigitExpansion X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : StepIndex → X) (s : TriState) : LaurentPoly :=
  ∑ st : StepIndex → ExpansionTermIndex J z, indicator2 (admissibleTermAssignment κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def isDigitClass (c : Fin 3) (s : ExpansionTermIndex J z) : Prop := ∃ k, s = .inr (some (c, k))
private def isLowCorrectionTerm (s : ExpansionTermIndex J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ isDigitClass 1 s
private def isDirectExpansionTerm (s : ExpansionTermIndex J z) : Prop := s ≠ .inr none ∧ ¬ isDigitClass 2 s

section values
variable {B : SignedDigitExpansion X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def SignedDigitExpansion.lowDigitSum (B : SignedDigitExpansion X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma ev_main_term (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [SignedDigitExpansion.term, ev_mul, ev_mono, ev_intCast, mul_comm]
private lemma ev_indicator_term (x : X) : ev (B.term lo hi i I x (.inr none)) = indicator2 (I x) := by
  simp [SignedDigitExpansion.term, ev_boolIndicator]
private lemma ev_low_digit_term (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [SignedDigitExpansion.term, SignedDigitExpansion.decodeEntry, ev_mono]
private lemma ev_high_digit_term (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  simp [SignedDigitExpansion.term, SignedDigitExpansion.decodeEntry, ev_mono, ← zpow_natCast]
private lemma ev_neg_low_digit_term (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [SignedDigitExpansion.term, SignedDigitExpansion.decodeEntry, ev_mono]

private lemma sum_term_indices (f : ExpansionTermIndex J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma sum_low_correction_terms (x : X) (v : Bool) :
    ∑ s, indicator2 (v = decide (isDigitClass 0 s)) * (indicator2 (isLowCorrectionTerm s) * ev (B.term lo hi i I x s)) =
      cond v (B.lowDigitSum lo x) (indicator2 (I x) - B.lowDigitSum lo x) := by
  rw [sum_term_indices]
  simp only [ev_main_term, ev_indicator_term, ev_low_digit_term, ev_high_digit_term, ev_neg_low_digit_term]
  cases v <;> simp [isDigitClass, isLowCorrectionTerm, SignedDigitExpansion.lowDigitSum, indicator2]
  ring

private lemma sum_direct_expansion_terms (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, indicator2 (v = decide (isDigitClass 0 s)) * (indicator2 (isDirectExpansionTerm s) * ev (B.term lo hi i I x s)) =
      cond v (B.lowDigitSum lo x) (indicator2 (I x) - B.lowDigitSum lo x) := by
  rw [sum_term_indices]
  simp only [ev_main_term, ev_indicator_term, ev_low_digit_term, ev_high_digit_term, ev_neg_low_digit_term]
  cases v
  · have e := (h.2 x).1
    simp only [indicator2] at e
    simp at e
    simp [isDigitClass, isDirectExpansionTerm, SignedDigitExpansion.lowDigitSum, indicator2]
    linarith
  · simp [isDigitClass, isDirectExpansionTerm, SignedDigitExpansion.lowDigitSum, indicator2]

private lemma high_digit_term_divisible (x : X) {s : ExpansionTermIndex J z} (hs : isDigitClass 1 s) : IsDyadicMultiple hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  rw [ev_high_digit_term]
  refine ⟨(B.dg true k x : ℤ) * 2 ^ k.1, ?_⟩
  push_cast; rw [zpow_natCast, pow_add]; ring

private lemma term_dyadic_bound (h : B.Spec lo hi acc I) (x : X) (s : ExpansionTermIndex J z) :
    IsDyadicMultiple (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), IsDyadicMultiple (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    ⟨(B.dg false k x : ℤ) * 2 ^ k.1, by push_cast; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]; ring⟩
  rcases s with j | _ | ⟨c, k⟩
  · rw [ev_main_term]
    refine ⟨2 ^ (B.h j + lo).toNat * B.t j x, ?_⟩
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [(h.1 j).1]), ← mul_assoc, ← zpow_add₀ two_ne_zero]
    ring_nf
  · rw [ev_indicator_term]; exact isDyadicMultiple_of_le (isDyadicMultiple_boolIndicator _) (by simp)
  · fin_cases c
    · show IsDyadicMultiple _ (ev (B.term lo hi i I x (.inr (some (0, k)))))
      exact (ev_low_digit_term x k).symm ▸ hE k
    · show IsDyadicMultiple _ (ev (B.term lo hi i I x (.inr (some (1, k)))))
      exact isDyadicMultiple_of_le (high_digit_term_divisible x ⟨k, rfl⟩) (by omega)
    · show IsDyadicMultiple _ (ev (B.term lo hi i I x (.inr (some (2, k)))))
      rw [ev_neg_low_digit_term]
      have := isDyadicMultiple_sub isDyadicMultiple_zero (hE k)
      rwa [zero_sub] at this

private lemma term_support_single_stage (x : X) (s : ExpansionTermIndex J z) : VarsInRange i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (VarsInRange.intCast2 _).mul (supportedIn_mono _ le_rfl (Nat.lt_succ_self i))
  · exact (IsSign.indicator2 _).varsInRange
  · exact supportedIn_mono _ le_rfl (Nat.lt_succ_self i)

variable [Fintype StepIndex] {κ : ℕ}

private lemma ev_grouped_expansion (x : StepIndex → X) (s : TriState) : ev (B.evaluate lo hi i κ I x s) =
    ∑ st : StepIndex → ExpansionTermIndex J z, indicator2 (admissibleTermAssignment κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) := by
  rw [SignedDigitExpansion.evaluate, ev, weightedEval_sum]
  refine Finset.sum_congr rfl fun st _ => ?_
  change ev _ = _
  rw [ev_mul, ev_boolIndicator, ev_prod]

private lemma digit_count_eq_filter_card (st : StepIndex → ExpansionTermIndex J z) (c : Fin 3) : auxNode st c = #{b | isDigitClass c (st b)} := by
  unfold auxNode isDigitClass; convert rfl

private lemma sum_by_low_digit_pattern (w : ℕ → Prop) (L : ExpansionTermIndex J z → Prop) (g : StepIndex → ExpansionTermIndex J z → ℚ) :
    ∑ st : StepIndex → ExpansionTermIndex J z, indicator2 ((∀ b, L (st b)) ∧ w (auxNode st 0)) * ∏ b, g b (st b) =
      ∑ S : StepIndex → Bool, indicator2 (w #{b | S b = true}) *
        ∏ b, ∑ s, indicator2 (S b = decide (isDigitClass 0 s)) * (indicator2 (L s) * g b s) := by
  simp_rw [← sum_prod_pi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  simp_rw [Finset.prod_mul_distrib, prod_boolIndicator]
  have e : ∀ S : StepIndex → Bool, (∀ b, S b = decide (isDigitClass 0 (st b))) ↔ S = fun b => decide (isDigitClass 0 (st b)) :=
    fun S => funext_iff.symm
  simp_rw [bool_indicator_congr (e _), mul_left_comm _ (indicator2 (_ = _)), sum_indicator_eq_mul_right, ← mul_assoc, indicator_mul, digit_count_eq_filter_card]
  simp [and_comm]

private lemma digit_count_eq_zero_iff {st : StepIndex → ExpansionTermIndex J z} {c : Fin 3} : auxNode st c = 0 ↔ ∀ b, ¬ isDigitClass c (st b) := by
  rw [digit_count_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

private lemma ev_excess_low_digits (x : StepIndex → X) : ev (B.evaluate lo hi i κ I x (some false)) =
    ∑ S : StepIndex → Bool, indicator2 (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.lowDigitSum lo (x b)) (indicator2 (I (x b)) - B.lowDigitSum lo (x b)) := by
  rw [ev_grouped_expansion]
  have e : ∀ st : StepIndex → ExpansionTermIndex J z, admissibleTermAssignment κ (some false) st ↔ (∀ b, isLowCorrectionTerm (st b)) ∧ κ < auxNode st 0 := by
    intro st
    simp only [admissibleTermAssignment, Option.elim_some, Bool.cond_false, isLowCorrectionTerm, digit_count_eq_zero_iff, forall_and, and_assoc]
  simp_rw [bool_indicator_congr (e _)]
  rw [sum_by_low_digit_pattern (κ < ·) isLowCorrectionTerm fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_low_correction_terms]

private lemma ev_bounded_low_digits (h : B.Spec lo hi acc I) (x : StepIndex → X) :
    ev (B.evaluate lo hi i κ I x none) + ev (B.evaluate lo hi i κ I x (some true)) =
    ∑ S : StepIndex → Bool, indicator2 (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.lowDigitSum lo (x b)) (indicator2 (I (x b)) - B.lowDigitSum lo (x b)) := by
  rw [ev_grouped_expansion, ev_grouped_expansion, ← Finset.sum_add_distrib]
  have e : ∀ st : StepIndex → ExpansionTermIndex J z, (indicator2 (admissibleTermAssignment κ none st) : ℚ) + indicator2 (admissibleTermAssignment κ (some true) st) =
      indicator2 ((∀ b, isDirectExpansionTerm (st b)) ∧ auxNode st 0 ≤ κ) := by
    intro st
    by_cases hc : auxNode st 1 ≤ κ
    · rw [bool_indicator_of_false (p := admissibleTermAssignment κ (some true) st) fun ha => absurd ha.2.2.2 (not_lt.mpr hc), add_zero]
      exact bool_indicator_congr (by simp [admissibleTermAssignment, isDirectExpansionTerm, hc, digit_count_eq_zero_iff, forall_and, and_assoc])
    · rw [bool_indicator_of_false (p := admissibleTermAssignment κ none st) fun ha => hc ha.2.2.2, zero_add]
      exact bool_indicator_congr (by simp [admissibleTermAssignment, isDirectExpansionTerm, not_le.mp hc, digit_count_eq_zero_iff, forall_and, and_assoc])
  simp_rw [← add_mul, e]
  rw [sum_by_low_digit_pattern (· ≤ κ) isDirectExpansionTerm fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_direct_expansion_terms h]

private lemma sum_ev_eq_conjunction (h : B.Spec lo hi acc I) (x : StepIndex → X) :
    ∑ s, ev (B.evaluate lo hi i κ I x s) = indicator2 (∀ b, I (x b)) := by
  rw [sum_triState, ← add_assoc, ev_bounded_low_digits h, ev_excess_low_digits, ← Finset.sum_add_distrib]
  have e : ∀ n : ℕ, (indicator2 (n ≤ κ) : ℚ) + indicator2 (κ < n) = 1 := fun n => by
    rcases le_or_gt n κ with hn | hn
    · simp [indicator2, hn, hn.not_gt]
    · simp [indicator2, hn, hn.not_ge]
  simp_rw [← add_mul, e, one_mul]
  rw [sum_prod_pi (fun b v => cond v (B.lowDigitSum lo (x b)) (indicator2 (I (x b)) - B.lowDigitSum lo (x b)))]
  simp [prod_boolIndicator]

private lemma abs_ev_excess_low_digits_le (h : B.Spec lo hi acc I) (x : StepIndex → X) :
    |ev (B.evaluate lo hi i κ I x (some false))| ≤ 2 ^ (2 * card StepIndex) / 2 ^ (acc * κ) := by
  set g : StepIndex → TriState → ℚ := fun b t => t.elim (indicator2 (I (x b)) - B.lowDigitSum lo (x b)) fun c => cond c 0 (B.lowDigitSum lo (x b))
  have hs : ∀ b, ∑ t, g b t = indicator2 (I (x b)) := fun b => by simp [g]
  have e := sum_triState_expand (fun S : StepIndex → Bool => (indicator2 (κ < #{b | S b = true}) : ℚ)) g
  simp only [hs, decide_eq_true_eq] at e
  rw [ev_excess_low_digits]
  refine (congrArg abs e).symm.le.trans (abs_sum_threshold_le g (fun b => ?_) fun b => (h.2 (x b)).2)
  rw [hs]; unfold indicator2; split_ifs <;> simp

private lemma ev_divisible_of_high_digit_count (h : B.Spec lo hi acc I) (x : StepIndex → X) (s : TriState) {n : ℕ}
    (hn : ∀ st : StepIndex → ExpansionTermIndex J z, admissibleTermAssignment κ s st → n ≤ auxNode st 1) :
    IsDyadicMultiple (hi * n - lo * card StepIndex) (ev (B.evaluate lo hi i κ I x s)) := by
  rw [ev_grouped_expansion]
  refine isDyadicMultiple_sum fun st _ => ?_
  by_cases ha : admissibleTermAssignment κ s st
  · rw [bool_indicator_of_true ha, one_mul]
    have hk : ∀ b, IsDyadicMultiple ((if isDigitClass 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
      intro b
      split_ifs with hb
      · exact isDyadicMultiple_of_le (high_digit_term_divisible _ hb) (by omega)
      · rw [zero_sub]; exact term_dyadic_bound h _ _
    refine isDyadicMultiple_of_le (isDyadicMultiple_prod _ hk) ?_
    have hn' := hn st ha
    rw [digit_count_eq_filter_card] at hn'
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have : (hi : ℤ) * n ≤ #{b | isDigitClass 1 (st b)} * hi := by rw [mul_comm]; gcongr
    linarith
  · rw [bool_indicator_of_false ha, zero_mul]; exact isDyadicMultiple_zero
end values

theorem is_split_gadget_generated [Fintype StepIndex] {B : SignedDigitExpansion X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : GadgetParams} (h1 : p.e + 2 * card StepIndex ≤ acc * κ) (h2 : lo * card StepIndex ≤ p.b) (h3 : p.ζ + lo * card StepIndex ≤ hi * κ)
    (x : StepIndex → X) (h4 : ∀ s, norm2 D (B.evaluate lo hi i κ I x s) ≤ 2 ^ p.m) :
    IsSplitGadget D i p (∀ b, I (x b)) (B.evaluate lo hi i κ I x) := by
  have h2' : (lo : ℤ) * card StepIndex ≤ p.b := by exact_mod_cast h2
  have hZetaLe : (p.ζ : ℤ) + lo * card StepIndex ≤ hi * κ := by exact_mod_cast h3
  refine ⟨fun s => VarsInRange.sum2 fun st _ => (IsSign.indicator2 _).varsInRange.mul (VarsInRange.abelianProd fun b _ => term_support_single_stage _ _),
    by rw [sum_ev_eq_conjunction h x]; rfl, (abs_ev_excess_low_digits_le h x).trans ?_,
    isDyadicMultiple_of_le (ev_divisible_of_high_digit_count h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith),
    isDyadicMultiple_of_le (ev_divisible_of_high_digit_count h x _ fun st hst => hst.2.2.2.le) (by linarith), h4⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end
end AuxiliaryTheory.SignedSumProduct
