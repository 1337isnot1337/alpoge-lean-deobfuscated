/- Reading edition
Builds a SignedDigitExpansion from HasDyadicApproximation for lo ≤ acc + z, and from
B.Spec, parameter bounds and assumed weightedCoeffNorm bounds proves IsSplitGadget
for ∀ b, I (x b) via digit-count grouping, threshold error and dyadic divisibility.
-/

module

public import P.Auxiliary.T.TruncatedProductsAndSeparationRank
import P.Auxiliary.D.DyadicMultiplesAndTriStateSums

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
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h' : |(E : ℚ)| * 2 ^ acc ≤ 2 ^ z * 2 ^ acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)

theorem exists_signed_digit_expansion {I : X → Prop} {_ : DecidablePred I} {Good : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : HasDyadicApproximation (fun x => if I x then 1 else 0) Good J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : SignedDigitExpansion X J z, (∀ j, Good (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose eDigits hE using fun x => exists_signed_binary_expansion (abs_numerator_le_pow (hx x).2.1 hz)
  choose zDigits hDataZ using fun x => exists_signed_binary_expansion (hx x).2.2
  have hScaledSumEq : ∀ x, ∑ k, ((eDigits x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ' : ∀ x, ∑ k, ((zDigits x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := fun x => by
    rw [hDataZ x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (zDigits x k) (eDigits x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, hScaledSumEq, hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, indicator_eq_ite]
  split_ifs with hI <;> simp [hI]

def digitCount [Fintype StepIndex] (st : StepIndex → ExpansionTermIndex J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def admissibleTermAssignment [Fintype StepIndex] (κ : ℕ) (s : TriState) (st : StepIndex → ExpansionTermIndex J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ digitCount st 2 = 0 ∧ digitCount st 0 ≤ κ ∧ digitCount st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ digitCount st 2 = 0 ∧ digitCount st 0 ≤ κ ∧ κ < digitCount st 1)
      ((∀ b j, st b ≠ .inl j) ∧ digitCount st 1 = 0 ∧ κ < digitCount st 0)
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
private lemma ev_indicator_term (x : X) : ev (B.term lo hi i I x (.inr none)) = indicator2 (I x) := ev_boolIndicator _
private lemma ev_low_digit_term (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [SignedDigitExpansion.term, SignedDigitExpansion.decodeEntry, ev_mono]
private lemma ev_high_digit_term (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi : ℤ) + k.1)]
  exact ev_mono _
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
  cases v <;> simp [isDigitClass, isLowCorrectionTerm, SignedDigitExpansion.lowDigitSum, sub_eq_add_neg]

private lemma sum_direct_expansion_terms (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, indicator2 (v = decide (isDigitClass 0 s)) * (indicator2 (isDirectExpansionTerm s) * ev (B.term lo hi i I x s)) =
      cond v (B.lowDigitSum lo x) (indicator2 (I x) - B.lowDigitSum lo x) := by
  rw [sum_term_indices, (h.2 x).1, add_right_comm (∑ j, (2 : ℚ) ^ B.h j * B.t j x)]
  simp only [ev_main_term, ev_indicator_term, ev_low_digit_term, ev_high_digit_term, ev_neg_low_digit_term]
  cases v <;> simp [isDigitClass, isDirectExpansionTerm, SignedDigitExpansion.lowDigitSum]

private lemma high_digit_term_divisible (x : X) {s : ExpansionTermIndex J z} (hs : isDigitClass 1 s) : IsDyadicMultiple hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x * 2 ^ k.1, by rw [ev_high_digit_term, zpow_natCast, pow_add]; push_cast; ring⟩

private lemma term_dyadic_bound (h : B.Spec lo hi acc I) (x : X) (s : ExpansionTermIndex J z) :
    IsDyadicMultiple (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), IsDyadicMultiple (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    isDyadicMultiple_of_le ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact isDyadicMultiple_of_le ⟨_, ev_main_term x j⟩ (h.1 j).1
  · exact ev_indicator_term (B := B) x ▸ isDyadicMultiple_of_le (isDyadicMultiple_boolIndicator _) (by omega)
  · fin_cases c
    · exact ev_low_digit_term (B := B) x k ▸ hE k
    · exact isDyadicMultiple_of_le (high_digit_term_divisible x ⟨k, rfl⟩) (by omega)
    · simpa [ev_neg_low_digit_term] using isDyadicMultiple_sub isDyadicMultiple_zero (hE k)

private lemma term_support_single_stage (x : X) (s : ExpansionTermIndex J z) : VarsInRange i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (VarsInRange.intCast2 _).mul (supportedIn_mono _ le_rfl i.lt_succ_self)
  · exact (IsSign.indicator2 _).varsInRange
  · exact supportedIn_mono _ le_rfl i.lt_succ_self

variable [Fintype StepIndex] {κ : ℕ}

private lemma ev_grouped_expansion (x : StepIndex → X) (s : TriState) : ev (B.evaluate lo hi i κ I x s) =
    ∑ st : StepIndex → ExpansionTermIndex J z, indicator2 (admissibleTermAssignment κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (weightedEval_sum _ _).trans (sum_congr rfl fun st _ => by rw [← ev, ev_mul, ev_boolIndicator, ev_prod])

private lemma digit_count_eq_filter_card (st : StepIndex → ExpansionTermIndex J z) (c : Fin 3) : digitCount st c = #{b | isDigitClass c (st b)} := by
  unfold digitCount isDigitClass
  congr

private lemma sum_by_low_digit_pattern (w : ℕ → Prop) (L : ExpansionTermIndex J z → Prop) (g : StepIndex → ExpansionTermIndex J z → ℚ) :
    ∑ st : StepIndex → ExpansionTermIndex J z, indicator2 ((∀ b, L (st b)) ∧ w (digitCount st 0)) * ∏ b, g b (st b) =
      ∑ S : StepIndex → Bool, indicator2 (w #{b | S b = true}) *
        ∏ b, ∑ s, indicator2 (S b = decide (isDigitClass 0 s)) * (indicator2 (L s) * g b s) := by
  simp only [← sum_prod_pi, prod_mul_distrib, prod_boolIndicator, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (indicator2 (w _) : ℚ), sum_indicator_eq_mul_right, decide_eq_true_eq]
  rw [← indicator_mul, mul_assoc, digit_count_eq_filter_card]

private lemma digit_count_eq_zero_iff {st : StepIndex → ExpansionTermIndex J z} {c : Fin 3} : digitCount st c = 0 ↔ ∀ b, ¬ isDigitClass c (st b) := by
  simp [digitCount, isDigitClass]

private lemma ev_excess_low_digits (x : StepIndex → X) : ev (B.evaluate lo hi i κ I x (some false)) =
    ∑ S : StepIndex → Bool, indicator2 (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.lowDigitSum lo (x b)) (indicator2 (I (x b)) - B.lowDigitSum lo (x b)) := by
  simp only [← sum_low_correction_terms (hi := hi) (i := i)]
  rw [ev_grouped_expansion, ← sum_by_low_digit_pattern (κ < ·) isLowCorrectionTerm fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (bool_indicator_congr ?_)
  simp only [admissibleTermAssignment, Option.elim, Bool.cond_false, digit_count_eq_zero_iff, isLowCorrectionTerm, forall_and, and_assoc]

private lemma ev_bounded_low_digits (h : B.Spec lo hi acc I) (x : StepIndex → X) :
    ev (B.evaluate lo hi i κ I x none) + ev (B.evaluate lo hi i κ I x (some true)) =
    ∑ S : StepIndex → Bool, indicator2 (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.lowDigitSum lo (x b)) (indicator2 (I (x b)) - B.lowDigitSum lo (x b)) := by
  simp only [← sum_direct_expansion_terms (i := i) h]
  rw [ev_grouped_expansion, ev_grouped_expansion, ← sum_by_low_digit_pattern (· ≤ κ) isDirectExpansionTerm fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [admissibleTermAssignment, Option.elim, Bool.cond_true, digit_count_eq_zero_iff, isDirectExpansionTerm, forall_and, and_assoc, ← not_le]
  by_cases h1 : digitCount st 1 ≤ κ <;> simp [h1, -not_le]

private lemma sum_ev_eq_conjunction (h : B.Spec lo hi acc I) (x : StepIndex → X) :
    ∑ s, ev (B.evaluate lo hi i κ I x s) = indicator2 (∀ b, I (x b)) := by
  rw [sum_triState, ← add_assoc, ev_bounded_low_digits h, ev_excess_low_digits, ← sum_add_distrib]
  have hIndicatorsSumOne : ∀ n : ℕ, (indicator2 (n ≤ κ) + indicator2 (κ < n) : ℚ) = 1 := fun n => by
    by_cases hn : n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, hIndicatorsSumOne, one_mul]
  rw [sum_prod_pi fun b v => cond v (B.lowDigitSum lo (x b)) (indicator2 (I (x b)) - B.lowDigitSum lo (x b)), ← prod_boolIndicator]
  simp

private lemma abs_ev_excess_low_digits_le (h : B.Spec lo hi acc I) (x : StepIndex → X) :
    |ev (B.evaluate lo hi i κ I x (some false))| ≤ 2 ^ (2 * card StepIndex) / 2 ^ (acc * κ) := by
  let g : StepIndex → TriState → ℚ := fun b s => s.elim (indicator2 (I (x b)) - B.lowDigitSum lo (x b)) fun c => cond c 0 (B.lowDigitSum lo (x b))
  have hg : ∀ b, ∑ t, g b t = indicator2 (I (x b)) := fun b => by simp [g]
  have hS := sum_triState_expand (fun S => indicator2 (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [ev_excess_low_digits]
  refine (hS.symm ▸ abs_sum_threshold_le g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI : I (x b) <;> simp [hI]

private lemma ev_divisible_of_high_digit_count (h : B.Spec lo hi acc I) (x : StepIndex → X) (s : TriState) {n : ℕ}
    (hn : ∀ st : StepIndex → ExpansionTermIndex J z, admissibleTermAssignment κ s st → n ≤ digitCount st 1) :
    IsDyadicMultiple (hi * n - lo * card StepIndex) (ev (B.evaluate lo hi i κ I x s)) := by
  rw [ev_grouped_expansion]
  refine isDyadicMultiple_sum fun st _ => ?_
  by_cases hst : admissibleTermAssignment κ s st
  swap
  · rw [bool_indicator_of_false hst, zero_mul]
    exact isDyadicMultiple_zero
  have hfac : ∀ b, IsDyadicMultiple ((if isDigitClass 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact isDyadicMultiple_of_le (high_digit_term_divisible _ hb) (by omega)
    · exact zero_sub (lo : ℤ) ▸ term_dyadic_bound h _ _
  rw [bool_indicator_of_true hst, one_mul]
  refine isDyadicMultiple_of_le (isDyadicMultiple_prod univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo : ℤ), mul_comm _ (hi : ℤ)]
  gcongr
  exact digit_count_eq_filter_card st 1 ▸ hn st hst
end values

theorem conjunction_expansion_of_spec [Fintype StepIndex] {B : SignedDigitExpansion X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : GadgetParams} (h1 : p.e + 2 * card StepIndex ≤ acc * κ) (h2 : lo * card StepIndex ≤ p.b) (h3 : p.ζ + lo * card StepIndex ≤ hi * κ)
    (x : StepIndex → X) (h4 : ∀ s, weightedCoeffNorm D (B.evaluate lo hi i κ I x s) ≤ 2 ^ p.m) :
    IsSplitGadget D i p (∀ b, I (x b)) (B.evaluate lo hi i κ I x) where
  varsInRange _ := VarsInRange.sum2 fun _ _ => (IsSign.indicator2 _).varsInRange.mul (VarsInRange.finset_prod fun _ _ => term_support_single_stage _ _)
  sum := sum_ev_eq_conjunction h x
  small := (abs_ev_excess_low_digits_le h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have : (lo : ℤ) * card StepIndex ≤ p.b := by exact_mod_cast h2
    exact isDyadicMultiple_of_le (ev_divisible_of_high_digit_count h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have : (p.ζ : ℤ) + lo * card StepIndex ≤ hi * κ := by exact_mod_cast h3
    exact isDyadicMultiple_of_le (ev_divisible_of_high_digit_count h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4

end
end AuxiliaryTheory.SignedSumProduct
