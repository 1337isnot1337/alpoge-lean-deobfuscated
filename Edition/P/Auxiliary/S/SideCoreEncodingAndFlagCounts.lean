/- Reading edition
Encodes binary words with side and core indicator patterns, bounds their weights, routes
signed monomials through a decoding sum, and characterises state flag conditions to bound
a scheme.
-/

module

public import P.Auxiliary.M.MaskedSchemeRingFactorization

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FourVertex
variable {n J z : ℕ}

def binaryEquiv (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev ComplexSubfield (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def sideLength (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma exists_padded_encoding {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => tensorPow_regroup n ((binaryEquiv l).symm y), fun a => binaryEquiv l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [tensorPow_regroup]
  · by_cases hr : r < l
    · simp [tensorPow_regroup, hr]
    · simp [tensorPow_regroup, hr, ha r hr]

def sideIndicator (n p : ℕ) (ch : Option Bool) (e : ComplexSubfield n) : F := indicator2 (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < sideLength n p b)
def coreIndicator (n : ℕ) (ch : Option Bool) (e : ComplexSubfield n) : F := indicator2 (ch = none ∧ ∃ k, e.1 = .inr k)

lemma wt_sideIndicator_le (p : ℕ) (b : Bool) : wt (sideIndicator n p (some b)) ≤ sideLength n p b := by
  refine (card_le_card_of_injOn (t := range (sideLength n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' heBound2 k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@indicator_eq_one_iff Val.empty2 _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, k1_2, -⟩ := (@indicator_eq_one_iff Val.empty2 _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, k2, -⟩ := (@indicator_eq_one_iff Val.empty2 _).1 (mem_filter.1 heBound2).2
    exact Prod.ext (k1_2.trans k2.symm) (Fin.ext k)
lemma wt_sideIndicator_none (p : ℕ) : wt (sideIndicator n p none) = 0 := by simp [wt, sideIndicator]
lemma wt_coreIndicator_some (b : Bool) : wt (coreIndicator n (some b)) = 0 := by simp [wt, coreIndicator]
lemma wt_coreIndicator_le : wt (coreIndicator n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' heBound2 k => ?_).trans_eq (by simp)
  obtain ⟨-, a, k1_2⟩ := (@indicator_eq_one_iff Val.empty2 _).1 (mem_filter.1 he).2
  obtain ⟨-, b, k2⟩ := (@indicator_eq_one_iff Val.empty2 _).1 (mem_filter.1 heBound2).2
  simp only [k1_2, k2, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [k1_2, k2, k.1]) k.2

lemma exists_sign_tensor_decomp {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : IsSignNetwork (CellSide := fun _ => X) homogeneous_vanish_of_generic ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (ComplexSubfield n → F) → SignType, ∀ x, (t x : LaurentPoly) =
      ∑ d : Fin 4 → ComplexSubfield n → F, indicator2 (maskedAgreement (sideIndicator n p) d) * ∏ v, (T v (x v) (d v) : LaurentPoly) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have hLogD : ∀ s, ld s = sideLength n p (channelSide s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 e3 using fun s => exists_padded_encoding (n := n) (l := ld s) (by
    rw [hLogD]; cases channelSide s <;> simp [sideLength, hp])
  let filtered_contract_rank_and_abs_le : ComplexSubfield n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < sideLength n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, filtered_contract_rank_and_abs_le e → d e = 0 then A v x fun s => dec s fun r => d (.inl (channelSide s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : LaurentPoly) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : LaurentPoly) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (sharedEdgeIndex v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, channel_of_representative_side] using congrFun₂ k (eval3 s) (.inl (channelSide s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra hNonzero
    have hc := of_indicator_ne_zero (left_ne_zero_of_mul hNonzero)
    have hz : ∀ v e, filtered_contract_rank_and_abs_le e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hNonzero) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (eval3 s) (.inl (channelSide s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (eval3 s) (.inl (channelSide s), r)) s = fun r => d (eval3 s) (.inl (channelSide s), r) :=
      fun s => e3 s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← hLogD])
    simp only [Sum.elim_inl, k, channel_side_eq]
    by_cases hr : r < sideLength n p b
    · refine hc (some b) _ (boolIndicator_of_true ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := channel_of_representative_side (sharedEdgeIndex v b)
      rwa [channel_side_eq] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [boolIndicator_of_true, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (sharedEdgeIndex v (channelSide s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, homogeneous_vanish_of_generic s b = v) → sharedEdgeIndex v (channelSide s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [hLogD, channel_side_eq]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@indicator_eq_one_iff Val.empty2 _).1 hm
      exact congrArg (H y · r) hl

def routedMono (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : ComplexSubfield n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma sum_routed_mono_eq (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → ComplexSubfield n → F, indicator2 (maskedAgreement (coreIndicator n) d) * ∏ v, mono i (routedMono f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [boolIndicator_of_true, one_mul]
    · simp [routedMono, Fin.prod_univ_four, mono_zero_exponent]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra hNonzero
    have hc := of_indicator_ne_zero (left_ne_zero_of_mul hNonzero)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul hNonzero) v (mem_univ _)
    simp only [routedMono, mono_if_eq_indicator_mul] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (of_indicator_ne_zero (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (boolIndicator_of_true ⟨rfl, k, rfl⟩) v k trivial).trans ((of_indicator_ne_zero (left_ne_zero_of_mul (hz k))).2 r)

def stateFlags (st : ExpansionTermIndex J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => indicator2 (∃ a, st = .inr (some (c, a)))) fun b => cond b (indicator2 (∃ j, st = .inl j)) (indicator2 (st = .inr none))
def flagCondition (κ : ℕ) (s : TriState) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma flagCondition_iff {Index4 : Type} [Fintype Index4] (κ : ℕ) (s : TriState) (st : Index4 → ExpansionTermIndex J z) :
    (∀ k, flagCondition κ s k (wt fun b => stateFlags (st b) k)) ↔ admissibleTermAssignment κ s st := by
  have h1 : ∀ c, (wt fun b => stateFlags (st b) (.inl c)) = auxNode st c := fun c => by
    simp only [wt, auxNode, stateFlags, Sum.elim_inl, @indicator_eq_one_iff Val.empty2]
  have h2 : (wt fun b => stateFlags (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, stateFlags, @indicator_eq_one_iff Val.empty2]
  have h3 : (wt fun b => stateFlags (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, stateFlags, @indicator_eq_one_iff Val.empty2]
  rcases s with _ | _ | _ <;>
    simp only [flagCondition, admissibleTermAssignment, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma card_right_le {Index4 : Type} [Fintype Index4] {κ : ℕ} {st : Index4 → ExpansionTermIndex J z} (h : admissibleTermAssignment κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold auxNode at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have h6 := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e h6
  · fin_cases c <;> simp_all

theorem scheme_bound {B : SignedDigitExpansion (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, IsSignNetwork (CellSide := fun _ => Fin (2 ^ n)) homogeneous_vanish_of_generic ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : Scheme2 (ExpansionTermIndex J z) (ComplexSubfield n) (Fin 3 ⊕ Bool) (Fin n), S.flag = stateFlags ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => binaryEquiv n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => exists_sign_tensor_decomp (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => binaryEquiv n (x v) then (1, 0) else (0, 0)) fun d => B.binaryDigit lo hi d.1 d.2 fun v => binaryEquiv n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, SignedDigitExpansion.binaryDigit, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => sideIndicator n (p j)) fun _ => coreIndicator n, stateFlags, fun v => Sum.elim
    (fun j x d => (T j v (binaryEquiv n x) d, if v = 0 then -B.h j else 0)) fun o => routedMono (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [Scheme2.term, SignedDigitExpansion.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [mono_of_same_span i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, mono_zero_exponent]
    · refine (sum_routed_mono_eq i (f o) x).trans ?_
      rcases o with _ | d
      · exact (mono_if_eq_indicator_mul ..).trans (by rw [mono_zero_exponent]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (wt_sideIndicator_le _ false) (wt_sideIndicator_le _ true)).trans (by simp only [sideLength, cond]; omega)
    · simp [wt_coreIndicator_some]
  · rintro (j | o)
    · exact (wt_sideIndicator_none _).le
    · exact wt_coreIndicator_le
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, routedMono]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end FourVertex
end
end AuxiliaryTheory.SignedSumProduct
