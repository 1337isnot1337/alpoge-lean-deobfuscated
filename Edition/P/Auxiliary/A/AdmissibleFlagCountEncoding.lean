/- Reading edition
Encodes expansion-term states injectively as field vectors with flag coordinates,
characterizes admissible flag counts via lower and upper bounds, and shows their
indicators have small auxiliary representations.
-/

module

public import P.Auxiliary.S.SignedDigitConjunctionExpansion
public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.GroupTensor
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev TriBits := Fin 3 ⊕ Bool
abbrev fail {IsPlaneNorm : Type} : TriBits ⊕ IsPlaneNorm := .inl (.inr true)

variable {J z κ : ℕ} {Index4 IsPlaneNorm : Type} [Fintype Index4] [Fintype IsPlaneNorm]

def transformedFamily (st : ExpansionTermIndex J z) (f : TriBits) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def encodeState (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (st : ExpansionTermIndex J z) : TriBits ⊕ IsPlaneNorm → F := Sum.elim (fun f => indicator2 (transformedFamily st f)) (nm st)

lemma encode_state_injective (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) : (encodeState nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma encode_state_flag_eq_one_iff (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (st : ExpansionTermIndex J z) (f : TriBits) : encodeState nm st (.inl f) = 1 ↔ transformedFamily st f :=
  @indicator_eq_one_iff Val.empty2 _

def dist_sq_le_of_segment (c : Index4 → TriBits ⊕ IsPlaneNorm → F) (f : TriBits) : ℕ := #{b | c b (.inl f) = 1}
def flagLowerBound (κ m : ℕ) (s : TriState) (f : TriBits) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def flagUpperBound (κ m : ℕ) (s : TriState) (f : TriBits) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def AdmissibleFlags (κ : ℕ) (s : TriState) (c : Index4 → TriBits ⊕ IsPlaneNorm → F) : Prop :=
  ∀ f, flagLowerBound κ (card Index4) s f ≤ dist_sq_le_of_segment c f ∧ dist_sq_le_of_segment c f ≤ flagUpperBound κ (card Index4) s f

lemma AdmissibleFlags.fail_count_le {c : Index4 → TriBits ⊕ IsPlaneNorm → F} (h : AdmissibleFlags κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma flag_count_le_card (c : Index4 → TriBits ⊕ IsPlaneNorm → F) (f : TriBits) : dist_sq_le_of_segment c f ≤ card Index4 := card_le_univ _

lemma admissible_flags_encode_iff (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (s : TriState) (st : Index4 → ExpansionTermIndex J z) :
    AdmissibleFlags κ s (fun b => encodeState nm (st b)) ↔ admissibleTermAssignment κ s st := by
  have e1 : ∀ c, dist_sq_le_of_segment (fun b => encodeState nm (st b)) (.inl c) = auxNode st c := fun c => by
    simp only [dist_sq_le_of_segment, auxNode, encode_state_flag_eq_one_iff]; convert rfl; rfl
  have e2 : dist_sq_le_of_segment (fun b => encodeState nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [dist_sq_le_of_segment, encode_state_flag_eq_one_iff, transformedFamily]
  have e3 : card Index4 ≤ dist_sq_le_of_segment (fun b => encodeState nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(flag_count_le_card _ _).ge_iff_eq, dist_sq_le_of_segment, ← card_univ, card_filter_eq_iff]
    simp [encode_state_flag_eq_one_iff, transformedFamily]
  have hEstimate12 : (∀ b, st b ≠ .inr none) → auxNode st 2 = 0 →
      dist_sq_le_of_segment (fun b => encodeState nm (st b)) (.inr true) ≤ auxNode st 0 + auxNode st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [auxNode, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [encode_state_flag_eq_one_iff, mem_filter, mem_univ, true_and, transformedFamily, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := flag_count_le_card fun b => encodeState nm (st b)
  have relativeMass := l (.inl 0); have l1 := l (.inl 1); have routing_lower_bound := l (.inl 2)
  have routing_index_count_le_two_pow_T := l (.inr true); have routing_cost_le_q_mul_overflow := l (.inr false)
  rw [e1] at relativeMass l1 routing_lower_bound
  rcases s with _ | _ | _ <;>
    simp only [AdmissibleFlags, admissibleTermAssignment, flagLowerBound, flagUpperBound, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, e3, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := hEstimate12 h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, routing_cost_le_q_mul_overflow, h.1, routing_index_count_le_two_pow_T⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, routing_index_count_le_two_pow_T⟩⟩

lemma sum_admissible_flags_eq (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (s : TriState) (T : Index4 → (TriBits ⊕ IsPlaneNorm → F) → LaurentPoly)
    (hT : ∀ b c, (¬ ∃ st, encodeState nm st = c) → T b c = 0) :
    ∑ c : Index4 → TriBits ⊕ IsPlaneNorm → F, indicator2 (AdmissibleFlags κ s c) * ∏ b, T b (c b) =
      ∑ st : Index4 → ExpansionTermIndex J z, indicator2 (admissibleTermAssignment κ s st) * ∏ b, T b (encodeState nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : Index4 → ExpansionTermIndex J z) b => encodeState nm (st b))
    (fun a b h => funext fun i => encode_state_injective nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra hNonzero
    have : ∀ b, ∃ st, encodeState nm st = c b := fun b => by
      by_contra h
      exact hNonzero (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [boolIndicator_congr (admissible_flags_encode_iff nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma count_range_indicator_small {w : ℕ} {act : (ι → F) → Index4 → F} (ha : ∀ j, DependsOnOneCoord (act · j)) (hw : card Index4 < 2 ^ (w + 1))
    (lo hi : ℕ) : hasSizeBound (40 * (card Index4 + 1) * (w + 1)) fun x =>
      indicator2 (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card Index4
  · refine (indicator_and (circuit_count_le (n := card Index4 - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (circuit_count_le (n := min hi (card Index4)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => boolIndicator_congr ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases zmod2_eq_zero_or_one (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : Index4 → F, height_bound_of_offdiag (a · = 1) (card Index4) = #{b | a b = 1} := fun a => by rw [prefixCount_card]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (atom_relation (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => boolIndicator_congr ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma admissible_flags_indicator_small {w : ℕ} {c : (ι → F) → Index4 → TriBits ⊕ IsPlaneNorm → F} (hc : ∀ j k, DependsOnOneCoord (c · j k)) (hw : card Index4 < 2 ^ (w + 1))
    (s : TriState) : hasSizeBound (200 * (card Index4 + 1) * (w + 1)) fun x => indicator2 (AdmissibleFlags κ s (c x)) :=
  of_size_le (indicator_forall fun f : TriBits => count_range_indicator_small (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma exists_universal_selector {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.Has2 j φ → ∀ t, hasSizeBound 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let selectionMatrix : T → T → F := fun t => Pi.single t 1
  have hs : selectionMatrix.Injective := fun t t' h => by
    by_contra hNonzero
    simpa [selectionMatrix, hNonzero] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun selectionMatrix fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.Has2 j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine congr_fun2 (hasSizeBound.of_has_mono hV (g := fun u => Sum.elim (selectionMatrix t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
