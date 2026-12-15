/- Reading edition
Builds a concrete control template from a signed digit expansion using monomial factors
and function extension, bounding coefficients and showing its combined tensor equals the
expansion term.
-/

module
public import P.Auxiliary.C.ControlTemplateTensorAssembly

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

variable {H G StepIndex IsPlaneNorm L Y X : Type} [Fintype H] [Fintype G] [Fintype StepIndex] [Fintype IsPlaneNorm] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def HasSignTensorRepresentation (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (incidentEdge2 fl v p.1, p.2)) : ℤ)

lemma edge_dimension_bound_of_factorization {Λ : Type} {M : ℕ} {alpha_add_three_le_two_pow_I_two : DecidableEq H} {one_le_second_constant : Fintype (H × G)}
    {scaled_second_constant_le_aux : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @IsSignNetwork H (H × G) _ alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (encode4 : (L → F) → Λ) : HasSignTensorRepresentation Y fl (fun y v => encode4 fun l => y (v, l)) t := by
  obtain rfl : one_le_second_constant = instFintypeProd H G := Subsingleton.elim _ _
  obtain ⟨A, h1, h2⟩ := h
  have functionEquivFin : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v l w => A v (encode4 l) fun p => functionEquivFin fun q => w ((decide (p.1 ≠ v), p.2), q), fun y => ?_⟩
  rw [h2]
  symm
  convert Fintype.sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => functionEquivFin)) _ _ fun u => ?_
  refine Finset.prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ fun ⟨a, g⟩ ⟨b, hb⟩ => ?_)
  show functionEquivFin _ = functionEquivFin _
  congr 2; funext q
  by_cases ha : a = v
  · simp [incidentEdge2, ha]
  · cases b
    · exact absurd hb ha
    · simp only [Bool.cond_true] at hb
      subst hb
      simp [incidentEdge2, ha]

lemma mono_sign_mul (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : LaurentPoly) * mono j (1, a) := by
  rw [mono, mono, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]; simp
lemma mono_sign_zero (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : LaurentPoly) := by
  rw [mono, AddMonoidAlgebra.intCast_def, Finsupp.single_zero]; rfl
def signOf (p : Prop) : SignType := if p then 1 else 0
lemma mono_sign_of_prop (j : ℕ) (p : Prop) : mono j (signOf p, 0) = indicator2 p := by
  rw [mono_sign_zero, signOf, indicator2]; split_ifs <;> simp
lemma extend_mem {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]; split_ifs; exacts [hg _, he _]

variable (B : SignedDigitExpansion X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def decoderEntry (u : (TriBits ⊕ IsPlaneNorm) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (encodeState nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (signOf (I (toX fun p => u (.inr p))), 0) fun d => B.decodeEntry lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def vertexEntry (v : H) (u : (TriBits ⊕ IsPlaneNorm) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (encodeState nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (signOf (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma decoder_entry_abs_le {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(decoderEntry lo hi B I toX nm u).2| ≤ D := by
  unfold decoderEntry; split_ifs
  · refine extend_mem (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2; fin_cases c <;> simp [SignedDigitExpansion.decodeEntry] <;> rw [abs_le] <;> constructor <;> omega
  · simp
lemma vertex_entry_abs_le {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(vertexEntry B nm v₀ A v u).2| ≤ D := by
  refine extend_mem (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
  rintro (j | _)
  · dsimp only [Sum.elim_inl]; split_ifs
    · simpa using h j
    · simp
  · simp

def block2 (j : ℕ) : ControlTemplate H G IsPlaneNorm L Y where
  checkPoly u := mono j (decoderEntry lo hi B I toX nm u)
  stepPoly v u := mono j (vertexEntry B nm v₀ A v u)
  good c y h := by simp [decoderEntry, h, mono_sign_zero]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (incidentEdge2 fl v p.1, p.2)) : ℤ))

include hA in
lemma sum_matrix_block_encode (j : ℕ) (st : ExpansionTermIndex J z) (y : H × L → F) :
    ∑ u, (block2 lo hi B I toX nm v₀ A j).matrixBlock fl (encodeState nm st) y u = B.term lo hi j I (toX y) st := by
  have hinj := encode_state_injective nm
  rcases st with i | o
  · have hf : ¬ encodeState nm (.inl i) fail = 1 := by rw [encode_state_flag_eq_one_iff]; simp [MatchesTermFlag]
    simp only [ControlTemplate.matrixBlock, block2, decoderEntry, vertexEntry, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply]
    rw [mono_sign_zero]
    simp_rw [mono_sign_mul _ (A i _ _ _)]
    simp_rw [Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single v₀ (fun v _ hVNeBase => by simp [hVNeBase, mono_sign_zero]) (by simp)]
    simp [SignedDigitExpansion.term, ← Finset.sum_mul, hA]
  · have hf : encodeState nm (.inr o) fail = 1 := by rw [encode_state_flag_eq_one_iff]; simp [MatchesTermFlag]
    simp only [ControlTemplate.matrixBlock, block2, decoderEntry, vertexEntry, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply, mono_sign_of_prop]
    rw [← Finset.mul_sum]
    have h1 : ∑ u : (H × G) × Y → F, ∏ v, (indicator2 (∀ p : (Bool × G) × Y, u (incidentEdge2 fl v p.1, p.2) = 0) : LaurentPoly) = 1 := by
      simp_rw [prod_boolIndicator]
      rw [sum_indicator_unique (p := True) (fun _ _ => trivial) fun _ => ⟨0, fun _ _ => rfl, fun u hu => ?_⟩, boolIndicator_true]
      funext ⟨⟨a, g⟩, w⟩
      exact hu a ((false, g), w)
    rw [h1, mul_one]
    rcases o with _ | d
    · exact mono_sign_of_prop _ _
    · rfl

lemma sum_matrix_block_of_not_encoded (j : ℕ) {c : TriBits ⊕ IsPlaneNorm → F} (hc : ¬ ∃ st, encodeState nm st = c) (y : H × L → F) :
    ∑ u, (block2 lo hi B I toX nm v₀ A j).matrixBlock fl c y u = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [ControlTemplate.matrixBlock, Finset.prod_eq_zero (Finset.mem_univ v₀), mul_zero]
  simp only [block2, vertexEntry, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc, mono_sign_zero]; simp

include hA in
lemma combined_tensor_eq_expansion (j : ℕ) (s : TriState) (x : StepIndex → H × L → F) :
    (block2 lo hi B I toX nm v₀ A j).combinedTensor fl κ s x = B.evaluate lo hi j κ I (fun b => toX (x b)) s := by
  rw [ControlTemplate.combinedTensor, sum_admissible_flags_eq nm s _ fun b c hc => sum_matrix_block_of_not_encoded (hc := hc) ..]
  exact Finset.sum_congr rfl fun st _ => congrArg _ (Finset.prod_congr rfl fun b _ => sum_matrix_block_encode (hA := hA) ..)

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
