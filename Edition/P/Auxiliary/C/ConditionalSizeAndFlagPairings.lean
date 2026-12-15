/- Reading edition
Defines conditional size systems with monotonicity, conjunction and elimination rules, and
studies opposite flag pairings, showing they are fixed-point-free involutions and bounding
the size of matching conditions.
-/

module
public import P.Auxiliary.C.CircuitIndicatorsForBinaryEncodings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LocalFactors
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def SubmoduleModel (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → LaurentPoly, hasPlainSizeBound s Φ ∧ ∀ x, P x → Φ x = indicator2 (q x)

lemma SubmoduleModel.of_dist_le2 (h : hasPlainSizeBound s fun x => indicator2 (p x)) (e : ∀ x, P x → (p x ↔ q x)) : SubmoduleModel P s q := by
  exact ⟨_, h, fun x hx => bool_indicator_congr (e x hx)⟩

lemma SubmoduleModel.mono (h : SubmoduleModel P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : SubmoduleModel P' s' q' := by
  obtain ⟨Φ, hΦ, hq⟩ := h
  exact ⟨Φ, of_size_le hΦ hs, fun x hx => (hq x (hP x hx)).trans (bool_indicator_congr (e x hx))⟩

lemma SubmoduleModel.conj2 (h : SubmoduleModel P s p) (h' : SubmoduleModel (fun x => P x ∧ p x) s' q) : SubmoduleModel P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  obtain ⟨Ψ, hΨ, hq⟩ := h'
  refine ⟨fun x => Φ x * Ψ x, hΦ.mul hΨ, fun x hx => ?_⟩
  show Φ x * Ψ x = indicator2 (p x ∧ q x)
  rw [hp x hx, bool_indicator_and]
  by_cases h : p x
  · rw [hq x ⟨hx, h⟩]
  · simp [indicator2, h]

lemma SubmoduleModel.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : SubmoduleModel (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : SubmoduleModel P (card B + s) q := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  refine ⟨_, sum_aux_vars hΦ, fun x hx => ?_⟩
  rw [Finset.sum_congr rfl fun b _ => hp (Sum.elim x b) hx]
  exact Carry2.sum_indicator_eq_mul (f x) fun b => e x b hx

lemma coordinate_eq_indicator_size (h : hasPlainSizeBound s fun x => indicator2 (P x)) {o : (ι → F) → F} (ho : DependsOnOneCoord o) :
    hasPlainSizeBound (10 * s + 2) fun x => indicator2 (o x = indicator2 (P x)) := by
  have hb : DependsOnOneCoord fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  obtain ⟨i, ψ, hψ⟩ := ho
  have hLeftDependsOnOneCoord : DependsOnOneCoord fun z : ι ⊕ Unit → F => o fun i => z (.inl i) := ⟨.inl i, ψ, fun z => hψ _⟩
  have H := sum_aux_vars (B := Unit) ((hasSizeBound.val hLeftDependsOnOneCoord hb hb fun a c _ =>
    if a = 1 then (indicator2 (c = 1) : LaurentPoly) else if c = 1 then -1 else 1).mul
      (conditional_rule _ _ _ _ hb (reindex_vars h Sum.inl)))
  refine congr_fun2 (of_size_le H (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (Finset.univ : Finset F) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  have hZeroNeOne : (0 : F) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_one (o x) with h0 | h0 <;> by_cases hP : P x <;> simp [h0, hP, indicator2, hZeroNeOne, hZeroNeOne.symm]

lemma graph_size_mono {g : (ι → F) → κ → F} (h : hasGraphSizeBound s g) (hs : s ≤ s') : hasGraphSizeBound s' g := by
  exact of_size_le h hs

lemma SubmoduleModel.total_layout_size_le [Fintype κ] {g : (ι → F) → κ → F} (hP : hasPlainSizeBound s fun x => indicator2 (P x))
    (h : SubmoduleModel (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    hasGraphSizeBound (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Ψ, hΨ, hq⟩ := h
  have hc : DependsOnOneCoord fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  have h1 := coordinate_eq_indicator_size (reindex_vars hP fun i => (Sum.inl (Sum.inl i) : (ι ⊕ κ) ⊕ Unit)) hc
  have h0 : hasPlainSizeBound (card κ) fun z : (ι ⊕ κ) ⊕ Unit → F => indicator2 ((fun k => z (.inl (.inr k))) = fun _ => 0) :=
    circuit_indicator_eq (fun k => ⟨.inl (.inr k), id, fun _ => rfl⟩) fun _ => ⟨.inr (), fun _ => 0, fun _ => rfl⟩
  have H := sum_aux_vars (B := Unit) (h1.mul (circuit_ite hc (reindex_vars hΨ Sum.inl) h0))
  unfold hasGraphSizeBound
  refine congr_fun2 (of_size_le H (by simp; omega)) fun z => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  rw [show (Finset.univ : Finset F) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hZeroNeOne : (0 : F) ≠ 1 := by decide
  by_cases hp : P fun i => z (Sum.inl i)
  · have := hq z hp
    simp_all [indicator2]
  · simp [hp, indicator2, hZeroNeOne]
    rfl

variable {X CodeBit Kv : Type}

def SquareMatrix (T : X → CodeBit → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace SquareMatrix
variable {T : X → CodeBit → F} {r : X → F} {φ : X → X} (h : SquareMatrix T r φ)
include h
lemma pairing_involutive (x : X) : φ (φ x) = x := by
  exact ((h (φ x) x).1 ⟨((h x _).2 rfl).1.symm, fun e => ((h x _).2 rfl).2 e.symm⟩).symm
lemma apply_ne_self (x : X) : φ x ≠ x := by
  intro e
  exact ((h x _).2 rfl).2 (by rw [e])
lemma eq_of_pairing_components_eq {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have hx := (h x _).2 rfl
  rw [← h.pairing_involutive x]
  exact ((h (φ x) y).1 ⟨hx.1.symm.trans a, fun e => hx.2 (b.trans e.symm)⟩).symm
end SquareMatrix

lemma paired_values_conditional_size [Fintype X] [Fintype CodeBit] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → CodeBit → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, DependsOnOneCoord (T · z k)) (hr : ∀ z, DependsOnOneCoord (r · z))
    (hWitness : ∀ z k, DependsOnOneCoord (v · z k)) (ho : ∀ z k, DependsOnOneCoord (o · z k)) (φ : (ι → F) → X → X) :
    SubmoduleModel (fun x => SquareMatrix (T x) (r x) (φ x)) (2000 * card X * (card CodeBit + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  have hct : card (X × Bool) ≤ 2 ^ (w + 1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, pow_succ]; omega
  let tag : (ι → F) → X × Bool → Option CodeBit → F := fun x j k =>
    k.elim (r x j.1 + bif j.2 then 1 else 0) (T x j.1)
  let val : (ι → F) → X × Bool → Kv → F := fun x j => bif j.2 then o x j.1 else v x j.1
  have hTagDependsOnOneCoord : ∀ j k, DependsOnOneCoord (tag · j k) := by
    rintro ⟨z, c⟩ (_ | k)
    · obtain ⟨i, ψ, hψ⟩ := hr z
      exact ⟨i, fun a => ψ a + bif c then 1 else 0, fun x => by simp [tag, hψ]⟩
    · exact hT z k
  have hValDependsOnOneCoord : ∀ j k, DependsOnOneCoord (val · j k) := by
    rintro ⟨z, (_ | _)⟩ k
    · exact hWitness z k
    · exact ho z k
  have H := consistency_rule ι (X × Bool) (Option CodeBit) Kv (w + 1) tag val hct hTagDependsOnOneCoord hValDependsOnOneCoord
  refine ⟨_, of_size_le H (le_of_eq (by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; ring)), fun x hM => bool_indicator_congr ?_⟩
  have key : ∀ z c z' c', tag x (z, c) = tag x (z', c') ↔
      T x z = T x z' ∧ r x z + (bif c then 1 else 0) = r x z' + (bif c' then 1 else 0) := by
    intro z c z' c'
    constructor
    · intro e
      exact ⟨funext fun k => congrFun e (some k), congrFun e none⟩
    · rintro ⟨e1, e2⟩
      funext k
      cases k
      exacts [e2, congrFun e1 _]
  have a1 : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  constructor
  · intro H z
    have hz := (hM z _).2 rfl
    simpa [val] using H (z, true) (φ x z, false) ((key ..).2 ⟨hz.1, by simpa using (a1 _ _).2 hz.2⟩)
  · rintro H ⟨z, c⟩ ⟨z', c'⟩ e
    obtain ⟨e1, e2⟩ := (key ..).1 e
    cases c <;> cases c' <;> simp only [Bool.cond_false, Bool.cond_true, add_zero] at e2
    · rw [hM.eq_of_pairing_components_eq e1 e2]
    · have : z = φ x z' := (hM z' z).1 ⟨e1.symm, (a1 _ _).1 e2.symm⟩
      simp [val, H z', ← this]
    · have : z' = φ x z := (hM z z').1 ⟨e1, (a1 _ _).1 e2⟩
      simp [val, H z, ← this]
    · rw [hM.eq_of_pairing_components_eq e1 (add_right_cancel e2)]

end
end AuxiliaryTheory.SignedSumProduct.LocalFactors
