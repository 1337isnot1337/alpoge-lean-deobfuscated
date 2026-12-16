/- Reading edition
Builds a tagged gadget from reduced four-vertex data by gating vertex and auxiliary
factors with selector and slot masks, then summing branches to recover the hat polynomial
or G, with size bound 1000(x+2)²(s+1).
-/

module
public import P.Auxiliary.S.SelectorMasksAndCutWeights
public import P.Auxiliary.R.ReducedFourVertexDataExtension

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x w s : ℕ} {p : GadgetParams} {ι : Type}

def interleaveTaggedInputs (y : Bool → BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) : Fin 4 → BlockCoordinate x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def taggedVertexFactor (S : ReducedFourVertexData D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : BlockCoordinate x w → F)
    (f₁ : BlockCoordinate c w → F) (t₁ : BlockCoordinate (x + 1 - c) w → F) (t : Bool × BlockCoordinate x w → F) : LaurentPoly :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def taggedAuxFactor (S : ReducedFourVertexData D i p x w s) (h b : Bool) (z y : BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) : LaurentPoly :=
  cond b (indicator2 (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : ReducedFourVertexData D i p x w s)

lemma tagged_vertex_factor_bound [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → BlockCoordinate x w → F} {f₁ : (ι → F) → BlockCoordinate c w → F} {t₁ : (ι → F) → BlockCoordinate (x + 1 - c) w → F}
    {t : (ι → F) → Bool × BlockCoordinate x w → F} (hθ : ∀ k, DependsOnOneCoord (θ · k)) (hy : ∀ k, DependsOnOneCoord (y · k)) (hf : ∀ k, DependsOnOneCoord (f₁ · k))
    (ht₁ : ∀ k, DependsOnOneCoord (t₁ · k)) (ht : ∀ k, DependsOnOneCoord (t · k)) :
    BoundedRepresentation D i ((x + 4) * s) fun u => taggedVertexFactor S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  · have hΨ : BoundedRepresentation D i (s + s + s) fun v : (ι ⊕ BlockCoordinate c w) ⊕ BlockCoordinate (x + 1 - c) w → F =>
        S.P c 0 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (y fun j => v (.inl (.inl j)))
          (fun q => v (.inl (.inr q))) (fun q => v (.inr q)) *
        S.P c 1 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (false, q))
          (fun q => v (.inl (.inr q))) (t₁ fun j => v (.inl (.inl j))) *
        S.P c 3 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (true, q))
          (f₁ fun j => v (.inl (.inl j))) (fun q => v (.inr q)) :=
      ((S.composeStep c 0 (fun k => (hθ ((), k)).reindex2 _) (fun k => (hy k).reindex2 _) (fun q => DependsOnOneCoord.coord3 _) fun q => DependsOnOneCoord.coord3 _).mul
        (S.composeStep c 1 (fun k => (hθ ((), k)).reindex2 _) (fun k => (ht (false, k)).reindex2 _) (fun q => DependsOnOneCoord.coord3 _)
          fun k => (ht₁ k).reindex2 _)).mul
        (S.composeStep c 3 (fun k => (hθ ((), k)).reindex2 _) (fun k => (ht (true, k)).reindex2 _) (fun k => (hf k).reindex2 _)
          fun q => DependsOnOneCoord.coord3 _)
    refine hΨ.sum2.sum2.mono ?_ fun u => rfl
    simp only [BlockCoordinate, Fintype.card_prod, Fintype.card_fin]
    have : c * w + (x + 1 - c) * w = (x + 1) * w := by rw [← add_mul]; congr 1; omega
    nlinarith [Nat.mul_le_mul_left (x + 1) hs]
  · exact (S.composeStep c 2 (fun k => hθ ((), k)) hy hf ht₁).mono (by nlinarith) fun u => rfl

lemma tagged_aux_factor_bound (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → BlockCoordinate x w → F} {t : (ι → F) → Bool × BlockCoordinate x w → F}
    (hz : ∀ k, DependsOnOneCoord (z · k)) (hy : ∀ k, DependsOnOneCoord (y · k)) (ht : ∀ k, DependsOnOneCoord (t · k)) :
    BoundedRepresentation D i ((x + 4) * s) fun u => taggedAuxFactor S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.aux_branch_bounded h (X := fun u => ![y u, fun q => t u (false, q), z u, fun q => t u (true, q)]) fun v k => ?_).mono
      (by nlinarith) fun u => rfl
    fin_cases v
    exacts [hy k, ht (false, k), hz k, ht (true, k)]
  · exact (BoundedRepresentation.of_indicator (circuit_indicator_eq hz hy)).mono (by simp only [BlockCoordinate, Fintype.card_prod, Fintype.card_fin]; nlinarith) fun u => rfl

lemma sum_tagged_vertex_factors_eq_hat (c : Fin (x + 1)) (y : Bool → BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, taggedVertexFactor S c b θ (y b) f₁ t₁ t = hat S.P c (interleaveTaggedInputs y t) := by
  simp only [hat, Fintype.prod_bool, taggedVertexFactor, Bool.cond_true, Bool.cond_false, Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (Equiv.refl F)) _ _ fun θ => ?_
  conv_lhs => enter [2, f₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  show _ = S.P c 0 (fun k => θ ((), k)) (y false) f₀ t₀ * S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 2 (fun k => θ ((), k)) (y true) f₁ t₁ * S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀
  ring

lemma sum_tagged_aux_factors_eq_G (h : Bool) (y : Bool → BlockCoordinate x w → F) (t : Bool × BlockCoordinate x w → F) :
    ∑ z, ∏ b, taggedAuxFactor S h b z (y b) t = S.G h (interleaveTaggedInputs y t) := by
  simp only [Fintype.prod_bool, taggedAuxFactor, Bool.cond_true, Bool.cond_false, sum_indicator_eq_mul_right]
  rfl

def weightLevelSet (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def slotMask (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := indicator2 (weightLevelSet c q.1 = q.2)
def SupportedOnSlots (m : Bool × Fin (x + 2) → F) (σ : TaggedSlotIndex x w → F) : Prop := ∀ q : TaggedSlotIndex x w, m (q.1, q.2.1) = 0 → σ q = 0
def frontSlot (c : Fin (x + 1)) (q : BlockCoordinate c w) : TaggedSlotIndex x w := (true, ⟨weightLevelSet c true, q⟩)
def tailSlot (c : Fin (x + 1)) (q : BlockCoordinate (x + 1 - c) w) : TaggedSlotIndex x w := (false, ⟨weightLevelSet c false, q⟩)

lemma sum_consistent_slots_eq_sum_blocks (c : Fin (x + 1)) (H : (BlockCoordinate c w → F) → (BlockCoordinate (x + 1 - c) w → F) → LaurentPoly) :
    ∑ σ : TaggedSlotIndex x w → F, indicator2 (SupportedOnSlots (slotMask c) σ) * H (fun q => σ (frontSlot c q)) (fun q => σ (tailSlot c q)) =
      ∑ f, ∑ t, H f t := by
  have hp : (Sum.elim (frontSlot (w := w) c) (tailSlot c)).Injective := by
    rintro (k | k) (k' | k') e <;> simp_all [frontSlot, tailSlot] <;> exact eq_of_heq (Sigma.mk.inj e).2
  have key : ∀ σ : TaggedSlotIndex x w → F,
      SupportedOnSlots (slotMask c) σ ↔ ∀ q, (¬ ∃ a, Sum.elim (frontSlot c) (tailSlot c) a = q) → σ q = 0 := by
    refine fun σ => forall_congr' fun q => imp_congr ?_ Iff.rfl
    rw [slotMask, bool_indicator_eq_zero_iff, not_iff_not]
    obtain ⟨h, c', k⟩ := q
    dsimp only
    constructor
    · rintro rfl
      cases h
      · exact ⟨.inr k, rfl⟩
      · exact ⟨.inl k, rfl⟩
    · rintro ⟨a | a, e⟩ <;> cases e <;> rfl
  calc _ = ∑ σ : TaggedSlotIndex x w → F, indicator2 (∀ q, (¬ ∃ a, Sum.elim (frontSlot c) (tailSlot c) a = q) → σ q = 0) *
        (fun g : BlockCoordinate c w ⊕ BlockCoordinate (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q))
          fun a => σ (Sum.elim (frontSlot c) (tailSlot c) a) :=
        Finset.sum_congr rfl fun σ _ => by rw [bool_indicator_congr (key σ)]; rfl
    _ = ∑ g : BlockCoordinate c w ⊕ BlockCoordinate (x + 1 - c) w → F, H (fun q => g (.inl q)) fun q => g (.inr q) :=
        sum_indicator_injective_extend (0 : F) _ hp fun g : BlockCoordinate c w ⊕ BlockCoordinate (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q)
    _ = _ := by rw [sum_sum_type_fun]; rfl
lemma sum_zero_slot_mask (r : LaurentPoly) : ∑ σ : TaggedSlotIndex x w → F, indicator2 (SupportedOnSlots 0 σ) * r = r := by
  calc ∑ σ : TaggedSlotIndex x w → F, indicator2 (SupportedOnSlots 0 σ) * r = ∑ σ : TaggedSlotIndex x w → F, indicator2 (σ = 0) * r :=
        Finset.sum_congr rfl fun σ _ => by
          rw [bool_indicator_congr (show SupportedOnSlots 0 σ ↔ σ = 0 from ⟨fun h => funext fun q => h q rfl, fun h q _ => by simp [h]⟩)]
    _ = r := sum_indicator_eq_mul_right 0 fun _ => r
lemma card_tagged_slot_index_le2 : card (TaggedSlotIndex x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  gcongr
  calc ∑ c : Fin (x + 2), card (BlockCoordinate c w) ≤ ∑ _c : Fin (x + 2), (x + 2) * w :=
        Finset.sum_le_sum fun c _ => by simp only [BlockCoordinate, Fintype.card_prod, Fintype.card_fin]; gcongr; exact c.2.le
    _ = _ := by simp

def taggedSelector : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (selectorMask none fun _ : Unit => Fin.last x) (slotMask c))
    fun h => Sum.elim (selectorMask (some h) Fin.castSucc) 0
lemma sum_elim_eq_components {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' := ⟨funext fun q => congrFun h (.inl q), funext fun q => congrFun h (.inr q)⟩
lemma tagged_selector_injective : (taggedSelector (x := x)).Injective := by
  rintro (c | h) (c' | h') e <;> simp only [taggedSelector, Sum.elim_inl, Sum.elim_inr] at e <;> obtain ⟨e1, e2⟩ := sum_elim_eq_components e
  · have h1 := congrFun e2 (true, weightLevelSet c true)
    simp only [slotMask, boolIndicator_true] at h1
    have h2 := bool_indicator_eq_one_iff.1 h1.symm
    simp only [weightLevelSet, Bool.cond_true, Fin.mk.injEq] at h2
    exact congrArg Sum.inl (Fin.ext h2.symm)
  · exact absurd (selector_state_eq_of_mask_eq e1) (by simp)
  · exact absurd (selector_state_eq_of_mask_eq e1) (by simp)
  · exact congrArg Sum.inr (Option.some_injective _ (selector_state_eq_of_mask_eq e1))

def taggedFactor (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : BlockCoordinate x w → F) (σ : TaggedSlotIndex x w → F) (t : Bool × BlockCoordinate x w → F) : LaurentPoly :=
  indicator2 (SupportedOnSelector (fun j => u (.inl j)) θ) * indicator2 (SupportedOnSlots (fun j => u (.inr j)) σ) * sumMatchingMasks taggedSelector u
    (Sum.elim (fun c => taggedVertexFactor S c b (restrictSelectorSlots (fun _ => Fin.last x) θ) y (fun q => σ (frontSlot c q)) (fun q => σ (tailSlot c q)) t)
      fun h => taggedAuxFactor S h b (restrictSelectorSlots Fin.castSucc θ) y t)

lemma tagged_factor_ne_zero_conditions {b u θ y σ t} (h : taggedFactor S b u θ y σ t ≠ 0) :
    SupportedOnSelector (fun j => u (.inl j)) θ ∧ SupportedOnSlots (fun j => u (.inr j)) σ ∧ ∃ m, u = taggedSelector m := by
  unfold taggedFactor at h
  exact ⟨of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h)), of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    mem_range_of_representative_ne_zero (right_ne_zero_of_mul h)⟩

variable (y : Bool → BlockCoordinate x w → F) (σ : Bool → TaggedSlotIndex x w → F) (t : Bool × BlockCoordinate x w → F)
lemma sum_tagged_factor_vertex_branch (c) : ∑ θ, ∏ b, taggedFactor S b (taggedSelector (.inl c)) θ (y b) (σ b) t =
    (∏ b, indicator2 (SupportedOnSlots (slotMask c) (σ b))) *
      ∑ θ, ∏ b, taggedVertexFactor S c b θ (y b) (fun q => σ b (frontSlot c q)) (fun q => σ b (tailSlot c q)) t := by
  have he : (fun _ : Unit => Fin.last x).Injective := fun _ _ _ => rfl
  rw [← sum_supported_selector_assignments (w := w) none he fun z => ∏ b, taggedVertexFactor S c b z (y b) (fun q => σ b (frontSlot c q)) (fun q => σ b (tailSlot c q)) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, taggedFactor S b (taggedSelector (.inl c)) θ (y b) (σ b) t = indicator2 (SupportedOnSelector (selectorMask none fun _ : Unit => Fin.last x) θ) *
      indicator2 (SupportedOnSlots (slotMask c) (σ b)) *
        taggedVertexFactor S c b (restrictSelectorSlots (fun _ => Fin.last x) θ) (y b) (fun q => σ b (frontSlot c q)) (fun q => σ b (tailSlot c q)) t := by
    intro b; rw [taggedFactor, representative_or_zero_at_mask tagged_selector_injective]; rfl
  have hIndexJ : (indicator2 (SupportedOnSelector (selectorMask none fun _ : Unit => Fin.last x) θ) : LaurentPoly) =
      indicator2 (SupportedOnSelector (selectorMask none fun _ : Unit => Fin.last x) θ) * indicator2 (SupportedOnSelector (selectorMask none fun _ : Unit => Fin.last x) θ) := by
    rw [indicator_mul, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [hIndexJ]
  ring
lemma sum_tagged_factor_aux_branch (h) : ∑ θ, ∏ b, taggedFactor S b (taggedSelector (.inr h)) θ (y b) (σ b) t =
    (∏ b, indicator2 (SupportedOnSlots 0 (σ b))) * S.G h (interleaveTaggedInputs y t) := by
  rw [← sum_tagged_aux_factors_eq_G, ← sum_supported_selector_assignments (w := w) (some h) (Fin.castSucc_injective x) fun z => ∏ b, taggedAuxFactor S h b z (y b) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, taggedFactor S b (taggedSelector (.inr h)) θ (y b) (σ b) t = indicator2 (SupportedOnSelector (selectorMask (some h) Fin.castSucc) θ) *
      indicator2 (SupportedOnSlots 0 (σ b)) * taggedAuxFactor S h b (restrictSelectorSlots Fin.castSucc θ) (y b) t := by
    intro b; rw [taggedFactor, representative_or_zero_at_mask tagged_selector_injective]; rfl
  have hIndexJ : (indicator2 (SupportedOnSelector (selectorMask (some h) Fin.castSucc) θ) : LaurentPoly) =
      indicator2 (SupportedOnSelector (selectorMask (some h) Fin.castSucc) θ) * indicator2 (SupportedOnSelector (selectorMask (some h) Fin.castSucc) θ) := by
    rw [indicator_mul, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [hIndexJ]
  ring

lemma sum_tagged_factors_eq_branch (m) : ∑ θ, ∑ σ, ∏ b, taggedFactor S b (taggedSelector m) θ (y b) σ t =
    m.elim (hat S.P · (interleaveTaggedInputs y t)) (S.G · (interleaveTaggedInputs y t)) := by
  rw [Finset.sum_comm]
  rcases m with c | h
  · have e : ∀ σ₀ : TaggedSlotIndex x w → F, ∑ θ, ∏ b, taggedFactor S b (taggedSelector (.inl c)) θ (y b) σ₀ t = indicator2 (SupportedOnSlots (slotMask c) σ₀) *
        ∑ θ, ∏ b, taggedVertexFactor S c b θ (y b) (fun q => σ₀ (frontSlot c q)) (fun q => σ₀ (tailSlot c q)) t := fun σ₀ => by
      rw [sum_tagged_factor_vertex_branch S y (fun _ => σ₀) t c, Fintype.prod_bool, indicator_mul, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, sum_consistent_slots_eq_sum_blocks c fun f t₁ => ∑ θ, ∏ b, taggedVertexFactor S c b θ (y b) f t₁ t,
      Sum.elim_inl, ← sum_tagged_vertex_factors_eq_hat]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  · have e : ∀ σ₀ : TaggedSlotIndex x w → F, ∑ θ, ∏ b, taggedFactor S b (taggedSelector (.inr h)) θ (y b) σ₀ t =
        indicator2 (SupportedOnSlots 0 σ₀) * S.G h (interleaveTaggedInputs y t) := fun σ₀ => by
      rw [sum_tagged_factor_aux_branch S y (fun _ => σ₀) t h, Fintype.prod_bool, indicator_mul, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, sum_zero_slot_mask, Sum.elim_inr]

abbrev taggedCutSide (x w : ℕ) (h : Bool) : Bool × (BlockCoordinate x w ⊕ TaggedSlotIndex x w) ⊕ Bool × BlockCoordinate x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma cut_weight_slot_support_zero (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutOutInWeight2 (taggedCutSide x w h) 0 fun Y => ∏ b, indicator2 (SupportedOnSlots m fun q => Y (.inl (b, .inr q))) := by
  refine (CutOutInWeight2.abelianProd (b := fun _ => 0) fun b => ?_).mono (by simp)
  refine CutOutInWeight2.congr ((CutOutInWeight2.abelianProd (b := fun _ => 0) fun q : TaggedSlotIndex x w =>
    CutOutInWeight2.cutOutInWeight_zero_of_depends_on_side (T := fun Y => indicator2 (m (q.1, q.2.1) = 0 → Y (.inl (b, .inr q)) = 0))
      (taggedCutSide x w h (.inl (b, .inr q))) fun Y Y' e => by simp only [e _ rfl]).mono (by simp)) fun Y => ?_
  rw [prod_boolIndicator]; rfl

lemma cut_weight_tagged_vertex_sum (h : Bool) (c : Fin (x + 1)) : CutOutInWeight2 (taggedCutSide x w h) ((x + 1 - weightLevelSet c h) * w + w) fun Y =>
    ∑ θ, ∏ b, taggedVertexFactor S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (frontSlot c q))))
      (fun q => Y (.inl (b, .inr (tailSlot c q)))) fun q => Y (.inr q) := by
  refine (cut_weight_sum_assignments (b := (↑x + 1 - ↑↑(weightLevelSet c h)) * ↑w) fun θ => ?_).mono (by simp)
  have B := cut_weight_three_inputs_one_side (sd := taggedCutSide x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (frontSlot c q)))
    (fun q => .inl (true, .inr (tailSlot c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun a b d => S.P c 2 (fun k => θ ((), k)) a b d
  cases h
  · have A := fun f₀ : BlockCoordinate c w → F =>
      (cut_weight_two_inputs_one_side (sd := taggedCutSide x w false) (fun q => .inr (false, q)) (fun q => .inl (false, .inr (tailSlot c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 1 (fun k => θ ((), k)) a f₀ d).mul
      (cut_weight_three_inputs_one_side (sd := taggedCutSide x w false) (fun q => .inl (false, .inl q)) (fun q => .inr (true, q))
        (fun q => .inl (false, .inr (frontSlot c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ t₀ : BlockCoordinate (x + 1 - c) w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 3 (fun k => θ ((), k)) b d t₀)
    refine CutOutInWeight2.congr (((cut_weight_sum_assignments A).mul B).mono ?_) fun Y => ?_
    · simp only [weightLevelSet, Bool.cond_false, BlockCoordinate, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, taggedVertexFactor, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring
  · have A := fun t₀ : BlockCoordinate (x + 1 - c) w → F =>
      (cut_weight_two_inputs_one_side (sd := taggedCutSide x w true) (fun q => .inr (true, q)) (fun q => .inl (false, .inr (frontSlot c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 3 (fun k => θ ((), k)) a d t₀).mul
      (cut_weight_three_inputs_one_side (sd := taggedCutSide x w true) (fun q => .inl (false, .inl q)) (fun q => .inr (false, q))
        (fun q => .inl (false, .inr (tailSlot c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ f₀ : BlockCoordinate c w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 1 (fun k => θ ((), k)) b f₀ d)
    refine CutOutInWeight2.congr (((cut_weight_sum_assignments A).mul B).mono ?_) fun Y => ?_
    · simp only [weightLevelSet, Bool.cond_true, BlockCoordinate, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, taggedVertexFactor, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring

lemma cut_weight_interleaved_inputs (h : Bool) (G : (Fin 4 → BlockCoordinate x w → F) → LaurentPoly) : CutOutInWeight2 (taggedCutSide x w h) (x * w) fun Y =>
    G (interleaveTaggedInputs (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  refine (CutOutInWeight2.congr (cut_weight_substitute_one_side (T := fun u Y => G (interleaveTaggedInputs (fun b q => Y (.inl (b, .inl q)))
      fun q => if q.1 = h then u q.2 else Y (.inr q))) (fun q : BlockCoordinate x w => .inr (h, q)) true (by simp [taggedCutSide])
      fun u => CutOutInWeight2.cutOutInWeight_zero_of_depends_on_side false fun Y Y' e => ?_) fun Y => ?_).mono (by simp [BlockCoordinate])
  · have e1 : (fun b q => Y (.inl (b, .inl q))) = fun b q => Y' (.inl (b, .inl q)) :=
      funext₂ fun b q => e _ rfl
    have e2 : (fun q : Bool × BlockCoordinate x w => if q.1 = h then u q.2 else Y (.inr q)) =
        fun q => if q.1 = h then u q.2 else Y' (.inr q) :=
      funext fun q => by
        by_cases hq : q.1 = h
        · simp [hq]
        · simp only [hq, ↓reduceIte]; exact e _ (by simp [taggedCutSide, hq])
    simp only [e1, e2]
  · congr 2
    funext q
    split_ifs with hq
    · subst hq; rfl
    · rfl

lemma tagged_factor_bound [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → BlockCoordinate x w → F} {σ : (ι → F) → TaggedSlotIndex x w → F}
    {t : (ι → F) → Bool × BlockCoordinate x w → F} (hu : ∀ k, DependsOnOneCoord (u · k)) (hθ : ∀ k, DependsOnOneCoord (θ · k)) (hy : ∀ k, DependsOnOneCoord (y · k))
    (hσ : ∀ k, DependsOnOneCoord (σ · k)) (ht : ∀ k, DependsOnOneCoord (t · k)) :
    BoundedRepresentation D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => taggedFactor S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((selector_support_indicator_bound (a := fun z j => u z (.inl j)) (fun k => hu _) hθ).mul
    (BoundedRepresentation.of_indicator (indicator_forall fun q : TaggedSlotIndex x w => atom_relation (hu (.inr (q.1, q.2.1))) (hσ q) (hu (.inr (q.1, q.2.1)))
      fun a b _ => a = 0 → b = 0))).mul (representative_or_zero_bound (s := (x + 4) * s) (combinedMask := taggedSelector) hu fun m => ?_)).mono ?_ fun z => rfl
  · rcases m with c | h
    · exact tagged_vertex_factor_bound S hs c b (fun k => hθ (.inr (Fin.last x), k.2)) hy (fun k => hσ _) (fun k => hσ _) ht
    · exact tagged_aux_factor_bound S hs h b (fun k => hθ (.inr k.1.castSucc, k.2)) hy ht
  · have := card_tagged_slot_index_le2 (x := x) (w := w)
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at this ⊢
    generalize Fintype.card ((c : Fin (x + 2)) × BlockCoordinate c w) = K at this ⊢
    nlinarith [Nat.mul_le_mul_left ((x + 2) * (x + 2)) hs, Nat.mul_le_mul_left (x + 3) hs, Nat.zero_le (x * x * s),
      Nat.zero_le (x * s), Nat.zero_le (x * x)]

lemma slot_mask_weight_le_one (c : Fin (x + 1)) (h : Bool) : wt (fun c' => slotMask c (h, c')) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotMask, bool_indicator_eq_one_iff] at ha hb
  exact ha.symm.trans hb

private lemma tagged_vertex_factor_true {c θ y f₁ t₁ t} :
    taggedVertexFactor S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma tagged_aux_factor_true {h z y t} : taggedAuxFactor S h true z y t = indicator2 (z = y) := (rfl)
private lemma tagged_factor_true_independent {u θ y σ t t'} : taggedFactor S true u θ y σ t = taggedFactor S true u θ y σ t' := by
  simp only [taggedFactor, tagged_vertex_factor_true, tagged_aux_factor_true]

include S in
theorem has_tagged_gadget_of_vertex_data (hs : w ≤ s) : HasTaggedGadget D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have G : ∀ b, BoundedRepresentation D i (1000 * (x + 2) ^ 2 * (s + 1)) fun v : (((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕
      (Bool ⊕ Fin (x + 1)) × Fin w) ⊕ (BlockCoordinate x w ⊕ TaggedSlotIndex x w) ⊕ Bool × BlockCoordinate x w → F =>
      taggedFactor S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
        (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)) :=
    fun b => tagged_factor_bound S hs b (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _)
      fun _ => DependsOnOneCoord.coord3 _
  refine ⟨fun b v => taggedFactor S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
    (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)), fun b => (G b).1, fun b v => (G b).2 v,
    fun u y t t' => tagged_factor_true_independent S, fun b a m θ y σ t hA => ?_, fun y t => ?_, fun h a m => ?_⟩
  · change taggedFactor S b (Sum.elim a m) θ y σ t ≠ 0 at hA
    obtain ⟨hIndexJ, hD, hCases13, hmo⟩ := tagged_factor_ne_zero_conditions S hA
    refine ⟨fun j k hj => hIndexJ (j, k) (.inl hj), fun h c k hm => hD (h, ⟨c, k⟩) hm, ?_⟩
    rcases hCases13 with c | h <;> obtain ⟨rfl, rfl⟩ := sum_elim_eq_components hmo
    · exact ⟨slot_mask_weight_le_one c, by rw [selector_weight_none]; omega, by rw [weight_selector_mask none (fun _ _ _ => rfl), selector_weight_none]; simp⟩
    · exact ⟨fun _ => by simp [wt], by rw [selector_weight_some], by rw [weight_selector_mask (some h) (Fin.castSucc_injective x), selector_weight_some]; simp⟩
  · have hI : (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) ↔ (interleaveTaggedInputs y t 0 = interleaveTaggedInputs y t 2 ∧ interleaveTaggedInputs y t 1 = interleaveTaggedInputs y t 3) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, funext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrFun h2⟩⟩
    rw [propext hI]
    refine (congrArg (IsSplitGadget D i p _) (funext fun st => ?_)).mpr (S.degree_blockSum_ge (interleaveTaggedInputs y t))
    calc _ = ∑ a, ∑ m, indicator2 (IsSelectorCode a st) * ∑ θ, ∑ σ, ∏ b, taggedFactor S b (Sum.elim a m) θ (y b) σ t :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; rfl
      _ = ∑ u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F,
          indicator2 (IsSelectorCode (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, taggedFactor S b u θ (y b) σ t :=
          (sum_sum_type_fun fun u => indicator2 (IsSelectorCode (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, taggedFactor S b u θ (y b) σ t).symm
      _ = ∑ hCases13, indicator2 (IsSelectorCode (fun j => taggedSelector hCases13 (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, taggedFactor S b (taggedSelector hCases13) θ (y b) σ t :=
          sum_eq_sum_over_masks tagged_selector_injective fun u hu => by
            obtain ⟨θ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
            obtain ⟨σ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            obtain ⟨-, -, hCases13, hmo⟩ := tagged_factor_ne_zero_conditions S (Finset.prod_ne_zero_iff.1 h2 true (Finset.mem_univ _))
            exact ⟨hCases13, hmo⟩
      _ = ∑ c, indicator2 (none = st) * hat S.P c (interleaveTaggedInputs y t) + ∑ h, indicator2 (some h = st) * S.G h (interleaveTaggedInputs y t) := by
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [sum_tagged_factors_eq_branch]
            exact congrArg (· * _) (bool_indicator_congr (selector_mask_code_iff (t := none) (e := fun _ : Unit => Fin.last x)))
          · refine Finset.sum_congr rfl fun h _ => ?_
            rw [sum_tagged_factors_eq_branch]
            exact congrArg (· * _) (bool_indicator_congr (selector_mask_code_iff (t := some h) (e := Fin.castSucc)))
      _ = _ := sum_selector_indicators_eq_elim st _ _
  · by_cases hu : ∃ hCases13, Sum.elim a m = taggedSelector hCases13
    · obtain ⟨c | h', hmo⟩ := hu <;> obtain ⟨rfl, rfl⟩ := sum_elim_eq_components hmo
      · refine CutOutInWeight2.congr (((cut_weight_slot_support_zero h (slotMask c)).mul (cut_weight_tagged_vertex_sum S h c)).mono ?_) fun Y =>
          sum_tagged_factor_vertex_branch S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) c
        have e : (∑ c' : Fin (x + 2), if slotMask c (h, c') = 1 then ((c' : ℕ) * w : ℝ) else 0) = (weightLevelSet c h : ℕ) * w := by
          simp only [slotMask, bool_indicator_eq_one_iff]
          rw [Finset.sum_ite_eq]
          simp
        rw [e]
        exact le_of_eq (by ring)
      · refine CutOutInWeight2.congr (((cut_weight_slot_support_zero h 0).mul (cut_weight_interleaved_inputs h (S.G h'))).mono ?_) fun Y =>
          sum_tagged_factor_aux_branch S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) h'
        simp
    · refine CutOutInWeight2.congr CutOutInWeight2.topPath fun Y => Finset.sum_eq_zero fun θ _ => Finset.prod_eq_zero (Finset.mem_univ true) ?_
      by_contra hNonzero
      exact hu (tagged_factor_ne_zero_conditions S hNonzero).2.2

end
end AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
