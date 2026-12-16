/- Reading edition
Introduces local expansion data for box factors and, combining orbit decomposition with
per-orbit expansions, establishes a batched representation for the combined tensor with
flag-count control and fixed orientation flags.
-/

module
public import P.Auxiliary.O.OrbitDecompositionOfBoxedSums
public import P.Auxiliary.F.FourVertexToTaggedGadget
public import P.Auxiliary.B.BatchedBoxRepresentationsPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : GadgetParams}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (MaskPayloadIndex (Bool ⊕ R) w ⊕ Bool × L → F) → LaurentPoly} {c : J → Option (Bool × Fin τ) → F}

structure LocalExpansionData (D i : ℕ) (p : GadgetParams) (γ : ℝ) (A : Bool → (MaskPayloadIndex (Bool ⊕ R) w ⊕ Bool × L → F) → LaurentPoly) : Prop where
  mask : RespectsMask A
  weight_le_one_of_ne_zero : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → hWitness a ≤ 1
  degree_blockSum_ge : ∀ y : Bool × Bool × L → F, IsSplitGadget D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, indicator2 (IsSelectorCode a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, CutOutInWeight2 (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * hWitness a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def left_independent_input_proof {T : Type} (y : (J × BoxRow (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma exists_unique_flag_state {a : Bool ⊕ R → F} (h : hWitness a ≤ 1) : ∃ t, ∀ t', IsSelectorCode a t' ↔ t' = t := by
  rcases zmod2_eq_zero_or_one (a (.inl true)) with h1 | h1 <;> rcases zmod2_eq_zero_or_one (a (.inl false)) with h0 | h0
  · exact ⟨none, fun t' => by rcases t' with _ | _ | _ <;> simp [IsSelectorCode, Bool.forall_bool, h0, h1, indicator2]⟩
  · exact ⟨some false, fun t' => by rcases t' with _ | _ | _ <;> simp [IsSelectorCode, Bool.forall_bool, h0, h1, indicator2]⟩
  · exact ⟨some true, fun t' => by rcases t' with _ | _ | _ <;> simp [IsSelectorCode, Bool.forall_bool, h0, h1, indicator2]⟩
  · have e : (Finset.univ.filter fun c : Bool => a (.inl c) = 1) = Finset.univ := by
      ext c; cases c <;> simp [h0, h1]
    simp [hWitness, wt, e] at h

lemma LocalExpansionData.exp (h : LocalExpansionData D i p γ A) : batchedBoxRep D i p 1 0
    (fun y : Bool × Bool × L → F => indicator2 (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : MaskPayloadIndex (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (batchedBoxRep.one2 h.degree_blockSum_ge).congr (fun _ => rfl) fun y k => ?_
  rw [sum_sum_type_fun]
  conv_rhs => enter [2, t]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hl : hWitness a ≤ 1
  · obtain ⟨t0, hIffEqTZero⟩ := exists_unique_flag_state hl
    have e1 : ∀ t, (indicator2 (IsSelectorCode a t) : LaurentPoly) = indicator2 (t = t0) := fun t => bool_indicator_congr (hIffEqTZero t)
    have hn : (fun c => if a (.inl c) = 1 then 1 else 0 : Bool → ℕ) = fun c => if t0 = some c then 1 else 0 := by
      funext c
      have := (hIffEqTZero t0).2 rfl c
      rw [this]
      by_cases e : t0 = some c <;> simp [indicator2, e]
    conv_rhs => rw [Finset.sum_eq_single t0 (fun t _ ht => by simp [e1, bool_indicator_of_false ht]) (by simp)]
    rw [e1, bool_indicator_of_true rfl, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    exact congrArg (fun f : Bool → ℕ => (indicator2 (f = k) : LaurentPoly) * ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) hn
  · have hz : ∀ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q)) = 0 := fun θ =>
      Finset.prod_eq_zero (Finset.mem_univ true) (by
        by_contra hNonzero
        exact hl (h.weight_le_one_of_ne_zero true a θ _ hNonzero))
    simp only [hz, mul_zero, Finset.sum_const_zero]

lemma precomp2 {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → LaurentPoly} {f' : X → B → LaurentPoly} {n : X → B → Bool → ℕ}
    (h : batchedBoxRep D i p u m f f' n) (r : X' → X) :
    batchedBoxRep D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := by
  exact fun x => h (r x)

lemma orbit_factor_expansion (h : LocalExpansionData D i p γ A) (C : CycleLabelDecomposition π) (r : J × Bool) : batchedBoxRep D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      indicator2 (∀ b k, X (cond b (C.partner2 r) r) (false, k) = X (cond (!b) (C.partner2 r) r) (true, k)))
    (fun X μ => C.point2 A X r μ) fun _ μ b => if C.partner2 r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases hr : C.partner2 r = r
  · have hc : batchedBoxRep D i p 0 0 (fun X : J × Bool → Bool × L → F =>
        indicator2 (∀ b k, X (cond b (C.partner2 r) r) (false, k) = X (cond (!b) (C.partner2 r) r) (true, k)))
        (fun X (_ : Unit) => indicator2 (∀ b k, X (cond b (C.partner2 r) r) (false, k) = X (cond (!b) (C.partner2 r) r) (true, k)))
        fun _ _ _ => 0 :=
      batchedBoxRep.const (fun _ => (IsSign.indicator2 _).varsInRange) fun _ => by simpa using norm_indicator_le_one (D := D) _
    refine (hc.mono zero_le_one le_rfl).congr (fun _ => rfl) fun X k => ?_
    have hw : ∀ μ : MaskPayloadIndex (Bool ⊕ R) w → F,
        C.point2 A X r μ = indicator2 (μ = 0) * indicator2 (∀ i, X r (false, i) = X r (true, i)) := fun μ => by
      simp only [CycleLabelDecomposition.point2, hr, ↓reduceIte, indicator_mul]
    simp only [hw, hr, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [Finset.sum_eq_single 0 (fun μ _ hμ => by rw [bool_indicator_of_false hμ]; ring) (by simp)]
    simp
  · refine (precomp2 h.exp fun (X : J × Bool → Bool × L → F) (q : Bool × Bool × L) =>
      X (cond q.1 (C.partner2 r) r) q.2).congr (fun X => rfl) fun X k => ?_
    simp only [CycleLabelDecomposition.point2, ne_eq, hr, not_false_eq_true, true_and, ↓reduceIte]

lemma orbit_equalities_iff_partner_eq (C : CycleLabelDecomposition π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.DegreeCompatible) b k, X (cond b (C.partner2 r) r) (false, k) = X (cond (!b) (C.partner2 r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.partner2 p) (true, k) := by
  constructor
  · intro H p k
    rcases C.rep_eq_self_or_partner p with hp | hp
    · simpa [hp] using H (C.rep p) false k
    · simpa [hp, C.partner_partner] using H (C.rep p) true k
  · intro H r b k
    cases b
    · exact H r k
    · simpa [C.partner_partner] using H (C.partner2 r) k

lemma flag_count_eq_ascending_card (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (m : J × Bool → MaskPayloadIndex (Bool ⊕ R) w → F) (b) :
    left_independent_input_proof (C.certificateBoxes e₁ e₂ e₃ c m) b = #{p : J × Bool | C.isAscending p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  unfold left_independent_input_proof
  congr 1
  refine Finset.filter_congr fun q _ => ?_
  simp only [CycleLabelDecomposition.certificateBoxes, box_path_activity e₁ e₂ e₃ hk, box_path_orientation e₁ e₂ e₃ hk, Option.elim_some]
  constructor
  · rintro ⟨h1, h2⟩
    have hq : C.isAscending q.2 q.1 := by
      by_contra hq
      simp [bool_indicator_of_false hq] at h2
    refine ⟨hq, ?_⟩
    simpa [bool_indicator_of_true (C.ne_of_isAscending hq)] using h1
  · rintro ⟨hq, h1⟩
    simp [bool_indicator_of_true hq, bool_indicator_of_true (C.ne_of_isAscending hq), h1]

lemma flag_count_eq_orbit_sum (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (μ : C.DegreeCompatible → MaskPayloadIndex (Bool ⊕ R) w → F) (b) :
    left_independent_input_proof (C.certificateBoxes e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.DegreeCompatible, if C.partner2 r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  have hrep : ∀ q : J × Bool, C.isAscending q.2 q.1 → (C.rep q).1 = C.partner2 q := fun q hq => by
    simp [CycleLabelDecomposition.rep, hq]
  have hNonzero : ∀ q : J × Bool, C.isAscending q.2 q.1 → C.partner2 q ≠ q := fun q hq e =>
    C.ne_of_isAscending hq ((C.partner_fixed_iff q).1 e)
  rw [flag_count_eq_ascending_card e₁ e₂ e₃ hk, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_nbij' C.rep (fun r => C.partner2 r) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [hrep q hq.1, C.partner_partner]
    exact ⟨fun e => hNonzero q hq.1 e.symm, hq.2⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    have hs : C.σ r.1.2 r.1.1 ≠ r.1.1 := fun e => hr.1 ((C.partner_fixed_iff r.1).2 e)
    refine ⟨(C.isAscending_partner_iff_not hs).2 r.2, ?_⟩
    rw [C.rep_partner, C.rep_of_representative]
    exact hr.2
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    show C.partner2 (C.rep q).1 = q
    rw [hrep q hq.1, C.partner_partner]
  · intro r _
    rw [C.rep_partner, C.rep_of_representative]

theorem permutation_equality_expansion (hk : card J ≤ 2 ^ k) (h : LocalExpansionData D i p γ A) (hc : EncodesPermutation c π) :
    batchedBoxRep D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => indicator2 (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y) fun _ y => left_independent_input_proof y := by
  obtain ⟨C⟩ := exists_permutation_certificate π
  have H := (batchedBoxRep.abelianProd fun r : C.DegreeCompatible => orbit_factor_expansion h C r.1).weighted_sum2 (fun _ (_ : J × L → F) => (1 : LaurentPoly))
    (fun x v => spliceInputs x v) (fun _ _ => IsSign.one2.varsInRange) (m' := card J * card L) fun _ => by
      simp [Fintype.card_prod, ZMod.card]
  refine (H.mono ?_ (by simp)).congr (fun x => ?_) fun x k => ?_
  · have := Fintype.card_le_of_injective (fun r : C.DegreeCompatible => r.1) Subtype.val_injective
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    omega
  · rw [permutation_eq_indicator_as_sum C x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [one_mul, prod_boolIndicator, bool_indicator_congr (orbit_equalities_iff_partner_eq C (spliceInputs x v))]
  · rw [weighted_sum_eq_sum_orbit_products e₁ e₂ e₃ hk h.mask hc C x (fun y => indicator2 (left_independent_input_proof y = k)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [one_mul, show (left_independent_input_proof (C.certificateBoxes e₁ e₂ e₃ c fun q => μ (C.rep q)) : Bool → ℕ) = _ from
      funext (flag_count_eq_orbit_sum e₁ e₂ e₃ hk C μ)]

theorem flag_weight_le_twice_count (hk : card J ≤ 2 ^ k) (h : RespectsMask A) (hc : EncodesPermutation c π) {x y}
    (n : combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * left_independent_input_proof y b := by
  obtain ⟨C⟩ := exists_permutation_certificate π
  obtain ⟨m, hm, rfl⟩ := exists_invariant_data_of_nonzero e₁ e₂ e₃ hk h hc C n
  rw [flag_count_eq_ascending_card e₁ e₂ e₃ hk, wt]
  set S : Finset (J × Bool) := {q | C.isAscending q.2 q.1 ∧ m q (.inl (.inl b)) = 1} with hS
  calc _ ≤ #(S ∪ S.image C.partner2) := Finset.card_le_card fun r hr => ?_
    _ ≤ #S + #(S.image C.partner2) := Finset.card_union_le _ _
    _ ≤ #S + #S := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * #S := by ring
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, CycleLabelDecomposition.certificateBoxes, box_path_activity e₁ e₂ e₃ hk,
    Option.elim_some] at hr
  have hs : C.σ r.2 r.1 ≠ r.1 := fun e => by simp [e] at hr
  have hm1 : m r (.inl (.inl b)) = 1 := by simpa [bool_indicator_of_true hs] using hr
  rw [Finset.mem_union, Finset.mem_image]
  by_cases hro : C.isAscending r.2 r.1
  · exact Or.inl (by simp [hS, hro, hm1])
  · refine Or.inr ⟨C.partner2 r, ?_, C.partner_partner r⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(C.isAscending_partner_iff_not hs).2 hro, by rw [← hm r]; exact hm1⟩

theorem exists_fixed_orientation_on_support (hk : card J ≤ 2 ^ k) (h : RespectsMask A) (hc : EncodesPermutation c π) : ∃ ρ : J → Bool → F, ∀ x y,
    combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := exists_permutation_certificate π
  refine ⟨fun j s => indicator2 (C.isAscending s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := exists_invariant_data_of_nonzero e₁ e₂ e₃ hk h hc C n
  exact box_path_orientation e₁ e₂ e₃ hk C _ j s o

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
