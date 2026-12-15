/- Reading edition
Combines expansions for individual involution orbits into an expansion for permutation
equality and bounds the weight of active flags on nonzero contributions.
-/

module

public import P.Auxiliary.I.InvolutionOrbitTensorFactorization
public import P.Auxiliary.Q.QuadraticLocalFactorSizeBounds
public import P.Auxiliary.B.BatchedBoxRepresentations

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
  hSupportLe2 : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → hWitness a ≤ 1
  degree_blockSum_ge : ∀ y : Bool × Bool × L → F, IsSplitGadget D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, indicator2 (IsSelectorCode a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, CutOutInWeight2 (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * hWitness a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def left_independent_input_proof {T : Type} (y : (J × BoxRow (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma exists_unique_flag_state {a : Bool ⊕ R → F} (h : hWitness a ≤ 1) : ∃ t, ∀ t', IsSelectorCode a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : hWitness a = 2 := by simp [hWitness, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases zmod2_eq_zero_or_one (a (.inl false)) with h0 | h0 <;> rcases zmod2_eq_zero_or_one (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [IsSelectorCode, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [IsSelectorCode, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [IsSelectorCode, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma LocalExpansionData.exp (h : LocalExpansionData D i p γ A) : batchedBoxRep D i p 1 0
    (fun y : Bool × Bool × L → F => indicator2 (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : MaskPayloadIndex (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (batchedBoxRep.one2 h.degree_blockSum_ge).congr (fun _ => rfl) fun y n => ?_
  simp only [sum_sum_type_fun (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → LaurentPoly) (I : TriState → LaurentPoly),
      ∑ t, I t * ∑ a, indicator2 (IsSelectorCode a t) * S a = ∑ a, (∑ t, I t * indicator2 (IsSelectorCode a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (indicator2 ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := exists_unique_flag_state (h.hSupportLe2 _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (indicator2 (_ = t)), sum_indicator_eq_mul_right]
  simp only [(ht t).2 rfl _, indicator_eq_one_iff]

lemma precomp2 {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → LaurentPoly} {f' : X → B → LaurentPoly} {n : X → B → Bool → ℕ}
    (h : batchedBoxRep D i p u m f f' n) (r : X' → X) :
    batchedBoxRep D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma orbit_factor_expansion (h : LocalExpansionData D i p γ A) (C : CycleLabelDecomposition π) (r : J × Bool) : batchedBoxRep D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      indicator2 (∀ b k, X (cond b (C.partner2 r) r) (false, k) = X (cond (!b) (C.partner2 r) r) (true, k)))
    (fun X μ => C.point2 A X r μ) fun _ μ b => if C.partner2 r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.partner2 r = r
  · refine ((batchedBoxRep.const (m := 0) (f := fun X : J × Bool → Bool × L → F => indicator2 (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (IsSign.indicator2 _).f670928) fun _ => norm_indicator_le_one _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [CycleLabelDecomposition.point2, n, ← mul_sum, bool_indicator_and]
  · refine (precomp2 h.exp fun X q => X (cond q.1 (C.partner2 r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [CycleLabelDecomposition.point2, n, ite_false, Ne, not_false_eq_true, true_and]

lemma orbit_equalities_iff_partner_eq (C : CycleLabelDecomposition π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.DegreeCompatible) b k, X (cond b (C.partner2 r) r) (false, k) = X (cond (!b) (C.partner2 r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.partner2 p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.rep_eq_self_or_partner p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.partner_partner] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.partner_partner] using h (C.partner2 r)]

lemma flag_count_eq_ascending_card (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (m : J × Bool → MaskPayloadIndex (Bool ⊕ R) w → F) (b) :
    left_independent_input_proof (C.certificateBoxes e₁ e₂ e₃ c m) b = #{p : J × Bool | C.isAscending p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [CycleLabelDecomposition.certificateBoxes, box_path_activity e₁ e₂ e₃ hk, box_path_orientation e₁ e₂ e₃ hk, indicator_eq_one_iff, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.ne_of_isAscending t])

lemma flag_count_eq_orbit_sum (hk : card J ≤ 2 ^ k) (C : CycleLabelDecomposition π) (μ : C.DegreeCompatible → MaskPayloadIndex (Bool ⊕ R) w → F) (b) :
    left_independent_input_proof (C.certificateBoxes e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.DegreeCompatible, if C.partner2 r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [flag_count_eq_ascending_card e₁ e₂ e₃ hk, card_filter, sum_pair C.partner_orientation_spec]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_partner, C.rep_of_representative]
  by_cases n : C.partner2 r = r
  · simp [n, r.2]
  · have := (C.isAscending_partner_iff_not (mt (C.partner_fixed_iff _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [CycleLabelDecomposition.partner2, this]

theorem permutation_equality_expansion (hk : card J ≤ 2 ^ k) (h : LocalExpansionData D i p γ A) (hc : EncodesPermutation c π) :
    batchedBoxRep D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => indicator2 (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y) fun _ y => left_independent_input_proof y := by
  obtain ⟨C⟩ := exists_permutation_certificate π
  refine (((batchedBoxRep.abelianProd fun r : C.DegreeCompatible => orbit_factor_expansion h C r).weighted_sum2 (m' := card J * card L) (fun _ _ => 1) spliceInputs
    (fun _ _ => IsSign.one2.f670928) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, prod_boolIndicator, orbit_equalities_iff_partner_eq, permutation_eq_indicator_as_sum C]
  · simp only [weighted_sum_eq_sum_orbit_products e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (flag_count_eq_orbit_sum e₁ e₂ e₃ hk C _)]

theorem flag_weight_le_twice_count (hk : card J ≤ 2 ^ k) (h : RespectsMask A) (hc : EncodesPermutation c π) {x y}
    (n : combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * left_independent_input_proof y b := by
  obtain ⟨C⟩ := exists_permutation_certificate π
  obtain ⟨m, hm, rfl⟩ := exists_invariant_data_of_nonzero e₁ e₂ e₃ hk h hc C n
  rw [flag_count_eq_ascending_card e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.partner2 _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, CycleLabelDecomposition.certificateBoxes, box_path_activity e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := of_indicator_ne_zero (left_ne_zero_of_mul_eq_one hr)
  rw [bool_indicator_of_true ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.isAscending r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.partner2 r, ⟨(C.isAscending_partner_iff_not ne).2 t, by rw [← hm]; exact hr⟩, C.partner_partner r⟩

theorem exists_fixed_orientation_on_support (hk : card J ≤ 2 ^ k) (h : RespectsMask A) (hc : EncodesPermutation c π) : ∃ ρ : J → Bool → F, ∀ x y,
    combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := exists_permutation_certificate π
  refine ⟨fun j s => indicator2 (C.isAscending s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := exists_invariant_data_of_nonzero e₁ e₂ e₃ hk h hc C n
  exact box_path_orientation e₁ e₂ e₃ hk C ..

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
