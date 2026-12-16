/- Reading edition
Defines bounded cube functions on lattice-expression inputs with size, degree and norm
controls. Proves closure under monotonicity, coordinate substitution, finite products,
summing out variables, finite sums and equality indicators.
-/

module
public import P.Auxiliary.F.FamilySizeWithAdviceClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def IsBoundedCubeFunction (D j s : ℕ) (f : (ι → LatticeExpression l) → LaurentPoly) : Prop :=
  hasCubeInputSize s f ∧ ∀ a, VarsInRange j (j + 1) (f a) ∧ norm2 D (f a) ≤ 2 ^ (2 * s)

def IsCoordinateOrZero (g : (ι → LatticeExpression l) → LatticeExpression l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma IsCoordinateOrZero.coord3 (i : ι) : IsCoordinateOrZero fun x : ι → LatticeExpression l => x i :=
  ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma IsCoordinateOrZero.opt (o : Option κ) (r : κ → ι) : IsCoordinateOrZero fun x : ι → LatticeExpression l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

private lemma norm_prod_le_two_pow_mul_card {D s : ℕ} {J : Type} [Fintype J] {f : J → LaurentPoly} (h : ∀ c, norm2 D (f c) ≤ 2 ^ (2 * s)) :
    norm2 D (∏ c, f c) ≤ 2 ^ (2 * (card J * s)) :=
  (norm_prod_le _ _).trans <| (prod_le_prod₀ (fun c _ => normOf_nonneg _ _) fun c _ => h c).trans <| by
    rw [prod_const, card_univ, ← pow_mul]; ring_nf; rfl

private lemma norm_sum_le_two_pow_add {D k m : ℕ} {B : Type} [Fintype B] {f : B → LaurentPoly} (hc : card B ≤ 2 ^ k)
    (h : ∀ b, norm2 D (f b) ≤ 2 ^ m) : norm2 D (∑ b, f b) ≤ 2 ^ (k + m) :=
  (norm_sum_le2 _ _).trans <| (sum_le_card_nsmul _ _ _ fun b _ => h b).trans <| by
    rw [nsmul_eq_mul, card_univ, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma auxiliary_space_finset_sum2 {J : Type} [Fintype J] {Φ : J → (ι → F) → LaurentPoly} (h : ∀ c, hasSizeBound s (Φ c)) :
    hasSizeBound (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hg : ∀ c, hasSizeBound (10 * s) fun z : ι ⊕ J → F => if z (.inr c) = 1 then Φ c (fun i => z (.inl i)) else 1 :=
    fun c => conditional_rule _ _ _ _ ⟨.inr c, id, fun _ => rfl⟩ (reindex_vars (h c) Sum.inl)
  have hb := reindex_vars (representable_sign_table J fun b => indicator2 (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  refine congr_fun2 (sum_aux_vars (hb.mul (prod_uniform hg))) fun x => Fintype.sum_of_injective (fun c => Pi.single c 1)
    (fun c c' e => by_contra fun hc => by simpa [Pi.single_apply, Ne.symm hc] using congrFun e c') _ _ (fun b hb => ?_) fun c => ?_
  · rw [bool_indicator_of_false fun ⟨c, e⟩ => hb ⟨c, e.symm⟩, zero_mul]
  · rw [bool_indicator_of_true ⟨c, rfl⟩, one_mul, prod_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp

namespace IsBoundedCubeFunction
variable {f g : (ι → LatticeExpression l) → LaurentPoly}

lemma mono (h : IsBoundedCubeFunction D j s f) (hs : s ≤ s') : IsBoundedCubeFunction D j s' f :=
  ⟨of_size_le h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : IsBoundedCubeFunction D j s f) (e : ∀ a, g a = f a) : IsBoundedCubeFunction D j s g :=
  ⟨congr_fun2 h.1 fun _ => e _, fun a => e a ▸ h.2 a⟩

lemma comp [Nonempty κ] (h : IsBoundedCubeFunction D j s f) {t : (κ → LatticeExpression l) → ι → LatticeExpression l} (ht : ∀ i, IsCoordinateOrZero (t · i)) :
    IsBoundedCubeFunction D j s fun x => f (t x) := by
  refine ⟨h.1.comp (g := fun y pairing2 => t (fun k p => y (k, p)) pairing2.1 pairing2.2) fun pairing2 => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht pairing2.1
  cases r with
  | none => exact ⟨(Classical.arbitrary κ, pairing2.2), fun _ => 0, fun y => by simp [hr]⟩
  | some k => exact ⟨(k, pairing2.2), id, fun y => by simp [hr]⟩

lemma abelianProd {J : Type} [Fintype J] {f : J → (ι → LatticeExpression l) → LaurentPoly} (h : ∀ c, IsBoundedCubeFunction D j s (f c)) :
    IsBoundedCubeFunction D j (card J * s) fun x => ∏ c, f c x :=
  ⟨prod_uniform fun c => (h c).1, fun a => ⟨VarsInRange.abelianProd fun c _ => ((h c).2 a).1, norm_prod_le_two_pow_mul_card fun c => ((h c).2 a).2⟩⟩

lemma sum2 {B : Type} [Fintype B] {f : (ι ⊕ B → LatticeExpression l) → LaurentPoly} (h : IsBoundedCubeFunction D j s f) :
    IsBoundedCubeFunction D j (card B * 2 ^ l + s) fun x => ∑ b : B → LatticeExpression l, f (Sum.elim x b) := by
  have hc : card (B × BinaryVector l) = card B * 2 ^ l := by simp
  have hr := reindex_vars h.1 fun pairing2 : (ι ⊕ B) × BinaryVector l =>
    (pairing2.1.elim (fun i => .inl (i, pairing2.2)) fun b => .inr (b, pairing2.2) : ι × BinaryVector l ⊕ B × BinaryVector l)
  refine ⟨congr_fun2 (hc ▸ sum_aux_vars hr) fun y => Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun b => ?_,
    fun a => ⟨VarsInRange.sum2 fun b _ => (h.2 _).1, ?_⟩⟩
  · congr 1; funext i p; cases i <;> rfl
  · refine (norm_sum_le_two_pow_add (k := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) fun b => (h.2 _).2).trans
      (pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (card B * 2 ^ l)]))

lemma add {J : Type} [Fintype J] {f : J → (ι → LatticeExpression l) → LaurentPoly} (h : ∀ c, IsBoundedCubeFunction D j s (f c)) :
    IsBoundedCubeFunction D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨auxiliary_space_finset_sum2 fun c => (h c).1, fun a => ⟨VarsInRange.sum2 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp
  · have : 10 * s ≤ card J * (10 * s) := Nat.le_mul_of_pos_left _ Fintype.card_pos
    exact (norm_sum_le_two_pow_add Nat.lt_two_pow_self.le fun c => ((h c).2 a).2).trans
      (pow_le_pow_right₀ one_le_two (by generalize card J * (10 * s) = X at *; omega))

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    IsBoundedCubeFunction D j (card J * 2 ^ l) fun x : ι → LatticeExpression l => indicator2 (∀ c, x (a c) = x (b c)) := by
  refine ⟨hasSizeBound.mono (indicator_forall fun c => indicator_forall fun p : BinaryVector l => atom_relation (f := fun y => y (a c, p)) (g := fun y => y (b c, p)) (k := fun y => y (a c, p))
      ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ fun u v _ => u = v) (by simp)
      fun y => bool_indicator_congr (by simp [funext_iff]), fun x => ⟨IsSign.varsInRange (by solve_witt_identities), (norm_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩

end IsBoundedCubeFunction

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
