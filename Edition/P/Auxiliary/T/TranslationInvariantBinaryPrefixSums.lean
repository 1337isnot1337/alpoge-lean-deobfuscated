/- Reading edition
Builds translation invariant checks for binary prefix totals by combining local sums over
variable indices with successive sums over Boolean cube directions.
-/

module

public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.SubringCounting
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma eliminate_unique_auxiliary_assignment {B : Type} [Fintype B] {p : (BinaryVector T → ι ⊕ B → F) → Prop} {q : (BinaryVector T → ι → F) → Prop}
    (h : hasTranslationInvariantSize s fun x => indicator2 (p x)) (f : (BinaryVector T → ι → F) → BinaryVector T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : hasTranslationInvariantSize (card B + s) fun x => indicator2 (q x) :=
  translated_mono_congr (translated_sum_aux h) le_rfl fun x => (SignedSumProduct.Carry2.sum_indicator_eq_mul _ (e x)).symm

lemma invariant_size_indicator_and {p q : (BinaryVector T → ι → F) → Prop} (h : hasTranslationInvariantSize s fun x => indicator2 (p x)) (h' : hasTranslationInvariantSize s' fun x => indicator2 (q x)) :
    hasTranslationInvariantSize (s + s') fun x => indicator2 (p x ∧ q x) :=
  translated_mono_congr (translated_mul h h') le_rfl fun _ => bool_indicator_and _ _

lemma invariant_size_prod {J : Type} [Fintype J] {Θ : J → (BinaryVector T → ι → F) → LaurentPoly} (h : ∀ j, hasTranslationInvariantSize s (Θ j)) :
    hasTranslationInvariantSize (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, hasTranslationInvariantSize (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact translated_mono_congr (local_rules.loc (representable_one (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact translated_mono_congr (translated_mul (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma invariant_size_indicator_forall {J : Type} [Fintype J] {p : J → (BinaryVector T → ι → F) → Prop} (h : ∀ j, hasTranslationInvariantSize s fun x => indicator2 (p j x)) :
    hasTranslationInvariantSize (card J * s) fun x => indicator2 (∀ j, p j x) :=
  translated_mono_congr (invariant_size_prod h) le_rfl fun _ => indicator_forall_eq_prod _

lemma invariant_size_forall_rows {p : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) :
    hasTranslationInvariantSize s fun x : BinaryVector T → ι → F => indicator2 (∀ g, p (x g)) :=
  translated_mono_congr (local_rules.loc h) le_rfl fun _ => indicator_forall_eq_prod _

lemma invariant_size_forall_translates {p : (BinaryVector T × ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) :
    hasTranslationInvariantSize s fun x : BinaryVector T → ι → F => indicator2 (∀ g, p fun q => x (g + q.1) q.2) :=
  translated_mono_congr (translated_product_of_local h) le_rfl fun _ => indicator_forall_eq_prod _

def subcubeSum (f : BinaryVector T → ℕ) (S : Finset (Fin T)) (g : BinaryVector T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma subcube_sum_empty (f : BinaryVector T → ℕ) (g : BinaryVector T) : subcubeSum f ∅ g = f g := by simp [subcubeSum]

omit [Val] in
lemma subcube_sum_insert (f : BinaryVector T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : BinaryVector T) :
    subcubeSum f (insert i S) g = subcubeSum f S g + subcubeSum f S (g + Pi.single i 1) := by
  rw [subcubeSum, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma subcube_sum_univ (f : BinaryVector T → ℕ) (g : BinaryVector T) : subcubeSum f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : BinaryVector T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [subcubeSum, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma invariant_size_subcube_sum {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, DependsOnOneCoord (a · i)) → (∀ i, DependsOnOneCoord (o · i)) → hasTranslationInvariantSize (#S * (7 * w + 1) + w) fun x : BinaryVector T → ι → F =>
      indicator2 (∀ g, binaryEncode (o (x g)) = subcubeSum (fun g => binaryEncode (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine translated_mono_congr (invariant_size_forall_rows (circuit_indicator_eq ho ha)) (by simp) fun x => bool_indicator_congr ?_
    simp only [subcube_sum_empty, binaryEncode_injective.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := binary_add_circuit w (ι := BinaryVector T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _) (fun k => (ho k).reindex2 fun j => ((0 : BinaryVector T), Sum.inl j)) (DependsOnOneCoord.const 0)
    refine translated_mono_congr (eliminate_unique_auxiliary_assignment (invariant_size_indicator_and (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).reindex2 Sum.inl) fun _ => DependsOnOneCoord.coord3 _) (invariant_size_forall_translates add))
      (fun x g => binaryDecode w (subcubeSum (fun g => binaryEncode (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, subcube_sum_insert _ hi]
      refine ⟨fun h => ⟨funext fun g => eq_binaryDecode_of_encode_eq (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, binaryEncode (b g) = subcubeSum (fun g => binaryEncode (a (x g))) S g := fun g => by
        have := binaryEncode_lt_two_pow (o (x g))
        rw [h.1]; exact binaryEncode_binaryDecode (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma invariant_size_total_sum [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasTranslationInvariantSize (T * (7 * w + 1) + w) fun x : BinaryVector T → ι → F => indicator2 (∀ g, binaryEncode (o (x g)) = ∑ g', binaryEncode (a (x g'))) :=
  translated_mono_congr (invariant_size_subcube_sum univ ha ho) (by simp) fun x => by simp only [subcube_sum_univ]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_fibers_le_eq_filter (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma auxiliary_space_binary_fiber_sums [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, DependsOnOneCoord (y · c i)) (ho : ∀ k i, DependsOnOneCoord (o · k i)) : hasSizeBound (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      indicator2 (∀ k, binaryEncode (o x k) = ∑ c : {c // vr c = k}, binaryEncode (y x c)) := by
  refine (hasSizeBound.prod_sum_size fun k => sum_binary_circuit (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prod_boolIndicator _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma auxiliary_space_binary_prefix_sums [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, DependsOnOneCoord (y · c i)) (ho : ∀ k i, DependsOnOneCoord (o · k i)) :
    hasSizeBound (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      indicator2 (∀ j, binaryEncode (o x j) = ∑ c with vr c ≤ j, binaryEncode (y x c)) := by
  have tree := fun j : Fin r => of_size_le (s' := 1000 * (r * (w + 1) + w + 1))
    (sum_binary_circuit (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => DependsOnOneCoord.coord3 _) fun i => (ho j i).reindex2 Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine of_size_le (elim_unique_witness (indicator_and (auxiliary_space_binary_fiber_sums vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).reindex2 Sum.inl) fun _ _ => DependsOnOneCoord.coord3 _) (indicator_forall tree))
    (fun x p => binaryDecode w (∑ c : {c // vr c = p.1}, binaryEncode (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sum_fibers_le_eq_filter]
    refine ⟨fun h => ⟨funext fun p => congrFun (eq_binaryDecode_of_encode_eq (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, binaryEncode (fun i => b (k, i)) = ∑ c : {c // vr c = k}, binaryEncode (y x c) := fun k => by
      rw [h.1]
      refine binaryEncode_binaryDecode (k := ∑ c : {c // vr c = k}, binaryEncode (y x c)) (lt_of_le_of_lt ?_ (binaryEncode_lt_two_pow (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, binaryEncode (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma invariant_size_binary_prefix_totals [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, DependsOnOneCoord (y · c i)) (ho : ∀ k i, DependsOnOneCoord (o · k i)) :
    hasTranslationInvariantSize (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : BinaryVector T → ι → F =>
      indicator2 (∀ j g, binaryEncode (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, binaryEncode (y (x g') c)) := by
  refine translated_mono_congr (eliminate_unique_auxiliary_assignment (invariant_size_indicator_and
    (invariant_size_forall_rows (auxiliary_space_binary_prefix_sums vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).reindex2 Sum.inl) fun _ _ => DependsOnOneCoord.coord3 _))
    (invariant_size_indicator_forall fun j : Fin r => invariant_size_total_sum (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => DependsOnOneCoord.coord3 _) fun i => (ho j i).reindex2 Sum.inl))
    (fun x g p => binaryDecode w (∑ c with vr c ≤ p.1, binaryEncode (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (eq_binaryDecode_of_encode_eq (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, binaryEncode (fun i => b g (j, i)) = ∑ c with vr c ≤ j, binaryEncode (y (x g) c) := fun g j => by
      rw [h.1]
      refine binaryEncode_binaryDecode (k := ∑ c with vr c ≤ j, binaryEncode (y (x g) c)) (lt_of_le_of_lt ?_ (binaryEncode_lt_two_pow (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, binaryEncode (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end AuxiliaryTheory.SignedSumProduct.SubringCounting
