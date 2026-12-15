/- Reading edition
Proves translation-invariant size bounds are closed under eliminating determined
variables, conjunctions and finite products. Defines subcube sums and uses them to express
total and prefix sums over translations with bounded size.
-/

module
public import P.Auxiliary.F.FamilySizeWithAdviceClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Encoder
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
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : hasTranslationInvariantSize (card B + s) fun x => indicator2 (q x) := by
  exact translated_mono_congr (translated_sum_aux h) le_rfl fun x => (Carry2.sum_indicator_eq_mul (f x) (e x)).symm

lemma invariant_size_indicator_and {p q : (BinaryVector T → ι → F) → Prop} (h : hasTranslationInvariantSize s fun x => indicator2 (p x)) (h' : hasTranslationInvariantSize s' fun x => indicator2 (q x)) :
    hasTranslationInvariantSize (s + s') fun x => indicator2 (p x ∧ q x) := by
  exact translated_mono_congr (translated_mul h h') le_rfl fun x => bool_indicator_and _ _

lemma invariant_size_prod {J : Type} [Fintype J] {Θ : J → (BinaryVector T → ι → F) → LaurentPoly} (h : ∀ j, hasTranslationInvariantSize s (Θ j)) :
    hasTranslationInvariantSize (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, hasTranslationInvariantSize (#S * s) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact translated_mono_congr (local_rules.loc (representable_one (ι := ι) (s := 0))) (by simp) fun x => by simp
    | insert j S hj ih =>
      exact translated_mono_congr (translated_mul (h j) ih) (by rw [card_insert_of_notMem hj]; nlinarith)
        fun x => prod_insert hj
  simpa using key univ

lemma invariant_size_indicator_forall {J : Type} [Fintype J] {p : J → (BinaryVector T → ι → F) → Prop} (h : ∀ j, hasTranslationInvariantSize s fun x => indicator2 (p j x)) :
    hasTranslationInvariantSize (card J * s) fun x => indicator2 (∀ j, p j x) := by
  exact translated_mono_congr (invariant_size_prod h) le_rfl fun x => indicator_forall_eq_prod _

lemma invariant_size_forall_rows {p : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) :
    hasTranslationInvariantSize s fun x : BinaryVector T → ι → F => indicator2 (∀ g, p (x g)) := by
  exact translated_mono_congr (local_rules.loc h) le_rfl fun x => indicator_forall_eq_prod _

lemma invariant_size_forall_translates {p : (BinaryVector T × ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) :
    hasTranslationInvariantSize s fun x : BinaryVector T → ι → F => indicator2 (∀ g, p fun q => x (g + q.1) q.2) := by
  exact translated_mono_congr (translated_product_of_local h) le_rfl fun x => indicator_forall_eq_prod _

def subcubeSum (f : BinaryVector T → ℕ) (S : Finset (Fin T)) (g : BinaryVector T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma subcube_sum_empty (f : BinaryVector T → ℕ) (g : BinaryVector T) : subcubeSum f ∅ g = f g := by
  simp [subcubeSum]

omit [Val] in
lemma subcube_sum_insert (f : BinaryVector T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : BinaryVector T) :
    subcubeSum f (insert i S) g = subcubeSum f S g + subcubeSum f S (g + Pi.single i 1) := by
  unfold subcubeSum
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have : i ∉ U := fun h => hi (mem_powerset.1 hU h)
  rw [sum_insert this, add_assoc]

omit [Val] in
lemma subcube_sum_univ (f : BinaryVector T → ℕ) (g : BinaryVector T) : subcubeSum f univ g = ∑ g', f g' := by
  unfold subcubeSum
  rw [powerset_univ]
  have hinj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : BinaryVector T) := by
    intro U U' hU
    have h2 := add_left_cancel hU
    ext j
    have := congrFun h2 j
    simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq', eq_comm (a := j)] at this
    by_cases a : j ∈ U <;> by_cases b : j ∈ U' <;> simp_all
  have hbij : Function.Bijective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : BinaryVector T) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl

lemma invariant_size_subcube_sum {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, DependsOnOneCoord (a · i)) → (∀ i, DependsOnOneCoord (o · i)) → hasTranslationInvariantSize (#S * (7 * w + 1) + w) fun x : BinaryVector T → ι → F =>
      indicator2 (∀ g, binaryEncode (o (x g)) = subcubeSum (fun g => binaryEncode (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine translated_mono_congr (invariant_size_forall_rows (circuit_indicator_eq ho ha)) (by simp) fun x => bool_indicator_congr ?_
    simp only [subcube_sum_empty]
    exact forall_congr' fun g => binaryEncode_injective.eq_iff
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have h1 := ih (ι := ι ⊕ Fin w) (a := fun y => a fun j => y (.inl j)) (o := fun y k => y (.inr k))
      (fun k => (ha k).reindex2 _) (fun k => DependsOnOneCoord.coord3 _)
    have h2 := invariant_size_forall_translates (T := T) (binary_add_circuit w (ι := BinaryVector T × (ι ⊕ Fin w))
      (a := fun y k => y (0, .inr k)) (b := fun y k => y (Pi.single i 1, .inr k))
      (c := fun y k => o (fun j => y (0, .inl j)) k) (ci := fun _ => 0)
      (fun k => DependsOnOneCoord.coord3 _) (fun k => DependsOnOneCoord.coord3 _) (fun k => (ho k).reindex2 _) (DependsOnOneCoord.const 0))
    refine translated_mono_congr (eliminate_unique_auxiliary_assignment (q := fun x => ∀ g, binaryEncode (o (x g)) = subcubeSum (fun g => binaryEncode (a (x g))) (insert i S) g)
      (invariant_size_indicator_and h1 h2) (fun x g => binaryDecode w (subcubeSum (fun g => binaryEncode (a (x g))) S g)) ?_)
      (by rw [card_insert_of_notMem hi, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
    intro x b
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun g => eq_binaryDecode_of_encode_eq (h1 g), fun g => ?_⟩
      rw [h2 g, subcube_sum_insert _ hi, h1, h1]
    · rintro ⟨rfl, hq⟩
      have hlt : ∀ g, subcubeSum (fun g => binaryEncode (a (x g))) S g < 2 ^ w := fun g => by
        have h3 := hq g
        rw [subcube_sum_insert _ hi] at h3
        have := binaryEncode_lt_two_pow (o (x g))
        omega
      refine ⟨fun g => binaryEncode_binaryDecode (hlt g), fun g => ?_⟩
      rw [binaryEncode_binaryDecode (hlt _), binaryEncode_binaryDecode (hlt _), ← subcube_sum_insert _ hi, hq]

lemma invariant_size_total_sum [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasTranslationInvariantSize (T * (7 * w + 1) + w) fun x : BinaryVector T → ι → F => indicator2 (∀ g, binaryEncode (o (x g)) = ∑ g', binaryEncode (a (x g'))) := by
  exact translated_mono_congr (invariant_size_subcube_sum univ ha ho) (by simp) fun x => bool_indicator_congr (forall_congr' fun g => by rw [subcube_sum_univ])

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_fibers_le_eq_filter (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (s := {c | vr c ≤ j}) (t := {k | k ≤ j}) (g := vr) (by simp)]
  rw [sum_subtype ({k | k ≤ j} : Finset (Fin r)) (p := fun k => k ≤ j) (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) n).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma auxiliary_space_binary_fiber_sums [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, DependsOnOneCoord (y · c i)) (ho : ∀ k i, DependsOnOneCoord (o · k i)) : hasSizeBound (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      indicator2 (∀ k, binaryEncode (o x k) = ∑ c : {c // vr c = k}, binaryEncode (y x c)) := by
  have hk : ∀ k : Fin r, hasSizeBound (1000 * (card {c // vr c = k} * (v + 1) + w + 1))
      fun x => indicator2 (binaryEncode (o x k) = ∑ c : {c // vr c = k}, binaryEncode (y x c)) := fun k =>
    sum_binary_circuit (J := {c // vr c = k}) (a := fun x c => y x c.1) (o := fun x => o x k) (fun c i => hy c i)
      (fun i => ho k i)
  have hC : ∑ k : Fin r, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv vr)]
  refine hasSizeBound.mono (hasSizeBound.prod_sum_size hk) ?_ fun x => (indicator_forall_eq_prod _).symm
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, hC]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf; omega

lemma auxiliary_space_binary_prefix_sums [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, DependsOnOneCoord (y · c i)) (ho : ∀ k i, DependsOnOneCoord (o · k i)) :
    hasSizeBound (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      indicator2 (∀ j, binaryEncode (o x j) = ∑ c with vr c ≤ j, binaryEncode (y x c)) := by
  have hf := auxiliary_space_binary_fiber_sums vr (ι := ι ⊕ (Fin r × Fin w)) (v := v) (w := w)
    (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : Fin r) (i : Fin w) => x (.inr (k, i))) (fun c i => (hy c i).reindex2 _) (fun k i => DependsOnOneCoord.coord3 _)
  have ht : ∀ j : Fin r, hasSizeBound (1000 * (r * (w + 1) + w + 1)) fun x : ι ⊕ (Fin r × Fin w) → F =>
      indicator2 (binaryEncode (fun i => o (fun l => x (.inl l)) j i) = ∑ k : {k // k ≤ j}, binaryEncode fun i => x (.inr (k.1, i))) := fun j =>
    of_size_le (sum_binary_circuit (ι := ι ⊕ (Fin r × Fin w)) (J := {k // k ≤ j}) (v := w) (w := w)
      (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : {k // k ≤ j}) (i : Fin w) => x (.inr (k.1, i)))
      (o := fun (x : ι ⊕ (Fin r × Fin w) → F) i => o (fun l => x (.inl l)) j i) (fun k i => DependsOnOneCoord.coord3 _) (fun i => (ho j i).reindex2 _))
      (by have := Fintype.card_subtype_le (fun k : Fin r => k ≤ j); simp only [Fintype.card_fin] at this; nlinarith)
  refine of_size_le (elim_unique_witness (q := fun x => ∀ j, binaryEncode (o x j) = ∑ c with vr c ≤ j, binaryEncode (y x c)) (indicator_and hf (indicator_forall ht))
    (fun x p => binaryDecode w (∑ c : {c // vr c = p.1}, binaryEncode (y x c)) p.2) ?_) (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega)
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun p => congrFun (eq_binaryDecode_of_encode_eq (h1 p.1)) p.2, fun j => ?_⟩
    rw [h2 j, ← sum_fibers_le_eq_filter vr (fun c => binaryEncode (y x c)) j]
    exact sum_congr rfl fun k _ => h1 k.1
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ k, ∑ c : {c // vr c = k}, binaryEncode (y x c) < 2 ^ w := fun k => by
      have h3 : ∑ c : {c // vr c = k}, binaryEncode (y x c) ≤ ∑ c with vr c ≤ k, binaryEncode (y x c) := by
        rw [← sum_fibers_le_eq_filter vr (fun c => binaryEncode (y x c)) k]
        exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, binaryEncode (y x c))
          (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
      have := binaryEncode_lt_two_pow (o x k)
      rw [hq k] at this
      omega
    refine ⟨fun k => binaryEncode_binaryDecode (hlt k), fun j => ?_⟩
    rw [hq j, ← sum_fibers_le_eq_filter vr (fun c => binaryEncode (y x c)) j]
    exact sum_congr rfl fun k _ => (binaryEncode_binaryDecode (hlt k.1)).symm

lemma invariant_size_binary_prefix_totals [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, DependsOnOneCoord (y · c i)) (ho : ∀ k i, DependsOnOneCoord (o · k i)) :
    hasTranslationInvariantSize (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : BinaryVector T → ι → F =>
      indicator2 (∀ j g, binaryEncode (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, binaryEncode (y (x g') c)) := by
  have hl := invariant_size_forall_rows (T := T) (auxiliary_space_binary_prefix_sums vr (ι := ι ⊕ (Fin r × Fin w))
    (v := v) (w := w) (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (j : Fin r) (i : Fin w) => x (.inr (j, i)))
    (fun c i => (hy c i).reindex2 _) (fun k i => DependsOnOneCoord.coord3 _))
  have ht := invariant_size_indicator_forall (T := T) fun j : Fin r => invariant_size_total_sum (ι := ι ⊕ (Fin r × Fin w)) (T := T) (w := w)
    (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => x (.inr (j, i)))
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => o (fun k => x (.inl k)) j i) (fun i => DependsOnOneCoord.coord3 _)
    (fun i => (ho j i).reindex2 _)
  refine translated_mono_congr (eliminate_unique_auxiliary_assignment (q := fun x => ∀ j g, binaryEncode (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, binaryEncode (y (x g') c))
    (invariant_size_indicator_and hl ht) (fun x g p => binaryDecode w (∑ c with vr c ≤ p.1, binaryEncode (y (x g) c)) p.2) ?_)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun g => funext fun p => congrFun (eq_binaryDecode_of_encode_eq (h1 g p.1)) p.2, fun j g => ?_⟩
    rw [h2 j g]
    exact sum_congr rfl fun g' _ => h1 g' j
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ g j, ∑ c with vr c ≤ j, binaryEncode (y (x g) c) < 2 ^ w := fun g j => by
      have h3 := single_le_sum (f := fun g' => ∑ c with vr c ≤ j, binaryEncode (y (x g') c))
        (fun _ _ => Nat.zero_le _) (mem_univ g)
      have := binaryEncode_lt_two_pow (o (x g) j)
      rw [hq j g] at this
      omega
    refine ⟨fun g j => binaryEncode_binaryDecode (hlt g j), fun j g => ?_⟩
    rw [hq j g]
    exact sum_congr rfl fun g' _ => (binaryEncode_binaryDecode (hlt g' j)).symm

end
end AuxiliaryTheory.SignedSumProduct.Encoder
