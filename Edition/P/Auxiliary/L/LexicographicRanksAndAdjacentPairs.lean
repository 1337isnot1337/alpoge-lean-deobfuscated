/- Reading edition
Defines ranks by counting smaller values, bounds verification of binary ranks, and pairs
consecutive ranks on a doubled set while preserving keys.
-/

module

public import P.Auxiliary.C.ConditionalGraphBoundsForPairedValues

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LocalFactors
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {ι X J : Type} [Fintype X] [Fintype J]

def scaled_adjoint_product_nonneg (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma rank_le_card (f : X → ℕ) (x : X) : scaled_adjoint_product_nonneg f x ≤ card X := card_le_univ _

lemma rank_eq_sorted_index {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : scaled_adjoint_product_nonneg f x = q x := by
  rw [scaled_adjoint_product_nonneg, ← Fin.card_Iio, ← card_map q.toEmbedding]
  refine congrArg _ (Finset.ext fun i => ?_)
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and, mem_Iio, ← h.lt_iff_lt, Equiv.symm_apply_apply]

lemma exists_strictMono_enumeration {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := (Fintype.equivFinOfCardEq hm).symm
  exact ⟨((Tuple.sort (f ∘ e)).trans e).symm, (Tuple.monotone_sort (f ∘ e)).strictMono_of_injective
    ((hf.comp e.injective).comp (Equiv.injective _))⟩

lemma packed_lt_iff_lex {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  rcases lt_trichotomy a b with l | l | l
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · simp [l]
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

omit [Fintype X] in
lemma packed_key_injective {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := fun x y h => by
  have a := packed_lt_iff_lex (a := k x) (b := k y) (hW x) (hW y)
  have b := packed_lt_iff_lex (a := k y) (b := k x) (hW y) (hW x)
  exact he (by simp only at h; omega)

lemma rank_check_plain_size_bound {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, DependsOnOneCoord (k · z i))
    (hp : ∀ z i, DependsOnOneCoord (p · z i)) : hasPlainSizeBound (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      indicator2 (∀ z, binaryEncode (p x z) = scaled_adjoint_product_nonneg (fun z => binaryEncode (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact congr_fun2 representable_one fun x => by simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  choose q hq using fun x => exists_strictMono_enumeration (packed_key_injective (k := fun z => binaryEncode (k x z)) he hw) hn
  have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w) → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have hwPos : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have : Nonempty (ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w)) := ⟨.inr (0, .inr ⟨0, hwPos⟩)⟩
  let val : (ι → F) → X → Fin h ⊕ Fin w → F := fun x z => Sum.elim (k x z) (binaryDecode w (e z))
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and
    (indicator_forall fun z => SignedSumProduct.Carry2.binary_lt_with_carry w (fun i => (hp z i).reindex2 Sum.inl) (fun i => .const (binaryDecode w (n + 1) i)) (.const 0)
      (.const 1))
    (indicator_forall fun i : Fin n => hasSizeBound.concat_binary_lt (fun b => v (i.castSucc, .inl b)) (fun b => v (i.succ, .inl b))
      (fun b => v (i.castSucc, .inr b)) fun b => v (i.succ, .inr b)))
    (consistency_rule _ (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
      (fun x => Sum.elim (p fun i => x (.inl i)) fun i => binaryDecode w i)
      (fun x => Sum.elim (val fun i => x (.inl i)) fun i t => x (.inr (i, t)))
      (by simp [pow_succ]; omega) ?_ ?_))
    (fun x t => val x ((q x).symm t.1) t.2) fun x A => ?_) ?_
  · rintro (z | i) t
    exacts [(hp z t).reindex2 Sum.inl, .const _]
  · rintro (z | i) t
    · rcases t with t | t
      exacts [(hk z t).reindex2 Sum.inl, .const _]
    · exact v _
  swap
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hn]
    have a : (n + 1) * (h + 2 * w + 1) * 1 ≤ (n + 1) * (h + 2 * w + 1) * (w + 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w)]
  have hEncodeDecode : ∀ i : Fin (n + 1), binaryEncode (binaryDecode w i) = i := fun i => binaryEncode_binaryDecode (by omega)
  have hStrictMonoImp : ∀ q' : X ≃ Fin (n + 1), (StrictMono fun i => binaryEncode (k x (q'.symm i)) * 2 ^ w + e (q'.symm i)) →
      ∀ z, scaled_adjoint_product_nonneg (fun z => binaryEncode (k x z) * 2 ^ w + e z) z = q' z := fun q' a z => rank_eq_sorted_index q' a z
  have hValInjective : ∀ z z', val x z = val x z' → z = z' := fun z z' a => he (by
    rw [← binaryEncode_binaryDecode (hw z), ← binaryEncode_binaryDecode (hw z'), (Sum.elim_eq_iff.1 a).2])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, Sum.forall,
    binaryEncode_binaryDecode (show n + 1 < 2 ^ w by omega)]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hA : ∀ z, val x z = fun t => A (⟨_, h1 z⟩, t) := fun z => (h3 z).2 _ (eq_binaryDecode_of_encode_eq rfl)
    let q' : X ≃ Fin (n + 1) := .ofBijective (fun z => ⟨_, h1 z⟩) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun z z' a => hValInjective z z' (by rw [hA, hA, show (⟨_, h1 z⟩ : Fin _) = _ from a]), by simp [hn]⟩)
    have hA' : ∀ i t, A (i, t) = val x (q'.symm i) t := fun i t => by
      rw [hA]; exact congrArg (fun i => A (i, t)) (q'.apply_symm_apply i).symm
    have mono : StrictMono fun i => binaryEncode (k x (q'.symm i)) * 2 ^ w + e (q'.symm i) :=
      Fin.strictMono_iff_lt_succ.2 fun i => by
        simpa only [hA', val, Sum.elim_inl, Sum.elim_inr, binaryEncode_binaryDecode (hw _)] using h2 i
    have qq : q' = q x := Equiv.ext fun z => Fin.ext ((hStrictMonoImp q' mono z).symm.trans (hStrictMonoImp _ (hq x) z))
    exact ⟨funext fun t => qq ▸ hA' _ _, fun z => (hStrictMonoImp _ mono z).symm⟩
  · subst h1
    simp only [hStrictMonoImp _ (hq x)] at h2
    have hp' : ∀ z, p x z = binaryDecode w (q x z) := fun z => eq_binaryDecode_of_encode_eq (h2 z)
    have inj : ∀ i j : Fin (n + 1), binaryDecode w i = binaryDecode w j → i = j := fun i j a => Fin.ext (by rw [← hEncodeDecode, a, hEncodeDecode])
    refine ⟨⟨fun z => h2 z ▸ (q x z).2, fun i => ?_⟩, fun z => ⟨fun z' a => ?_, fun i a => ?_⟩,
      fun i => ⟨fun z a => ?_, fun j a => by rw [inj i j a]⟩⟩
    · simpa only [val, Sum.elim_inl, Sum.elim_inr, binaryEncode_binaryDecode (hw _)] using hq x i.castSucc_lt_succ
    · rw [(q x).injective (inj _ _ ((hp' z).symm.trans (a.trans (hp' z'))))]
    · rw [← inj _ _ ((hp' z).symm.trans a)]; simp only [Equiv.symm_apply_apply]
    · rw [inj _ _ (a.trans (hp' z))]; simp only [Equiv.symm_apply_apply]

lemma exists_key_preserving_rank_pairing (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, scaled_adjoint_product_nonneg (fun z => k z.1 * W + e z) x / 2 = scaled_adjoint_product_nonneg (fun z => k z.1 * W + e z) y / 2 ∧
      scaled_adjoint_product_nonneg (fun z => k z.1 * W + e z) x % 2 ≠ scaled_adjoint_product_nonneg (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  obtain ⟨q, hq⟩ := exists_strictMono_enumeration (packed_key_injective (k := fun z => k z.1) he hW) (m := card J * 2) (by simp)
  have lt : ∀ x y, (q x : ℕ) < q y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y := fun x y => by
    rw [← packed_lt_iff_lex (hW x) (hW y), ← Fin.lt_def, ← hq.lt_iff_lt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have even : ∀ x y, (q y : ℕ) = q x + 1 → (q x : ℕ) % 2 = 0 → k y.1 = k x.1 := fun x y a b => by
    by_contra c
    have : scaled_adjoint_product_nonneg (fun z => k z.1 * W + e z) y = #(({j | k j ≤ k x.1} : Finset J) ×ˢ (univ : Finset Bool)) :=
      congrArg _ (Finset.ext fun z => by
        have := lt x y; have := lt z y; have := lt x z
        simp only [mem_filter, mem_univ, true_and, mem_product, and_true, packed_lt_iff_lex (hW z) (hW y)]
        omega)
    rw [rank_eq_sorted_index q hq, card_product, card_univ, Fintype.card_bool] at this
    omega
  let σ : J × Bool → J × Bool := fun x => q.symm ⟨if (q x : ℕ) % 2 = 0 then q x + 1 else q x - 1, by
    have := (q x).2; split_ifs <;> omega⟩
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else q x - 1 := fun x => by simp [σ]
  have key : ∀ x, k (σ x).1 = k x.1 := fun x => by
    have := hσ x
    split_ifs at this with c
    exacts [even _ _ this c, (even _ _ (by omega) (by omega)).symm]
  refine ⟨σ, fun x y => ?_, key, fun i j a b c => ?_⟩
  · have := hσ x
    rw [rank_eq_sorted_index q hq, rank_eq_sorted_index q hq, ← q.injective.eq_iff, Fin.ext_iff]
    split_ifs at this <;> omega
  · have up : ∀ i j, k i = k j → (σ (j, false)).2 = true → (q (i, false) : ℕ) < q (σ (j, false)) := fun i j a b => by
      refine (lt _ _).2 (.inr ⟨a.trans (key (j, false)).symm, ?_⟩)
      rw [show σ (j, false) = ((σ (j, false)).1, true) from Prod.ext rfl b]
      exact hb _ _
    have := up i j a c; have := up j i a.symm b; have := up i i rfl b; have := up j j rfl c
    have h1 := hσ (i, false); have h2 := hσ (j, false)
    refine congrArg Prod.fst (q.injective (Fin.ext ?_) : (i, false) = (j, false))
    split_ifs at h1 h2 <;> omega

end
end AuxiliaryTheory.SignedSumProduct.LocalFactors
