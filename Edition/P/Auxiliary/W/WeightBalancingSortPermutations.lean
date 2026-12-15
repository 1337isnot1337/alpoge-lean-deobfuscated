/- Reading edition
Constructs data-dependent permutations that sort binary-encoded rows or balance column
weights, bounding each column's total weight against the overall average, with polynomial
graph size bounds for the permuted outputs.
-/

module

public import P.Auxiliary.R.RestrictedGraphRepresentationBounds
import P.Auxiliary.S.SignMatrixAndSortingCircuits

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.empty2

private lemma sum_le_sum_add_of_lt_index {m M : ℕ} (u w : Fin m → ℕ) (hu : ∀ i, u i ≤ M)
    (h : ∀ i j : Fin m, i.val < j.val → u i ≤ w j) : ∑ i, u i ≤ ∑ i, w i + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := w)]
    have := Finset.sum_le_sum (s := univ) fun (i : Fin m) _ => h i.castSucc i.succ (by simp)
    linarith [hu (Fin.last m)]

lemma exists_column_balancing_order (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  let e := Fintype.equivFin A
  refine ⟨fun p => (finProdFinEquiv (e p.1, Fintype.equivFin C p.2) : ℕ), Fin.val_injective.comp
    (finProdFinEquiv.injective.comp (e.injective.prodMap (Fintype.equivFin C).injective)),
    fun v M hM hWitness c => ?_⟩
  have key : ∀ c', ∑ a, v (a, c) ≤ ∑ a, v (a, c') + M := fun c' => by
    rw [← e.symm.sum_comp, ← e.symm.sum_comp]
    refine sum_le_sum_add_of_lt_index _ _ (fun _ => hM _) fun i j hij => hWitness _ _ ?_
    show _ + card C * (e (e.symm i)).val < _ + card C * (e (e.symm j)).val
    simp only [Equiv.apply_symm_apply]
    nlinarith [(Fintype.equivFin C c).2,
      Nat.mul_le_mul_left (card C) (show i.val + 1 ≤ j.val by omega)]
  simpa [sum_add_distrib, Fintype.sum_prod_type_right] using
    sum_le_sum fun c' (_ : c' ∈ univ) => key c'

lemma hasGraphSizeBound.exists_binary_sort_permutation {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    {h τ : ℕ} (equivC : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q →
      binaryEncode (fun b => x (σ x p, equivC b)) ≤ binaryEncode fun b => x (σ x q, equivC b)) ∧
    hasGraphSizeBound (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2))
      fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, hn1⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I hn1
  let key : (I × Kv → F) → Fin (n + 1) → ℕ := fun x q => binaryEncode fun b => x (o q, equivC b)
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort (key x)), fun x p q hpq =>
    Tuple.monotone_sort (key x) (o.symm.lt_iff_lt.2 hpq).le, ?_⟩
  obtain ⟨L, r, hr, hL, hS⟩ := exists_sort_reduction (τ := τ) equivC (n := n) (by omega)
  have hN : hasSizeBound _ (sortedRowsIndicator (n := n + 1) equivC) := congr_fun2 (sum_aux_vars (hL.mul ((flagged_consistency_cost_bound (N := 2 * card I)
    (b := card Kv + 3 * τ + 4) (by simp [hn1]) hn (by simp only [Fintype.card_fin]; omega)).comp
      hr))) hS
  let rr : Bool × Fin (n + 1) × Kv → (I × Kv) ⊕ (I × Kv) := fun j =>
    bif j.1 then .inr (o j.2.1, j.2.2) else .inl (o j.2.1, j.2.2)
  refine (reindex_vars hN rr).mono ?_ fun x => bool_indicator_congr ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, hn1, Nat.succ_eq_add_one]
    have key : 6 * τ + 5 * h + 3 + 2004 * (card Kv + 3 * τ + 4) ≤
      3000 * (card Kv + 3 * τ + h + 4) := by omega
    nlinarith [Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_right ((τ + 1) ^ 2) key),
      Nat.mul_le_mul_left ((n + 1) * (6 * τ + 5 * h + 3)) (Nat.one_le_pow 2 (τ + 1) (by omega))]
  · simp only [funext_iff, Prod.forall, rr, cond_true, cond_false]
    exact ⟨fun h a b => by simpa [Equiv.permCongr_apply, key] using h (o.symm a) b,
      fun h p i => by simpa [Equiv.permCongr_apply, key] using h (o p) i⟩

lemma hasGraphSizeBound.exists_weight_balancing_permutation {A C I Slot3 BoxRow : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype Slot3]
    [Fintype BoxRow] {N q τ : ℕ} (swapLabel : A × C ≃ I) (ac : BoxRow ↪ Slot3) (h1 : card I * card Slot3 ≤ N)
    (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × Slot3 → F) → Equiv.Perm I, (∀ (x : I × Slot3 → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (swapLabel (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card BoxRow) ∧
      hasGraphSizeBound (N * q ^ 20) fun x (p : I × Slot3) => x (σ x p.1, p.2) := by
  by_cases hE : IsEmpty (I × Slot3)
  · refine ⟨fun _ => 1, fun x c => ?_, congr_fun2 representable_one fun _ => bool_indicator_of_true (Subsingleton.elim _ _)⟩
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · simp
    · haveI : IsEmpty BoxRow := ⟨fun s => hE.false (swapLabel (a, c), ac s)⟩
      simp [wt]
  obtain ⟨⟨i0, hIndexMem⟩⟩ := not_isEmpty_iff.1 hE
  haveI : Nonempty I := ⟨i0⟩
  haveI : Nonempty Slot3 := ⟨hIndexMem⟩
  have hI := Fintype.card_pos (α := I)
  have hR := Fintype.card_pos (α := Slot3)
  have hCardLeOfEmbedding : card BoxRow ≤ card Slot3 := Fintype.card_le_of_embedding ac
  have hIR := Nat.le_mul_of_pos_left (card Slot3) hI
  have hRI := Nat.le_mul_of_pos_right (card I) hR
  have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 fun h => by rw [h, pow_zero] at h2; omega
  have hw : ∀ (x : I × Slot3 → F) p, wt (fun s => x (p, ac s)) < 2 ^ τ := fun x p =>
    ((card_filter_le _ _).trans_eq card_univ).trans_lt (by omega)
  have hWitness : ∀ b : BoxRow → F, ∑ s, binaryEncode (tensorPow_regroup τ fun _ : Fin 1 => b s) = wt b := fun b => by
    rw [wt, card_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [binaryEncode_padTo hτ, binaryEncode_eq_sum, Fin.sum_univ_one]
    generalize b s = f; revert f; decide
  let g1 : (I × Slot3 → F) → I × (Slot3 ⊕ Fin τ) → F := fun x p =>
    p.2.elim (fun r => x (p.1, r)) fun t => binaryDecode τ (wt fun s => x (p.1, ac s)) t
  have hg1 : hasGraphSizeBound (card I * (card Slot3 + 300 * (card BoxRow + 1) * (τ + 1))) g1 :=
    (indicator_forall fun p : I => indicator_and (circuit_indicator_eq (f := fun y r => y (.inr (p, .inl r)))
      (g := fun y r => y (.inl (p, r))) (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _)
      (circuit_sum_encodings (J := BoxRow) (w := τ) (a := fun y s => tensorPow_regroup τ fun _ : Fin 1 => y (.inl (p, ac s)))
        (o := fun y t => y (.inr (p, .inr t))) (fun _ t => dependsOnOneCoord_padTo (fun _ => DependsOnOneCoord.coord3 _) t)
        fun _ => DependsOnOneCoord.coord3 _)).mono le_rfl fun y => bool_indicator_congr <| by
      rw [funext_iff, Prod.forall]
      refine forall_congr' fun p => ?_
      rw [Sum.forall]
      exact and_congr funext_iff ⟨fun h => funext_iff.1 (eq_binaryDecode_of_encode_eq (h.trans (hWitness _))), fun h => by
        rw [show (fun t => y (.inr (p, .inr t))) = binaryDecode τ (wt fun s => y (.inl (p, ac s))) from
          funext h, binaryEncode_binaryDecode (hw (fun i => y (.inl i)) p), hWitness]⟩
  obtain ⟨f, finj, hf⟩ := exists_column_balancing_order A C
  letI : LinearOrder I := LinearOrder.lift' (fun i => f (swapLabel.symm i)) (finj.comp swapLabel.symm.injective)
  obtain ⟨σ', hσ1, h2'⟩ := hasGraphSizeBound.exists_binary_sort_permutation (I := I) (Kv := Slot3 ⊕ Fin τ) (h := τ) (τ := τ) Sum.inr (by omega)
  refine ⟨fun x => σ' (g1 x), fun x c => ?_, ((hg1.comp h2').comp (hasGraphSizeBound.assembleBits fun k =>
    hasGraphSizeBound.graph_size_of_finite_lookup (fun _ : Unit => (k.1, Sum.inl k.2)) fun y => y ())).le ?_ fun x => rfl⟩
  · have := hf (fun p => wt fun s => x (σ' (g1 x) (swapLabel p), ac s)) (card BoxRow)
      (fun p => (card_filter_le _ _).trans_eq card_univ) (fun p q hpq => by
        have := hσ1 (g1 x) (swapLabel p) (swapLabel q) (by
          show f (swapLabel.symm (swapLabel p)) < f (swapLabel.symm (swapLabel q)); simpa using hpq)
        change binaryEncode (binaryDecode τ (wt fun s => x (σ' (g1 x) (swapLabel p), ac s))) ≤
          binaryEncode (binaryDecode τ (wt fun s => x (σ' (g1 x) (swapLabel q), ac s))) at this
        rwa [binaryEncode_binaryDecode (hw _ _), binaryEncode_binaryDecode (hw _ _)] at this) c
    rw [← (swapLabel.trans (σ' (g1 x))).sum_comp fun i => wt fun s => x (i, ac s)]
    exact this
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have hTauSuccLeQ : τ + 1 ≤ q := by omega
    have hq4 : 10000 ≤ q := by omega
    have hRMulTau := Nat.mul_le_mul_right τ hR
    have e1 : card Slot3 + τ ≤ card Slot3 * (τ + 1) := by nlinarith
    have e2 : card Slot3 + 300 * (card BoxRow + 1) * (τ + 1) ≤ card Slot3 * (601 * (τ + 1)) := by
      nlinarith [Nat.mul_le_mul_right (τ + 1) (show card BoxRow + 1 ≤ 2 * card Slot3 by omega)]
    have hCardSumLe : card Slot3 + τ + 3 * τ + τ + 4 ≤ card Slot3 * (5 * (τ + 1)) := by nlinarith
    have hT : τ + 1 ≤ (τ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hq3 := Nat.mul_le_mul (Nat.pow_le_pow_left hq4 2) (Nat.pow_le_pow_left hTauSuccLeQ 3)
    have hTauPolyLeQPow : 603 * (τ + 1) + 15000 * (τ + 1) ^ 3 + 32 ≤ q ^ 5 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (card I) e1, Nat.mul_le_mul_left (card I) e2,
      Nat.mul_le_mul_right ((τ + 1) ^ 2) (Nat.mul_le_mul_left (card I) hCardSumLe), Nat.mul_le_mul h1 hTauPolyLeQPow,
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega : q > 0) (by norm_num : 5 ≤ 20))]

end
end AuxiliaryTheory.SignedSumProduct
