/- Reading edition
Defines lifted index types and local lift constraints along a shift structure, then
expands the pair-consistency product as a sum over lifted witnesses to obtain
translation-invariant reductions, assuming the bucket-coloring claim.
-/

module

public import P.Auxiliary.T.TwoLayerNameExistence

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.PairingNetwork
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {T η : ℕ} {CodeBit Kv : Type}

abbrev LiftIndex (η : ℕ) (Kv : Type) := (Bool × Bool × F × BinaryVector η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev LiftedIndex (η : ℕ) (CodeBit Kv : Type) := BinaryVector η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ LiftIndex η Kv
abbrev BaseIndex (η : ℕ) (CodeBit : Type) := BinaryVector η × (Bool ⊕ CodeBit) ⊕ Bool × (F × BinaryVector η) × Option (Bool × Fin η)
def embedBaseIndex : BaseIndex η CodeBit → LiftedIndex η CodeBit Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def liftedPairData (x : LiftedIndex η CodeBit Kv → F) : Fin 3 → ((F × BinaryVector η) ⊕ F × BinaryVector η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![packPairData (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim centeredMatrixOfCode fun n => centeredMatrixOfCode (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    packPairData (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim centeredMatrixOfCode fun n => centeredMatrixOfCode (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    packPairData (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim centeredMatrixOfCode fun n => centeredMatrixOfCode (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

lemma dependsOnOneCoord_liftedPairData (q p) : DependsOnOneCoord fun x : LiftedIndex η CodeBit Kv → F => liftedPairData x q p := by
  have : Nonempty (LiftedIndex η CodeBit Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine dependsOnOneCoord_packPairData ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .coord3 _
    | exact .const _
    | exact DependsOnOneCoord.dite2 (fun _ => .coord3 _) fun _ => .const _
    | exact fun _ => .coord3 _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .coord3 _])

variable [Fintype CodeBit] [Fintype Kv]

def IsShiftConsistent (G : GeometricPoint2 T η) (y : BinaryVector T × LiftedIndex η CodeBit Kv → F) : Prop := ∀ (s : Bool) (n : F × BinaryVector η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.embedSide s n.2, .inr ((s, false, n), r))

lemma auxSpace_localLiftPair_bound (G : GeometricPoint2 T η) :
    hasSizeBound (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : BinaryVector T × LiftedIndex η CodeBit Kv → F => indicator2 (IsShiftConsistent G y) := by
  refine of_size_le (indicator_forall fun s => indicator_forall fun n => indicator_and
    (indicator_forall fun k => atom_relation (.coord3 _) (.coord3 _) (.coord3 (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (indicator_forall fun r => atom_relation (.coord3 _) (.coord3 _) (.coord3 (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma pairProduct_eq_sum_localLift (G : GeometricPoint2 T η) (m : (NodeSpace T η → Bool ⊕ CodeBit → F) → Bool → NodeSpace T η → BinaryVector η) (ok : ∀ c, hasOppositePairs c → G.withinBounds c (m c))
    (x : BinaryVector T → BinaryVector η × ((Bool ⊕ CodeBit) ⊕ Kv) → F) : globalFlaggedConsistency x = ∑ u : BinaryVector T → LiftIndex η Kv → F,
      (indicator2 ((fun s (p : PureShimura2 T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.boxRowCode2 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          hasOppositePairs fun (j : NodeSpace T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, indicator2 (IsShiftConsistent G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      flaggedConsistencyProduct fun g p => liftedPairData (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [globalFlaggedConsistency, flaggedConsistencyProduct, pair_consistency_indicator_eq fun p : NodeSpace T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, liftedPairData, Matrix.cons_val,
    pairConsistency_packPairData, prod_boolIndicator, indicator_mul, IsShiftConsistent, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : NodeSpace T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : NodeSpace T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → PureShimura2 T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.boxRowCode2 c (m c) s p) (activeFiberValue (GroupAction2 c) (G.boxCoord c (m c) s) v p)
  refine (Carry2.sum_indicator_eq_mul (fun g p => cond p.1.2.1 (G.evalShifted p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : hasOppositePairs c => GeometricPoint2.two_layer_pairing_iff h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.boxRowCode2 c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have hExpEqPow2 : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [hExpEqPow2 s g n r, (w g s n r).trans (hExpEqPow2 ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, hZProp⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, hZProp⟩

lemma liftReduction_of_coloring (hc : BucketColoringClaim) (CodeBit Kv : Type) [Fintype CodeBit] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card CodeBit + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    ExactReduction (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (globalFlaggedConsistency (T := T) (J := BinaryVector η) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Fin 3) (J := (F × BinaryVector η) ⊕ F × BinaryVector η) (CodeBit := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := nonempty_half_split h1
  obtain ⟨m, ok, hm⟩ := G.exists_two_layer_names hc CodeBit (by omega) h2
  have hM := hm (BinaryVector T × BaseIndex η CodeBit) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .coord3 _) fun _ _ _ => .coord3 _
  have hx : card (BaseIndex η CodeBit) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card CodeBit + T ≤ (card CodeBit + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card CodeBit + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card CodeBit)]
  have hApprox := ((hasFamilySizeWithAdvice.basis2 (I := Unit) hT (fun _ => of_size_le hM (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).reindex2
    (embedBaseIndex (Kv := Kv))).mul (hasFamilySizeWithAdvice.of_dist_le2 (translated_product_of_local (auxSpace_localLiftPair_bound (CodeBit := CodeBit) (Kv := Kv) G)))
  refine ⟨LiftIndex η Kv, inferInstance, _, fun y p => liftedPairData y p.1 p.2, ?_, hApprox,
    fun y => (IsSign.indicator2 _).mul (IsSign.abelianProd fun _ => IsSign.indicator2 _), fun p => dependsOnOneCoord_liftedPairData _ _, pairProduct_eq_sum_localLift G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem pairProduct_reduction_main (hc : BucketColoringClaim) (T N : ℕ) (J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hIndexJ : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card CodeBit + T) ^ 8 ≤ 2 ^ T) :
    ExactReduction (100 * N * (card Kv + (card CodeBit + T) ^ 12)) (N * (card CodeBit + T) ^ 10) (100 * N * (card Kv + card CodeBit + T))
      (globalFlaggedConsistency (T := T) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Fin 3) (J := Fin (16 * N)) (CodeBit := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card CodeBit + T = y at h2 ⊢
  have hyLarge : 10 ^ 8 ≤ y := by omega
  have hyLePow : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have hExpEqPow2 : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have hEtaLtT : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (hyLarge.trans hyLePow)])
  have hScaledEtaLeNYEight : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left hyLarge 3)
      _ = _ := by ring
  have H := ((pairProduct_reduction_mono_card (J' := BinaryVector η) (hIndexJ.trans (by simpa using e1.le))).trans
    (liftReduction_of_coloring hc CodeBit Kv hT hExpEqPow2 hEtaLtT.le (hy ▸ hScaledEtaLeNYEight) h2)).trans
    (blockProduct_reduction_mono_card (J' := Fin (16 * N)) (BlockIndex2 := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have hYLePowTwelve : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card CodeBit)]

end
end AuxiliaryTheory.SignedSumProduct.PairingNetwork
