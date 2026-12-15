/- Reading edition
Builds lifted index types and a local lift constraint, then reduces the global flagged
pair-consistency product to a lifted product under coloring and size hypotheses with
explicit cost bounds.
-/

module
public import P.Auxiliary.P.PairingNetworkLayoutRealization

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.MainStep2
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

private lemma dependsOnOneCoord_ite {ι : Type} {c : Prop} [Decidable c] {f g : (ι → F) → F} (hf : DependsOnOneCoord f) (hg : DependsOnOneCoord g) :
    DependsOnOneCoord fun x => if c then f x else g x := by
  by_cases h : c <;> simpa [h]

lemma dependsOnOneCoord_liftedPairData (q p) : DependsOnOneCoord fun x : LiftedIndex η CodeBit Kv → F => liftedPairData x q p := by
  have : Nonempty (LiftedIndex η CodeBit Kv) := ⟨.inl (0, .inl (.inl true))⟩
  fin_cases q <;> refine dependsOnOneCoord_packPairData (fun n => ?_) (fun n => ?_) (fun n k => ?_) (fun n k => ?_) p <;>
    rcases n with n | n <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    first
    | exact DependsOnOneCoord.coord3 _
    | exact DependsOnOneCoord.const _
    | exact dependsOnOneCoord_ite (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.const _)
    | (cases k <;> first | exact DependsOnOneCoord.coord3 _ | exact DependsOnOneCoord.const _)

variable [Fintype CodeBit] [Fintype Kv]

def IsShiftConsistent (G : GeometricPoint2 T η) (y : BinaryVector T × LiftedIndex η CodeBit Kv → F) : Prop := ∀ (s : Bool) (n : F × BinaryVector η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.embedSide s n.2, .inr ((s, false, n), r))

lemma auxSpace_localLiftPair_bound (G : GeometricPoint2 T η) :
    hasSizeBound (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : BinaryVector T × LiftedIndex η CodeBit Kv → F => indicator2 (IsShiftConsistent G y) := by
  have h (j : Bool × F × BinaryVector η) := indicator_and
    (indicator_forall fun k : Kv => atom_relation (DependsOnOneCoord.coord3 (ι := BinaryVector T × LiftedIndex η CodeBit Kv) (0, .inr ((j.1, false, j.2), .inl none)))
      (DependsOnOneCoord.coord3 (0, .inr ((j.1, false, j.2), .inr k))) (DependsOnOneCoord.coord3 (0, .inr ((j.1, false, j.2), .inl none)))
      fun a b _ => a ≠ 1 → b = 0)
    (indicator_forall fun r : Option (Bool × Fin η) ⊕ Kv =>
      atom_relation (DependsOnOneCoord.coord3 (ι := BinaryVector T × LiftedIndex η CodeBit Kv) (0, .inr ((j.1, true, j.2), r)))
        (DependsOnOneCoord.coord3 (G.embedSide j.1 j.2.2, .inr ((j.1, false, j.2), r))) (DependsOnOneCoord.coord3 (0, .inr ((j.1, true, j.2), r)))
        fun a b _ => a = b)
  refine (indicator_forall h).mono (le_of_eq ?_) fun y => ?_
  · simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, ZMod.card]
    ring
  · simp only [IsShiftConsistent, Prod.forall]

lemma pairProduct_eq_sum_localLift (G : GeometricPoint2 T η) (m : (NodeSpace T η → Bool ⊕ CodeBit → F) → Bool → NodeSpace T η → BinaryVector η) (ok : ∀ c, hasOppositePairs c → G.withinBounds c (m c))
    (x : BinaryVector T → BinaryVector η × ((Bool ⊕ CodeBit) ⊕ Kv) → F) : globalFlaggedConsistency x = ∑ u : BinaryVector T → LiftIndex η Kv → F,
      (indicator2 ((fun s (p : PureShimura2 T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.boxRowCode2 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          hasOppositePairs fun (j : NodeSpace T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, indicator2 (IsShiftConsistent G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      flaggedConsistencyProduct fun g p => liftedPairData (Sum.elim (x g) (u g)) p.1 p.2 := by
  rw [globalFlaggedConsistency, pair_consistency_indicator_eq]
  simp only [flaggedConsistencyProduct, Fin.prod_univ_three, liftedPairData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pairConsistency_packPairData, prod_boolIndicator, ← bool_indicator_and, Sum.elim_inl, Sum.elim_inr]
  let c : NodeSpace T η → Bool ⊕ CodeBit → F := fun j t => x j.1 (j.2, .inl t)
  let v : NodeSpace T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → PureShimura2 T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.boxRowCode2 c (m c) s p) (activeFiberValue (GroupAction2 c) (G.boxCoord c (m c) s) v p)
  let u₀ : BinaryVector T → LiftIndex η Kv → F := fun g q =>
    cond q.1.2.1 (G.evalShifted q.1.1 (full q.1.1) g q.1.2.2) (full q.1.1 (g, q.1.2.2)) q.2
  refine (Carry2.sum_indicator_eq_mul u₀ fun u => ?_).symm
  constructor
  · rintro ⟨⟨⟨hCode, hMem35⟩, hw⟩, hp⟩
    have hc : ∀ s g n t, u g ((s, false, n), .inl t) = G.boxRowCode2 c (m c) s (g, n) t := fun s g n t =>
      congrFun (congrFun (congrFun hCode s) (g, n)) t
    have hr : ∀ s g n r, u g ((s, true, n), r) = u (g + G.embedSide s n.2) ((s, false, n), r) := fun s g n r => by
      simpa only [add_zero, Sum.elim_inr] using (hw g s n).2 r
    have h0 : ∀ s g n k, G.boxRowCode2 c (m c) s (g, n) none ≠ 1 → u g ((s, false, n), .inr k) = 0 := fun s g n k h => by
      have := (hw g s n).1 k
      simp only [add_zero, Sum.elim_inr, hc] at this
      exact this h
    have key := (GeometricPoint2.two_layer_pairing_iff hMem35 (ok c hMem35) v fun s p k => u p.1 ((s, false, p.2), .inr k)).1
      ⟨fun s p h => funext fun k => h0 s p.1 p.2 k h, fun g => ?_, fun g => ?_, fun g => ?_⟩
    rotate_left
    · have := (hp g).1.1
      simp only [hc] at this
      exact this
    · have := (hp g).1.2
      simp only [hr, hc] at this
      exact this
    · have := (hp g).2
      simp only [hr, hc] at this
      exact this
    refine ⟨funext fun g => funext fun q => ?_, hMem35, key.2⟩
    obtain ⟨⟨s, b, n⟩, r⟩ := q
    have e : ∀ g, u g ((s, false, n), r) = full s (g, n) r := fun g => by
      rcases r with t | k
      · exact hc s g n t
      · exact congrFun (congrFun (key.1 s) (g, n)) k
    cases b
    · exact e g
    · rw [hr]
      exact e _
  · rintro ⟨rfl, hMem35, hmt⟩
    obtain ⟨h0, h1, h2, h3⟩ :=
      (GeometricPoint2.two_layer_pairing_iff hMem35 (ok c hMem35) v fun s => activeFiberValue (GroupAction2 c) (G.boxCoord c (m c) s) v).2 ⟨fun _ => rfl, hmt⟩
    refine ⟨⟨⟨rfl, hMem35⟩, fun g s n => ⟨fun k h => ?_, fun r => ?_⟩⟩, fun g => ⟨⟨h1 g, h2 g⟩, h3 g⟩⟩
    · simp only [add_zero, Sum.elim_inr] at h ⊢
      exact congrFun (h0 s (g, n) h) k
    · simp only [add_zero, Sum.elim_inr]
      rfl

lemma liftReduction_of_coloring (hc : BucketColoringClaim) (CodeBit Kv : Type) [Fintype CodeBit] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card CodeBit + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    ExactReduction (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (globalFlaggedConsistency (T := T) (J := BinaryVector η) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Fin 3) (J := (F × BinaryVector η) ⊕ F × BinaryVector η) (CodeBit := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := nonempty_half_split h1
  obtain ⟨m, hm, hpc⟩ := G.exists_two_layer_names hc CodeBit (by omega) h2
  have hy : card CodeBit + T ≤ (card CodeBit + T) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hK : card (BaseIndex η CodeBit) < x := calc
    card (BaseIndex η CodeBit) = 2 ^ η * (2 + card CodeBit + 4 * (2 * η + 1)) := by
      simp [BaseIndex, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
      ring
    _ ≤ 2 ^ η * (15 * (card CodeBit + T)) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ η * (10 ^ 16 * (card CodeBit + T) ^ 5) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hy)) (by positivity)
    _ = 10 ^ 16 * 2 ^ η * (card CodeBit + T) ^ 5 := by ring
    _ ≤ x := h3
  have hle : 10 ^ 16 * (2 ^ T * 2 ^ η) * (card CodeBit + T) ^ 5 ≤ x * 2 ^ T := by
    rw [show 10 ^ 16 * (2 ^ T * 2 ^ η) * (card CodeBit + T) ^ 5 = 2 ^ T * (10 ^ 16 * 2 ^ η * (card CodeBit + T) ^ 5) by ring,
      mul_comm x]
    exact Nat.mul_le_mul_left _ h3
  have hCode := hpc (BinaryVector T × BaseIndex η CodeBit) (fun z j t => z (j.1, .inl (j.2, t)))
    (fun z s p t => z (p.1, .inr (s, p.2, t))) (fun _ _ => DependsOnOneCoord.coord3 _) (fun _ _ _ => DependsOnOneCoord.coord3 _)
  refine ⟨LiftIndex η Kv, inferInstance, fun y : BinaryVector T → LiftedIndex η CodeBit Kv → F =>
      indicator2 ((fun s (p : PureShimura2 T η) t => y p.1 (.inr ((s, false, p.2), .inl t))) =
              G.boxRowCode2 (fun j t => y j.1 (.inl (j.2, .inl t))) (m fun j t => y j.1 (.inl (j.2, .inl t))) ∧
        hasOppositePairs fun (j : NodeSpace T η) t => y j.1 (.inl (j.2, .inl t))) * ∏ g, indicator2 (IsShiftConsistent G fun p => y (g + p.1) p.2),
    fun y p => liftedPairData y p.1 p.2, le_of_eq ?_, ?_, fun y => (IsSign.indicator2 _).mul (IsSign.abelianProd fun _ => IsSign.indicator2 _),
    fun _ => dependsOnOneCoord_liftedPairData _ _, fun y => pairProduct_eq_sum_localLift G m hm y⟩
  · simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
    ring
  · exact ((hasFamilySizeWithAdvice.basis2 hT (fun _ => of_size_le hCode hle) hK h4).reindex2 embedBaseIndex).mul (hasFamilySizeWithAdvice.of_dist_le2 (translated_product_of_local (auxSpace_localLiftPair_bound G)))

theorem pairProduct_reduction_main (hc : BucketColoringClaim) (T N : ℕ) (J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hIndexJ : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card CodeBit + T) ^ 8 ≤ 2 ^ T) :
    ExactReduction (100 * N * (card Kv + (card CodeBit + T) ^ 12)) (N * (card CodeBit + T) ^ 10) (100 * N * (card Kv + card CodeBit + T))
      (globalFlaggedConsistency (T := T) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Fin 3) (J := Fin (16 * N)) (CodeBit := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := le_trans Nat.one_le_two_pow h1
  have hFourLeCardAddTPow : 4 ≤ (card CodeBit + T) ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hA1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hA2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    omega
  have hHalfTSuccLeLogSucc : T / 2 + 1 ≤ Nat.log 2 N + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega
  have hLogSuccLtT : Nat.log 2 N + 1 < T := by
    have h4 : N * 4 ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ hFourLeCardAddTPow) h2
    have e : 2 ^ T = 2 ^ (T - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : N ≠ 0) (show N < 2 ^ (T - 1) by omega)
    omega
  generalize Nat.log 2 N + 1 = η at hA1 hA2 hHalfTSuccLeLogSucc hLogSuccLtT
  set y := card CodeBit + T with hy
  have hTLeY : T ≤ y := by omega
  have hx3 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 := calc
    10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
    _ = N * (2 * 10 ^ 16) * y ^ 5 := by ring
    _ ≤ N * y ^ 3 * y ^ 5 := by
      gcongr
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ^ 8 ≤ y) 3)
    _ = N * y ^ 8 := by ring
  refine ExactReduction.mono (((pairProduct_reduction_mono_card ?_).trans (liftReduction_of_coloring hc CodeBit Kv hT hHalfTSuccLeLogSucc hLogSuccLtT.le hx3 h2)).trans (blockProduct_reduction_mono_card ?_ ?_)) ?_ ?_ ?_
  · simp [ZMod.card]
    omega
  · simp [ZMod.card]
    omega
  · simp
    omega
  · have e1 : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := calc
      N * y ^ 8 * T ^ 4 ≤ N * y ^ 8 * y ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTLeY 4)
      _ = N * y ^ 12 := by ring
    have e2 : 4 * 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 4 * (2 * N) * (2 * card Kv + 2 * T + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have hNTLeNYPow : N * T ≤ N * y ^ 12 := Nat.mul_le_mul_left _ (le_trans hTLeY (Nat.le_self_pow (by norm_num) _))
    have hNLeNYPow : N ≤ N * y ^ 12 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · simp only [zero_add, add_zero]
    calc N * y ^ 8 * T ^ 2 ≤ N * y ^ 8 * y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTLeY 2)
      _ = N * y ^ 10 := by ring
  · have hEtaTermLeNTTerm : 8 * 2 ^ η * (2 * η + 1 + card Kv) ≤ 8 * (2 * N) * (2 * T + 1 + card Kv) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have hNLeNT : N ≤ N * T := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

end
end AuxiliaryTheory.SignedSumProduct.MainStep2
