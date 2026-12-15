/- Reading edition
Defines a signed matrix entry with pairwise cancellation lemmas, builds bounded
sign-valued circuits for pair consistency and sorted rows, and characterizes sorting
consistency through existence of a permutation.
-/

module

public import P.Auxiliary.P.PairingInvolutionConsistency

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ J CodeBit Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype CodeBit] [Fintype Kv]
  {s s' : ℕ}
def signedBitFactor (u f : F) : LaurentPoly := if u = 1 then indicator2 (f = 1) else if f = 1 then -1 else 1
private lemma is_sign_sign_matrix (u f : F) : IsSign (signedBitFactor u f) := by unfold signedBitFactor; solve_witt_identities
private lemma sign_matrix_zero_zero : signedBitFactor 0 0 = 1 := by
  unfold signedBitFactor; rw [if_neg (by decide), if_neg (by decide)]
private lemma sign_matrix_zero_add_one (a : F) : signedBitFactor 0 (a + 1) = -signedBitFactor 0 a := by
  have z : (0 : F) ≠ 1 := by decide
  have o : (1 : F) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signedBitFactor, z, o]
lemma involution_pair_cancel {α : Type} {P : α → Prop} {f : α → α} {W : α → LaurentPoly} (e : ∀ a, f (f a) = a)
    (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * indicator2 (P a) + W (f a) * indicator2 (P (f a)) = 0 := by
  by_cases p : P a
  · rw [bool_indicator_of_true p, bool_indicator_of_true (h a p), w a p]; ring
  · rw [bool_indicator_of_false p, bool_indicator_of_false fun q => p (e a ▸ h _ q)]; ring
lemma weighted_sum_single_witness {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → LaurentPoly} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * indicator2 (p b) = indicator2 q := by
  rw [Fintype.sum_eq_single a fun b hb => by simp [h, hb]]; simp [h, w]
lemma exists_signed_consistency_reduction {k : ℕ} (hIndexJ : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → LaurentPoly)
    (r : J × ((Unit ⊕ CodeBit) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A),
    card A ≤ card J * (card Kv + 2 * k + 2) ∧
    hasSizeBound (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, IsSign (L x)) ∧ ∀ x : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F,
      pairConsistencyIndicator x = ∑ a, L (Sum.elim x a) * Deduction2 fun i => Sum.elim x a (r i) := by
  have hEquivFinRoundtrip : ∀ j, binaryEncode (binaryDecode k (Fintype.equivFin J j)) = Fintype.equivFin J j :=
    fun j => binaryEncode_binaryDecode ((Fin.is_lt _).trans_le hIndexJ)
  obtain ⟨e, he, he0⟩ : ∃ e : J → Fin (k + 1) → F, Function.Injective e ∧ ∀ j, e j 0 = 0 :=
    ⟨fun j => Fin.cons 0 (binaryDecode k (Fintype.equivFin J j)), fun i j h =>
      (Fintype.equivFin J).injective <|
      Fin.ext <| by simpa only [Fin.tail_cons, hEquivFinRoundtrip] using congrArg (fun g => binaryEncode (Fin.tail g)) h,
      fun _ => Fin.cons_zero _ _⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, fun y =>
    (∏ j, signedBitFactor 0 (y (.inr (j, .inr (true, 0))) + y (.inr (j, .inr (false, 0))))) *
    indicator2 (∀ j, (∀ v, y (.inr (j, .inl v)) = y (.inl (j, .inl (.inl true))) * y (.inl (j, .inr v))) ∧
      ∀ taggedValue : Bool × Fin (k + 1), (y (.inl (j, .inl (.inl true))) = 1 →
        (y (.inl (j, .inl (.inl false))) = 1 ↔ taggedValue.1 = true) → y (.inr (j, .inr taggedValue)) = e j taggedValue.2) ∧
        (y (.inl (j, .inl (.inl true))) ≠ 1 → y (.inr (j, .inr taggedValue)) = 0)),
    fun w => w.2.elim (fun u => .inl (w.1, .inl (u.map (fun _ => true) id))) fun c => .inr (w.1, c),
    le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; ring),
    ?_, fun y => (IsSign.abelianProd fun _ => is_sign_sign_matrix _ _).mul (IsSign.indicator2 _), fun x => ?_⟩
  · refine (hasSizeBound.mul (prod_uniform fun j => hasSizeBound.val (DependsOnOneCoord.coord3 (.inr (j, .inr (true, 0))))
      (DependsOnOneCoord.coord3 (.inr (j, .inr (false, 0)))) (DependsOnOneCoord.coord3 (.inr (j, .inr (false, 0))))
      (fun u v _ => signedBitFactor 0 (u + v)) fun _ _ _ => is_sign_sign_matrix _ _) (indicator_forall fun j => indicator_and
      (indicator_forall fun v => atom_relation (DependsOnOneCoord.coord3 (.inr (j, .inl v))) (DependsOnOneCoord.coord3 (.inl (j, .inl (.inl true))))
        (DependsOnOneCoord.coord3 (.inl (j, .inr v))) fun m a b => m = a * b)
      (indicator_forall fun taggedValue => atom_relation (DependsOnOneCoord.coord3 (.inl (j, .inl (.inl true))))
        (DependsOnOneCoord.coord3 (.inl (j, .inl (.inl false)))) (DependsOnOneCoord.coord3 (.inr (j, .inr taggedValue)))
        fun a ρ m => (a = 1 → (ρ = 1 ↔ taggedValue.1 = true) → m = e j taggedValue.2) ∧ (a ≠ 1 → m = 0)))).mono
      (le_of_eq (by simp; ring)) fun _ => rfl
  let a := fun j => x (j, .inl (.inl true))
  let o := fun j => x (j, .inl (.inl false))
  let M := sameActiveKey fun j k => x (j, .inl k)
  let W : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → LaurentPoly := fun b =>
    ∏ j, signedBitFactor 0 (b (j, .inr (true, 0)) + b (j, .inr (false, 0)))
  let P : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → Prop := fun b =>
    (∀ j, (∀ v, b (j, .inl v) = a j * x (j, .inr v)) ∧
      ∀ taggedValue : Bool × Fin (k + 1), (a j = 1 →
        (o j = 1 ↔ taggedValue.1) → b (j, .inr taggedValue) = e j taggedValue.2) ∧
        (a j ≠ 1 → b (j, .inr taggedValue) = 0)) ∧
    ∀ i j, (∀ u : Unit ⊕ CodeBit, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) → ∀ w, b (i, w) = b (j, w)
  refine Eq.trans ?_ (Fintype.sum_congr (fun a => W a * indicator2 (P a)) _ fun a =>
    ((congrArg (HMul.hMul (W a)) (indicator_mul _ _)).symm.trans (mul_assoc _ _ _).symm))
  have hU : ∀ i j, (∀ u : Unit ⊕ CodeBit, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) ↔ a i = a j ∧
      ∀ t, x (i, .inl (.inr t)) = x (j, .inl (.inr t)) := fun i j => by simp [Sum.forall, a]
  have fl : ∀ (a c : F) (β : Bool), a ≠ c → ((c = 1 ↔ β) ↔ ¬(a = 1 ↔ β)) := by decide
  have two : ∀ a b c : F, a ≠ b → a ≠ c → b = c := by decide
  have mtr : ∀ i j l, M i j → M i l →
      M j l :=
    fun i j l m m' => ⟨m.2.1, m'.2.1, fun t => (m.2.2 t).symm.trans (m'.2.2 t)⟩
  have hRowsEqOfM : ∀ b, P b → ∀ i j, M i j → ∀ w, b (i, w) = b (j, w) :=
    fun b hb i j m => hb.2 i j ((hU i j).2 ⟨m.1.trans m.2.1.symm, m.2.2⟩)
  have own : ∀ b, P b → ∀ j, a j = 1 → ∀ (β : Bool) t,
      (o j = 1 ↔ β) → b (j, .inr (β, t)) = e j t :=
    fun b hb j h β t hβ => ((hb.1 j).2 (β, t)).1 h hβ
  have hEqOfMOfOutputEq : ∀ b, P b → ∀ i j, M i j →
      o i = o j → i = j :=
    fun b hb i j m hr => he (funext fun t => by
      rw [← own b hb i m.1 (decide (o i = 1)) t (by simp), hRowsEqOfM b hb i j m,
        own b hb j m.2.1 (decide (o i = 1)) t (by simp [hr])])
  rw [pairConsistencyIndicator]
  by_cases H : ∀ i, a i = 1 → ∃ μ, M i μ ∧
      o i ≠ o μ
  · choose! μ hμ using H
    obtain ⟨a0, hm, hn⟩ : ∃ a0 : J × (Kv ⊕ Bool × Fin (k + 1)) → F,
        (∀ j v, a0 (j, .inl v) = a j * x (j, .inr v)) ∧ ∀ j β t,
        a0 (j, .inr (β, t)) = if a j = 1 then
          (if (o j = 1 ↔ β) then e j t else e (μ j) t) else 0 :=
      ⟨fun w => w.2.elim (fun v => a w.1 * x (w.1, .inr v)) fun taggedValue =>
        if a w.1 = 1 then (if (o w.1 = 1 ↔ taggedValue.1)
          then e w.1 taggedValue.2 else e (μ w.1) taggedValue.2) else 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
    symm
    refine weighted_sum_single_witness a0 ?_ fun b => ?_
    · exact prod_eq_one fun j _ => by rw [hn, hn]; split_ifs <;> simp [he0, sign_matrix_zero_zero]
    constructor
    · intro hb
      have other : ∀ i j, M i j →
          o i ≠ o j → j = μ i :=
        fun i j m hr => hEqOfMOfOutputEq b hb j (μ i) (mtr i j (μ i) m (hμ i m.1).1) (two _ _ _ hr (hμ i m.1).2)
      refine ⟨funext fun ⟨j, w⟩ => ?_, fun i h => ⟨μ i, (hμ i h).1, (hμ i h).2, fun l m => ?_⟩,
        fun i j m v => ?_⟩
      · rcases w with v | ⟨β, t⟩
        · rw [hm]; exact (hb.1 j).1 v
        · rw [hn]; split_ifs with h1 h2
          · exact own b hb j h1 β t h2
          · rw [hRowsEqOfM b hb j (μ j) (hμ j h1).1]
            exact own b hb _ (hμ j h1).1.2.1 β t ((fl _ _ β (hμ j h1).2).2 h2)
          · exact ((hb.1 j).2 (β, t)).2 h1
      · by_cases hr : o i = o l
        · exact .inl (hEqOfMOfOutputEq b hb i l m hr).symm
        · exact .inr (other i l m hr)
      · have := hRowsEqOfM b hb i j m (.inl v)
        have m1 : a i = 1 := m.1
        have hAjEqOne : a j = 1 := m.2.1
        rw [(hb.1 i).1, (hb.1 j).1, m1, hAjEqOne, one_mul, one_mul] at this; exact this
    · rintro ⟨rfl, hWitness, hMatchingSpec⟩
      have uniq : ∀ i l, M i l → l = i ∨ l = μ i := fun i l m => by
        obtain ⟨j, -, -, hPartnerCases⟩ := hWitness i m.1
        rcases hPartnerCases (μ i) (hμ i m.1).1 with h | h
        · exact absurd (congrArg o h.symm) (hμ i m.1).2
        · rw [h]; exact hPartnerCases l m
      refine ⟨fun j => ⟨hm j, fun ⟨β, t⟩ => ⟨fun h1 h2 => by rw [hn, if_pos h1, if_pos h2],
        fun h1 => by rw [hn, if_neg h1]⟩⟩, fun i j hij => ?_⟩
      obtain ⟨ha, hTagSpec⟩ := (hU i j).1 hij
      rintro (v | ⟨β, t⟩)
      · rw [hm, hm, ha]
        rcases zmod2_eq_zero_or_one (a j) with h | h
        · rw [h, zero_mul, zero_mul]
        · rw [hMatchingSpec i j ⟨ha.trans h, h, hTagSpec⟩ v]
      · rw [hn, hn, ha]
        by_cases h : a j = 1
        · rw [if_pos h, if_pos h]
          have m : M i j := ⟨ha.trans h, h, hTagSpec⟩
          rcases uniq i j m with rfl | hj
          · rfl
          rcases uniq j i (mtr i j i m ⟨m.1, m.1, fun _ => rfl⟩) with rfl | hi
          · rfl
          have hr : o i ≠ o j := by
            rw [hj]; exact (hμ i m.1).2
          rw [← hj, ← hi]
          by_cases hA : (o i = 1 ↔ β)
          · rw [if_pos hA, if_neg fun hB => (fl _ _ β hr).1 hB hA]
          · rw [if_neg hA, if_pos ((fl _ _ β hr).2 hA)]
        · rw [if_neg h, if_neg h]
  · push_neg at H
    obtain ⟨i, hi, hno⟩ := H
    have hMRefl : M i i := ⟨hi, hi, fun _ => rfl⟩
    refine (bool_indicator_of_false ?_).trans ?_
    · rintro ⟨hWitness, -⟩; obtain ⟨j, m, r, -⟩ := hWitness i hi; exact r (hno j m)
    obtain ⟨δ, hDeltaInlZero, hDeltaSpec⟩ : ∃ δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F, (∀ j v, δ (j, .inl v) = 0) ∧
        ∀ j β t, δ (j, .inr (β, t)) = if M i j ∧
          ¬(o i = 1 ↔ β) ∧ t = 0 then 1 else 0 :=
      ⟨fun w => w.2.elim (fun _ => 0) fun taggedValue => if M i w.1 ∧
        ¬(o i = 1 ↔ taggedValue.1) ∧ taggedValue.2 = 0 then 1 else 0,
        fun _ _ => rfl, fun _ _ _ => rfl⟩
    have cls : ∀ b, P b → ∀ j, M i j → j = i :=
      fun b hb j m => (hEqOfMOfOutputEq b hb i j m (hno j m)).symm
    have hP : ∀ b, P b → P (b + δ) := fun b hb =>
      ⟨fun j => ⟨fun v => by rw [Pi.add_apply, hDeltaInlZero, add_zero]; exact (hb.1 j).1 v,
        fun ⟨β, t⟩ => ⟨fun h1 h2 => by
          rw [Pi.add_apply, hDeltaSpec, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).1 h1 h2
          · exact fun c => c.2.1 (by rwa [hno j c.1]),
        fun h1 => by
          rw [Pi.add_apply, hDeltaSpec, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).2 h1
          · exact fun c => h1 c.1.2.1⟩⟩,
      fun i' j' hij w => by
        obtain ⟨ha, hTagSpec⟩ := (hU i' j').1 hij
        have hm : M i i' ↔ M i j' :=
          ⟨fun m => ⟨m.1, ha.symm.trans m.2.1, fun t => (m.2.2 t).trans (hTagSpec t)⟩,
           fun m => ⟨m.1, ha.trans m.2.1, fun t => (m.2.2 t).trans (hTagSpec t).symm⟩⟩
        rcases w with v | ⟨β, t⟩
        · rw [Pi.add_apply, Pi.add_apply, hDeltaInlZero, hDeltaInlZero, hb.2 i' j' hij]
        · rw [Pi.add_apply, Pi.add_apply, hDeltaSpec, hDeltaSpec, hb.2 i' j' hij, hm]⟩
    have hW : ∀ b, P b → W (b + δ) = -W b := fun b hb => by
      have hd : ∀ j, j ≠ i → ∀ β, δ (j, .inr (β, 0)) = 0 := fun j hj β => by
        rw [hDeltaSpec, if_neg]; exact fun c => hj (cls b hb j c.1)
      have hdi : δ (i, .inr (true, 0)) + δ (i, .inr (false, 0)) = 1 := by
        have z : (0 : F) ≠ 1 := by decide
        rw [hDeltaSpec, hDeltaSpec]; rcases zmod2_eq_zero_or_one (o i) with h | h <;> simp [h, hMRefl, z]
      show ∏ j, _ = -∏ j, _
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ← neg_mul]
      congr 1
      · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, hdi, sign_matrix_zero_add_one]
      · exact prod_congr rfl fun j hj => by
          rw [Pi.add_apply, Pi.add_apply, hd j (ne_of_mem_erase hj), hd j (ne_of_mem_erase hj),
            add_zero, add_zero]
    have hAddSelfZero : ∀ a : F, a + a = 0 := by decide
    have hgg : ∀ b : J × (Kv ⊕ Bool × Fin (k + 1)) → F, b + δ + δ = b := fun b => funext fun w => by
      rw [Pi.add_apply, Pi.add_apply, add_assoc, hAddSelfZero, add_zero]
    symm
    refine sum_ninvolution (fun b => b + δ) (fun b => involution_pair_cancel (f := fun b => b + δ) hgg hP hW b)
      (fun b _ h => ?_) (fun _ => mem_univ _) hgg
    have := congrFun h (i, .inr (decide (o i ≠ 1), 0))
    rw [Pi.add_apply, hDeltaSpec, if_pos] at this
    · simp at this
    · exact ⟨hMRefl, by simp, rfl⟩
lemma deduction_cost_bound {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    hasSizeBound (1000 * card J * (card CodeBit + card Kv + 1) * (σ + 1) ^ 2)
      (Deduction2 (J := J) (CodeBit := CodeBit) (Kv := Kv)) :=
  congr_fun2 (consistency_rule _ J CodeBit Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h
    (fun _ _ => DependsOnOneCoord.coord3 _) fun _ _ => DependsOnOneCoord.coord3 _) fun x => by simp only [Deduction2, funext_iff]
variable {N k τ v b : ℕ}
lemma flagged_consistency_cost_bound (hIndexJ : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card CodeBit + card Kv + 2 * k + 4 ≤ b) :
    hasSizeBound (1002 * (N * b * (k + 1) ^ 2)) (pairConsistencyIndicator (J := J) (CodeBit := CodeBit) (Kv := Kv)) := by
  obtain ⟨A, _, L, r, hA, hL, -, e⟩ := exists_signed_consistency_reduction (CodeBit := CodeBit) (Kv := Kv) (hIndexJ.trans hN)
  refine of_size_le (congr_fun2 (sum_aux_vars (hL.mul (reindex_vars (deduction_cost_bound (CodeBit := Unit ⊕ CodeBit)
    (Kv := Kv ⊕ Bool × Fin (k + 1)) (hIndexJ.trans hN)) r))) e) ?_
  have h1 := Nat.mul_le_mul_right ((k + 1) ^ 2) (Nat.mul_le_mul hIndexJ hb)
  have h2 : N * b ≤ N * b * (k + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at *
  nlinarith

def sortedRowsIndicator {n h : ℕ} (equivC : Fin h → Kv) (z : Bool × Fin n × Kv → F) : LaurentPoly :=
  indicator2 (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => binaryEncode fun b => z (false, q, equivC b)) p, i))
private lemma mul_add_lt_mul_add_iff {a b x y M : ℕ} (hx : x < M) (hy : y < M) :
    a * M + x < b * M + y ↔ a < b ∨ a = b ∧ x < y := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := Nat.mul_le_mul_right M (show a + 1 ≤ b from h)
    simp only [h, true_or, iff_true]; nlinarith
  · simp
  · have := Nat.mul_le_mul_right M (show b + 1 ≤ a from h)
    simp only [h.not_gt, h.ne', false_or, false_and, iff_false, not_lt]; nlinarith
private lemma sort_consistency_iff_exists_perm {N : ℕ} {V : Type} (hN : N ≤ 2 ^ τ) (T : Bool × Fin N → Fin τ → F)
    (hT : ∀ q, T (false, q) = binaryDecode τ q) (v : Bool × Fin N → V → F) :
    (hasOppositePairs (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) ∧
      ∀ i j, sameActiveKey (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) i j →
        ∀ k, v i k = v j k) ↔
    ∃ σ : Fin N ≃ Fin N, ∀ p, T (true, p) = binaryDecode τ (σ p) ∧ v (true, p) = v (false, σ p) := by
  have hWitness : ∀ q q' : Fin N, binaryDecode τ q = binaryDecode τ q' ↔ q = q' := fun q q' =>
    ⟨fun e => Fin.ext (by rw [← binaryEncode_binaryDecode (q.2.trans_le hN), e, binaryEncode_binaryDecode (q'.2.trans_le hN)]),
      fun e => e ▸ rfl⟩
  have hR : ∀ i j : Bool × Fin N, (cond i.1 (1 : F) 0 = cond j.1 1 0) ↔ i.1 = j.1 := by
    rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> simp
  have hM : ∀ i j, (∀ k, T i k = T j k) ↔ T i = T j := fun i j => funext_iff.symm
  simp only [hasOppositePairs, sameActiveKey, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, true_and, true_implies,
    ne_eq, hR, hM]
  constructor
  · rintro ⟨h, e⟩
    choose g hg using fun p => h (true, p)
    have hg1 : ∀ p, g p = (false, (g p).2) := fun p => Prod.ext (by simpa using (hg p).2.1) rfl
    have inj : Function.Injective fun p => (g p).2 := fun p p' (h' : (g p).2 = (g p').2) => by
      have := ((hg p).2.2 (true, p') (by rw [(hg p).1, (hg p').1, hg1 p, hg1 p', h'])).resolve_right
        fun c => (hg p).2.1 (by rw [← c])
      exact (Prod.ext_iff.1 this).2.symm
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun p => ?_⟩
    have t : T (true, p) = T (false, (g p).2) := (hg p).1.trans (congrArg T (hg1 p))
    exact ⟨t.trans (hT _), by first | exact e _ _ t | exact funext (e _ _ t)⟩
  · rintro ⟨σ, hσ⟩
    have hG : ∀ j, T j = binaryDecode τ (cond j.1 (σ j.2) j.2) := by
      rintro ⟨(_ | _), q⟩; exacts [hT q, (hσ q).1]
    simp only [hG, hWitness]
    refine ⟨fun i => ⟨(!i.1, cond i.1 (σ i.2) (σ.symm i.2)), ?_⟩, ?_⟩
    · rcases i with ⟨(_ | _), q⟩ <;> refine ⟨by simp, by simp, ?_⟩ <;> rintro ⟨(_ | _), q'⟩ h <;>
        simp_all [σ.injective.eq_iff, Equiv.eq_symm_apply]
    · rintro ⟨(_ | _), x⟩ ⟨(_ | _), y⟩ h <;> intros <;> simp only [cond_true, cond_false, hWitness] at h
      · rw [h]
      · rw [h, (hσ y).2]
      · rw [← h, (hσ x).2]
      · rw [σ.injective h]
lemma exists_signed_sort_reduction {n h : ℕ} (equivC : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → LaurentPoly)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, DependsOnOneCoord (r · i)) ∧
    hasSizeBound (n * (5 * (h + τ) + 3)) L ∧ (∀ x, IsSign (L x)) ∧
    ∀ z, sortedRowsIndicator (n := n + 1) equivC z = ∑ a, L (Sum.elim z a) * pairConsistencyIndicator (r (Sum.elim z a)) := by
  haveI : Nonempty (Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ) :=
    ⟨.inl (true, 0, Classical.arbitrary Kv)⟩
  refine ⟨fun y => indicator2 (∀ p : Fin n, binaryEncode (fun b => y (.inl (true, p.castSucc, equivC b))) * 2 ^ τ +
      binaryEncode (fun t => y (.inr (p.castSucc, t))) <
      binaryEncode (fun b => y (.inl (true, p.succ, equivC b))) * 2 ^ τ + binaryEncode (fun t => y (.inr (p.succ, t)))),
    fun y inputPair => Sum.elim (Sum.elim (fun b => cond b 1 (cond inputPair.1.1 1 0))
      fun t => cond inputPair.1.1 (y (.inr (inputPair.1.2, t))) (binaryDecode τ inputPair.1.2 t))
      (fun i => y (.inl (inputPair.1.1, inputPair.1.2, i))) inputPair.2,
    ?_, of_size_le (indicator_forall fun p => hasSizeBound.concat_binary_lt (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _)
      (fun _ => DependsOnOneCoord.coord3 _)) (by simp), fun _ => IsSign.indicator2 _, fun z => ?_⟩
  · rintro ⟨⟨(_ | _), p⟩, ((_ | _) | t) | i⟩ <;> first | exact DependsOnOneCoord.const _ | exact DependsOnOneCoord.coord3 _
  have hq : ∀ q : Fin (n + 1), (q : ℕ) < 2 ^ τ := fun q => q.2.trans_le hn
  have hWitness : ∀ q : Fin (n + 1), binaryEncode (binaryDecode τ q) = q := fun q => binaryEncode_binaryDecode (hq q)
  simp only [sortedRowsIndicator, pairConsistencyIndicator, indicator_mul, Sum.elim_inl, Sum.elim_inr]
  symm
  refine Carry2.sum_indicator_eq_mul
    (fun pt => binaryDecode τ (Tuple.sort (fun q => binaryEncode fun b => z (false, q, equivC b)) pt.1) pt.2)
    fun a => ?_
  rw [sort_consistency_iff_exists_perm hn (fun j t => cond j.1 (a (j.2, t)) (binaryDecode τ j.2 t)) (fun _ => rfl)
    fun j k => z (j.1, j.2, k)]
  constructor
  · rintro ⟨hl, σ, hσ⟩
    have hk : ∀ p, (binaryEncode fun b => z (true, p, equivC b)) = binaryEncode fun b => z (false, σ p, equivC b) :=
      fun p => congrArg binaryEncode (funext fun b => congrFun (hσ p).2 (equivC b))
    have ht : ∀ p, (binaryEncode fun t => a (p, t)) = σ p := fun p => by
      rw [show (fun t => a (p, t)) = binaryDecode τ (σ p) from (hσ p).1, hWitness]
    obtain rfl : σ = Tuple.sort (fun q => binaryEncode fun b => z (false, q, equivC b)) :=
      Tuple.eq_sort_iff'.2 (Fin.strictMono_iff_lt_succ.2 fun p =>
      Prod.Lex.toLex_lt_toLex.2 (by
        have := hl p; rw [hk, hk, ht, ht, mul_add_lt_mul_add_iff (hq _) (hq _)] at this; exact this))
    exact ⟨funext fun pt => congrFun (hσ pt.1).1 pt.2, fun p i => congrFun (hσ p).2 i⟩
  · rintro ⟨rfl, hs⟩
    refine ⟨fun p => ?_, Tuple.sort (fun q => binaryEncode fun b => z (false, q, equivC b)),
      fun p => ⟨rfl, funext (hs p)⟩⟩
    have hk : ∀ p, (binaryEncode fun b => z (true, p, equivC b)) =
        binaryEncode fun b => z (false, Tuple.sort (fun q => binaryEncode fun b => z (false, q, equivC b)) p, equivC b) :=
      fun p => congrArg binaryEncode (funext fun b => hs p (equivC b))
    dsimp only
    rw [hk, hk, hWitness, hWitness, mul_add_lt_mul_add_iff (hq _) (hq _)]
    exact Prod.Lex.toLex_lt_toLex.1
      ((Tuple.eq_sort_iff' (f := fun q => binaryEncode fun b => z (false, q, equivC b))).1 rfl
      Fin.castSucc_lt_succ)
lemma exists_sort_reduction {n h : ℕ} (equivC : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → LaurentPoly)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, DependsOnOneCoord (r · i)) ∧ hasSizeBound (n * (5 * (h + τ) + 3)) L ∧
    ∀ z, sortedRowsIndicator (n := n + 1) equivC z = ∑ a, L (Sum.elim z a) * pairConsistencyIndicator (r (Sum.elim z a)) := by
  obtain ⟨L, r, h1, h2, -, h3⟩ := exists_signed_sort_reduction equivC hn; exact ⟨L, r, h1, h2, h3⟩

end
end AuxiliaryTheory.SignedSumProduct
