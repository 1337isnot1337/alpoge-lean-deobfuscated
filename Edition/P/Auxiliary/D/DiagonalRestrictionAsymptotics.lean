/- Reading edition
Defines restriction up to a diagonal of size J and proves closure under products and
powers. Shows valuation dominance yields restrictions of tensor powers with subexponential
diagonal size.
-/

module

public import P.Auxiliary.B.BasicPropertiesOfTensorValuations
import Q.Analytic.A.AsymptoticTensorRestrictionDecomposition

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory.FirstMomentExtension

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def RestrictsWithDiagonal (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  RatRestricts S (tensor2 (diagonalIndicator (A := Fin J) univ) T)

theorem RestrictsWithDiagonal.of_card_eq {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RatRestricts S (tensor2 (diagonalIndicator (A := A) univ) T)) :
    RestrictsWithDiagonal J S T := by
  let e := Fintype.equivFinOfCardEq hA
  exact h.trans (RatRestricts.sub' (fun _ z => (e z.1, z.2)) fun _ => by simp [tensor2, diagonalIndicator])

theorem RestrictsWithDiagonal.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h' : RatRestricts S' S) (h : RestrictsWithDiagonal J S T) : RestrictsWithDiagonal J S' T := h'.trans h

theorem RestrictsWithDiagonal.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : RestrictsWithDiagonal J S T) (h' : RatRestricts T T') : RestrictsWithDiagonal J S T' := h.trans ((RatRestricts.refl2 _).tensor2 h')

protected theorem RestrictsWithDiagonal.tensor2 {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : RestrictsWithDiagonal J S T) (h' : RestrictsWithDiagonal J' S' T') :
    RestrictsWithDiagonal (J * J') (tensor2 S S') (tensor2 T T') := by
  refine RestrictsWithDiagonal.of_card_eq (A := Fin J × Fin J') (by simp) <| (RatRestricts.tensor2 h h').trans <|
    RatRestricts.trans ?_ ((tensor_diagonal univ).1.upper_companion.tensor2 (RatRestricts.refl2 (tensor2 T T')))
  exact RatRestricts.sub' (fun v (z : (Fin J × Y v) × Fin J' × Y' v) => ((z.1.1, z.2.1), z.1.2, z.2.2))
    fun _ => by simp only [tensor2]; ring

protected theorem RestrictsWithDiagonal.scale2 {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RestrictsWithDiagonal J S T)
    (n : ℕ) : RestrictsWithDiagonal (J ^ n) (scale2 n S) (scale2 n T) :=
  RestrictsWithDiagonal.of_card_eq (A := Fin n → Fin J) (by simp) <| (RatRestricts.scale2 h n).trans <|
    (tensorPow_tensor _ _ n).1.upper_companion.trans ((tensorPow_diagonal univ n).1.upper_companion.tensor2 (RatRestricts.refl2 _))

theorem RestrictsWithDiagonal.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    RestrictsWithDiagonal (Fintype.card (∀ v, X v)) S T := by
  classical
  refine RestrictsWithDiagonal.of_card_eq rfl <| (RatRestricts.scaleParameter S id fun x _ => ⟨x, rfl⟩).trans <|
    RatRestricts.trans ?_ ((RatRestricts.refl2 _).tensor2 (RatRestricts.prod_coeff_dominated (fun _ (_ : Unit) => 1) hT))
  exact RatRestricts.sub' (fun _ a => (a, ())) fun _ => by simp [tensor2]

theorem restricts_push_id (S : (∀ v, X v) → ℚ) : RatRestricts S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hx | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => (IsEmpty.false x).elim⟩
  · exact RatRestricts.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem push_id_restricts (S : (∀ v, X v) → ℚ) : RatRestricts (push id S) S :=
  RatRestricts.sub' (fun v z => z v) fun _ => rfl

theorem push_weight_le_of_val_le [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) {φ : TensorRestrictions.FiniteTensor ℚ V → ℝ}
    (hφ : TensorRestrictions.SubFamily φ) : φ (TensorRestrictions.ofFunction (push id S)) ≤ φ (TensorRestrictions.ofFunction (push id T)) := by
  obtain ⟨F, hF⟩ := TensorValuation.exists_of_log_valuation hφ
  have key := h F
  rw [hF, hF] at key
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero h0 id)
  have h1 := hφ.one_le_height _ t ht
  rcases (hφ.nonneg2 (TensorRestrictions.ofFunction (push id S))).eq_or_lt with h2 | h2
  · rw [← h2]; linarith
  · exact (Real.log_le_log_iff h2 (by linarith)).1 key

theorem eventually_split_of_not_hardFineApprox [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ RestrictsWithDiagonal J (scale2 (m * k) S) (scale2 (m * k) T) := by
  haveI : Inhabited V := Classical.inhabited_of_nonempty ‹_›
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (tensorPow_ne_zero (push_ne_zero h0 id) k)
  obtain ⟨m, J, hm, hIndexJ, R, hR, hS⟩ := TensorRestrictions.dualValuation (TensorRestrictions.scale2 k (push id S))
    (TensorRestrictions.scale2 k (push id T)) ht fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.nonneg2 _) (push_weight_le_of_val_le h0 h hφ) k
  refine ⟨m, J, hm, hIndexJ, RestrictsWithDiagonal.left ((tensorPow_mul S m k).1.upper_companion.trans (((restricts_push_id S).scale2 k).scale2 m))
    (RestrictsWithDiagonal.right ?_ ((((push_id_restricts T).scale2 k).scale2 m).trans (tensorPow_mul T m k).2.upper_companion))⟩
  have := RatRestricts.sum2 (T := scale2 m (scale2 k (push id T))) hR
  rwa [← hS] at this

theorem RestrictsWithDiagonal.flattenFinEquiv [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : RestrictsWithDiagonal J (scale2 N S) (scale2 N T)) (l r : ℕ) :
    RestrictsWithDiagonal (J ^ l * Fintype.card (∀ v, X v) ^ r) (scale2 (l * N + r) S) (scale2 (l * N + r) T) :=
  RestrictsWithDiagonal.left (tensorPow_add S _ r).1.upper_companion <| RestrictsWithDiagonal.right (.tensor2 (RestrictsWithDiagonal.left (tensorPow_mul S l N).1.upper_companion <|
    RestrictsWithDiagonal.right (h.scale2 l) (tensorPow_mul T l N).2.upper_companion) ((RestrictsWithDiagonal.card S h0).scale2 r)) (tensorPow_add T _ r).2.upper_companion

theorem pow_le_exp_mul {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (hIndexJ : J ≤ 2 ^ m)
    (hn : l * (m * k) ≤ n) : ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ (Real.exp 1 ^ m) ^ l := by
        push_cast; gcongr; exact (Nat.cast_le.2 hIndexJ).trans (by push_cast; gcongr)
    _ = Real.exp (l * (m * 1)) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp (η * n) := Real.exp_le_exp.2 (by
        nlinarith [mul_le_mul_of_nonneg_left hn' hη, mul_le_mul_of_nonneg_left hk
          (mul_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg m) : (0 : ℝ) ≤ l * m)])

theorem eventually_restricts_exp_bound [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ RestrictsWithDiagonal J (scale2 n S) (scale2 n T) := by
  have hk : 1 ≤ η / 2 * ⌈2 / η⌉₊ := by
    have := (div_le_iff₀ hη).1 (Nat.le_ceil (2 / η))
    linarith
  obtain ⟨m, J, hm, hIndexJ, hc⟩ := eventually_split_of_not_hardFineApprox h0 h ⌈2 / η⌉₊
  have hN : 0 < m * ⌈2 / η⌉₊ := Nat.mul_pos hm (Nat.ceil_pos.2 (by positivity))
  filter_upwards [(Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos hη))).eventually_ge_atTop
      (((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) : ℝ)] with n hn
  refine ⟨_, ?_, Nat.div_add_mod' n (m * ⌈2 / η⌉₊) ▸ hc.flattenFinEquiv h0 (n / _) (n % _)⟩
  have h2 : ((Fintype.card (∀ v, X v) ^ (n % (m * ⌈2 / η⌉₊)) : ℕ) : ℝ) ≤
      ((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) := Nat.cast_le.2 <|
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mod_lt n hN).le)
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul (pow_le_exp_mul hk hIndexJ (Nat.div_mul_le_self _ _)) (h2.trans hn) (Nat.cast_nonneg _)
    (Real.exp_pos _).le

end AuxiliaryTheory.FirstMomentExtension
