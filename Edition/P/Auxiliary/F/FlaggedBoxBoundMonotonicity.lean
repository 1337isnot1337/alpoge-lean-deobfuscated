/- Reading edition
Records positivity and growth of the dimension function, monotonicity of flagged box
bounds in budget and parameters, a trivial base case, a halving step, and passage to the
global flagged bound.
-/

module
public import P.Auxiliary.E.ExactReductionBoundsForTaggedArrays

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ScaleBounds5
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
noncomputable section

lemma dim_pos2 (w : ℕ) : 0 < size2 w := by
  unfold size2; positivity

lemma dim_mono {w w' : ℕ} (e : w ≤ w') : size2 w ≤ size2 w' := by
  unfold size2; gcongr

lemma dim_double_le (w : ℕ) : size2 (2 * w) ≤ 8 * size2 w := by
  unfold size2
  have h : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base (by norm_num) hw.ne']
  calc (Nat.log 2 (2 * w) + 1) ^ 3 ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := by gcongr; omega
    _ = 8 * (Nat.log 2 w + 1) ^ 3 := by ring

lemma pow_two_clog_le_double {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.lt_or_ge 1 a with ha | ha
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) ha
    have h2 := Nat.clog_pos (b := 2) (by norm_num) ha
    have : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega
  · obtain rfl : a = 1 := by omega
    simp

variable [V : Val] {Frame2 : Frame} {T h i : ℕ} {p q : BoxBudget} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma flagged_box_budget_mono (H : FlaggedBoxBound Frame2 T h i p W N τ u) (e : p.Le q) (hF : Frame2.Flat i (i + q.f670928) h) : FlaggedBoxBound Frame2 T h i q W N τ u := by
  intro Q J CodeBit Kv _ _ _ _ a b c d
  exact (H Q J CodeBit Kv a b c d).mono e hF

lemma global_flagged_box_budget_mono (H : GlobalFlaggedBoxBound Frame2 T h i p N τ u) (e : p.Le q) (hF : Frame2.Flat i (i + q.f670928) h) : GlobalFlaggedBoxBound Frame2 T h i q N τ u := by
  intro J CodeBit Kv _ _ _ a b c
  exact (H J CodeBit Kv a b c).mono e hF

lemma flagged_box_params_antitone (H : FlaggedBoxBound Frame2 T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    FlaggedBoxBound Frame2 T h i p W' N' τ' u' := by
  intro Q J CodeBit Kv _ _ _ _ h1 h2 h3 h4
  exact H Q J CodeBit Kv (h1.trans a) (h2.trans b) (h3.trans c) (h4.trans d)

lemma flagged_box_direct_bound (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    FlaggedBoxBound Frame2 T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J CodeBit Kv _ _ _ _ hQ hIndexJ hCardLeTau hLogBound6
  refine Box.of_dist_le2 ?_ fun x => IsSign.abelianProd fun g => IsSign.abelianProd fun q => IsSign.indicator2 _
  let := Val.empty2
  exact hasFamilySizeWithAdvice.compare_of_coordinate_dependence (of_size_le (prod_uniform fun q => reindex_vars (flagged_consistency_cost_bound (CodeBit := CodeBit) (Kv := Kv) hIndexJ hN (by omega)) fun p => (q, p))
    (Nat.mul_le_mul_right _ hQ))

lemma flagged_box_double_exponent (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : FlaggedBoxBound Frame2 T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    FlaggedBoxBound Frame2 T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J CodeBit Kv _ _ _ _ hQ hIndexJ hCardLeTau hLogBound6
  have hτ : card CodeBit + η + 1 ≤ τ + η + 1 := by omega
  have h5 : (card CodeBit + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left hτ 5).trans hu
  have h1 : card CodeBit + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have key : ∀ r ≤ u, card Q * 2 ^ (2 * η) * (card Kv + r) ≤ 2 * m := fun r hr =>
    calc card Q * 2 ^ (2 * η) * (card Kv + r) ≤ W * 2 ^ (2 * η) * (2 * u) := by gcongr; omega
      _ ≤ 2 * m := by linarith
  refine Box.use ((paired_representation_small_index T η Q J CodeBit Kv (hIndexJ.trans hN)).mono (s' := 2 * 10 ^ 15 * m) (a' := 40 * m) ?_ le_rfl ?_)
    (H _ _ _ _ (by simp [BinaryVector]; gcongr) (by simp [BinaryVector]) (by simp) hLogBound6)
  · nlinarith [key _ h5]
  · nlinarith [key _ h1]

lemma global_flagged_box_of_three_boxes (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : FlaggedBoxBound Frame2 T h i p 3 (16 * N') T u) :
    GlobalFlaggedBoxBound Frame2 T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J CodeBit Kv _ _ _ hIndexJ hCardLeTau hLogBound6
  have hPowLeU : ∀ e ≤ 12, (card CodeBit + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans ((Nat.pow_le_pow_right (by omega) he).trans hu)
  have hScaledCardBound : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := by gcongr; omega
      _ ≤ 200 * m := by linarith
  have h2 : N' * (card CodeBit + T) ^ 8 ≤ 2 ^ T :=
    ((Nat.mul_le_mul_left _ (hPowLeU 8 (by norm_num))).trans hm).trans hm'
  have hCardAddTPowLe : (card CodeBit + T) ^ 10 ≤ (τ + T) ^ 11 :=
    (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  refine Box.use ((paired_representation_large_dimension T N' J CodeBit Kv hT (hIndexJ.trans hN) h1 h2).mono (s' := 200 * m) (α' := N' * (τ + T) ^ 11)
    (a' := 200 * m) (hScaledCardBound _ (hPowLeU 12 le_rfl)) (Nat.mul_le_mul_left _ hCardAddTPowLe) ?_) (H _ _ _ _ (by simp) (by simp) (by simp) hLogBound6)
  have := hScaledCardBound _ (by simpa using hPowLeU 1 (by norm_num))
  linarith

end
end AuxiliaryTheory.SignedSumProduct.ScaleBounds5
