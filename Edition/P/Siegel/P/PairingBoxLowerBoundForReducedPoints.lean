/- Reading edition
Proves a pairing box lower bound with explicit constants c/8 and c²/(4(g+1)) for c-reduced
Siegel points, using truncated imaginary parts, inverse entry bounds, and integral shifts
restoring reducedness.
-/

import Mathlib
import P.Siegel.E.ExplicitPairingBoxStatement
import P.AdditionalResults.T.TowerBoundsForReciprocalsAndTheta
import P.Siegel.L.LinearPreimageProximityBounds
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {g : ℕ}

private lemma abs_inv_entry_le2 {y : Matrix (Fin g) (Fin g) ℝ} {c : ℝ} (hc : 0 < c) (hy : y.PosDef)
    (h : ∀ m : Fin g → ℝ, c * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m) (i j : Fin g) : |y⁻¹ i j| ≤ 1 / c := by
  have hu : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit
  set w : Fin g → ℝ := fun k => y⁻¹ k j with hw
  have hyw : y *ᵥ w = Pi.single j 1 := by
    ext k
    have := congrFun (congrFun (Matrix.mul_nonsing_inv y hu) k) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.mulVec, dotProduct, hw, this, Pi.single_apply]
  have hq : w ⬝ᵥ y *ᵥ w = w j := by rw [hyw, dotProduct_single, mul_one]
  have hN := h w
  rw [hq] at hN
  set N := ∑ k, w k ^ 2 with hNSpec
  have hk : ∀ k, w k ^ 2 ≤ N := fun k =>
    Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg (w k)) (Finset.mem_univ k)
  have hNNonneg : 0 ≤ N := Finset.sum_nonneg fun k _ => sq_nonneg (w k)
  have h1 : c ^ 2 * N ≤ 1 := by
    rcases eq_or_lt_of_le hNNonneg with h0 | hpos
    · rw [← h0]; norm_num
    · have hsq : (c * N) ^ 2 ≤ N :=
        (pow_le_pow_left₀ (by positivity) hN 2).trans (hk j)
      have : c ^ 2 * N * N ≤ 1 * N := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  have h2 : (c * |w i|) ^ 2 ≤ 1 := by
    rw [mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (hk i) (sq_nonneg c)).trans h1
  have h3 : c * |w i| ≤ 1 := by nlinarith [abs_nonneg (w i), hc]
  show |w i| ≤ 1 / c
  rw [le_div_iff₀ hc]
  linarith [mul_comm c |w i|]

private lemma abs_matrix_mul_apply_le4 {A B : Matrix (Fin g) (Fin g) ℝ} {α β : ℝ}
    (hA : ∀ i j, |A i j| ≤ α) (hB : ∀ i j, |B i j| ≤ β) (i j : Fin g) :
    |(A * B) i j| ≤ g * (α * β) := by
  rw [Matrix.mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = g * (α * β) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma exists_structure_norm_bound (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ : CoordinateFamily g, IsReduced3 c τ → ‖hcLe2 τ + empty2 (τ.map im)‖ ≤ K := by
  set β : ℝ := 1 / 2 + 1 / c ^ 2 with hβ
  have hBetaNonneg : 0 ≤ β := by positivity
  refine ⟨β + g * β ^ 2 + g ^ 2 * β ^ 3, fun τ hτ => ?_⟩
  obtain ⟨hs, hdiag, -, hq, hReEq11⟩ := hτ
  have hxb : ∀ i j, |(τ.map re) i j| ≤ β := fun i j => by
    have h1 := hReEq11 i j
    have h2 : 0 ≤ 1 / c ^ 2 := by positivity
    simp only [Matrix.map_apply]
    linarith
  have hyb : ∀ i j, |(τ.map im)⁻¹ i j| ≤ β := fun i j => by
    have h := abs_inv_entry_le2 (c := c ^ 2) (by positivity) hs.2 (fun m => by
      have h1 : c * ∑ i, m i ^ 2 ≤ ∑ i, (τ i i).im * m i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
      calc c ^ 2 * ∑ i, m i ^ 2 = c * (c * ∑ i, m i ^ 2) := by ring
        _ ≤ c * ∑ i, (τ i i).im * m i ^ 2 := mul_le_mul_of_nonneg_left h1 hc.le
        _ ≤ _ := hq m) i j
    have : (0 : ℝ) ≤ 1 / 2 := by norm_num
    linarith
  have hImEq7 : hcLe2 τ + empty2 (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
    simp only [hcLe2, empty2, fromBlocks_add]
    congr 1 <;> abel
  have hxy := abs_matrix_mul_apply_le4 hxb hyb
  have hyx := abs_matrix_mul_apply_le4 hyb hxb
  have hXY := abs_matrix_mul_apply_le4 hxy hxb
  have e2 : 0 ≤ (g : ℝ) * β ^ 2 := by positivity
  have hNonneg47 : 0 ≤ (g : ℝ) ^ 2 * β ^ 3 := by positivity
  rw [hImEq7, Matrix.norm_le_iff (by positivity)]
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Real.norm_eq_abs, Matrix.neg_apply, abs_neg]
  · linarith [hxy i j, show (g : ℝ) * (β * β) = g * β ^ 2 by ring]
  · linarith [hXY i j, show (g : ℝ) * (g * (β * β) * β) = g ^ 2 * β ^ 3 by ring]
  · linarith [hyb i j]
  · linarith [hyx i j, show (g : ℝ) * (β * β) = g * β ^ 2 by ring]

private lemma abs_quadratic_form_le_weighted (A : Matrix (Fin g) (Fin g) ℝ) (w m : Fin g → ℝ) {κ : ℝ}
    (h₁ : ∀ i j, |A i j| ≤ κ * w i) (h₂ : ∀ i j, |A i j| ≤ κ * w j) :
    |m ⬝ᵥ A *ᵥ m| ≤ κ * g * ∑ i, w i * m i ^ 2 := by
  have hCrossBound : ∀ i j, |m i * (A i j * m j)| ≤ κ / 2 * (w i * m i ^ 2) + κ / 2 * (w j * m j ^ 2) := by
    intro i j
    rw [abs_mul, abs_mul]
    have h2 : 2 * (|m i| * |m j|) ≤ m i ^ 2 + m j ^ 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    have hA := abs_nonneg (A i j)
    have e1 := mul_le_mul_of_nonneg_left h2 hA
    have e2 := mul_le_mul_of_nonneg_right (h₁ i j) (sq_nonneg (m i))
    have hNonneg47 := mul_le_mul_of_nonneg_right (h₂ i j) (sq_nonneg (m j))
    nlinarith
  calc |m ⬝ᵥ A *ᵥ m| = |∑ i, ∑ j, m i * (A i j * m j)| := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |m i * (A i j * m j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (κ / 2 * (w i * m i ^ 2) + κ / 2 * (w j * m j ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hCrossBound i j
    _ = κ * g * ∑ i, w i * m i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring


private lemma exists_int_shift_reduced {c δ η b : ℝ} {τ : CoordinateFamily g} {S : Matrix (Fin g) (Fin g) ℝ}
    {I : Finset (Fin g)} (hc : 0 < c) (hc1 : c ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hDeltaGLe : δ * g ≤ c / 4) (hη : 0 ≤ η) (hEtaLe : η ≤ 1 / 4) (hEtaProd : η * (2 * g) ≤ c ^ 2 / 2)
    (hτ : IsReduced3 c τ) (hI : ∀ i ∈ I, b ≤ (τ i i).im)
    (hS : S.IsSymm) (hSI : ∀ i j, i ∉ I ∨ j ∉ I → S i j = 0)
    (hImClose : ∀ i ∈ I, ∀ j ∈ I, |S i j - (τ i j).im| ≤ δ * b) (z : ℂ) (hz : -η ≤ z.im) :
    ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
      IsReduced3 (c / 8) (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) := by
  obtain ⟨⟨hsym, -⟩, hdiag, hoff, hImBound, -⟩ := hτ
  set t := z.im with ht
  let B : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => -round ((τ i j).re + z.re * S i j)
  have hB : B.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp [B, hsym.apply i j, hS.apply i j]
  refine ⟨B, hB, ?_⟩
  set τ' := τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ) with hτ'
  have hImShift : ∀ i j, (τ' i j).im = (τ i j).im + t * S i j := by
    intro i j; simp [τ', B, ht]
  have hReEq11 : ∀ i j, (τ' i j).re = (τ i j).re + z.re * S i j - round ((τ i j).re + z.re * S i j) := by
    intro i j; simp [τ', B]; ring
  have hSymm : τ'.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp [τ', B, hsym.apply i j, hS.apply i j]
  have hy0 : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (hdiag i)
  have hDiagLower : ∀ i, (1 - δ) * (if i ∈ I then (τ i i).im else 0) ≤ S i i ∧
      S i i ≤ (1 + δ) * (if i ∈ I then (τ i i).im else 0) := by
    intro i
    by_cases hi : i ∈ I
    · have h1 := abs_le.mp (hImClose i hi i hi)
      have h2 := mul_le_mul_of_nonneg_left (hI i hi) hδ
      simp only [hi, ite_true]
      constructor <;> nlinarith [h1.1, h1.2]
    · simp [hi, hSI i i (Or.inl hi)]
  have hSDiagNonneg : ∀ i, 0 ≤ S i i := fun i => by
    have := (hDiagLower i).1
    have : 0 ≤ (1 - δ) * (if i ∈ I then (τ i i).im else 0) :=
      mul_nonneg (by linarith) (by split_ifs <;> simp [hy0])
    linarith
  have hSBound : ∀ i j, c * |S i j| ≤ 2 * (τ i i).im := by
    intro i j
    by_cases hij : i ∈ I ∧ j ∈ I
    · have h1 : |S i j| ≤ |(τ i j).im| + δ * b := by
        have := hImClose i hij.1 j hij.2
        calc |S i j| = |(S i j - (τ i j).im) + (τ i j).im| := by ring_nf
          _ ≤ |S i j - (τ i j).im| + |(τ i j).im| := abs_add_le _ _
          _ ≤ _ := by linarith
      have h2 := mul_le_mul_of_nonneg_left (hI i hij.1) hδ
      have h3 := hoff i j
      have h4 : c * (δ * b) ≤ (τ i i).im := by
        have : c * δ ≤ 1 := by nlinarith
        have hb : 0 ≤ δ * b := by
          by_cases hb : 0 ≤ b
          · positivity
          · nlinarith [abs_nonneg (S i j - (τ i j).im), hImClose i hij.1 j hij.2]
        nlinarith [hy0 i]
      nlinarith
    · rw [not_and_or] at hij
      rw [hSI i j hij, abs_zero, mul_zero]
      linarith [hy0 i]
  have hDiagHalf : ∀ i, (τ i i).im / 2 ≤ (τ' i i).im := by
    intro i
    rw [hImShift]
    have h1 := (hDiagLower i).2
    have h2 : S i i ≤ (5 / 4) * (τ i i).im := by
      by_cases hi : i ∈ I
      · simp only [hi, ite_true] at h1; nlinarith [hy0 i]
      · simp only [hi, ite_false, mul_zero] at h1; linarith [hy0 i]
    nlinarith [mul_le_mul_of_nonneg_right (show -(1 / 4 : ℝ) ≤ t by linarith) (hSDiagNonneg i), hy0 i]
  have hDiagLower3 : ∀ i, c / 8 ≤ (τ' i i).im := fun i => by linarith [hDiagHalf i, hdiag i]
  have hImEq7 : τ'.map im = τ.map im + t • S := by
    ext i j; simp [hImShift]
  have hq : ∀ m : Fin g → ℝ, c / 8 * ∑ i, (τ' i i).im * m i ^ 2 ≤ m ⬝ᵥ τ'.map im *ᵥ m := by
    intro m
    set w : Fin g → ℝ := fun i => if i ∈ I then (τ i i).im else 0 with hw
    set mTrunc : Fin g → ℝ := fun i => if i ∈ I then m i else 0 with hIntegralAux
    set Q := ∑ i, (τ i i).im * m i ^ 2 with hQ
    set weightedSum := ∑ i, w i * m i ^ 2 with hIQ2
    set D := ∑ i, S i i * m i ^ 2 with hD
    let Y : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (τ i j).im else 0
    have hw0 : ∀ i, 0 ≤ w i := fun i => by simp only [hw]; split_ifs <;> simp [hy0]
    have hwy : ∀ i, w i ≤ (τ i i).im := fun i => by simp only [hw]; split_ifs <;> simp [hy0]
    have hWeightedNonneg : 0 ≤ weightedSum := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
    have hWeightedLeQ : weightedSum ≤ Q := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwy i) (sq_nonneg _)
    have hDLower : (1 - δ) * weightedSum ≤ D := by
      rw [hIQ2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hDiagLower i).1 (sq_nonneg _)
    have hDUpper : D ≤ (1 + δ) * weightedSum := by
      rw [hIQ2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hDiagLower i).2 (sq_nonneg _)
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (hSDiagNonneg i) (sq_nonneg _)
    have hDiagSum : ∑ i, (τ' i i).im * m i ^ 2 = Q + t * D := by
      simp only [hImShift, hQ, hD, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hsplit : m ⬝ᵥ τ'.map im *ᵥ m = m ⬝ᵥ τ.map im *ᵥ m + t * (m ⬝ᵥ S *ᵥ m) := by
      rw [hImEq7, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hQuadSplit : m ⬝ᵥ S *ᵥ m = mTrunc ⬝ᵥ τ.map im *ᵥ mTrunc + m ⬝ᵥ (S - Y) *ᵥ m := by
      have : m ⬝ᵥ Y *ᵥ m = mTrunc ⬝ᵥ τ.map im *ᵥ mTrunc := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [Y, hIntegralAux, hi, hj]
      rw [← this, sub_mulVec, dotProduct_sub]; ring
    have hyI : c * weightedSum ≤ mTrunc ⬝ᵥ τ.map im *ᵥ mTrunc := by
      have := hImBound mTrunc
      have e : ∑ i, (τ i i).im * mTrunc i ^ 2 = weightedSum := Finset.sum_congr rfl fun i _ => by
        by_cases hi : i ∈ I <;> simp [hw, hIntegralAux, hi]
      rwa [e] at this
    have hE : |m ⬝ᵥ (S - Y) *ᵥ m| ≤ δ * g * weightedSum := by
      have hDiffBound : ∀ i j, |(S - Y) i j| ≤ δ * w i ∧ |(S - Y) i j| ≤ δ * w j := by
        intro i j
        by_cases hij : i ∈ I ∧ j ∈ I
        · have h1 := hImClose i hij.1 j hij.2
          have hDiffEq6 : (S - Y) i j = S i j - (τ i j).im := by simp [Y, hij.1, hij.2]
          have hwi : w i = (τ i i).im := by simp [hw, hij.1]
          have hwj : w j = (τ j j).im := by simp [hw, hij.2]
          rw [hDiffEq6, hwi, hwj]
          exact ⟨h1.trans (mul_le_mul_of_nonneg_left (hI i hij.1) hδ),
            h1.trans (mul_le_mul_of_nonneg_left (hI j hij.2) hδ)⟩
        · have h0 := hSI i j (not_and_or.mp hij)
          have hDiffEq6 : (S - Y) i j = 0 := by simp [Y, hij, h0]
          rw [hDiffEq6, abs_zero]
          exact ⟨mul_nonneg hδ (hw0 i), mul_nonneg hδ (hw0 j)⟩
      exact abs_quadratic_form_le_weighted (S - Y) w m (fun i j => (hDiffBound i j).1) (fun i j => (hDiffBound i j).2)
    have hQuadBound : |m ⬝ᵥ S *ᵥ m| ≤ 2 / c * g * Q := by
      have h1 : ∀ i j, |S i j| ≤ 2 / c * (τ i i).im := fun i j => by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith [hSBound i j]
      refine abs_quadratic_form_le_weighted S (fun i => (τ i i).im) m h1 fun i j => ?_
      rw [← hS.apply i j]; exact h1 j i
    have hy := hImBound m
    rw [hDiagSum, hsplit]
    have hQNonneg : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (hy0 i) (sq_nonneg _)
    have hDeltaMul : δ * g * weightedSum ≤ c / 4 * weightedSum := mul_le_mul_of_nonneg_right hDeltaGLe hWeightedNonneg
    rcases le_or_gt 0 t with h0 | h0
    · have hQuadLower : 3 * c / 4 * weightedSum ≤ m ⬝ᵥ S *ᵥ m := by
        rw [hQuadSplit]; linarith [neg_abs_le (m ⬝ᵥ (S - Y) *ᵥ m)]
      have e1 := mul_le_mul_of_nonneg_left hQuadLower h0
      have e2 := mul_le_mul_of_nonneg_left hDUpper h0
      have hNonneg47 : 0 ≤ t * weightedSum := mul_nonneg h0 hWeightedNonneg
      have f1 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ c / 8 by positivity)
      have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ1 hNonneg47) hc.le
      have hcQNonneg : 0 ≤ c * Q := mul_nonneg hc.le hQNonneg
      have hcTWNonneg : 0 ≤ c * (t * weightedSum) := mul_nonneg hc.le hNonneg47
      nlinarith
    · have e1 : -(η * |m ⬝ᵥ S *ᵥ m|) ≤ t * (m ⬝ᵥ S *ᵥ m) := by
        have : |t| ≤ η := by rw [abs_of_neg h0]; linarith
        have := mul_le_mul_of_nonneg_right this (abs_nonneg (m ⬝ᵥ S *ᵥ m))
        rw [← abs_mul] at this
        linarith [neg_abs_le (t * (m ⬝ᵥ S *ᵥ m))]
      have e2 : η * |m ⬝ᵥ S *ᵥ m| ≤ c / 2 * Q := by
        calc η * |m ⬝ᵥ S *ᵥ m| ≤ η * (2 / c * g * Q) := mul_le_mul_of_nonneg_left hQuadBound hη
          _ = (η * (2 * g)) / c * Q := by ring
          _ ≤ (c ^ 2 / 2) / c * Q := by gcongr
          _ = c / 2 * Q := by field_simp
      have hNonneg47 : t * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le hD0
      nlinarith
  refine ⟨⟨hSymm, ?_⟩, hDiagLower3, ?_, hq, ?_⟩
  ·
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun i j => ?_
      simp [hImShift, hsym.apply i j, hS.apply i j]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      have hpos : 0 < ∑ i, (τ' i i).im * x i ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (by linarith [hDiagLower3 i]) (sq_nonneg _))
          ⟨k, Finset.mem_univ _, mul_pos (by linarith [hDiagLower3 k])
            (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk)))⟩
      have := hq x
      simp only [star_trivial]
      nlinarith
  · intro i j
    rw [hImShift i j, hImShift i i]
    by_cases hi : i ∈ I
    · have hDiag := (hDiagLower i).1
      simp only [hi, ite_true] at hDiag
      have habs : |(τ i j).im + t * S i j| ≤ |(τ i j).im| + |t| * |S i j| := by
        rw [← abs_mul]; exact abs_add_le _ _
      have h1 := mul_le_mul_of_nonneg_left (hSBound i j) (abs_nonneg t)
      have h2 := hoff i j
      have h3 : c / 8 * |(τ i j).im + t * S i j| ≤ (τ i i).im / 8 + |t| * (τ i i).im / 4 := by
        nlinarith [abs_nonneg (S i j)]
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at h3
        have f1 := mul_le_mul_of_nonneg_left hDiag h0
        have f2 := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg h0 (hy0 i))
        nlinarith [hy0 i, mul_nonneg h0 (hy0 i)]
      · rw [abs_of_neg h0] at h3
        have := hDiagHalf i
        rw [hImShift] at this
        nlinarith [hy0 i]
    · rw [hSI i j (Or.inl hi), hSI i i (Or.inl hi), mul_zero, add_zero, add_zero]
      have := hoff i j
      nlinarith [abs_nonneg (τ i j).im]
  · intro i j
    rw [hReEq11]
    have := abs_sub_round ((τ i j).re + z.re * S i j)
    exact this

private lemma exists_gap_index (d : Fin g → ℝ) {R₀ C : ℝ} (hR₀ : 0 < R₀) (hC : 1 < C) :
    ∃ j ≤ g, ∀ i, d i < R₀ * C ^ j ∨ R₀ * C ^ (j + 1) ≤ d i := by
  by_contra h
  push Not at h
  choose f hf using fun j : Fin (g + 1) => h j (Nat.lt_succ_iff.mp j.isLt)
  have hNonzero : ∀ j k : Fin (g + 1), j < k → f j ≠ f k := by
    intro j k hjk hfe
    have h1 := (hf j).2
    have h2 := (hf k).1
    rw [hfe] at h1
    have : R₀ * C ^ ((j : ℕ) + 1) ≤ R₀ * C ^ (k : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC.le (Nat.succ_le_of_lt hjk)) hR₀.le
    linarith
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hNe31
    rcases lt_or_gt_of_ne hNe31 with hlt | hlt
    · exact hNonzero j k hlt hjk
    · exact hNonzero k j hlt hjk.symm
  have := Fintype.card_le_of_injective f hinj
  simp at this

private lemma norm_upperBlock_le (S : Matrix (Fin g) (Fin g) ℝ) : ‖empty2 S‖ ≤ ‖S‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => ?_
  rcases i with i | i <;> rcases j with j | j
  · simp [empty2]
  · exact Matrix.norm_entry_le_entrywise_sup_norm S
  · simp [empty2]
  · simp [empty2]

private def truncatedImag (I : Finset (Fin g)) (τ : CoordinateFamily g) : Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (τ i j).im else 0

private lemma truncatedImag_isSymm {c : ℝ} {τ : CoordinateFamily g} (I : Finset (Fin g)) (hτ : IsReduced3 c τ) :
    (truncatedImag I τ).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [truncatedImag, Matrix.of_apply, hτ.1.1.apply i j, and_comm]

private lemma truncatedImag_eq_zero {I : Finset (Fin g)} {τ : CoordinateFamily g} (i j : Fin g) (h : i ∉ I ∨ j ∉ I) :
    truncatedImag I τ i j = 0 := by
  simp only [truncatedImag, Matrix.of_apply]
  split_ifs with h'
  · tauto
  · rfl

private lemma norm_imag_sub_truncated_le {c a : ℝ} {τ : CoordinateFamily g} {I : Finset (Fin g)} (hc : 0 < c)
    (ha : 0 ≤ a) (hτ : IsReduced3 c τ) (hSmallIm : ∀ i ∉ I, (τ i i).im < a) :
    ‖τ.map im - truncatedImag I τ‖ ≤ a / c := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [Real.norm_eq_abs, le_div_iff₀ hc]
  simp only [truncatedImag, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · simp only [sub_self, abs_zero, zero_mul]
    exact ha
  · rw [sub_zero]
    rcases not_and_or.1 h with hi | hj
    · have h1 := hτ.2.2.1 i j
      have h2 := hSmallIm i hi
      linarith [mul_comm c |(τ i j).im|]
    · have h1 := hτ.2.2.1 j i
      have h2 := hSmallIm j hj
      rw [show (τ j i).im = (τ i j).im by rw [hτ.1.1.apply i j]] at h1
      linarith [mul_comm c |(τ i j).im|]

private lemma trace_lower_bound_truncated {δ a b : ℝ} {τ : CoordinateFamily g} {S : Matrix (Fin g) (Fin g) ℝ}
    {I : Finset (Fin g)} {i₁ : Fin g} (hDeltaPos15 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (ha : 0 ≤ a)
    (hgaLe : g * a ≤ b) (hI : ∀ i ∈ I, b ≤ (τ i i).im)
    (hSmallIm : ∀ i ∉ I, (τ i i).im < a) (hi₁ : i₁ ∈ I) (hSI : ∀ i j, i ∉ I ∨ j ∉ I → S i j = 0)
    (hImClose : ∀ i ∈ I, ∀ j ∈ I, |S i j - (τ i j).im| ≤ δ * b) :
    3 * imaginaryTrace τ ≤ 8 * S.trace := by
  have hbNonneg : 0 ≤ b := le_trans (mul_nonneg (Nat.cast_nonneg g) ha) hgaLe
  set w : Fin g → ℝ := fun i => if i ∈ I then (τ i i).im else 0 with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    simp only [hw]
    split_ifs with hi
    · linarith [hI i hi]
    · rfl
  have hDiagLower : ∀ i, (1 - δ) * w i ≤ S i i := fun i => by
    by_cases hi : i ∈ I
    · have h1 := hImClose i hi i hi
      have h2 := mul_le_mul_of_nonneg_left (hI i hi) hDeltaPos15
      simp only [hw, hi, ↓reduceIte]
      rw [abs_le] at h1
      linarith
    · rw [hSI i i (Or.inl hi)]
      simp [hw, hi]
  have hDiagLe : ∀ i, (τ i i).im ≤ w i + a := fun i => by
    by_cases hi : i ∈ I
    · simp only [hw, hi, ↓reduceIte]
      linarith
    · simp only [hw, hi, ↓reduceIte]
      linarith [hSmallIm i hi]
  have hbLeSum : b ≤ ∑ i, w i := by
    have := Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ i₁)
    simp only [hw, hi₁, ↓reduceIte] at this
    linarith [hI i₁ hi₁]
  have h1 : imaginaryTrace τ ≤ ∑ i, (w i + a) := Finset.sum_le_sum fun i _ => hDiagLe i
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ _i : Fin g, a = g * a := by simp
  have h3 : (1 - δ) * ∑ i, w i ≤ ∑ i, S i i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hDiagLower i
  have h4 : S.trace = ∑ i, S i i := rfl
  have hSumNonneg : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw0 i
  have h5 := mul_le_mul_of_nonneg_right hδ1 hSumNonneg
  linarith

theorem pairing_box_lower_bound (g : ℕ) (c : ℝ) (hc : 0 < c) : PairingBoxLowerBound g c (c / 8) (c ^ 2 / (4 * (g + 1))) := by
  have hg0 : (0 : ℝ) ≤ g := by positivity
  intro U J₀
  obtain ⟨K₀, hK₀⟩ := exists_structure_norm_bound (g := g) c hc
  obtain ⟨routeSlots, hSlotsSpec, hLocalEstimate2⟩ := LinearPreimageProximity.exists_symm_block_approx_in_submodule U
  set δ : ℝ := c / (4 * (g + 1)) with hDeltaDef
  have hDeltaPos15 : 0 < δ := by positivity
  set K₁ : ℝ := |K₀| + ‖J₀‖ with hK₁
  have hK1Nonneg : 0 ≤ K₁ := by positivity
  set R₀ : ℝ := c * K₁ + 1 with hRZeroEq
  have hR₀ : 0 < R₀ := by positivity
  have hRatioNonneg : 0 ≤ 2 * routeSlots / (c * δ) := by positivity
  set C : ℝ := 2 * routeSlots / (c * δ) + g + 2 with hCGe
  have hCGtOne : 1 < C := by linarith only [hRatioNonneg, hg0, hCGe]
  have hgLeC : (g : ℝ) ≤ C := by linarith only [hRatioNonneg, hCGe]
  have hSlotLe : 2 * routeSlots / c ≤ δ * C := by
    have e : δ * (2 * routeSlots / (c * δ)) = 2 * routeSlots / c := by field_simp
    have h1 : 0 ≤ δ * g := by positivity
    rw [hCGe, mul_add, mul_add, e]
    linarith only [h1, hDeltaPos15]
  refine ⟨g * R₀ * C ^ (g + 1) + 1, ?_⟩
  intro τ hτ hU hR
  have hpos : 0 < imaginaryTrace τ := lt_of_lt_of_le (by positivity) hR
  obtain ⟨i₀⟩ : Nonempty (Fin g) := by
    by_contra hNonzero
    rw [not_nonempty_iff] at hNonzero
    simp [imaginaryTrace] at hpos
  have hc1 : c ≤ 1 := by
    have h2 := hτ.2.2.1 i₀ i₀
    have h1 := hτ.2.1 i₀
    rw [abs_of_pos (by linarith)] at h2
    exact le_of_mul_le_mul_right (by linarith : c * (τ i₀ i₀).im ≤ 1 * (τ i₀ i₀).im) (by linarith)
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ (fun i => (τ i i).im)
    ⟨i₀, Finset.mem_univ _⟩
  have hTraceLe : imaginaryTrace τ ≤ g * (τ i₁ i₁).im := by
    calc imaginaryTrace τ = ∑ i, (τ i i).im := rfl
      _ ≤ ∑ _i : Fin g, (τ i₁ i₁).im := Finset.sum_le_sum fun i _ => hi₁ i (Finset.mem_univ _)
      _ = g * (τ i₁ i₁).im := by simp
  have hDiagLarge : R₀ * C ^ (g + 1) ≤ (τ i₁ i₁).im := by
    have h1 : (g : ℝ) * (R₀ * C ^ (g + 1)) < g * (τ i₁ i₁).im := by
      have : (g : ℝ) * R₀ * C ^ (g + 1) = g * (R₀ * C ^ (g + 1)) := by ring
      linarith only [this, hR, hTraceLe]
    exact (lt_of_mul_lt_mul_left h1 hg0).le
  obtain ⟨j, hjMem, hjGap⟩ := exists_gap_index (fun i => (τ i i).im) hR₀ hCGtOne
  have ha0 : R₀ ≤ R₀ * C ^ j := le_mul_of_one_le_right hR₀.le (one_le_pow₀ hCGtOne.le)
  have hba : R₀ * C ^ (j + 1) = C * (R₀ * C ^ j) := by rw [pow_succ]; ring
  have hgaLe : (g : ℝ) * (R₀ * C ^ j) ≤ R₀ * C ^ (j + 1) := by
    rw [hba]; exact mul_le_mul_of_nonneg_right hgLeC (by positivity)
  have hb1 : R₀ * C ^ (j + 1) ≤ (τ i₁ i₁).im :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hCGtOne.le (by omega)) hR₀.le) hDiagLarge
  have ha : 0 ≤ R₀ * C ^ j := hR₀.le.trans ha0
  set a : ℝ := R₀ * C ^ j with hA6
  set b : ℝ := R₀ * C ^ (j + 1) with hbDef
  set I : Finset (Fin g) := Finset.univ.filter fun i => b ≤ (τ i i).im with hI3
  have hI : ∀ i ∈ I, b ≤ (τ i i).im := fun i hi => (Finset.mem_filter.1 hi).2
  have hSmallIm : ∀ i ∉ I, (τ i i).im < a := fun i hi => by
    rcases hjGap i with h | h
    · exact h
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) hi
  have hi1Mem : i₁ ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hb1⟩
  have hu : J₀ - hcLe2 τ ∈ U := by simpa using U.neg_mem hU
  obtain ⟨S, hSDist, hSI, hSU, hSn⟩ :=
    hLocalEstimate2 I (truncatedImag I τ) (truncatedImag_isSymm I hτ) truncatedImag_eq_zero (J₀ - hcLe2 τ) hu
  have hsplit : empty2 (truncatedImag I τ) - (J₀ - hcLe2 τ) =
      (hcLe2 τ + empty2 (τ.map im)) - J₀ - empty2 (τ.map im - truncatedImag I τ) := by
    ext i k
    rcases i with i | i <;> rcases k with k | k <;> simp [empty2]
    ring
  have hdist : ‖empty2 (truncatedImag I τ) - (J₀ - hcLe2 τ)‖ ≤ 2 * a / c := by
    rw [hsplit]
    have h1 := norm_sub_le (hcLe2 τ + empty2 (τ.map im) - J₀) (empty2 (τ.map im - truncatedImag I τ))
    have h2 := norm_sub_le (hcLe2 τ + empty2 (τ.map im)) J₀
    have h3 := hK₀ τ hτ
    have h4 := norm_upperBlock_le (τ.map im - truncatedImag I τ)
    have h5 := norm_imag_sub_truncated_le hc ha hτ hSmallIm
    have hK1Le : K₁ ≤ a / c := by
      rw [le_div_iff₀ hc]
      linarith only [ha0, hRZeroEq, mul_comm K₁ c]
    have h7 : 2 * a / c = a / c + a / c := by ring
    linarith only [h1, h2, h3, h4, h5, hK1Le, h7, le_abs_self K₀, hK₁]
  have hNormLe : ‖truncatedImag I τ - S‖ ≤ δ * b := by
    have h1 := mul_le_mul_of_nonneg_left hdist hSlotsSpec
    have h2 : routeSlots * (2 * a / c) = 2 * routeSlots / c * a := by ring
    have h3 := mul_le_mul_of_nonneg_right hSlotLe ha
    have h4 : δ * C * a = δ * b := by rw [hba]; ring
    linarith only [hSn, h1, h2, h3, h4]
  have hImClose : ∀ i ∈ I, ∀ k ∈ I, |S i k - (τ i k).im| ≤ δ * b := fun i hi k hk => by
    have := Matrix.norm_entry_le_entrywise_sup_norm (truncatedImag I τ - S) (i := i) (j := k)
    rw [Real.norm_eq_abs, Matrix.sub_apply, abs_sub_comm] at this
    simpa [truncatedImag, hi, hk] using this.trans hNormLe
  have hδ1 : δ ≤ 1 / 4 := by
    rw [hDeltaDef, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc1, hg0]
  have hDeltaGLe : δ * g ≤ c / 4 := by
    rw [hDeltaDef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc, hg0]
  have hEtaLe : c ^ 2 / (4 * (g + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc1, hc, hg0]
  have hEtaProd : c ^ 2 / (4 * (g + 1)) * (2 * g) ≤ c ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg c, hg0]
  have hResult := trace_lower_bound_truncated hDeltaPos15.le hδ1 ha hgaLe hI hSmallIm hi1Mem hSI hImClose
  refine ⟨S, hSU, ?_, fun z hz => exists_int_shift_reduced hc hc1 hDeltaPos15.le hδ1 hDeltaGLe (by positivity) hEtaLe hEtaProd hτ
    hI hSDist hSI hImClose z hz⟩
  have h1 := mul_le_mul_of_nonneg_right hEtaLe hpos.le
  linarith only [h1, hResult, hpos]

theorem explicit_pairing_box_bound : ExplicitPairingBoxBound := fun g c hc R₀ hR _ hcR => ⟨_, _, GrowthBounds.real_le_E_of_le_E (GrowthBounds.real_le_E_one_of_abs_le hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)),
  by positivity, by linarith, by positivity, pairing_box_lower_bound g c hc⟩

end Siegel2
