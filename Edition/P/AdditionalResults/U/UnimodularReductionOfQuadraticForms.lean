/- Reading edition
Proves by induction on dimension, via Schur complements and unipotent block matrices, that
a symmetric form with large minima becomes, after a unimodular change, bounded below by
μ‖x‖² up to (g+1)^g.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

set_option linter.unusedSectionVars false
open Module Matrix AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def intMatrixCast5 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := U.map Int.cast

def quadForm5 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ Y *ᵥ x

theorem intMatrixCast_mul5 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) : intMatrixCast5 (U * W) = intMatrixCast5 U * intMatrixCast5 W := by
  ext i j
  simp [intMatrixCast5, Matrix.mul_apply]

theorem quadForm_conj_eq {n : ℕ} (Y A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm5 (Aᵀ * Y * A) x = quadForm5 Y (A *ᵥ x) := by
  unfold quadForm5
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem quadForm_single2 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quadForm5 Y (Pi.single i 1) = Y i i := by
  simp [quadForm5]

def HasMinimaAtLeast {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U → ∀ i, μ ≤ quadForm5 Y (intMatrixCast5 U *ᵥ Pi.single i 1)

def blockUnipotent (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 s) fun i => Fin.cons 0 (W i))

theorem blockUnipotent_isUnit (s : Fin g → ℤ) {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) : IsUnit (blockUnipotent s W) := by
  rw [Matrix.isUnit_iff_isUnit_det] at w ⊢
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have e : (blockUnipotent s W).submatrix (Fin.succAbove 0) Fin.succ = W := by
    ext i j
    simp [blockUnipotent]
  rw [e]
  simpa [blockUnipotent] using w

theorem blockUnipotent_mulVec (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (a : ℝ) (y : Fin g → ℝ) :
    intMatrixCast5 (blockUnipotent s W) *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ) =
      Fin.cons (a + (fun j => (s j : ℝ)) ⬝ᵥ y) (intMatrixCast5 W *ᵥ y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [intMatrixCast5, blockUnipotent, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def firstRowRatio (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Fin g → ℝ := fun j => Y 0 j.succ / Y 0 0

def schurComplement4 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Y.submatrix Fin.succ Fin.succ - Y 0 0 • Matrix.vecMulVec (firstRowRatio Y) (firstRowRatio Y)

theorem schurComplement_isSymm2 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) : (schurComplement4 Y).IsSymm := by
  ext i j
  simp [schurComplement4, Matrix.vecMulVec_apply, s.apply, mul_comm]

theorem quadForm_complete_square3 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0) (a : ℝ)
    (y : Fin g → ℝ) : quadForm5 Y (Fin.cons a y) = Y 0 0 * (a + firstRowRatio Y ⬝ᵥ y) ^ 2 + quadForm5 (schurComplement4 Y) y := by
  have e₁ : quadForm5 (schurComplement4 Y) y = quadForm5 (Y.submatrix Fin.succ Fin.succ) y - Y 0 0 * (firstRowRatio Y ⬝ᵥ y) ^ 2 := by
    unfold quadForm5 schurComplement4
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
      op_smul_eq_smul, dotProduct_smul, dotProduct_comm y (firstRowRatio Y)]
    simp only [smul_eq_mul]
    ring
  have e₂ : Y 0 0 * (firstRowRatio Y ⬝ᵥ y) = ∑ j, Y 0 j.succ * y j := by
    unfold dotProduct firstRowRatio
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₃ : quadForm5 Y (Fin.cons a y) = Y 0 0 * a ^ 2 + 2 * a * (∑ j, Y 0 j.succ * y j) +
      quadForm5 (Y.submatrix Fin.succ Fin.succ) y := by
    have : ∑ j, y j * (Y j.succ 0 * a) = a * ∑ j, Y 0 j.succ * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [s.apply 0 j.succ]
      ring
    simp only [quadForm5, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
    rw [this]
    ring
  rw [e₁, e₃, ← e₂]
  ring

theorem exists_unimodular_split {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0)
    {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) :
    ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (t : Fin g → ℝ), IsUnit U ∧ (∀ j, |t j| ≤ 1 / 2) ∧
      ∀ a y, quadForm5 Y (intMatrixCast5 U *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ)) =
        Y 0 0 * (a + t ⬝ᵥ y) ^ 2 + quadForm5 (schurComplement4 Y) (intMatrixCast5 W *ᵥ y) := by
  refine ⟨blockUnipotent (fun j => -round ((firstRowRatio Y ᵥ* intMatrixCast5 W) j)) W,
    (fun j => ((-round ((firstRowRatio Y ᵥ* intMatrixCast5 W) j) : ℤ) : ℝ)) + firstRowRatio Y ᵥ* intMatrixCast5 W, blockUnipotent_isUnit _ w, fun j => ?_,
    fun a y => ?_⟩
  · have := abs_sub_round ((firstRowRatio Y ᵥ* intMatrixCast5 W) j)
    simpa [sub_eq_neg_add] using this
  · rw [blockUnipotent_mulVec, quadForm_complete_square3 s m, add_dotProduct, Matrix.dotProduct_mulVec, add_assoc]

theorem dot_sq_le_of_abs_le_half2 {t : Fin g → ℝ} (h : ∀ j, |t j| ≤ 1 / 2) (y : Fin g → ℝ) :
    (t ⬝ᵥ y) ^ 2 ≤ g / 4 * y ⬝ᵥ y := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t y
  have b : ∑ j, t j ^ 2 ≤ (g : ℝ) / 4 := by
    calc ∑ j, t j ^ 2 ≤ ∑ _j : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := h j
          nlinarith [abs_nonneg (t j), sq_abs (t j)]
      _ = g / 4 := by simp; ring
  have c : y ⬝ᵥ y = ∑ j, y j ^ 2 := by simp [dotProduct, sq]
  rw [c]
  exact a.trans (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem reduction_induction_step (ih : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → HasMinimaAtLeast Y μ →
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * quadForm5 Y (intMatrixCast5 U *ᵥ x))
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) {μ : ℝ} (p : 0 < μ) (h : HasMinimaAtLeast Y μ)
    (a : μ ≤ Y 0 0) (b : Y 0 0 ≤ 2 * μ) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U ∧
      ∀ x, μ * x ⬝ᵥ x ≤ (g + 2) ^ (g + 1) * quadForm5 Y (intMatrixCast5 U *ᵥ x) := by
  have m : Y 0 0 ≠ 0 := (p.trans_le a).ne'
  have h' : HasMinimaAtLeast (schurComplement4 Y) (μ / 2) := fun W w i => by
    obtain ⟨U, t, u, ht, e⟩ := exists_unimodular_split s m w
    have k := h U u i.succ
    have : (Pi.single i.succ 1 : Fin (g + 1) → ℝ) = Fin.cons 0 (Pi.single i 1) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Pi.single_apply, (Fin.succ_ne_zero i).symm]
    rw [this, e] at k
    simp only [dotProduct_single, zero_add, mul_one] at k
    have t2 : t i ^ 2 ≤ 1 / 4 := by
      have := ht i
      nlinarith [abs_nonneg (t i), sq_abs (t i)]
    nlinarith [mul_le_mul_of_nonneg_left t2 (p.trans_le a).le]
  obtain ⟨W, w, k⟩ := ih _ (schurComplement_isSymm2 s) _ (half_pos p) h'
  obtain ⟨U, t, u, ht, e⟩ := exists_unimodular_split s m w
  refine ⟨U, u, fun x => ?_⟩
  rw [← Fin.cons_self_tail x, e]
  generalize x 0 = c
  generalize Fin.tail x = y
  have d : (Fin.cons c y : Fin (g + 1) → ℝ) ⬝ᵥ Fin.cons c y = c ^ 2 + y ⬝ᵥ y := by
    simp [dotProduct, Fin.sum_univ_succ, sq]
  rw [d]
  have k := k y
  have cs := dot_sq_le_of_abs_le_half2 ht y
  have hDotNonneg : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hgNonneg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have C1 : (1 : ℝ) ≤ (g + 1) ^ g := one_le_pow₀ (by linarith)
  have hPowLe : ((g : ℝ) + 1) ^ g ≤ (g + 2) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
  generalize quadForm5 (schurComplement4 Y) (intMatrixCast5 W *ᵥ y) = q at k ⊢
  generalize y ⬝ᵥ y = n at *
  generalize t ⬝ᵥ y = z at *
  have q0 : 0 ≤ q := by
    by_contra hq
    have := mul_neg_of_pos_of_neg (lt_of_lt_of_le one_pos C1) (not_le.1 hq)
    nlinarith [mul_nonneg (half_pos p).le hDotNonneg]
  have A : c ^ 2 ≤ 2 * (c + z) ^ 2 + g / 2 * n := by nlinarith [sq_nonneg (c + 2 * z)]
  have B : μ * (c + z) ^ 2 ≤ Y 0 0 * (c + z) ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have hTermNonneg : 0 ≤ Y 0 0 * (c + z) ^ 2 := mul_nonneg (p.trans_le a).le (sq_nonneg _)
  have D : μ / 2 * n ≤ (g + 2) ^ g * q := k.trans (mul_le_mul_of_nonneg_right hPowLe q0)
  have D' := mul_le_mul_of_nonneg_left D (by linarith : (0 : ℝ) ≤ g + 2)
  have E : (2 : ℝ) ≤ (g + 2) ^ g * (g + 2) := by nlinarith
  have E' := mul_le_mul_of_nonneg_right E hTermNonneg
  have A' := mul_le_mul_of_nonneg_left A p.le
  rw [pow_succ ((g : ℝ) + 2)]
  nlinarith

theorem exists_unimodular_reduction (g : ℕ) : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → HasMinimaAtLeast Y μ →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * quadForm5 Y (intMatrixCast5 U *ᵥ x) := by
  induction g with
  | zero => exact fun Y _ μ _ _ => ⟨1, isUnit_one, fun x => by simp [quadForm5, dotProduct]⟩
  | succ g ih =>
    intro Y s μ p h
    let S : Set ℝ := {v | ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (i : _), IsUnit U ∧
      v = quadForm5 Y (intMatrixCast5 U *ᵥ Pi.single i 1)}
    have ne : S.Nonempty := ⟨_, 1, 0, isUnit_one, rfl⟩
    have lb : ∀ v ∈ S, μ ≤ v := by
      rintro _ ⟨U, i, u, rfl⟩
      exact h U u i
    have l : μ ≤ sInf S := le_csInf ne lb
    have h₀ : HasMinimaAtLeast Y (sInf S) := fun U u i => csInf_le ⟨μ, lb⟩ ⟨U, i, u, rfl⟩
    obtain ⟨_, ⟨U, i, u, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (by linarith : sInf S < 2 * sInf S)
    let U₁ := U.submatrix id (Equiv.swap 0 i)
    have u₁ : IsUnit U₁ := by
      rw [Matrix.isUnit_iff_isUnit_det] at u ⊢
      rw [Matrix.det_permute']
      exact (Units.isUnit _).mul u
    have e : intMatrixCast5 U₁ *ᵥ Pi.single 0 1 = intMatrixCast5 U *ᵥ Pi.single i 1 := by
      funext j
      simp [intMatrixCast5, U₁]
    have e₀ : ((intMatrixCast5 U₁)ᵀ * Y * intMatrixCast5 U₁) 0 0 = quadForm5 Y (intMatrixCast5 U *ᵥ Pi.single i 1) := by
      rw [← e, ← quadForm_conj_eq, quadForm_single2]
    have s₁ : ((intMatrixCast5 U₁)ᵀ * Y * intMatrixCast5 U₁).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, s.eq, Matrix.mul_assoc]
    have h₁ : HasMinimaAtLeast ((intMatrixCast5 U₁)ᵀ * Y * intMatrixCast5 U₁) (sInf S) := fun W w j => by
      rw [quadForm_conj_eq, Matrix.mulVec_mulVec, ← intMatrixCast_mul5]
      exact h₀ _ (u₁.mul w) j
    obtain ⟨W, w, k⟩ := reduction_induction_step ih s₁ (p.trans_le l) h₁ (by rw [e₀]; exact h₀ U u i) (by rw [e₀]; exact lt.le)
    refine ⟨U₁ * W, u₁.mul w, fun x => ?_⟩
    have k := k x
    rw [quadForm_conj_eq, Matrix.mulVec_mulVec, ← intMatrixCast_mul5] at k
    have x0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have c : ((g + 1 : ℕ) : ℝ) + 1 = g + 2 := by push_cast; ring
    rw [c]
    exact (mul_le_mul_of_nonneg_right l x0).trans k

theorem exists_unimodular_reduction_bound (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ) (s : Y.IsSymm) (μ : ℝ) (m : 0 < μ)
    (h : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U → ∀ i,
      μ ≤ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) i i) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x : Fin g → ℝ,
      μ * x ⬝ᵥ x ≤ (g + 1) ^ g * x ⬝ᵥ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) *ᵥ x := by
  obtain ⟨U, u, k⟩ := exists_unimodular_reduction g Y s μ m fun U u i => by
    rw [← quadForm_conj_eq, quadForm_single2]
    exact h U u i
  refine ⟨U, u, fun x => ?_⟩
  have k := k x
  rw [← quadForm_conj_eq] at k
  exact k

end diagonalEqualizer.K.IsFormulaDefinable

end
