/- Reading edition
Replaces arctan coordinates by algebraic functions a/√(1+a²) and 1/3 + exp(arsinh a),
proving injectivity, range and degree bounds so the reparametrized chart still reaches
every approximately reduced Gram matrix.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticCalculusAndBlockMatrices

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds.GraphParametrization
open Finset PfaffianCounting PfaffianCounting.A Real Matrix
variable {g : ℕ}

def shiftedCentralBlock (a : ℝ) : ℝ := a * (√(1 + a * a))⁻¹
def ad_period_on_grade_two (a : ℝ) : ℝ := 1 / 3 + a + (1 + a * a) * (√(1 + a * a))⁻¹

theorem one_add_mul_self_pos (a : ℝ) : 0 < 1 + a * a := by nlinarith [mul_self_nonneg a]
theorem sigmoid_eq_sin_arctan (a : ℝ) : shiftedCentralBlock a = sin (arctan a) := by rw [sin_arctan, shiftedCentralBlock, sq, div_eq_mul_inv]
theorem shiftedExp_eq_exp_arsinh (a : ℝ) : ad_period_on_grade_two a = 1 / 3 + exp (arsinh a) := by
  rw [exp_arsinh, ad_period_on_grade_two, sq, ← div_eq_mul_inv, div_sqrt, add_assoc]

theorem abs_sigmoid_lt_one (a : ℝ) : |shiftedCentralBlock a| < 1 := by
  have h := sqrt_pos.2 (one_add_mul_self_pos a)
  rw [shiftedCentralBlock, ← div_eq_mul_inv, abs_div, abs_of_pos h, div_lt_one h]
  exact lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem sigmoid_injective {a b : ℝ} (h : shiftedCentralBlock a = shiftedCentralBlock b) : a = b := by
  rw [sigmoid_eq_sin_arctan, sigmoid_eq_sin_arctan, sin_arctan, sin_arctan] at h
  exact arctan_injective (by rw [arctan_eq_arcsin, arctan_eq_arcsin, h])

theorem exists_scaled_sigmoid_eq {c u : ℝ} (h : |u| < c) : ∃ a, c * shiftedCentralBlock a = u := by
  have c0 := (abs_nonneg u).trans_lt h
  have k : |u / c| < 1 := by rwa [abs_div, abs_of_pos c0, div_lt_one c0]
  rw [abs_lt] at k
  refine ⟨tan (arcsin (u / c)), ?_⟩
  rw [sigmoid_eq_sin_arctan, arctan_tan (neg_pi_div_two_lt_arcsin.2 k.1) (arcsin_lt_pi_div_two.2 k.2), sin_arcsin k.1.le k.2.le,
    mul_div_cancel₀ _ c0.ne']

theorem abs_scaled_sigmoid_le {c : ℝ} (h : 0 ≤ c) (a : ℝ) : |c * shiftedCentralBlock a| ≤ c := by
  rw [abs_mul, abs_of_nonneg h]; exact mul_le_of_le_one_right h (abs_sigmoid_lt_one a).le

theorem one_third_lt_shiftedExp (a : ℝ) : 1 / 3 < ad_period_on_grade_two a := by rw [shiftedExp_eq_exp_arsinh]; linarith [exp_pos (arsinh a)]
theorem inv_shiftedExp_pos_lt_three (a : ℝ) : 0 < (ad_period_on_grade_two a)⁻¹ ∧ (ad_period_on_grade_two a)⁻¹ < 3 :=
  ⟨inv_pos.2 (by linarith [one_third_lt_shiftedExp a]), inv_lt_of_inv_lt₀ three_pos (by linarith [one_third_lt_shiftedExp a])⟩

def normalizedCoordinate (l : KernelTestBounds g) (a : ℝ) : ℝ :=
  l.elim (fun _ => 3 / 4 * shiftedCentralBlock a) fun p => if p.1.1 = p.1.2 then (ad_period_on_grade_two a)⁻¹ / 2 - 1 else 3 / 4 * shiftedCentralBlock a
def tanCoordinates (x : KernelTestBounds g → ℝ) : KernelTestBounds g → ℝ := fun l => tan (π / 2 * normalizedCoordinate l (x l))

theorem scaledArctan_reparam_eq (x : KernelTestBounds g → ℝ) (l : KernelTestBounds g) : exceptionRateNNReal (tanCoordinates x l) = normalizedCoordinate l (x l) := by
  have h := fun a => (abs_scaled_sigmoid_le (c := 3 / 4) (by norm_num) a).trans_lt (show (3 / 4 : ℝ) < 1 by norm_num)
  refine scaledArctan_tan ?_
  rcases l with p | p
  · exact h _
  · simp only [normalizedCoordinate, Sum.elim_inr]
    split_ifs
    exacts [abs_lt.2 ⟨by linarith [(inv_shiftedExp_pos_lt_three (x (.inr p))).1], by linarith [(inv_shiftedExp_pos_lt_three (x (.inr p))).2]⟩, h _]

theorem reparam_injective {x y : KernelTestBounds g → ℝ} (h : tanCoordinates x = tanCoordinates y) : x = y := funext fun l => by
  have k := (scaledArctan_reparam_eq x l).symm.trans (h ▸ scaledArctan_reparam_eq y l)
  rcases l with p | p
  · exact sigmoid_injective (mul_left_cancel₀ (by norm_num) k)
  · simp only [normalizedCoordinate, Sum.elim_inr] at k
    split_ifs at k
    · have : ad_period_on_grade_two (x (.inr p)) = ad_period_on_grade_two (y (.inr p)) := inv_injective (by linarith)
      rw [shiftedExp_eq_exp_arsinh, shiftedExp_eq_exp_arsinh] at this
      exact arsinh_injective (exp_injective (add_left_cancel this))
    · exact sigmoid_injective (mul_left_cancel₀ (by norm_num) k)

theorem realCoord_reparam (p : IsSplitGadget g) (x : KernelTestBounds g → ℝ) : leftParameter p (tanCoordinates x) = 3 / 4 * shiftedCentralBlock (x (.inl p)) := scaledArctan_reparam_eq x _
theorem centralEntry_reparam {i j : Fin g} (h : i < j) (x : KernelTestBounds g → ℝ) : nu2 i j (tanCoordinates x) = 3 / 4 * shiftedCentralBlock (x (.inr ⟨(i, j), h.le⟩)) := by
  rw [nu2, dif_pos h]; exact (scaledArctan_reparam_eq x _).trans (if_neg h.ne)
theorem diagFactor_reparam (i : Fin g) (x : KernelTestBounds g → ℝ) : diagonalFactor i (tanCoordinates x) = (ad_period_on_grade_two (x (.inr ⟨(i, i), le_rfl⟩)))⁻¹ := by
  rw [diagonalFactor, dif_pos i.2]
  simp only [scaledArctan_reparam_eq, normalizedCoordinate, Sum.elim_inr, if_true, Fin.eta]
  ring

theorem diagFactor_mul_inv_cumProd (t : KernelTestBounds g → ℝ) (i : Fin g) : diagonalFactor i t * inverseDiagonal i t = (hIdem4 i t)⁻¹ := by
  rw [inverseDiagonal, cumProd_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ (diagFactor_pos_le_four _ t).1.ne', mul_one]

theorem inv_cumProd_reparam_ratio_bounds (x : KernelTestBounds g → ℝ) : (∀ i j : Fin g, (i : ℕ) + 1 = j → inverseDiagonal i (tanCoordinates x) ≤ 3 * inverseDiagonal j (tanCoordinates x)) ∧
    ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ inverseDiagonal i (tanCoordinates x) := by
  have k : ∀ j : Fin g, (hIdem4 j (tanCoordinates x))⁻¹ ≤ 3 * inverseDiagonal j (tanCoordinates x) := fun j => by
    rw [← diagFactor_mul_inv_cumProd, diagFactor_reparam]; exact mul_le_mul_of_nonneg_right (inv_shiftedExp_pos_lt_three _).2.le ((inverse_diagonal_bounds _).pos j).le
  refine ⟨fun i j h => by have := k j; rwa [← h] at this, fun i h => ?_⟩
  have := k i
  rw [h, show hIdem4 0 (tanCoordinates x) = 1 from rfl, inv_one] at this
  linarith

theorem exists_reparam_of_gram_approx {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : IsSplitGadget g → ℝ) (hX : ∀ p, |X p| < 3 / 4)
    (n1 : ∀ i, ν i i = 1) (hOffDiag8 : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |ldlEntry Y i j - d i * ν i j| ≤ η) :
    ∃ x, (∀ p, leftParameter p (tanCoordinates x) = X p) ∧ ∀ i j, i ≤ j → gramEntry i j (tanCoordinates x) = Y i j := by
  obtain ⟨t, a1, a2, a3⟩ := exists_param_of_gram_approx X (fun p => (hX p).trans (by norm_num)) n1 hOffDiag8 d0 d1 d2 hη h
  have w : ∀ i, d i - η ≤ inverseDiagonal i t ∧ inverseDiagonal i t ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1, ← a2] at this
    constructor <;> linarith [this.1, this.2]
  have k : ∀ l, ∃ a, normalizedCoordinate l a = exceptionRateNNReal (t l) := by
    rintro (p | ⟨⟨i, j⟩, hij⟩)
    · exact exists_scaled_sigmoid_eq (show |leftParameter p t| < _ from a1 p ▸ hX p)
    rcases hij.eq_or_lt with e | l
    · obtain rfl : i = j := e
      have hLtThree : diagonalFactor i t < 3 := lt_of_mul_lt_mul_right (a := inverseDiagonal i t) (by
        rw [diagFactor_mul_inv_cumProd]
        obtain ⟨_ | k, hk⟩ := i
        · rw [show hIdem4 _ t = 1 from rfl, inv_one]; linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]
        · have hk' := Nat.lt_of_succ_lt hk
          change inverseDiagonal ⟨k, hk'⟩ t < _
          linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩])
        ((inverse_diagonal_bounds t).pos i).le
      have hInvSubPos : 0 < (diagonalFactor i t)⁻¹ - 1 / 3 := by rw [sub_pos, one_div]; exact inv_strictAnti₀ (diagFactor_pos_le_four _ t).1 hLtThree
      refine ⟨sinh (log ((diagonalFactor i t)⁻¹ - 1 / 3)), ?_⟩
      simp only [normalizedCoordinate, Sum.elim_inr, if_true]
      rw [shiftedExp_eq_exp_arsinh, arsinh_sinh, exp_log hInvSubPos, add_sub_cancel, inv_inv, diagonalFactor, dif_pos i.2]
      ring
    · have l : i < j := l
      have e := pivot_eq_of_exact (wittVariables t) (inverse_diagonal_bounds t).pos (fun i j l => (a3 i j l).symm) i j hij
      have b := abs_sub_abs_le_abs_sub (ldlEntry Y i j) (d i * ν i j)
      have c := h i j hij
      rw [e] at b c
      rw [abs_mul, abs_mul, abs_of_pos (d0 i), abs_of_pos ((inverse_diagonal_bounds t).pos i)] at b
      have : |nu2 i j t| < 3 / 4 := lt_of_mul_lt_mul_left (a := inverseDiagonal i t) (by
        linarith [(w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (hOffDiag8 i j l) (d0 i).le]) ((inverse_diagonal_bounds t).pos i).le
      rw [nu2, dif_pos l] at this
      simp only [normalizedCoordinate, Sum.elim_inr, if_neg l.ne]
      exact exists_scaled_sigmoid_eq this
  choose x hx using k
  obtain rfl : tanCoordinates x = t := funext fun l => scaledArctan_injective ((scaledArctan_reparam_eq x l).trans (hx l))
  exact ⟨x, a1, a3⟩

theorem abs_coord_le_of_mulVec_small {Y : Matrix (Fin g) (Fin g) ℝ} {N ε : ℝ} (hNPos23 : 0 < N) (h1 : ∀ i, 1 < N * Y i i)
    (h2 : ∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, Y i i * m i ^ 2 < N * (m ⬝ᵥ Y *ᵥ m)) {m : Fin g → ℝ} (h : ∀ i, |(Y *ᵥ m) i| ≤ ε)
    (i : Fin g) : |m i| ≤ N ^ 2 * (g * ε) := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun j => |m j|) ⟨i, mem_univ i⟩
  have e0 := (abs_nonneg _).trans (h i)
  refine (ha i (mem_univ i)).trans ?_
  rcases eq_or_ne (m a) 0 with z | z
  · rw [z, abs_zero]; positivity
  have hNotZero := h2 m fun e => z (congrFun e a)
  have hSingleLe := single_le_sum (f := fun i => Y i i * m i ^ 2) (fun i _ => mul_nonneg
    ((mul_pos_iff_of_pos_left hNPos23).1 (one_pos.trans (h1 i))).le (sq_nonneg _)) (mem_univ a)
  have hQuadLe : m ⬝ᵥ Y *ᵥ m ≤ g * (|m a| * ε) := (le_abs_self _).trans (abs_sum_le_card_mul3 univ (by positivity) fun j _ =>
    (abs_mul _ _).trans_le (mul_le_mul (ha j (mem_univ j)) (h j) (abs_nonneg _) (abs_nonneg _)))
  have hMulLe := mul_le_mul_of_nonneg_left ((hSingleLe.trans hNotZero.le).trans (mul_le_mul_of_nonneg_left hQuadLe hNPos23.le)) hNPos23.le
  have hMulSq := mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg (m a))
  rw [← sq_abs] at hMulLe hMulSq
  exact le_of_mul_le_mul_left (by linarith) (abs_pos.2 z)

section
variable {ι : Type} {L : List (hasGraphSizeBound ι)} (hL : ∀ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) ∈ L)
include hL

theorem scaled_sigmoid_mem_pow_two (c : ℝ) (l : ι) : (fun x => c * shiftedCentralBlock (x l)) ∈ W L ^ 2 :=
  Submodule.smul_mem _ c (A.mul_mem_pow_add3 ((pow_one (W L)).ge (coord_mem_span2 l)) (mem_W_pow_one_of_mem (hL l)))

theorem shiftedExp_mem_pow_three (l : ι) : (fun x => ad_period_on_grade_two (x l)) ∈ W L ^ 3 :=
  have c := (pow_one (W L)).ge (coord_mem_span2 l)
  add_mem (add_mem (const_mem_pow _) (up (by norm_num) c)) (A.mul_mem_pow_add3 (add_mem (const_mem_pow 1) (A.mul_mem_pow_add3 c c)) (mem_W_pow_one_of_mem (hL l)))

theorem imag_entry_reparam_mem_pow (e : KernelTestBounds g → ι) (i j : Fin g) : (fun x => gramEntry i j (tanCoordinates (x ∘ e))) ∈ W L ^ (3 * g + 2 + 2) := by
  have a : ∀ i j, (fun x => nu2 i j (tanCoordinates (x ∘ e))) ∈ W L ^ 2 := fun i j => by
    by_cases h : i < j
    · simp only [centralEntry_reparam h]; exact scaled_sigmoid_mem_pow_two hL _ _
    · rw [nu2, dif_neg h]; exact const_mem_pow _
  have b : ∀ k ≤ g, (fun x => (hIdem4 k (tanCoordinates (x ∘ e)))⁻¹) ∈ W L ^ (3 * k) := fun k hk => by
    induction k with
    | zero => exact const_mem_pow (1 : ℝ)⁻¹
    | succ k ih =>
      simp only [cumProd_succ, mul_inv, diagFactor_reparam ⟨k, hk⟩, inv_inv]
      exact A.mul_mem_pow_add3 (ih (Nat.le_of_succ_le hk)) (shiftedExp_mem_pow_three hL _)
  have c : (fun x => gramEntry i j (tanCoordinates (x ∘ e))) =
      ∑ k : Fin g, (fun x => (hIdem4 (k + 1) (tanCoordinates (x ∘ e)))⁻¹) * (fun x => nu2 k i (tanCoordinates (x ∘ e))) * fun x => nu2 k j (tanCoordinates (x ∘ e)) :=
    funext fun x => by simp [gramEntry, weightedGramEntry, inverseDiagonal]
  rw [c]
  exact sum_mem fun k _ => A.mul_mem_pow_add3 (A.mul_mem_pow_add3 (up (Nat.mul_le_mul_left 3 k.2) (b _ k.2)) (a k i)) (a k j)

theorem hasBoundedPartials_sqrt_inv [Fintype ι] [DecidableEq ι] (h : ∀ f ∈ L, ∃ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) = f) : HasBoundedPartials 4 L := by
  intro f hf
  obtain ⟨l, rfl⟩ := h f hf
  have p := fun a => (sqrt_pos.2 (one_add_mul_self_pos a)).ne'
  refine ⟨fun k => (ContDiff.sqrt (by fun_prop) fun x => (one_add_mul_self_pos _).ne').inv fun x => p _, fun j => ?_⟩
  have d : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (√(1 + a * a))⁻¹)
      (-(a * ((√(1 + a * a))⁻¹ * ((√(1 + a * a))⁻¹ * (√(1 + a * a))⁻¹)))) a := fun a =>
    (((((hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)).const_add 1).sqrt (one_add_mul_self_pos a).ne').fun_inv (p a)).congr_deriv (by
      have := p a
      field_simp
      ring)
  have w := mem_W_pow_one_of_mem (hL l)
  refine Set.mem_of_eq_of_mem (funext fun x => (fderiv_comp_real_function_apply (u := fun x => x l) (differentiableAt_apply l x) (d (x l)) _).trans
    (congrArg _ (DFunLike.congr_fun (hasFDerivAt_apply l x).fderiv _))) ?_
  exact A.mul_mem_pow_add3 (D' := 0) (neg_mem (A.mul_mem_pow_add3 ((pow_one (W L)).ge (coord_mem_span2 l)) (A.mul_mem_pow_add3 w (A.mul_mem_pow_add3 w w)))) (const_mem_pow _)
end

end GrowthBounds.GraphParametrization
