/- Reading edition
Proves equal floors force nearby reals and uses a pigeonhole argument on power basis
coefficients to obtain simultaneous Dirichlet approximation with an explicit bound on the
multiplier.
-/

module
public import P.Arithmetic.R.ReducedBasisComponentStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

open NumberField Module

private theorem abs_sub_lt_of_floor_eq {N x y : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊N * x⌋₊ = ⌊N * y⌋₊) : |x - y| < 1 / N := by
  have hx₁ := Nat.floor_le (mul_nonneg hN.le hx)
  have hx₂ := Nat.lt_floor_add_one (N * x)
  have hy₁ := Nat.floor_le (mul_nonneg hN.le hy)
  have hy₂ := Nat.lt_floor_add_one (N * y)
  rw [h] at hx₁ hx₂
  rw [abs_sub_lt_iff, lt_div_iff₀ hN, lt_div_iff₀ hN]
  constructor <;> linarith

theorem dirichlet_approx_from_primitive : dirichletApproxFromPrimitive := by
  intro hEval2 K _ _ θ H hθ hH t
  set d := finrank ℚ K
  set κ := 1 + ∑ i ∈ Finset.range d, H ^ i with hκ
  set N := ⌈8 * κ⌉₊
  have hHeightEq : 0 ≤ H := (house_nonneg _).trans hH
  have hsum : 0 ≤ ∑ i ∈ Finset.range d, H ^ i := Finset.sum_nonneg fun i _ ↦ pow_nonneg hHeightEq i
  have hNAux12 : 8 * κ ≤ N := Nat.le_ceil _
  have hN : (0 : ℝ) < N := by linarith
  obtain ⟨r, hr⟩ := hEval2 K θ hθ (fun w ↦ w.embedding (t w)) fun w hw ↦ by
    rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im]
  let box : Fin (N ^ d + 1) → Fin d → Fin N := fun j i ↦
    ⟨⌊N * Int.fract ((j : ℕ) * r i)⌋₊, (Nat.floor_lt (mul_nonneg hN.le (Int.fract_nonneg _))).2
      (mul_lt_of_lt_one_right hN (Int.fract_lt_one _))⟩
  obtain ⟨a, b, hab, hProduct3⟩ : ∃ a b : Fin (N ^ d + 1), a < b ∧ box a = box b := by
    obtain ⟨a, b, hNonzero, h⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
    rcases lt_or_gt_of_ne hNonzero with h' | h'
    · exact ⟨a, b, h', h⟩
    · exact ⟨b, a, h', h.symm⟩
  set n : Fin d → ℤ := fun i ↦ ⌊((b : ℕ) : ℝ) * r i⌋ - ⌊((a : ℕ) : ℝ) * r i⌋
  have hApprox2 : ∀ i, |(((b : ℕ) - a : ℕ) : ℝ) * r i - n i| < 1 / N := by
    intro i
    have key : (((b : ℕ) - a : ℕ) : ℝ) * r i - n i =
        Int.fract (((b : ℕ) : ℝ) * r i) - Int.fract (((a : ℕ) : ℝ) * r i) := by
      simp only [n, Int.fract, Nat.cast_sub (le_of_lt hab), Int.cast_sub]
      ring
    rw [key]
    exact abs_sub_lt_of_floor_eq hN (Int.fract_nonneg _) (Int.fract_nonneg _)
      (congrArg Fin.val (congrFun hProduct3 i)).symm
  refine ⟨(b : ℕ) - a, Nat.sub_pos_of_lt hab, (Nat.sub_le _ _).trans (Nat.le_of_lt_succ b.2),
    ∑ i, (n i : 𝓞 K) * θ ^ (i : ℕ), fun w ↦ ?_⟩
  have hEmbedding : w.embedding ((((b : ℕ) - a : ℕ) : K) * t w - ((∑ i, (n i : 𝓞 K) * θ ^ (i : ℕ) :
      𝓞 K) : K)) = ∑ i, (((((b : ℕ) - a : ℕ) : ℝ) * r i - n i : ℝ) : ℂ) *
        w.embedding (θ : K) ^ (i : ℕ) := by
    have := hr w
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_natCast, this,
      Finset.mul_sum, map_sum, map_pow, map_intCast]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hHouse3 : ‖w.embedding (θ : K)‖ ≤ H := (norm_embedding_le_house _ _).trans hH
  calc w ((((b : ℕ) - a : ℕ) : K) * t w - ((∑ i, (n i : 𝓞 K) * θ ^ (i : ℕ) : 𝓞 K) : K))
      = ‖∑ i, (((((b : ℕ) - a : ℕ) : ℝ) * r i - n i : ℝ) : ℂ) * w.embedding (θ : K) ^ (i : ℕ)‖ := by
        rw [← hEmbedding, InfinitePlace.norm_embedding_eq]
    _ ≤ ∑ i : Fin d, 1 / (N : ℝ) * H ^ (i : ℕ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hApprox2 i).le (pow_le_pow_left₀ (norm_nonneg _) hHouse3 _) (by positivity)
          (by positivity)
    _ = (∑ i ∈ Finset.range d, H ^ i) / N := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ H ^ i)]
        ring
    _ ≤ 1 / 4 := by
        rw [div_le_iff₀ hN]
        linarith

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
