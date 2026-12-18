/- Reading edition
Embeds ℤ² via ((x+y)/2,(x-y)/2) and averages shifts s < h (h > 0), giving weighted
box distance ≤ √2/(2*h) * ∑ load for nonnegative loads on axis ±2-step pairs.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion

namespace ShiftedBoxes

noncomputable def latticeEmbed (p : ℤ × ℤ) : EuclideanPlane := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem latticeEmbed_injective : Function.Injective latticeEmbed := by
  intro p q hpq
  have h₀ : ((p.1 : ℝ) + p.2) / 2 = ((q.1 : ℝ) + q.2) / 2 := congrArg (fun z : EuclideanPlane => z 0) hpq
  have h₁ : ((p.1 : ℝ) - p.2) / 2 = ((q.1 : ℝ) - q.2) / 2 := congrArg (fun z : EuclideanPlane => z 1) hpq
  have e₁ : (p.1 : ℝ) = q.1 := by linarith
  have e₂ : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)

theorem dist_latticeEmbed_eq (p q : ℤ × ℤ) :
    dist (latticeEmbed p) (latticeEmbed q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [latticeEmbed, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem dist_latticeEmbed_le_l1 (p q : ℤ × ℤ) :
    dist (latticeEmbed p) (latticeEmbed q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  push_cast
  rw [dist_latticeEmbed_eq, Real.sqrt_le_left (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2)]
  nlinarith [mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem dist_latticeEmbed_le_of_coord_le {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (latticeEmbed p) (latticeEmbed q) ≤ m := by
  have h₁' : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans h₁'
  rw [dist_latticeEmbed_eq, Real.sqrt_le_left hm]
  linarith [sq_le_sq' (abs_le.1 h₁').1 (abs_le.1 h₁').2, sq_le_sq' (abs_le.1 h₂').1 (abs_le.1 h₂').2]

theorem dist_latticeEmbed_eq_of_coord_eq {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (latticeEmbed p) (latticeEmbed q) = m := by
  have h₁' : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [dist_latticeEmbed_eq, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), h₁', h₂', add_self_div_two,
    Real.sqrt_sq m.cast_nonneg]

def boxCoord (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem boxCoord_mono (hh : 0 < h) {t t' : ℤ} (htLe : t ≤ t') : boxCoord h s t ≤ boxCoord h s t' :=
  Int.ediv_le_ediv (by positivity) (by omega)

theorem le_boxCoord_of_mul_le (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ boxCoord h s t :=
  Int.le_ediv_of_mul_le (by positivity) (by nlinarith [Int.natCast_nonneg s])

theorem boxCoord_le_of_le_mul (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : boxCoord h s t ≤ m := by
  have hs' : (s : ℤ) < h := by exact_mod_cast hs
  have hh : (0 : ℤ) < h := by omega
  exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith))

theorem sum_abs_boxCoord_sub_shift_eq_one (hh : 0 < h) (t : ℤ) : ∑ s ∈ range h, |boxCoord h s t - boxCoord h s (t + 2)| = 1 := by
  have hBoxCoordDiff (s : ℕ) : |boxCoord h s t - boxCoord h s (t + 2)| = boxCoord h (s + 1) t - boxCoord h s t := by
    have e : boxCoord h s (t + 2) = boxCoord h (s + 1) t := by
      unfold boxCoord
      congr 1
      push_cast
      ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (boxCoord_mono hh (by omega))), e]
  have hlast : boxCoord h h t = boxCoord h 0 t + 1 := by
    have := Int.add_mul_ediv_right t 1 (show (2 * h : ℤ) ≠ 0 by positivity)
    simpa [boxCoord] using this
  rw [sum_congr rfl fun s _ => hBoxCoordDiff s, sum_range_sub fun s => boxCoord h s t, hlast, add_sub_cancel_left]

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (boxCoord h s p.1, boxCoord h s p.2)

def ForwardStep (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem ForwardStep.sum_dist_box_le (hh : 0 < h) {p q : ℤ × ℤ} (hpq : ForwardStep p q) :
    ∑ s ∈ range h, dist (latticeEmbed (box h s p)) (latticeEmbed (box h s q)) ≤ √2 / 2 := by
  have hSumEqOne : ∑ s ∈ range h, (|(box h s p).1 - (box h s q).1| + |(box h s p).2 - (box h s q).2|) = 1 := by
    rcases hpq with rfl | rfl <;> simpa [box] using sum_abs_boxCoord_sub_shift_eq_one hh _
  refine (sum_le_sum fun s _ => dist_latticeEmbed_le_l1 _ _).trans ?_
  rw [← mul_sum, ← Int.cast_sum, hSumEqOne, Int.cast_one, mul_one]

theorem exists_shift_weighted_dist_le (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, ForwardStep (p w) (q w) ∨ ForwardStep (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (latticeEmbed (box h s (p w))) (latticeEmbed (box h s (q w))) ≤ √2 / (2 * h) * ∑ w, load w := by
  have hDistSumLe (w : W) : ∑ s ∈ range h, dist (latticeEmbed (box h s (p w))) (latticeEmbed (box h s (q w))) ≤ √2 / 2 := by
    rcases hpq w with hw | hw
    · exact hw.sum_dist_box_le hh
    · simpa only [dist_comm] using hw.sum_dist_box_le hh
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have hsum : ∑ s ∈ range h, ∑ w, load w * dist (latticeEmbed (box h s (p w))) (latticeEmbed (box h s (q w))) ≤
      ∑ _s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    calc _ = ∑ w, load w * ∑ s ∈ range h, dist (latticeEmbed (box h s (p w))) (latticeEmbed (box h s (q w))) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ w, load w * (√2 / 2) := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hDistSumLe w) (hl w)
      _ = _ := by
          rw [← sum_mul, sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') hsum
  exact ⟨s, mem_range.1 hs, hle⟩

end ShiftedBoxes

end TensorWordExpansion

end AuxiliaryTheory
