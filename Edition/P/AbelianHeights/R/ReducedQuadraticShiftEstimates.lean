/- Reading edition
Expands quadratic forms under integer shifts, bounds the cross term for reduced positive
matrices, and proves a lower bound for the quadratic increase controlled by the shifted
lattice vector.
-/

module
public import P.AbelianHeights.G.GaussianThetaTailEstimates

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

variable {g : ℕ}

private lemma dotProduct_mulVec_triple_sum (Y : Matrix (Fin g) (Fin g) ℝ) (x y : Fin g → ℝ) :
    x ⬝ᵥ Y *ᵥ y = ∑ i, ∑ j, x i * Y i j * y j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

private lemma dot_product_mul_vec_comm_of_is_symm4 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.IsSymm)
    (x y : Fin g → ℝ) : y ⬝ᵥ Y *ᵥ x = x ⬝ᵥ Y *ᵥ y := by
  rw [dotProduct_mulVec_triple_sum, dotProduct_mulVec_triple_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hY.apply i j]
  ring

private lemma quad_form_shift_expansion {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.IsSymm)
    (w v : Fin g → ℝ) (N : ℝ) :
    (w + N • v) ⬝ᵥ Y *ᵥ (w + N • v) - w ⬝ᵥ Y *ᵥ w =
      2 * N * (w ⬝ᵥ Y *ᵥ v) + N ^ 2 * (v ⬝ᵥ Y *ᵥ v) := by
  have hc := dot_product_mul_vec_comm_of_is_symm4 hY w v
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul] at hc ⊢
  rw [hc]
  ring

private lemma abs_le_sq_int2 (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]

private lemma IsReducedImaginaryPart.const_nonneg {c C : ℝ} {Y : Matrix (Fin g) (Fin g) ℝ} (hc : 0 < c)
    (hY : IsReducedImaginaryPart c C Y) (i : Fin g) : 0 ≤ C := by
  obtain ⟨-, hoff, -, hdiag⟩ := hY
  have h := hoff i i
  rw [min_self] at h
  by_contra hC'
  have hC := not_le.mp hC'
  have := mul_neg_of_neg_of_pos hC (lt_of_lt_of_le hc (hdiag i))
  linarith [abs_nonneg (Y i i)]

private lemma abs_bilinear_le {c C R : ℝ} {Y : Matrix (Fin g) (Fin g) ℝ} (hc : 0 < c)
    (hY : IsReducedImaginaryPart c C Y) (w : Fin g → ℝ) (hw : ∀ i, |w i| ≤ R) (k : Fin g → ℤ) :
    |w ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)| ≤
      g * R * C * (((fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)) / c) := by
  obtain ⟨hsymm, hoff, hScaledEq2, hdiag⟩ := hY
  have hY : IsReducedImaginaryPart c C Y := ⟨hsymm, hoff, hScaledEq2, hdiag⟩
  set S := ∑ j, Y j j * (k j : ℝ) ^ 2 with hS
  have hTermBound : ∀ i j, |w i * Y i j * (k j : ℝ)| ≤ R * C * (Y j j * (k j : ℝ) ^ 2) := by
    intro i j
    have hR : 0 ≤ R := (abs_nonneg _).trans (hw i)
    have hC : 0 ≤ C := hY.const_nonneg hc i
    have hYjjNonneg : 0 ≤ Y j j := hc.le.trans (hdiag j)
    have hYijLe : |Y i j| ≤ C * Y j j :=
      (hoff i j).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
    rw [abs_mul, abs_mul]
    calc |w i| * |Y i j| * |(k j : ℝ)| ≤ R * (C * Y j j) * (k j : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul (hw i) hYijLe (abs_nonneg _) hR) (abs_le_sq_int2 (k j))
            (abs_nonneg _) (mul_nonneg hR (mul_nonneg hC hYjjNonneg))
      _ = R * C * (Y j j * (k j : ℝ) ^ 2) := by ring
  have hsum : |w ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)| ≤ g * R * C * S := by
    rw [dotProduct_mulVec_triple_sum]
    calc |∑ i, ∑ j, w i * Y i j * (k j : ℝ)|
        ≤ ∑ i, |∑ j, w i * Y i j * (k j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |w i * Y i j * (k j : ℝ)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin g, ∑ j, R * C * (Y j j * (k j : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hTermBound i j
      _ = g * R * C * S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS,
            ← Finset.mul_sum]
          ring
  have hGRCNonneg : 0 ≤ (g : ℝ) * R * C := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · simp [hg]
    · have i : Fin g := ⟨0, hg⟩
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hw i)))
        (hY.const_nonneg hc i)
  have hSLe : S ≤ ((fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)) / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact hScaledEq2 _
  exact hsum.trans (mul_le_mul_of_nonneg_left hSLe hGRCNonneg)

public theorem reduced_quad_shift_bound : ShiftedQuadFormLowerBound := by
  intro g c C R N Y w k hc hN hY hw
  set v : Fin g → ℝ := fun i => (k i : ℝ) with hWitness
  have hshift : shiftedLatticePoint2 w N k = w + N • v := by
    funext i
    simp [shiftedLatticePoint2, hWitness]
  refine ⟨?_, ?_⟩
  · rw [hshift, quad_form_shift_expansion hY.1]
    have hQuadBound := abs_bilinear_le hc hY w hw k
    have hNegAbsLe := neg_abs_le (w ⬝ᵥ Y *ᵥ v)
    have h : 0 ≤ N * (w ⬝ᵥ Y *ᵥ v + g * R * C * ((v ⬝ᵥ Y *ᵥ v) / c)) :=
      mul_nonneg hN (by linarith)
    have e : N * (N - 2 * g * C * R / c) * (v ⬝ᵥ Y *ᵥ v) =
        2 * N * (w ⬝ᵥ Y *ᵥ v) + N ^ 2 * (v ⬝ᵥ Y *ᵥ v) -
          2 * (N * (w ⬝ᵥ Y *ᵥ v + g * R * C * ((v ⬝ᵥ Y *ᵥ v) / c))) := by
      field_simp
      ring
    linarith
  · obtain ⟨-, -, hScaledEq2, hdiag⟩ := hY
    calc c ^ 2 * ∑ i, (k i : ℝ) ^ 2 = c * ∑ i, c * v i ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [hWitness]
          ring
      _ ≤ c * ∑ i, Y i i * v i ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)) hc.le
      _ ≤ v ⬝ᵥ Y *ᵥ v := hScaledEq2 v

end ArithmeticCore.AbelianHeights2
