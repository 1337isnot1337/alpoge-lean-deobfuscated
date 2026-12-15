/- Reading edition
Shows the bilinear torsion combination is analytic in both variables, periodic in the
strip and bounded by p⁴ times the coefficient bound times squared family bounds, using
shift reindexing.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

open StatementData Real Matrix
open scoped Classical

namespace BilinearBoundsFromShift

lemma add_one_row_eq_single {p : ℕ} (m : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) :
    (m + 1) i = m i + Pi.single i 1 := by
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

lemma abs_im_add_le_succ {Y : ℝ} {t s : ℂ} (ht : |t.im| ≤ Y) (hs : ‖s‖ ≤ 1) :
    |(t + s).im| ≤ Y + 1 := by
  rw [Complex.add_im]
  calc |t.im + s.im| ≤ |t.im| + |s.im| := abs_add_le _ _
    _ ≤ Y + 1 := add_le_add ht ((Complex.abs_im_le_norm s).trans hs)

lemma card_matrix_zmod_two (p : ℕ) [NeZero p] : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
  rw [Fintype.card_eq_nat_card, Matrix.card_matrix, Nat.card_zmod]
  simp

end BilinearBoundsFromShift

open BilinearBoundsFromShift in
theorem bilinear_bounds_of_shift : BilinearBoundsFromShift := by
  intro hshift p _ Λ l Y B S S' G G' c hY hS hS' hc hB
  have hG : ∀ a t, |t.im| ≤ Y + 1 → AnalyticAt ℂ (G a) t := fun a t ht => (hS.2.2 a).1 t ht
  have hG' : ∀ a t, |t.im| ≤ Y + 1 → AnalyticAt ℂ (G' a) t := fun a t ht => (hS'.2.2 a).1 t ht
  have h0 := hshift p Λ l Y S G 0 hY hS
  have h1 := hshift p Λ l Y S' G' 1 hY hS'
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht
    have ht' : |t.im| ≤ Y := ht
    show AnalyticAt ℂ (fun t => ∑ m, c m * (G (m 0) t * G' (m 1) (t + s))) t
    apply Finset.analyticAt_fun_sum
    intro m _
    refine analyticAt_const.mul ((hG _ _ (by linarith)).mul ?_)
    exact AnalyticAt.comp (g := G' (m 1)) (f := fun x => x + s)
      (hG' _ _ (abs_im_add_le_succ ht' hs)) (by fun_prop)
  · intro t ht s hs
    have hs' : ‖s‖ ≤ 1 := by simpa using hs
    show AnalyticAt ℂ (fun s => ∑ m, c m * (G (m 0) t * G' (m 1) (t + s))) s
    apply Finset.analyticAt_fun_sum
    intro m _
    refine analyticAt_const.mul (analyticAt_const.mul ?_)
    exact AnalyticAt.comp (g := G' (m 1)) (f := fun x => t + x)
      (hG' _ _ (abs_im_add_le_succ ht hs')) (by fun_prop)
  · intro t s ht hs
    have htSpec := abs_im_add_le_succ ht hs
    refine ⟨?_, ?_⟩
    · show ∑ m, c m * (G (m 0) (t + 1) * G' (m 1) (t + 1 + s)) =
        ∑ m, c m * (G (m 0) t * G' (m 1) (t + s))
      have e : ∀ m : Matrix (Fin 2) (Fin 2) (ZMod p),
          c m * (G (m 0) (t + 1) * G' (m 1) (t + 1 + s)) =
            c (m + 1) * (G ((m + 1) 0) t * G' ((m + 1) 1) (t + s)) := by
        intro m
        rw [hc, add_one_row_eq_single, add_one_row_eq_single, h0 _ t (by linarith), show t + 1 + s = t + s + 1 by ring,
          h1 _ _ htSpec]
      simp_rw [e]
      exact Equiv.sum_comp (Equiv.addRight 1) (fun m => c m * (G (m 0) t * G' (m 1) (t + s)))
    · have hK : 0 ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) := by positivity
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
      calc ‖bilinearCombination G G' c t s‖ ≤ ∑ m, ‖c m * (G (m 0) t * G' (m 1) (t + s))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m : Matrix (Fin 2) (Fin 2) (ZMod p),
              B * (((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2)) *
                ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2))) := by
            apply Finset.sum_le_sum
            intro m _
            rw [norm_mul, norm_mul]
            exact mul_le_mul (hB m) (mul_le_mul ((hS.2.2 (m 0)).2 t (by linarith)).1
              ((hS'.2.2 (m 1)).2 (t + s) htSpec).1 (norm_nonneg _) hK) (by positivity) hB0
        _ = p ^ 4 * B * ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, card_matrix_zmod_two, nsmul_eq_mul]
            push_cast
            ring

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
