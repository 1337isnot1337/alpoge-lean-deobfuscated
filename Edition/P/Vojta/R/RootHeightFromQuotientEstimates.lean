/- Reading edition
Derives a specialized polynomial root height bound from quotient height estimates by
absorbing the coefficient contributions into a larger growth function.
-/

module

public import P.Vojta.E.EffectiveSpecializationHeightReductions
import P.Vojta.R.RootHeightBounds
import P.Vojta.L.LogHeightSubadditivity

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Lang2
open StatementData NumberField Height MvPolynomial Module Finset

private theorem mul_growth_add_one_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) :
    (b + 1) * G b + 1 ≤ G' b := by
  have auxiliaryBlockCompatibility : id ≤ G := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 c))
  have hb : b + 2 ≤ G b := (Nat.le_self_pow (by omega) _).trans (h.1.2 b)
  calc (b + 1) * G b + 1 ≤ (G b + 2) ^ 2 := by nlinarith
    _ ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G b) := h.1.2 (G b)
    _ ≤ G^[97] (G^[2] b) := Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 97 _
    _ = G^[99] b := (Function.iterate_add_apply G 97 2 b).symm
    _ ≤ G' b := h.2 b

theorem implicit_derivative_height_from_quotient : ImplicitDerivativeHeightFromQuotient := by
  intro G G' hG hq g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  set p := R.map (aeval w).toRingHom
  have hcoeff (i : ℕ) : p.coeff i = aeval w (R.coeff i) := Polynomial.coeff_map _ i
  have hp0 : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hlc : aeval w (R.coeff p.natDegree) ≠ 0 := by
    rw [← hcoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  set N := p.natDegree
  set c : ℕ → F := fun i => aeval w (R.coeff i) / aeval w (R.coeff N)
  have hc : c N = 1 := div_self hlc
  have hRoot5 : ∑ i ∈ range (N + 1), c i * x ^ i = 0 := by
    have h : p.eval x = 0 := by rwa [Polynomial.eval_map]
    simp only [c, div_mul_eq_mul_div, ← sum_div, ← hcoeff]
    rw [← Polynomial.eval_eq_sum_range, h, zero_div]
  set S := ∑ l, ht (w l)
  have hS : 0 ≤ S := sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hDivBound (i : ℕ) : logHeight₁ (c i) ≤ finrank ℚ F * (G g * (1 + S)) := by
    have h := hq g F τ w (c i) ⟨R.coeff i, R.coeff N, hR.2 i, hR.2 N, hlc, mul_div_cancel₀ _ hlc⟩
    rwa [ht, div_le_iff₀ hd, mul_comm] at h
  have hsum : ∑ e : Fin (N + 1), logHeight₁ (c e) ≤ (g + 1) * (finrank ℚ F * (G g * (1 + S))) :=
    calc ∑ e : Fin (N + 1), logHeight₁ (c e) ≤ ∑ _e : Fin (N + 1), finrank ℚ F * (G g * (1 + S)) :=
          sum_le_sum fun e _ => hDivBound e
      _ = (N + 1) * (finrank ℚ F * (G g * (1 + S))) := by simp
      _ ≤ _ := by
          gcongr
          exact_mod_cast Polynomial.natDegree_map_le.trans hR.1
  have hx' := (Bounded2.log_height_root_le_of_monic_relation hc hRoot5).trans
    (add_le_add ((Bounded2.log_height_le_sum_log_height_single _).trans hsum) le_rfl)
  have hK : ((g + 1) * G g + 1 : ℝ) ≤ G' g := by exact_mod_cast mul_growth_add_one_le_lift hG g
  have hlog : Real.log 2 ≤ 1 + S := by linarith [Real.log_two_lt_d9]
  rw [ht, div_le_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + S) hd.le),
    mul_le_mul_of_nonneg_left hlog hd.le]

end ArithmeticCore.V.Vojta.Lang2
