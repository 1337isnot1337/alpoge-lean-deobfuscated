/- Reading edition
Establishes nonvanishing at nonzero even levels and transfers bounded theta height through
polarized period comparisons using a computable logarithmic height estimate.
-/

import P.Periods.S.SymplecticCorrespondenceLinearMaps
import P.Periods.L.LogHeightFromThetaRelations

namespace PeriodLatticeRealization

open Transcendence.K Matrix Module Height

theorem theta_values_ne_zero_of_even {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (hM : Even M) (M₀ : M ≠ 0) :
    thetaNullValue M Ω ≠ 0 := fun e => trivialAbelianVariety_ne_zero h hM M₀ 0 (funext fun b => by
  rw [theta_const_eq_translate h, translateWitt, zero_add, show thetaChar _ _ = 0 from congrFun e b, mul_zero, Pi.zero_apply])

theorem exists_computable_log_height_bound : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AlgebraicThetaPoint g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 → finrank ℚ L ≤ n → CellAssignment W →
      HasBoundedThetaHeight n W → HasPolarizedPeriodMaps z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.exists_proportional_theta_vectors k₀ hM z.siegelProof hW
  obtain ⟨μ, μ₀, hμ⟩ := z.hMatchesClass
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => theta_values_ne_zero_of_even hW (M := 8) (by decide) (by decide) (funext fun b => by
    rw [theta_level_eight_eq_phase_mul_constant hW, e, q, Pi.zero_apply, mul_zero])
  have hLeftNe := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := logHeight_ratio_bound_of_theta_relations (δ := LayeredIndex (Fin h) 2) (ε := LayeredIndex (Fin g) (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • thetaNullValue (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero hLeftNe) (theta_values_ne_zero_of_even hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h) (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := exists_quartic_theta_relation hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) : Fintype.card (LayeredIndex (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by omega, card _ _ _ (by omega) le_rfl two_pos]

theorem effective_theta_height_transfer : IsogenyHeightTransfer := by
  obtain ⟨H, hH, bound⟩ := exists_computable_log_height_bound
  refine ⟨fun n => 3 ^ (H (n + 8) + n), by fun_prop, ?_⟩
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.bounded_theta_height_of_log_height (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add, hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end PeriodLatticeRealization
