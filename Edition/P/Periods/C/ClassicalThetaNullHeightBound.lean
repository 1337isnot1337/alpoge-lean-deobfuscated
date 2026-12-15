/- Reading edition
Adjoins a primitive 128th root of unity, bounding the degree by 64, shows heights are
invariant under field isomorphisms and grow at most 64 times under such extensions, and
bounds classical theta null heights.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.E.ExplicitThetaHeightAndPeriodTransfers
import P.AdditionalResults.N.NumberFieldHeightInvarianceAndBounds

namespace PeriodLatticeRealization.ConcreteEstimates

namespace ClassicalThetaNullHeight

open Transcendence.K NumberField Height Module IntermediateField

variable {L : Type} [Field L] [NumberField L]

theorem root_pow_sixtyFour_eq_neg_one : ex (1 / 64) ^ 64 = -1 := by
  rw [ex, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem isIntegral_root_sixtyFour : IsIntegral ℚ (ex (1 / 64)) :=
  ⟨Polynomial.X ^ 64 + Polynomial.C 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_one, Polynomial.eval₂_one, root_pow_sixtyFour_eq_neg_one,
      neg_add_cancel]⟩

theorem finrank_adjoin_root_le2 : finrank ℚ ℚ⟮ex (1 / 64)⟯ ≤ 64 := by
  rw [IntermediateField.adjoin.finrank isIntegral_root_sixtyFour]
  have h := minpoly.min ℚ (ex (1 / 64)) (Polynomial.monic_X_pow_add_C (1 : ℚ) (n := 64) (by norm_num))
    (by rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, root_pow_sixtyFour_eq_neg_one, neg_add_cancel])
  rw [Polynomial.degree_X_pow_add_C (by norm_num)] at h
  exact Polynomial.natDegree_le_of_degree_le h

theorem exists_extension_with_root_of_unity (i : L →+* ℂ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ)
    (f : L →+* K) (ζ : K), (∀ a, j (f a) = i a) ∧ j ζ = ex (1 / 64) ∧ finrank ℚ K ≤ 64 * finrank ℚ L := by
  let R := i.toRatAlgHom.fieldRange
  have linearEquivLR : L ≃ₗ[ℚ] R := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv
  have := linearEquivLR.finiteDimensional
  have := IntermediateField.adjoin.finiteDimensional isIntegral_root_sixtyFour
  let E := R ⊔ ℚ⟮ex (1 / 64)⟯
  have hFinrankLe : finrank ℚ E ≤ 64 * finrank ℚ L := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [← linearEquivLR.finrank_eq, mul_comm]
    exact Nat.mul_le_mul_right _ finrank_adjoin_root_le2
  refine ⟨E, inferInstance, .of_module_finite ℚ _, E.val.toRingHom,
    i.codRestrict E fun a => (le_sup_left : R ≤ E) ⟨a, rfl⟩,
    ⟨ex (1 / 64), (le_sup_right : ℚ⟮ex (1 / 64)⟯ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ _)⟩,
    fun _ => rfl, rfl, hFinrankLe⟩

theorem logHeight_algEquiv {K F ι : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Fintype ι]
    (e : K ≃ₐ[ℚ] F) (y : ι → K) : logHeight (fun c => e (y c)) = logHeight y := by
  have k := Computable2.NormBound2.logHeight_div_finrank_map e.toRingEquiv.toRingHom y
  rw [← e.toLinearEquiv.finrank_eq] at k
  have : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  exact (div_left_inj' this).1 k

theorem logHeight_map_le {K ι : Type} [Field K] [NumberField K] [Fintype ι] (f : L →+* K) (y : ι → L)
    (hK : finrank ℚ K ≤ 64 * finrank ℚ L) : logHeight (fun c => f (y c)) ≤ 64 * logHeight y := by
  have k := Computable2.NormBound2.logHeight_div_finrank_map f y
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h₀ : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
  rw [div_eq_div_iff d₁.ne' d₀.ne'] at k
  have hK' : (finrank ℚ K : ℝ) ≤ 64 * finrank ℚ L := by exact_mod_cast hK
  refine le_of_mul_le_mul_right ?_ d₀
  rw [k]
  have := mul_le_mul_of_nonneg_right hK' h₀
  linarith

end ClassicalThetaNullHeight

open ClassicalThetaNullHeight Module Height

theorem classical_theta_null_height : ClassicalThetaNullHeight := by
  intro g Ω L _ _ i y hy
  obtain ⟨K, _, _, j, f, ζ, hf, hζ, hK⟩ := exists_extension_with_root_of_unity i
  obtain ⟨κ, hKappa, e⟩ := hy
  let z : AlgebraicThetaPoint g 8 K := ⟨Ω.1, j, fun c => f (y c), Ω.2, ⟨ζ, by rw [hζ]; norm_num⟩,
    ⟨κ, hKappa, by rw [e]; ext c; simp [hf]⟩⟩
  obtain ⟨y', κ', e', hy'⟩ := z.exists_level_eight_log_height_le (by norm_num) dvd_rfl
  let φ : K →ₐ[ℚ] NumberFieldHeights4.Algebraic2 := IsAlgClosed.lift
  let F : NumberFieldHeights4.Ground2 := φ.fieldRange
  let algEquivKF : K ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField φ
  have := algEquivKF.toLinearEquiv.finiteDimensional
  have : NumberField F := { }
  refine ⟨F, this, j.comp algEquivKF.symm.toRingEquiv.toRingHom, fun c => algEquivKF (y' c), κ', ?_, ?_, ?_⟩
  · change PeriodLatticeRealization.thetaConstantsLevelEight Ω.1 = _
    rw [e']
    ext c
    simp [z]
  · rw [← algEquivKF.toLinearEquiv.finrank_eq]
    omega
  · rw [logHeight_algEquiv]
    refine hy'.trans ((logHeight_map_le f y hK).trans ?_)
    have : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
    linarith

end PeriodLatticeRealization.ConcreteEstimates
