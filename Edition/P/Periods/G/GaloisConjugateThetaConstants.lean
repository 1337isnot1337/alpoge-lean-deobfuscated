/- Reading edition
Shows that changing the complex embedding of a field containing roots of unity sends a
projective theta constant point to another Siegel-domain theta point with a twisted
characteristic exponent.
-/

import P.Periods.T.ThetaCharacteristicTwistsAndTranslations
import P.Periods.T.ThetaLocusEquationsAndEmbeddings

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private theorem aeval_map_mvPowerSeries {L σ ι : Type} [CommRing L] (i : K →+* L) (a : ι → MvPowerSeries σ K)
    (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem coprime_of_root_of_unity_images (hM : M ≠ 0) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) :
    n.Coprime M :=
  have prim := isPrimitiveRoot_level_sq_exp hM
  (Nat.coprime_pow_right_iff two_pos _ _).1 ((prim.pow_iff_coprime (by positivity) n).1
    (hs ▸ ((hi ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective))

theorem exists_conjugate_theta_point (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2))
    (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : CellAssignment Ω) {y : ThetaCharacteristic g M → K} (hy : LatticeDescription i y (thetaConstant M Ω)) :
    ∃ W, CellAssignment W ∧ LatticeDescription s y (scaledPhaseCorrectedTheta M n W 0) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  obtain ⟨σ, ε, hε, hEpsSpec, twist, theta⟩ := exists_galois_permutation_thetaConstants (g := g) hM h₄ (coprime_of_root_of_unity_images hM hi hs)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  obtain ⟨κ, hKappaNe, hκ⟩ := hy
  have hy : i ∘ y ∈ thetaNullLocus g M := ⟨Ω, h, κ⁻¹, inv_ne_zero hKappaNe, by rw [hκ, inv_smul_smul₀ hKappaNe]⟩
  suffices key : (fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c))) ∈ thetaNullLocus g M by
    obtain ⟨W, hW, c, c₀, e⟩ := key
    refine ⟨W, hW, c⁻¹, inv_ne_zero c₀, funext fun b => ?_⟩
    have e' := congrFun e (σ b)
    simp only [Equiv.symm_apply_apply, inv_mul_eq_iff_eq_mul₀ (ε₀ b), Pi.smul_apply, smul_eq_mul] at e'
    rw [theta W 0 b hW, Pi.smul_apply, Function.comp, e', smul_eq_mul, mul_left_comm c⁻¹, inv_mul_cancel_left₀ c₀]
    rfl
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (thetaCone_iff_homogeneous_vanishing g M hL h₄ _).1 hy
  refine (thetaCone_iff_homogeneous_vanishing g M hL h₄ _).2 ⟨⟨σ ∘ χ, hEpsSpec χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (HeightConstants.algebraic_dependence_degree (thetaLocusComplexityBound g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := HeightConstants.eval_eq_zero_of_truncation_base_change s (a := formalThetaConstant M ζ) (y := y)
    (n := thetaLocusComplexityBound g M ^ 3 * HeightConstants.algebraic_dependence_degree (thetaLocusComplexityBound g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (vanishing_iff_jet_coeffs_zero g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hi, ← funext (map_formal_theta_series i _), aeval_map_mvPowerSeries, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (vanishing_iff_jet_coeffs_zero g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, map_formal_theta_series, hs, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

theorem exists_primitive_root_images (hM : M ≠ 0) (i s : K →+* ℂ) (h : ∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) :
    ∃ (ζ : K) (n : ℕ), n.Coprime M ∧ i ζ = ex (2 / M ^ 2) ∧ s ζ = ex (2 / M ^ 2) ^ n := by
  obtain ⟨ζ, hζ⟩ := h
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := isPrimitiveRoot_level_sq_exp hM
  obtain ⟨m, -, hm⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hm
  obtain ⟨n, -, hn⟩ := prim.eq_pow_of_pow_eq_one
    (((hm ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective).pow_eq_one
  exact ⟨_, n, coprime_of_root_of_unity_images hM hm hn.symm, hm, hn.symm⟩

end PeriodLatticeRealization
