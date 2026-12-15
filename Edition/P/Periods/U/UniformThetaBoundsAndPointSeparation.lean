/- Reading edition
Combines an explicit theta null determinant lower bound, a uniform degree bound, and point
separation at sufficiently divisible levels.
-/

import P.AdditionalResults.U.UpperBranchTriadAggregator
import P.Periods.T.ThetaNormImaginaryDeterminant
import P.Periods.U.UniformThetaFieldDegreeBound

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 MvPolynomial MeasureTheory

variable {g M : ℕ}

theorem theta_null_det_lower_bound (hL : reductionConstant g ≤ M) (h₂ : Even M) :
    thetaNullDetLowerBound g M (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) :=
  fun _ h => theta_sup_det_lower_bound hL h₂ h

theorem exists_uniform_degree_bound (hM : 0 < M) (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) :
    ∃ δ, uniformDegreeBound g M hM δ := by
  obtain ⟨δ, h⟩ := exists_uniform_theta_field_degree hM hL h₄
  refine ⟨δ, fun τ hτ L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a => ?_⟩
  exact h τ hτ L i y hy F ρ hρ L'' K'' a (fun j => linearThetaCombination hM ρ (a j)) fun _ => rfl

section
variable {L F : Type} [Field L] [Field F] [Algebra L F] {s : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M} {ε : ThetaCharacteristic g M → ℂ}
  {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}

private theorem differentiable_theta_poly_eval (h : sourceSiegel τ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    Differentiable ℂ (evalThetaPolynomial s τ σ ε P) := by
  unfold evalThetaPolynomial
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa only [eval₂_add] using hP.fun_add hQ
  | mul_X P c hP =>
    simpa only [eval₂_mul, eval₂_X] using hP.fun_mul ((differentiable_theta_series h (σ c)).const_mul (ε c))

private theorem eq_zero_iff_of_ker_eq (ker : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    (P : MvPolynomial (ThetaCharacteristic g M) L) : ρ P = 0 ↔ evalThetaPolynomial s τ σ ε P = 0 := by
  rw [← RingHom.mem_ker, ker, thetaRelationIdeal2, RingHom.mem_ker]
  refine Eq.congr_left (funext fun z => ?_)
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

private theorem theta_ratio_eq_off_null_set (h : sourceSiegel τ) (ker : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {o : ThetaCharacteristic g M} (ho : ρ (X o) ≠ 0) (c : ThetaCharacteristic g M) : ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧
      ∀ z ∉ Z, ε o * thetaSeries M τ z (σ o) ≠ 0 → evalFieldElement s τ σ ε ρ (ρ (X c) / ρ (X o)) z =
        ε c * thetaSeries M τ z (σ c) / (ε o * thetaSeries M τ z (σ o)) := by
  have e : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X o) = ρ PQ.1 / ρ PQ.2 := ⟨(X c, X o), ho, rfl⟩
  obtain ⟨p, q⟩ := e.choose_spec
  refine ⟨_, volume_zero_set_eq_zero (differentiable_theta_poly_eval h e.choose.2) (mt (eq_zero_iff_of_ker_eq ker _).2 p),
    fun z hz n => ?_⟩
  have := congrFun ((eq_zero_iff_of_ker_eq ker (e.choose.1 * X o - X c * e.choose.2)).1 (by
    rw [map_sub, map_mul, map_mul, (div_eq_div_iff ho p).1 q, sub_self])) z
  rw [evalFieldElement, dite_eq_left e, div_eq_div_iff hz n, ← sub_eq_zero]
  simpa only [evalThetaPolynomial, eval₂_sub, eval₂_mul, eval₂_X, Pi.zero_apply] using this

end

theorem theta_coords_separate_points (hM : 0 < M) (h₂ : Even M) : thetaCoordsSeparatePoints g M hM := by
  intro _ _ L _ _ _ _ _ F _ _ ρ _ s τ σ ε hτ hε ker
  have ε₀ (c) : ε c ≠ 0 := norm_ne_zero_iff.1 ((hε c).trans_ne one_ne_zero)
  obtain ⟨Z, hZSpec, ne, sep⟩ := theta_ratios_separate_off_null_set hτ hM.ne' h₂ (σ (zeroCharacteristic hM))
  have ho : ρ (X (zeroCharacteristic hM)) ≠ 0 := fun e => theta_series_ne_zero hτ (σ (zeroCharacteristic hM))
    (funext fun z => by simpa [evalThetaPolynomial, ε₀] using congrFun ((eq_zero_iff_of_ker_eq ker _).1 e) z)
  choose W hW k using theta_ratio_eq_off_null_set hτ ker ho
  refine ⟨Z ∪ ⋃ c, W c, measure_union_null hZSpec (measure_iUnion_null hW), ?_⟩
  rintro z ⟨⟨p, q, b, e⟩, m⟩ z' ⟨⟨p', q', b', e'⟩, m'⟩ o
  rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at m m'
  obtain ⟨c, hc⟩ := sep p q p' q' b b' z m.1 z' m'.1 e e' o
  obtain ⟨c, rfl⟩ := σ.surjective c
  refine ⟨c, fun f => hc ?_⟩
  rw [k c z (m.2 c) (mul_ne_zero (ε₀ _) (ne z m.1)), k c z' (m'.2 c) (mul_ne_zero (ε₀ _) (ne z' m'.1)),
    mul_div_mul_comm, mul_div_mul_comm] at f
  exact mul_left_cancel₀ (div_ne_zero (ε₀ _) (ε₀ _)) f

theorem exists_level_with_theta_bounds (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (δ : ℕ) (b₀ : ℝ), 0 < b₀ ∧
    thetaNullDetLowerBound g M b₀ ∧ uniformDegreeBound g M hM δ ∧ thetaCoordsSeparatePoints g M hM := by
  refine ⟨4 * reductionConstant g, by unfold reductionConstant; positivity, fun M hM hd => ?_⟩
  have hL : reductionConstant g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  obtain ⟨δ, h⟩ := exists_uniform_degree_bound hM hL h₄
  exact ⟨δ, _, by positivity, theta_null_det_lower_bound hL h₂, h, theta_coords_separate_points hM h₂⟩

end PeriodLatticeRealization
