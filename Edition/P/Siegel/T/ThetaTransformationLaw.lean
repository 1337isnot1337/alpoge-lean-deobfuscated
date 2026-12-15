/- Reading edition
Shows level-four congruence symplectic matrices transform theta values at rational
characteristics by a common nonzero factor and transform theta gradients correspondingly,
assembling the theta transformation statement.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false

noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex

variable {g : ℕ}

private lemma exists_common_denominator25 {ι : Type} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ι → ℤ, ∀ i, y i = (z i : ℚ) / N := by
  have hp : 0 < ∏ j, (y j).den := Finset.prod_pos fun j _ => (y j).den_pos
  refine ⟨∏ j, (y j).den, hp, fun i => (y i).num * ((∏ j, (y j).den) / (y i).den : ℕ), fun i => ?_⟩
  obtain ⟨k, hk⟩ : (y i).den ∣ ∏ j, (y j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [hk] at hp ⊢
  have hKNeZero : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hp)
  beta_reduce
  rw [Nat.mul_div_cancel_left k (y i).den_pos]
  push_cast
  rw [mul_div_mul_right _ _ hKNeZero, Rat.num_div_den]

private lemma theta_transform_rational_char (is_galois_of_algebraic_alg_closed : GaloisCompositionAndLevelFourAction) (hHeightInput : ThetaAnalyticProperties) (γ : SubFamily g) (hγ : CongruentMod 4 γ.1 1) (τ : CoordinateFamily g)
    (hτ : τ ∈ siegelProof g) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : hNLeMul3 g → ℚ,
      complexEquality τ (fun i => (y i : ℂ)) = κ * complexEquality (act2 γ.1 τ) (repMatrix ℂ γ *ᵥ fun i => (y i : ℂ)) := by
  obtain ⟨κ, hκ, hKappaSpec⟩ := ((is_galois_of_algebraic_alg_closed g).2 γ τ hτ (Or.inl hγ)).val
  refine ⟨κ, hκ, fun y => ?_⟩
  obtain ⟨N, hN, z, hz⟩ := exists_common_denominator25 y
  have h := hKappaSpec N (2 * N ^ 2) (by positivity) dvd_rfl z
  rw [RingEquiv.refl_apply, (hHeightInput g).1, (hHeightInput g).1] at h
  convert h using 3
  · simp [hz]
  · funext i
    simp [hz, repMatrix, mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

private lemma analyticAt_theta_of_mem (hHeightInput : ThetaAnalyticProperties) {v : Point3 g} (hWitness : v ∈ heightSubmodule g) (y : hNLeMul3 g → ℂ) :
    AnalyticAt ℂ (complexEquality (sym v)) y :=
  ((hHeightInput g).2 v hWitness y).1.comp (analyticAt_const.prod analyticAt_id)

private lemma symplectic_cast_J (γ : SubFamily g) :
    repMatrix ℂ γ * Matrix.J (Fin g) ℂ * (repMatrix ℂ γ)ᵀ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  have hJMap : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite]
  rw [hJMap] at h
  exact h

private lemma thetaGradient_transform (hHeightInput : ThetaAnalyticProperties) (γ : SubFamily g) {v v' : Point3 g} (hWitness : v ∈ heightSubmodule g) (hv' : v' ∈ heightSubmodule g)
    (j : CoordinateFamily g) (hP : repMatrix ℂ γ * fromRows (sym v) (1 : CoordinateFamily g) = fromRows (sym v') (1 : CoordinateFamily g) * j)
    (κ : ℂ) (hEqual : ∀ y, complexEquality (sym v) y = κ * complexEquality (sym v') (repMatrix ℂ γ *ᵥ y)) (y : hNLeMul3 g → ℂ) :
    j *ᵥ thetaGradient (sym v) y = κ • thetaGradient (sym v') (repMatrix ℂ γ *ᵥ y) := by
  set A := repMatrix ℂ γ with hA
  set jMatrix := Matrix.J (Fin g) ℂ with hTranspose
  let L : (hNLeMul3 g → ℂ) →L[ℂ] (hNLeMul3 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ y, L y = A *ᵥ y := fun y => rfl
  have hd' : HasFDerivAt (complexEquality (sym v')) (fderiv ℂ (complexEquality (sym v')) (L y)) (L y) :=
    (analyticAt_theta_of_mem hHeightInput hv' (L y)).differentiableAt.hasFDerivAt
  have hFderiv : ∀ η, fderiv ℂ (complexEquality (sym v)) y η = κ * fderiv ℂ (complexEquality (sym v')) (A *ᵥ y) (A *ᵥ η) := by
    intro η
    have hFunEq : complexEquality (sym v) = fun y => κ * (complexEquality (sym v') ∘ L) y := funext fun y => hEqual y
    rw [hFunEq, ((hd'.comp y L.hasFDerivAt).const_mul κ).fderiv]
    rfl
  set X := fromRows (sym v) (1 : CoordinateFamily g) *ᵥ thetaGradient (sym v) y + (complexEquality (sym v) y / 2) • y with hX
  set X' := fromRows (sym v') (1 : CoordinateFamily g) *ᵥ thetaGradient (sym v') (A *ᵥ y) +
    (complexEquality (sym v') (A *ᵥ y) / 2) • (A *ᵥ y) with hX'
  have hc : -(2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hJX : jMatrix *ᵥ X = κ • (Aᵀ *ᵥ (jMatrix *ᵥ X')) := by
    apply dotProduct_eq
    intro u
    have e := hFderiv u
    rw [((hHeightInput g).2 v hWitness y).2.2.1 u, ((hHeightInput g).2 v' hv' (A *ᵥ y)).2.2.1 (A *ᵥ u)] at e
    have hDotComm : (jMatrix *ᵥ X) ⬝ᵥ u = u ⬝ᵥ (jMatrix *ᵥ X) := dotProduct_comm _ _
    have hDotScale : (κ • (Aᵀ *ᵥ (jMatrix *ᵥ X'))) ⬝ᵥ u = κ * ((A *ᵥ u) ⬝ᵥ (jMatrix *ᵥ X')) := by
      rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
    rw [hDotComm, hDotScale]
    rw [← hTranspose, ← hX, ← hX'] at e
    apply mul_left_cancel₀ hc
    rw [e]
    ring
  have hAX : A *ᵥ X = κ • X' := by
    have h := congrArg (fun Z => (A * jMatrix) *ᵥ Z) hJX
    simp only [mulVec_mulVec, mulVec_smul] at h
    have m1 : A * jMatrix * jMatrix = -A := by rw [mul_assoc, hTranspose, J_squared, mul_neg, mul_one]
    have hNegOne : A * jMatrix * (Aᵀ * jMatrix) = -1 := by rw [← mul_assoc, hA, hTranspose, symplectic_cast_J, J_squared]
    rw [m1, hNegOne, neg_mulVec, neg_mulVec, one_mulVec, smul_neg, neg_inj] at h
    exact h
  have hRowsMul : fromRows (sym v') (1 : CoordinateFamily g) *ᵥ (j *ᵥ thetaGradient (sym v) y) =
      fromRows (sym v') (1 : CoordinateFamily g) *ᵥ (κ • thetaGradient (sym v') (A *ᵥ y)) := by
    rw [hX, hX', mulVec_add, mulVec_smul, smul_add, smul_smul, hEqual y, mul_div_assoc] at hAX
    rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, mulVec_smul]
    exact add_right_cancel hAX
  funext i
  have := congrFun hRowsMul (Sum.inr i)
  simpa [fromRows_mulVec] using this

theorem theta_transformation_proof : ThetaTransformationFromInputs := by
  intro is_galois_of_algebraic_alg_closed hSum hSymCond hHeightInput hLinearVanish g γ hγ v hWitness
  obtain ⟨hden, hv', hP, -⟩ := (hSum g).2.2.2 γ v hWitness
  have hτ' : sym (act5 γ v) = act2 γ.1 (sym v) := ((hSymCond g v).2 γ hden).2.1
  obtain ⟨κ, hκ, hKappaRel⟩ := theta_transform_rational_char is_galois_of_algebraic_alg_closed hHeightInput γ hγ (sym v) hWitness
  rw [← hτ'] at hKappaRel
  let L : (hNLeMul3 g → ℂ) →L[ℂ] (hNLeMul3 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (repMatrix ℂ γ))
  have hL : ∀ y, L y = repMatrix ℂ γ *ᵥ y := fun y => rfl
  have hEqual : ∀ y, complexEquality (sym v) y = κ * complexEquality (sym (act5 γ v)) (repMatrix ℂ γ *ᵥ y) := by
    have h0 := hLinearVanish (hNLeMul3 g) (fun y => complexEquality (sym v) y - κ * complexEquality (sym (act5 γ v)) (L y))
      (fun y _ => (analyticAt_theta_of_mem hHeightInput hWitness y).sub
        (analyticAt_const.mul ((analyticAt_theta_of_mem hHeightInput hv' (L y)).comp (L.analyticAt y))))
      (fun y => by simp only [hL]; exact sub_eq_zero.mpr (hKappaRel y))
    intro y
    simpa [hL, sub_eq_zero] using h0 y
  exact ⟨κ, hκ, fun y => ⟨hEqual y, thetaGradient_transform hHeightInput γ hWitness hv' _ hP κ hEqual y⟩⟩

end Siegel2.AnalyticUniformization
