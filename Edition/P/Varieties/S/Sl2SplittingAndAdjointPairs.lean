/- Reading edition
Uses sl2 commutation relations to split a square-zero operator into eigencomponents of a
shifted number operator, and proves algebraic rules for adjoint pairs giving orthogonal
norm decompositions.
-/

import P.Hypersurfaces.L.LadderOperatorsAndPerturbationBounds

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
open scoped InnerProductSpace
open SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel.kaehlerIds

theorem hodge_operator_eigen_shift {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {N L Λ h X : 𝔤} {ε : ℂ} (hBracket2 : ⁅L, Λ⁆ = h) (hΛ : ⁅h, Λ⁆ = (-2 : ℂ) • Λ)
    (hNLam : ⁅N, Λ⁆ = 0) (hCommLX : ⁅L, X⁆ = 0) (hX : ⁅h, X⁆ = (1 : ℂ) • X) (hNX2 : ⁅N, X⁆ = ε • X)
    (sl : ∀ Z : 𝔤, ⁅L, Z⁆ = 0 → ⁅h, Z⁆ = (-3 : ℂ) • Z → Z = 0) :
    ⁅N + I • (L - Λ), X - I • ⁅Λ, X⁆⁆ = (ε + 1) • (X - I • ⁅Λ, X⁆) ∧
      ⁅N + I • (L - Λ), X + I • ⁅Λ, X⁆⁆ = (ε - 1) • (X + I • ⁅Λ, X⁆) := by
  rw [one_smul] at hX
  have hLX : ⁅L, ⁅Λ, X⁆⁆ = X := by rw [leibniz_lie, hBracket2, hCommLX, hX, lie_zero, add_zero]
  have hY : ⁅h, ⁅Λ, X⁆⁆ = -⁅Λ, X⁆ := by rw [leibniz_lie, hΛ, hX, smul_lie]; module
  have hNLambdaX : ⁅N, ⁅Λ, X⁆⁆ = ε • ⁅Λ, X⁆ := by rw [leibniz_lie, hNLam, hNX2, zero_lie, zero_add, lie_smul]
  have Z : ⁅Λ, ⁅Λ, X⁆⁆ = 0 := sl _ (by rw [leibniz_lie, hBracket2, hLX, hY, neg_add_cancel])
    (by rw [leibniz_lie h, hΛ, hY, smul_lie, lie_neg]; module)
  constructor
  · simp only [add_lie, sub_lie, smul_lie, lie_sub, lie_smul, hNX2, hCommLX, hLX, hNLambdaX, Z]
    linear_combination (norm := module) -(I_mul_I • X)
  · simp only [add_lie, sub_lie, smul_lie, lie_add, lie_smul, hNX2, hCommLX, hLX, hNLambdaX, Z]
    linear_combination (norm := module) I_mul_I • X

section ring
variable {A : Type} [Ring A] [Algebra ℂ A] {N L Λ h d σ c p q p' q' X Y : A}

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
theorem bracket_X_pm_I_smul_Y_eigen {ε : ℂ} (hBracket2 : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ) (hNLam : Commute N Λ) (hCommLX : Commute L X)
    (hX : h * X - X * h = (1 : ℂ) • X) (hNX2 : N * X - X * N = ε • X)
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) {T : A} (hT : T = N + I • (L - Λ)) (hY : Y = Λ * X - X * Λ) :
    T * (X - I • Y) - (X - I • Y) * T = (ε + 1) • (X - I • Y) ∧ T * (X + I • Y) - (X + I • Y) * T = (ε - 1) • (X + I • Y) := by
  subst hT hY
  exact hodge_operator_eigen_shift (𝔤 := A) hBracket2 hΛ (sub_eq_zero.2 hNLam.eq) (sub_eq_zero.2 hCommLX.eq) hX hNX2 fun Z a b => sl Z (sub_eq_zero.1 a) b

theorem nilpotent_split_by_number (hBracket2 : L * Λ - Λ * L = h) (hCommNL : Commute N L) (hNLam : Commute N Λ) (sq : d * d = 0) (hCommLd : Commute L d)
    (hd : h * d - d * h = (1 : ℂ) • d) (hc : c = N * d - d * N) (hNc : N * c - c * N = d)
    (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c)) :
    (p * p = 0 ∧ q * q = 0 ∧ q * p + p * q = 0 ∧ d = p + q) ∧ N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧
      h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧ Commute L p ∧ Commute L q := by
  rw [one_smul] at hd
  have e : N * h = h * N := hBracket2 ▸ ((hCommNL.mul_right hNLam).sub_right (hNLam.mul_right hCommNL)).eq
  have hCommute : Commute L c := hc ▸ (hCommNL.symm.mul_right hCommLd).sub_right (hCommLd.mul_right hCommNL.symm)
  have hc' : h * c - c * h = c := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * hd - hd * N - e * d + d * e
  have hAnticomm : d * c + c * d = 0 := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * sq - sq * N
  have cc : c * c + c * c = 0 := by
    linear_combination (norm := noncomm_ring) N * hAnticomm - hAnticomm * N - d * hNc - hNc * d - sq - sq + hc * c + c * hc
  subst hp hq
  refine ⟨⟨?_, ?_, ?_, by module⟩, ?_, ?_, ?_, ?_, (hCommLd.add_right hCommute).smul_right _, (hCommLd.sub_right hCommute).smul_right _⟩
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq + (1 / 4 : ℂ) • hAnticomm + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq - (1 / 4 : ℂ) • hAnticomm + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • sq - (1 / 4 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hNc - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      -((1 / 2 : ℂ) • hNc) - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd + (1 / 2 : ℂ) • hc'
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd - (1 / 2 : ℂ) • hc'

theorem partner_eq_of_anticommuting (s : σ * σ = 1) (a : σ * (X - I • Y) = -((X - I • Y) * σ)) (b : σ * (X + I • Y) = (X + I • Y) * σ) :
    Y = I • -(σ * X * σ) := by
  have e : σ * X = I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y
theorem partner_eq_of_commuting (s : σ * σ = 1) (a : σ * (X - I • Y) = (X - I • Y) * σ) (b : σ * (X + I • Y) = -((X + I • Y) * σ)) :
    Y = -I • -(σ * X * σ) := by
  have e : σ * X = -I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y

theorem conjugate_pair_relations (pp : p * p = 0) (qq : q * q = 0) (qp : q * p + p * q = 0) (s : σ * σ = 1) (hp : p' = -(σ * q * σ))
    (hq : q' = -(σ * p * σ)) (a : Λ * q - q * Λ = -I • p') (b : Λ * p - p * Λ = I • q') :
    q' * q' = 0 ∧ p' * p' = 0 ∧ q * p' + p' * q = 0 ∧ q' * p + p * q' = 0 ∧ q' * p' + p' * q' = 0 ∧
      p * p' + p' * p = q * q' + q' * q := by
  have a' : p' = I • (Λ * q - q * Λ) := by rw [a]; linear_combination (norm := module) I_mul_I • p'
  have b' : q' = -I • (Λ * p - p * Λ) := by rw [b]; linear_combination (norm := module) I_mul_I • q'
  have hConjMul : ∀ x y : A, -(σ * x * σ) * -(σ * y * σ) = σ * (x * y) * σ := fun x y => by
    linear_combination (norm := noncomm_ring) σ * x * s * y * σ
  refine ⟨by rw [hq, hConjMul, pp, mul_zero, zero_mul], by rw [hp, hConjMul, qq, mul_zero, zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [a']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qq) - I • (qq * Λ)
  · rw [b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (pp * Λ) - I • (Λ * pp)
  · rw [hp, hq, hConjMul, hConjMul]
    linear_combination (norm := noncomm_ring) σ * qp * σ
  · rw [a', b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qp) - I • (qp * Λ)
end ring

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}

theorem integralAdjoints_one : IsAdjointPair2 (1 : Module.End ℂ S) 1 := fun _ _ => rfl
theorem adjoint_add (a : IsAdjointPair2 X X') (b : IsAdjointPair2 Y Y') : IsAdjointPair2 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, a, b]
theorem isAdjoint_sub (a : IsAdjointPair2 X X') (b : IsAdjointPair2 Y Y') : IsAdjointPair2 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, a, b]
theorem isAdjoint_mul_reverse (a : IsAdjointPair2 X X') (b : IsAdjointPair2 Y Y') : IsAdjointPair2 (X * Y) (Y' * X') := fun u v => by
  rw [Module.End.mul_apply, Module.End.mul_apply, a, b]
theorem adjoint_smul (c : ℂ) (a : IsAdjointPair2 X X') : IsAdjointPair2 (c • X) ((starRingEnd ℂ c) • X') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, a]
theorem adjoint_real_smul (c : ℝ) (a : IsAdjointPair2 X X') : IsAdjointPair2 ((c : ℂ) • X) ((c : ℂ) • X') := by
  have b := adjoint_smul c a
  rwa [conj_ofReal] at b
theorem shifted_number_selfadjoint {N L Λ : Module.End ℂ S} (a : IsAdjointPair2 N N) (b : IsAdjointPair2 L Λ) : IsAdjointPair2 (N + I • (L - Λ)) (N + I • (L - Λ)) := by
  have c := adjoint_add a (adjoint_smul I (isAdjoint_sub b b.symm))
  rwa [conj_I, neg_smul, ← smul_neg, neg_sub] at c
theorem norm_sq_add_adjoint_of_sq_eq_zero (a : IsAdjointPair2 X X') (s : X * X = 0) (u : S) : ‖(X + X') u‖ ^ 2 = ‖X u‖ ^ 2 + ‖X' u‖ ^ 2 := by
  have z : ⟪X u, X' u⟫_ℂ = 0 := by
    rw [← a (X u) u, ← Module.End.mul_apply, s, LinearMap.zero_apply, inner_zero_left]
  rw [LinearMap.add_apply, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
theorem norm_sq_eq_inner (a : IsAdjointPair2 X X') (u : S) : ((‖(X + X') u‖ ^ 2 : ℝ) : ℂ) = ⟪u, ((X + X') * (X + X')) u⟫_ℂ := by
  have b := adjoint_add a a.symm
  rw [add_comm X'] at b
  rw [Module.End.mul_apply, ← b, inner_self_eq_norm_sq_to_K]
  simp

theorem kahler_norm_identities {N L Λ h d σ T c p q d' p' q' : Module.End ℂ S} (hBracket2 : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ)
    (hCommNL : Commute N L) (hNLam : Commute N Λ) (sq : d * d = 0) (hCommLd : Commute L d) (hd : h * d - d * h = (1 : ℂ) • d)
    (hc : c = N * d - d * N) (hNc : N * c - c * N = d) (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c))
    (hT : T = N + I • (L - Λ)) (hd' : d' = -(σ * d * σ)) (hp' : p' = -(σ * q * σ)) (hq' : q' = -(σ * p * σ))
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) (s : σ * σ = 1)
    (s0 : ∀ X, T * X = X * T → σ * X = X * σ) (s1 : ∀ X, T * X - X * T = (2 : ℂ) • X → σ * X = -(X * σ))
    (s2 : ∀ X, T * X - X * T = (-2 : ℂ) • X → σ * X = -(X * σ)) (hNN2 : IsAdjointPair2 N N)
    (st : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) :
    (TwinDiffOperators q q' p p' ∧ d = p + q ∧ d' = p' + q') ∧
    (N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧ h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧
      Commute L p ∧ Commute L q) ∧ Λ * q - q * Λ = -I • p' ∧ Λ * p - p * Λ = I • q' ∧
    ∀ u, ‖(d + d') u‖ ^ 2 = ‖d u‖ ^ 2 + ‖d' u‖ ^ 2 ∧ ‖(q + q') u‖ ^ 2 = ‖q u‖ ^ 2 + ‖q' u‖ ^ 2 ∧
      ‖(p + p') u‖ ^ 2 = ‖p u‖ ^ 2 + ‖p' u‖ ^ 2 ∧ ‖(d + d') u‖ ^ 2 = 2 * ‖(q + q') u‖ ^ 2 ∧ ‖(p + p') u‖ = ‖(q + q') u‖ := by
  obtain ⟨⟨pp, qq, qp, e⟩, r⟩ := nilpotent_split_by_number hBracket2 hCommNL hNLam sq hCommLd hd hc hNc hp hq
  obtain ⟨hRFst, hRSnd⟩ := bracket_X_pm_I_smul_Y_eigen hBracket2 hΛ hNLam r.2.2.2.2.1 r.2.2.1 r.1 sl hT rfl
  obtain ⟨derivWitness, hStrictDeriv⟩ := bracket_X_pm_I_smul_Y_eigen hBracket2 hΛ hNLam r.2.2.2.2.2 r.2.2.2.1 r.2.1 sl hT rfl
  rw [one_add_one_eq_two] at hRFst
  rw [sub_self, zero_smul, sub_eq_zero] at hRSnd
  rw [neg_add_cancel, zero_smul, sub_eq_zero] at derivWitness
  rw [show (-1 - 1 : ℂ) = -2 by norm_num] at hStrictDeriv
  have a : Λ * q - q * Λ = -I • p' := hp' ▸ partner_eq_of_commuting s (s0 _ derivWitness) (s2 _ hStrictDeriv)
  have b : Λ * p - p * Λ = I • q' := hq' ▸ partner_eq_of_anticommuting s (s1 _ hRFst) (s0 _ hRSnd)
  obtain ⟨hBoundedPreds, hScalarsFormula, hEvalAdNeg, hTensorRel, hJacobianDef, hBoundedEquiv⟩ := conjugate_pair_relations pp qq qp s hp' hq' a b
  have e' : d' = p' + q' := by rw [hd', hp', hq', e]; noncomm_ring
  have ad : IsAdjointPair2 d d' := fun u v => by
    have z := st u (σ v)
    rw [← Module.End.mul_apply σ σ, s, Module.End.one_apply] at z
    rw [z, hd', LinearMap.neg_apply, inner_neg_right, Module.End.mul_apply, Module.End.mul_apply]
  have hSigmaN : σ * N = N * σ := s0 N (hT ▸ ((Commute.refl N).add_right ((hCommNL.sub_right hNLam).smul_right I)).symm.eq)
  have ac : IsAdjointPair2 c (σ * c * σ) := by
    have z := isAdjoint_sub (isAdjoint_mul_reverse hNN2 ad) (isAdjoint_mul_reverse ad hNN2)
    have y : d' * N - N * d' = σ * c * σ := by
      rw [hd', hc]; linear_combination (norm := noncomm_ring) -(σ * d * hSigmaN) - hSigmaN * d * σ
    rwa [← hc, y] at z
  have hHalfCast : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by simp
  have ap : IsAdjointPair2 p p' := by
    have z := adjoint_real_smul (1 / 2) (adjoint_add ad ac)
    have y : (1 / 2 : ℂ) • (d' + σ * c * σ) = p' := by
      rw [hd', hp', hq]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [hHalfCast, ← hp, y] at z
  have hAdjointQ : IsAdjointPair2 q q' := by
    have z := adjoint_real_smul (1 / 2) (isAdjoint_sub ad ac)
    have y : (1 / 2 : ℂ) • (d' - σ * c * σ) = q' := by
      rw [hd', hq', hp]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [hHalfCast, ← hq, y] at z
  have l1 : (p + p') * (p + p') = (q + q') * (q + q') := by
    linear_combination (norm := noncomm_ring) pp + hScalarsFormula - qq - hBoundedPreds + hBoundedEquiv
  have hSqSumEq : (d + d') * (d + d') = (q + q') * (q + q') + (q + q') * (q + q') := by
    rw [e', e]; linear_combination (norm := noncomm_ring) l1 + qp + hEvalAdNeg + hTensorRel + hJacobianDef
  refine ⟨⟨⟨hAdjointQ, qq, ap, pp, hBoundedPreds, hScalarsFormula, qp, hEvalAdNeg, hTensorRel, hJacobianDef, hBoundedEquiv⟩, e, e'⟩, r, a, b, fun u =>
    ⟨norm_sq_add_adjoint_of_sq_eq_zero ad sq u, norm_sq_add_adjoint_of_sq_eq_zero hAdjointQ qq u, norm_sq_add_adjoint_of_sq_eq_zero ap pp u, ?_, ?_⟩⟩
  · have z := norm_sq_eq_inner ad u
    rw [hSqSumEq, LinearMap.add_apply (_ * _), inner_add_right, ← norm_sq_eq_inner hAdjointQ u, ← ofReal_add, ofReal_inj] at z
    rw [z, two_mul]
  · have z := norm_sq_eq_inner ap u
    rw [l1, ← norm_sq_eq_inner hAdjointQ u, ofReal_inj] at z
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 z

end ProjectiveVarieties2.OperatorModel.kaehlerIds
