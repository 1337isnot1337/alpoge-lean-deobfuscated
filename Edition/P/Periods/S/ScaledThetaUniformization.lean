/- Reading edition
Rescales a Hermitian form and twists theta functions by a Gaussian factor to obtain
holomorphic quasi-periodic functions, then uses them to prove that theta uniformization
data exist.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.N.NormalizedExponentialThetaCoordinates
import P.Periods.T.ThetaCoordinateFormPositivity
import P.Periods.I.IntegralHermitianPeriodNormalization
import P.AdditionalResults.T.ThetaMultipliersAndHermitianCorrections
import P.Periods.L.LocalChartEstimatesAndThetaEvaluation

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K AbelianVarietyGalois Matrix CategoryTheory
open scoped ComplexOrder

namespace ThetaUniformizationExists

variable {g m : ℕ} {Ω N H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}

noncomputable def tripleForm (Ω N H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ) (i : Fin m)
    (a : V (Fin g)) : ℂ :=
  Complex.exp (-(Real.pi / 2) * ThetaArithmetic.T.hermitianForm H (N *ᵥ remaining_condition Ω a) (N *ᵥ remaining_condition Ω a)) * ϑ (N *ᵥ remaining_condition Ω a) i

theorem basis_form_conj_scale (z y : Fin g → ℂ) :
    ThetaArithmetic.T.hermitianForm ((16 : ℂ) • (Nᴴ * H * N)) z y = 16 * ThetaArithmetic.T.hermitianForm H (N *ᵥ z) (N *ᵥ y) := by
  simp only [ThetaArithmetic.T.hermitianForm, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, star_mulVec, smul_eq_mul]

theorem holomorphic (hPos22 : CellAssignment Ω) (hHerm2 : H.IsHermitian) (diff : Differentiable ℂ ϑ)
    (hs : ∀ a b, (ThetaArithmetic.T.hermitianForm H (N *ᵥ remaining_condition Ω a) (N *ᵥ remaining_condition Ω b)).im = sym a b) (i : Fin m) : IsHolomorphicAtIdentity Ω 1 (tripleForm Ω N H ϑ i) := by
  have hScaledHermitian : ((16 : ℂ) • (Nᴴ * H * N)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_mul N hHerm2).eq, star_ofNat]
  obtain ⟨f, f1, f2⟩ := ThetaArithmetic.T.ThetaMultiplierCorrection.holomorphic hPos22 hScaledHermitian fun a b => by
    rw [basis_form_conj_scale, Complex.mul_im, hs]
    norm_num
  refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ (N *ᵥ z) i,
    ((f1.const_mul _).cexp).mul ((differentiable_pi.1 diff i).comp
      (LinearMap.toContinuousLinearMap (mulVecLin N)).differentiable), fun a => ?_⟩
  simp only [tripleForm, f2, basis_form_conj_scale, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

theorem theta_translate_eq_smul {Λ : AddSubgroup (Fin g → ℂ)} (hTheta31 : ThetaArithmetic.T.AuxIndex2 Λ H ϑ)
    (hs : ∀ a b, (ThetaArithmetic.T.hermitianForm H (N *ᵥ remaining_condition Ω a) (N *ᵥ remaining_condition Ω b)).im = sym a b) {l : V (Fin g)}
    (hl : N *ᵥ remaining_condition Ω l ∈ Λ) : ∃ χ : ℂ, ∀ i, translateWitt 1 l (tripleForm Ω N H ϑ i) = χ • tripleForm Ω N H ϑ i := by
  obtain ⟨χ, -, h⟩ := hTheta31.remaining_condition _ hl
  refine ⟨χ, fun i => funext fun a => ?_⟩
  set x := N *ᵥ remaining_condition Ω a
  set y := N *ᵥ remaining_condition Ω l
  have hs' : (ThetaArithmetic.T.hermitianForm H x y).im = sym a l := hs a l
  have e : N *ᵥ remaining_condition Ω (a + l) = x + y := by rw [periodMap_add, mulVec_add]
  have key : ex (1 * sym l a) * Complex.exp (-(Real.pi / 2) * ThetaArithmetic.T.hermitianForm H (x + y) (x + y)) *
      Complex.exp (Real.pi * (ThetaArithmetic.T.hermitianForm H x y + ThetaArithmetic.T.hermitianForm H y y / 2)) =
        Complex.exp (-(Real.pi / 2) * ThetaArithmetic.T.hermitianForm H x x) := by
    rw [ex, ← Complex.exp_add, ← Complex.exp_add, ThetaArithmetic.T.ThetaMultiplierCorrection.hermitian_pair_add_add, ThetaArithmetic.T.ThetaMultiplierCorrection.hermitian_pair_swap hTheta31.hHerm2 x y]
    congr 1
    have c := Complex.sub_conj (ThetaArithmetic.T.hermitianForm H x y)
    have s : sym l a = -sym a l := by simp only [sym, dotProduct_comm l.1, dotProduct_comm l.2]; ring
    rw [s, ← hs']
    push_cast at c ⊢
    linear_combination (Real.pi / 2 : ℂ) * c
  simp only [translateWitt, tripleForm, e, h, Pi.smul_apply, smul_eq_mul]
  linear_combination (χ * ϑ x i) * key

end ThetaUniformizationExists

theorem exists_theta_uniformization2 : ThetaUniformizationExists := by
  intro K _ A e m c U t u hu
  have hΛ := ThetaUniformizationExists.normalized_exponential_ker_lattice hu
  obtain ⟨H, ϑ, hTheta31, co⟩ := ThetaUniformizationExists.exists_theta_coordinates c hu hΛ
  have ne : ϑ ≠ 0 := fun z => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [z]; rfl)
  obtain ⟨Ω, N, k, hPos22, hN, k₀, ker, exp, hs⟩ :=
    ThetaUniformizationExists.exists_symplectic_period_coordinates hΛ (ThetaUniformizationExists.riemannForm_posDef c hΛ hTheta31 co) (ThetaArithmetic.T.AuxIndex2.scaled_adjoint_product_nonneg hTheta31 hΛ ne).2.1
  let cover : V (Fin (dim A)) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers)) :=
    .mk' (fun a => u (N *ᵥ remaining_condition Ω a)) fun a b => by rw [periodMap_add, mulVec_add, map_add]
  exact ⟨k, ⟨{
    Ω := Ω
    linear := N
    cover := cover
    form := ThetaUniformizationExists.tripleForm Ω N H ϑ
    siegelProof := hPos22
    det_ne_zero := hN
    ne_zero := k₀
    coverEq := fun _ => rfl
    kernel := fun a h => ker a h
    exponent := fun l => exp l
    unitFactor2 := fun a => (importedCharts.IsChartCoordinates.conjProportional_smul_iff (co (N *ᵥ remaining_condition Ω a))).2
      ⟨Units.mk0 _ (Complex.exp_ne_zero (-(Real.pi / 2) * ThetaArithmetic.T.hermitianForm H (N *ᵥ remaining_condition Ω a) (N *ᵥ remaining_condition Ω a))),
        funext fun _ => rfl⟩
    isSection4 := ThetaUniformizationExists.holomorphic hPos22 hTheta31.hHerm2 hTheta31.diff hs
    periodic := fun l h => ThetaUniformizationExists.theta_translate_eq_smul hTheta31 hs h }⟩⟩

end PeriodLatticeRealization.ConcreteEstimates
