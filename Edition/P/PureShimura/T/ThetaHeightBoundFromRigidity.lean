/- Reading edition
Derives a theta-type height bound from assumed torsion rigidity and translation
invariance, using an explicit constant equal to twice the square of the dimension.
-/

import P.PureShimura.A.AdjointSeparabilityAndDenominators
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GaloisTorusReductionAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.H
open Polynomial Finset Matrix Datum2 PureShimura2.L
variable {n : ℕ} {L : LieLattice2 n} {S : Finset ℂ} {P : ℚ[X]}
theorem theta_height_bound_from_torsion_rigidity (sp : hasTranslationInvariantSize.TorsionReductionRigidity) (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) : TorusSemisimpleOrderBound := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' hNLe h₀ h ⟨hPrem, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, isFixedTorusConjugate D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ exists_finite_fiber_values δ, ‖b‖ = 1 := fun δ h =>
    have := idealUnit D x hNLe.1.1 δ h.1.1 h.2.1 ((realSpan_le_iff (W := LinearMap.eqLocus (toLin' (realMatrix δ)) LinearMap.id)).2
      (fun a m => (realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (h.2.2 a m))) hNLe.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨minpoly_ne_zero _, mem_minpolyRoots_iff.1 m⟩)⟩
  have hScaleEigen : ∀ {g : SquareMatrix D.n ℚ} {v : Vec2 D.n ℂ} {b : ℂ} (N : ℕ), matrixCastHom ℂ g *ᵥ v = b • v → matrixCastHom ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, hLSpec⟩ := eigenvalue_of_commute_fix s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun pt i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (annihilates_of_separable s).den smul_up_eq_self minpolyRoots_galois_stable (R := N) minpolyRoots_card_le hPrem (fun i j => by
    have := congrArg (fun B : SquareMatrix D.n ℚ => (B i j : ℂ)) hA
    simp only [Transfer4.queryKey, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ integral_intCast _) fun b m => by
      obtain ⟨v, v0, e⟩ := exists_eigenvector_of_mem_roots m
      exact ⟨isIntegral_eigenvalue (hA ▸ isIntegral_castIntMatrix A) (hScaleEigen N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x hNLe
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ exists_finite_fiber_values δ₀, ∃ a : ℂ, IsAlgInt (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, matrixCastHom ℂ δ₀ *ᵥ v = b • v → matrixCastHom ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := hLSpec δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := exists_eigenvector_of_mem_roots m
    exact ⟨r, isIntegral_eigenvalue i (hScaleEigen N' (hr v e)) v0, (a δ h).2 r ((annihilates_of_separable (a δ h).1).mem_hom_iff_intertwines (hr v e) v0), hr⟩
  choose Z hDataZ using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => hScaleEigen N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => hScaleEigen N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 pt, h.2.1, of Z, of Z', Matrix.ext fun i j => (hDataZ i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩
end PureShimura2.LatticeModel.H
