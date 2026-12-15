/- Reading edition
Shows that a real matrix commuting with a rational Lie algebra keeps commuting after
Hodge-metric conjugation of its transpose, and that this conjugate is constant along the
associated domain.
-/

import Mathlib
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
import P.Siegel.C.ComplexStructureOfSiegelPoints
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def CommutesWithLie (𝔩 : Lie g) (w : MatrixFamily g ℝ) : Prop := ∀ A ∈ 𝔩, w * toR A = toR A * w

private lemma CommutesWithLie.commute_of_mem {𝔩 : Lie g} {w : MatrixFamily g ℝ} (hw : CommutesWithLie 𝔩 w) :
    ∀ Y ∈ project2 𝔩, w * Y = Y * w := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨A, hA, rfl⟩ := hY
    exact hw A hA
  | zero => simp
  | add Y Z _ _ hY hDataZ => rw [mul_add, add_mul, hY, hDataZ]
  | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]

private lemma CommutesWithLie.add {𝔩 : Lie g} {v w : MatrixFamily g ℝ} (hWitness : CommutesWithLie 𝔩 v) (hw : CommutesWithLie 𝔩 w) :
    CommutesWithLie 𝔩 (v + w) := fun A hA => by rw [add_mul, mul_add, hWitness A hA, hw A hA]

private lemma CommutesWithLie.neg_mem3 {𝔩 : Lie g} {w : MatrixFamily g ℝ} (hw : CommutesWithLie 𝔩 w) : CommutesWithLie 𝔩 (-w) :=
  fun A hA => by rw [neg_mul, mul_neg, hw A hA]

private lemma CommutesWithLie.smul {𝔩 : Lie g} {w : MatrixFamily g ℝ} (c : ℝ) (hw : CommutesWithLie 𝔩 w) : CommutesWithLie 𝔩 (c • w) :=
  fun A hA => by rw [smul_mul_assoc, mul_smul_comm, hw A hA]

private lemma CommutesWithLie.commutator_mem2 {𝔩 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ) {w : MatrixFamily g ℝ} (hw : CommutesWithLie 𝔩 w) :
    CommutesWithLie 𝔩 (hcLe2 τ * w - w * hcLe2 τ) := by
  intro A hA
  have h := hw.commute_of_mem _ (hN.2.2 A hA)
  have hA' := hw A hA
  calc (hcLe2 τ * w - w * hcLe2 τ) * toR A
      = hcLe2 τ * (w * toR A) - w * (hcLe2 τ * toR A - toR A * hcLe2 τ) - w * toR A * hcLe2 τ := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = toR A * (hcLe2 τ * w - w * hcLe2 τ) := by
        rw [h, hA']; simp only [mul_sub, sub_mul, mul_assoc]; abel

private lemma to_real_J : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [toR, Matrix.J, Matrix.one_apply, apply_ite]

private lemma J_mul_toR_of_isInfSymplectic {A : MatrixFamily g ℚ} (hA : IsInfinitesimallySymplectic A) :
    J (Fin g) ℝ * toR A = -((toR A)ᵀ * J (Fin g) ℝ) := by
  have e : ∀ M : MatrixFamily g ℚ, (Rat.castHom ℝ).mapMatrix M = toR M := fun _ => rfl
  have hTranspose : toR Aᵀ = (toR A)ᵀ := rfl
  have h := congrArg (Rat.castHom ℝ).mapMatrix hA
  rw [map_add, map_mul, map_mul, map_zero] at h
  simp only [e, to_real_J, hTranspose] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma toR_mul_J_of_isInfSymplectic {A : MatrixFamily g ℚ} (hA : IsInfinitesimallySymplectic A) :
    toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
  have h2 := J_mul_toR_of_isInfSymplectic hA
  have hIndexJ := J_squared (Fin g) ℝ
  calc toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * J (Fin g) ℝ) * toR A * J (Fin g) ℝ := by
        rw [hIndexJ, neg_neg, one_mul]
    _ = -(J (Fin g) ℝ * (J (Fin g) ℝ * toR A) * J (Fin g) ℝ) := by
        simp only [neg_mul, mul_assoc]
    _ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
        rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc, hIndexJ, mul_one]

private lemma CommutesWithLie.symplecticTranspose_mem {𝔩 : Lie g} (hSymplectic4 : IsSymplecticLieSubalgebra 𝔩) {z : MatrixFamily g ℝ} (hz : CommutesWithLie 𝔩 z) :
    CommutesWithLie 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
  intro A hA
  have ha := toR_mul_J_of_isInfSymplectic (hSymplectic4 A hA)
  have hT : (toR A)ᵀ * zᵀ = zᵀ * (toR A)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hz A hA]
  have hb := J_mul_toR_of_isInfSymplectic (hSymplectic4 A hA)
  calc J (Fin g) ℝ * zᵀ * J (Fin g) ℝ * toR A
      = -(J (Fin g) ℝ * ((toR A)ᵀ * zᵀ) * J (Fin g) ℝ) := by
        rw [hT]; simp only [mul_assoc, hb, mul_neg]
    _ = toR A * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
        rw [← mul_assoc (J (Fin g) ℝ) (toR A)ᵀ, ← neg_neg (J (Fin g) ℝ * (toR A)ᵀ), ← ha]
        simp only [mul_assoc, neg_mul, neg_neg]

private lemma hodgeMetric_conj_transpose {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (z : MatrixFamily g ℝ) :
    (extendModuli τ)⁻¹ * zᵀ * extendModuli τ = hcLe2 τ * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) * hcLe2 τ := by
  have hc := ((complex_structure_properties g).1 τ hτ).1
  have hω := J_squared (Fin g) ℝ
  have hinv : (extendModuli τ)⁻¹ = -(hcLe2 τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_left_inv
    calc -(hcLe2 τ * J (Fin g) ℝ) * extendModuli τ = hcLe2 τ * (J (Fin g) ℝ * J (Fin g) ℝ) * hcLe2 τ := by
          simp only [extendModuli, neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = 1 := by rw [hω, mul_neg_one, neg_mul, hc, neg_neg]
  rw [hinv]
  simp only [extendModuli, neg_mul, mul_neg, neg_neg, mul_assoc]

private lemma J_conj_formula {J u : MatrixFamily g ℝ} (hIndexJ : J * J = -1) :
    J * u * J = (1 / 2 : ℝ) • (-(2 : ℝ) • u - (J * (J * u - u * J) - (J * u - u * J) * J)) := by
  have h1 : J * (J * u) = -u := by rw [← mul_assoc, hIndexJ, neg_one_mul]
  have h2 : u * J * J = -u := by rw [mul_assoc, hIndexJ, mul_neg_one]
  rw [mul_sub, sub_mul, h1, h2]
  simp only [mul_assoc]
  module

theorem hodge_conj_commutant_constant : CentralizerTransposeConstancy := by
  intro g 𝔩 τ₀ z hN hz
  have hu : CommutesWithLie 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := CommutesWithLie.symplecticTranspose_mem hN.2.1 hz
  set u := J (Fin g) ℝ * zᵀ * J (Fin g) ℝ
  have hJ₀ := ((complex_structure_properties g).1 τ₀ hN.1).1
  have hD : CommutesWithLie 𝔩 (hcLe2 τ₀ * u - u * hcLe2 τ₀) := hu.commutator_mem2 hN
  have hDN := hD.commutator_mem2 hN
  refine ⟨fun A hA => ?_, fun τ hτ => ?_⟩
  · rw [hodgeMetric_conj_transpose hN.1, J_conj_formula hJ₀]
    have h := ((hu.smul (-(2 : ℝ))).add hDN.neg_mem3).smul (1 / 2 : ℝ)
    rw [← sub_eq_add_neg] at h
    exact h A hA
  · obtain ⟨hTauMem, hL⟩ := hτ
    have hIndexJ := ((complex_structure_properties g).1 τ hTauMem).1
    have hCommEq : ∀ w, CommutesWithLie 𝔩 w → hcLe2 τ * w - w * hcLe2 τ = hcLe2 τ₀ * w - w * hcLe2 τ₀ := by
      intro w hw
      have := hw.commute_of_mem _ hL
      rw [mul_sub, sub_mul] at this
      rw [← sub_eq_zero]
      calc hcLe2 τ * w - w * hcLe2 τ - (hcLe2 τ₀ * w - w * hcLe2 τ₀)
          = -(w * hcLe2 τ - w * hcLe2 τ₀ - (hcLe2 τ * w - hcLe2 τ₀ * w)) := by abel
        _ = 0 := by rw [this, sub_self, neg_zero]
    rw [hodgeMetric_conj_transpose hTauMem, hodgeMetric_conj_transpose hN.1, J_conj_formula hIndexJ, J_conj_formula hJ₀, hCommEq u hu, hCommEq _ hD]

end Siegel2
