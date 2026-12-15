/- Reading edition
Shows symplectic matrices congruent to the identity modulo 4L² shift rational
characteristics by even lattice vectors, leaving theta values and gradients invariant, and
handles negation before assembling the automorphic matrix construction.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false

noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix

variable {g : ℕ}

private lemma rat_eq_int_div_of_den_dvd (q : ℚ) (D : ℕ) (hD0 : 0 < D) (hD : q.den ∣ D) :
    ∃ z : ℤ, (q : ℂ) = z / D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by
      rintro rfl
      simp at hD0
    exact_mod_cast this
  refine ⟨q.num * m, ?_⟩
  rw [Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ hm]

private lemma exists_shift_of_congruent_mul_div (L : ℕ) (hL : 0 < L) (γ : SubFamily g) (hγ : CongruentMod (4 * L ^ 2) γ.1 1)
    (y : hNLeMul3 g → ℤ) : ∃ k : hNLeMul3 g → ℤ,
      repMatrix ℂ γ *ᵥ (fun i => (y i : ℂ) / L) = fun i => (y i : ℂ) / L + 2 * L * k i := by
  choose E hE using hγ
  refine ⟨fun i => 2 * ∑ j, E i j * y j, ?_⟩
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext i
  have hGammaEntryEq : ∀ j, ((γ.1 i j : ℤ) : ℂ) = (1 : MatrixFamily g ℂ) i j + 4 * (L : ℂ) ^ 2 * E i j := by
    intro j
    have h := hE i j
    rw [Matrix.sub_apply, sub_eq_iff_eq_add] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  simp only [repMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, hGammaEntryEq, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

private lemma theta_invariant_of_congruent_action (hWittFamily : periodicity) (τ : CoordinateFamily g) (L : ℕ) (hL : 0 < L) (γ : SubFamily g)
    (hγ : CongruentMod (4 * L ^ 2) γ.1 1) (y : hNLeMul3 g → ℂ) (hy : ∀ i, ∃ z : ℤ, y i = z / L) :
    complexEquality τ (repMatrix ℂ γ *ᵥ y) = complexEquality τ y ∧ thetaGradient τ (repMatrix ℂ γ *ᵥ y) = thetaGradient τ y := by
  choose z hz using hy
  have hy' : y = fun i => (z i : ℂ) / L := funext hz
  obtain ⟨k, hk⟩ := exists_shift_of_congruent_mul_div L hL γ hγ z
  rw [hy', hk]
  exact hWittFamily g L τ z k hL

private def negSymplectic (γ : SubFamily g) : SubFamily g :=
  ⟨-γ.1, by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact SymplecticGroup.mem_iff.mp γ.2⟩

private lemma neg_matrix_inv (Y : CoordinateFamily g) : (-Y)⁻¹ = -Y⁻¹ := by
  by_cases h : IsUnit Y.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul Y h]
  · have h' : ¬IsUnit (-Y).det := by
      rw [Matrix.det_neg]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

private lemma den_negSymplectic (γ : SubFamily g) (τ : CoordinateFamily g) : den (negSymplectic γ).1 τ = -den γ.1 τ := by
  simp only [den, negSymplectic]
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Finset.sum_neg_distrib]
  ring

private lemma action_negSymplectic_eq (γ : SubFamily g) (v : Point3 g) : act5 (negSymplectic γ) v = act5 γ v := by
  have hnum : ((negSymplectic γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v +
      ((negSymplectic γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      -((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) := by
    simp only [negSymplectic]
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Finset.sum_neg_distrib]
    ring
  simp only [act5, act2]
  rw [hnum, den_negSymplectic, neg_matrix_inv, neg_mul_neg]

theorem automorphic_matrix_proof : AutomorphicMatrixFromInputs := by
  intro hHeightInput hHeightAux hWittFamily hWittAux hFamilyAux9 g y₀ v1 hv1 hProd
  obtain ⟨coeffFamily, hCoeffFamily⟩ := hFamilyAux9 g v1 hv1 ⟨y₀, hProd⟩
  set L₀ : ℕ := (∏ i, (y₀ i).den) * ∏ a, ∏ i, (coeffFamily a i).den with hLogEstimate
  have hL0Pos : 0 < L₀ := Nat.mul_pos (Finset.prod_pos fun i _ => (y₀ i).den_pos)
    (Finset.prod_pos fun a _ => Finset.prod_pos fun i _ => (coeffFamily a i).den_pos)
  have hy₀ : ∀ i, ∃ z : ℤ, ((y₀ i : ℚ) : ℂ) = z / L₀ := fun i =>
    rat_eq_int_div_of_den_dvd _ _ hL0Pos
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (y₀ i).den) (Finset.mem_univ i)) _)
  have hCommonDenominator : ∀ a i, ∃ z : ℤ, ((coeffFamily a i : ℚ) : ℂ) = z / L₀ := fun a i =>
    rat_eq_int_div_of_den_dvd _ _ hL0Pos (dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun i => (coeffFamily a i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ i, (coeffFamily a i).den) (Finset.mem_univ a))) _)
  let W : Point3 g → CoordinateFamily g := fun v => of fun j a => thetaGradient (sym v) (fun i => (coeffFamily a i : ℂ)) j
  have core : ∀ γ : SubFamily g, CongruentMod (4 * L₀ ^ 2) γ.1 1 → ∀ v ∈ heightSubmodule g,
      exceptionRateNNReal (sym v) y₀ • W (act5 γ v) = exceptionRateNNReal (sym (act5 γ v)) y₀ • (den γ.1 (sym v) * W v) := by
    intro γ hγ v hWitness
    have h4 : CongruentMod 4 γ.1 1 := fun i j =>
      (Int.natCast_dvd_natCast.mpr (Dvd.intro (L₀ ^ 2) rfl)).trans (hγ i j)
    obtain ⟨κ, -, hκ⟩ := hWittAux g γ h4 v hWitness
    have hθ : exceptionRateNNReal (sym v) y₀ = κ * exceptionRateNNReal (sym (act5 γ v)) y₀ := by
      rw [(hHeightInput g).1, (hHeightInput g).1, (hκ _).1, (theta_invariant_of_congruent_action hWittFamily _ L₀ hL0Pos γ hγ _ hy₀).1]
    have hW : den γ.1 (sym v) * W v = κ • W (act5 γ v) := by
      ext j a
      have h := congrFun (hκ fun i => (coeffFamily a i : ℂ)).2 j
      rw [(theta_invariant_of_congruent_action hWittFamily _ L₀ hL0Pos γ hγ _ (hCommonDenominator a)).2] at h
      simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [hW, hθ, smul_smul, mul_comm]
  refine ⟨2 * L₀ ^ 2, W, by positivity, fun i j => (hHeightAux g (coeffFamily j)).2 i, hCoeffFamily, ?_⟩
  intro γ hγ
  have h2 : 2 * (2 * L₀ ^ 2) = 4 * L₀ ^ 2 := by ring
  rw [h2] at hγ
  rcases hγ with hγ | hγ
  · exact ⟨1, one_pow 2, fun v hWitness => by rw [one_mul]; exact core γ hγ v hWitness⟩
  · refine ⟨-1, by norm_num, fun v hWitness => ?_⟩
    have hneg : CongruentMod (4 * L₀ ^ 2) (negSymplectic γ).1 1 := fun i j => by
      have h := dvd_neg.mpr (hγ i j)
      convert h using 1
      simp only [negSymplectic, Matrix.sub_apply, Matrix.neg_apply]
      ring
    have h := core (negSymplectic γ) hneg v hWitness
    rw [action_negSymplectic_eq, den_negSymplectic] at h
    rw [h, Matrix.neg_mul, smul_neg, neg_one_mul, neg_smul]

end Siegel2.AnalyticUniformization
