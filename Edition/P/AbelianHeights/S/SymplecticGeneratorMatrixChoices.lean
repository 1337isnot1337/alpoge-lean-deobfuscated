/- Reading edition
Chooses explicit integral symplectic matrices realizing translation, unimodular change of
basis and partial inversion, recording their membership in the symplectic group and their
Möbius actions on periods.
-/

module

public import P.AbelianHeights.S.SymplecticActionOnSiegelSpace
public import P.AbelianHeights.R.ReducedChartPartialInversion
public import Mathlib.LinearAlgebra.Matrix.Block
public import P.AdditionalResults.E.ExplicitSymplecticTransformations

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

variable {g : ℕ}

def elementaryTranslation (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (PolynomialHeightBounds.levelReduction2.exists_symplectic_first_translation g k).choose

theorem translationMatrix_mem_symplectic (k : ℤ) : elementaryTranslation g k ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (PolynomialHeightBounds.levelReduction2.exists_symplectic_first_translation g k).choose_spec.1

theorem mobius_translationMatrix (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    symplecticMobius (elementaryTranslation g k) τ = τ + Matrix.single 0 0 (k : ℂ) :=
  (PolynomialHeightBounds.levelReduction2.exists_symplectic_first_translation g k).choose_spec.2 τ

open Classical in
def unimodularSymplecticLift (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  if h : IsUnit U.det then (PolynomialHeightBounds.levelReduction2.exists_symplectic_congruence g U h).choose else 1

theorem unimodularSymplecticLift_mem {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    unimodularSymplecticLift U ∈ symplecticGroup (Fin g) ℤ := by
  rw [unimodularSymplecticLift, dif_pos hU]
  exact (PolynomialHeightBounds.levelReduction2.exists_symplectic_congruence g U hU).choose_spec.1

theorem mobius_unimodularSymplecticLift {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticMobius (unimodularSymplecticLift U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  rw [unimodularSymplecticLift, dif_pos hU]
  exact (PolynomialHeightBounds.levelReduction2.exists_symplectic_congruence g U hU).choose_spec.2 τ

def partialInversionSymplectic (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (PolynomialHeightBounds.levelReduction2.exists_symplectic_partial_inversion g).choose

theorem partialInversionSymplectic_mem : partialInversionSymplectic g ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (PolynomialHeightBounds.levelReduction2.exists_symplectic_partial_inversion g).choose_spec.1

theorem det_automorphy_partialInversion (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (automorphyFactor3 (partialInversionSymplectic g) τ).det = τ 0 0 :=
  ((PolynomialHeightBounds.levelReduction2.exists_symplectic_partial_inversion g).choose_spec.2 τ).1

theorem mobius_partialInversion {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    symplecticMobius (partialInversionSymplectic g) τ = partialInversionMatrix τ :=
  ((PolynomialHeightBounds.levelReduction2.exists_symplectic_partial_inversion g).choose_spec.2 τ).2 h

end ArithmeticCore.AbelianHeights2
