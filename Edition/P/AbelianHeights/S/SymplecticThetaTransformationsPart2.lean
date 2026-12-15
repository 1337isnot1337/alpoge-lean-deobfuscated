/- Reading edition
Constructs integral symplectic theta transformations realizing translations, unimodular
basis changes and partial inversion, and bounds the imaginary determinant along each
orbit.
-/

module
public import P.AbelianHeights.T.ThetaTransformationComposition
public import P.AbelianHeights.T.ThetaCornerTranslationTransformation
public import P.AbelianHeights.U.UnimodularThetaChartAction
public import P.AbelianHeights.P.PartialInversionInLevelGroupPart2
public import P.AbelianHeights.S.SiegelFractionalActionComposition
public import P.AbelianHeights.S.SymplecticAutomorphyDeterminantBound
public import P.AbelianHeights.S.SymplecticGeneratorsOnSiegelSpace

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

structure SymplecticThetaTransformation (g M : ℕ) extends ThetaChartTransformation g M where
  matrix : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ
  baseSpec : matrix ∈ symplecticGroup (Fin g) ℤ
  act_comp_eq : ∀ τ, sourceSiegel τ → act τ = symplecticMobius matrix τ

def SymplecticThetaTransformation.identity3 (g M : ℕ) : SymplecticThetaTransformation g M :=
  { ThetaChartTransformation.identity3 g M with
    matrix := 1
    baseSpec := one_mem _
    act_comp_eq := fun τ _ => by
      show τ = _
      rw [symplecticMobius, automorphyFactor3,
        show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      simp }

def SymplecticThetaTransformation.comp {M : ℕ} (Γ₂ Γ₁ : SymplecticThetaTransformation g M) : SymplecticThetaTransformation g M :=
  { Γ₂.toThetaChartTransformation.comp Γ₁.toThetaChartTransformation with
    matrix := Γ₂.matrix * Γ₁.matrix
    baseSpec := mul_mem Γ₂.baseSpec Γ₁.baseSpec
    act_comp_eq := fun τ hτ => by
      show Γ₂.act (Γ₁.act τ) = _
      rw [Γ₁.act_comp_eq τ hτ, Γ₂.act_comp_eq _ (symplecticMobius_mem_siegel Γ₁.baseSpec hτ), siegel_fractional_action_mul Γ₁.baseSpec _ hτ] }

theorem SymplecticThetaTransformation.comp_act {M : ℕ} (Γ₂ Γ₁ : SymplecticThetaTransformation g M) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Γ₂.comp Γ₁).act τ = Γ₂.act (Γ₁.act τ) := rfl

theorem SymplecticThetaTransformation.act_mem_source_siegel {M : ℕ} (Γ : SymplecticThetaTransformation g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) : sourceSiegel (Γ.act τ) := by
  rw [Γ.act_comp_eq τ hτ]
  exact symplecticMobius_mem_siegel Γ.baseSpec hτ

theorem sourceSiegel.entry_zero_zero_ne_zero {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : sourceSiegel τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos : 0 < (τ.map Complex.im) 0 0 := hτ.2.diag_pos
  simp [h] at hpos

theorem exists_first_diagonal_translation {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : SymplecticThetaTransformation (g + 1) M, ∀ τ, sourceSiegel τ → Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨Θ, hΘ⟩ := exists_level_corner_translation (g := g) hM h4 k
  exact ⟨{ Θ with
    matrix := elementaryTranslation g k
    baseSpec := translationMatrix_mem_symplectic k
    act_comp_eq := fun τ _ => by rw [hΘ, mobius_translationMatrix] }, fun τ _ => hΘ τ⟩

theorem exists_unimodular_congruence {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) :
    ∃ Γ : SymplecticThetaTransformation g M, ∀ τ, sourceSiegel τ → Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  obtain ⟨Θ, hΘ⟩ := exists_unimodular_theta_chart_action hM h4 hU
  exact ⟨{ Θ with
    matrix := unimodularSymplecticLift U
    baseSpec := unimodularSymplecticLift_mem hU
    act_comp_eq := fun τ _ => by rw [hΘ, mobius_unimodularSymplecticLift hU] }, fun τ _ => hΘ τ⟩

theorem exists_partial_inversion {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : SymplecticThetaTransformation (g + 1) M, ∀ τ, sourceSiegel τ → Γ.act τ = partialInversionMatrix τ ∧
      ((Γ.act τ).map Complex.im).det * ‖τ 0 0‖ ^ 2 = (τ.map Complex.im).det := by
  obtain ⟨Θ, hΘ⟩ := exists_level_element_acting_as_partial_inversion (g := g) hM h4
  refine ⟨{ Θ with
    matrix := partialInversionSymplectic g
    baseSpec := partialInversionSymplectic_mem
    act_comp_eq := fun τ hτ => by rw [hΘ, mobius_partialInversion hτ.entry_zero_zero_ne_zero] }, fun τ hτ => ?_⟩
  refine ⟨hΘ τ, ?_⟩
  have h := det_im_symplecticMobius_mul_normSq partialInversionSymplectic_mem hτ
  rw [det_automorphy_partialInversion, mobius_partialInversion hτ.entry_zero_zero_ne_zero] at h
  rw [show Θ.act τ = partialInversionMatrix τ from hΘ τ]
  exact h

theorem SymplecticThetaTransformation.bddAbove_im_det_orbit {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    BddAbove (Set.range fun Γ : SymplecticThetaTransformation g M => ((Γ.act τ).map Complex.im).det) := by
  obtain ⟨κ, hκ, hle⟩ := exists_uniform_automorphy_det_bound hτ
  refine ⟨(τ.map Complex.im).det / κ ^ 2, ?_⟩
  rintro _ ⟨Γ, rfl⟩
  show ((Γ.act τ).map Complex.im).det ≤ _
  have hd := hle Γ.matrix Γ.baseSpec
  have hpos : 0 < ‖(automorphyFactor3 Γ.matrix τ).det‖ ^ 2 := pow_pos (hκ.trans_le hd) 2
  have h := det_im_symplecticMobius_mul_normSq Γ.baseSpec hτ
  rw [← Γ.act_comp_eq τ hτ] at h
  rw [eq_div_of_mul_eq hpos.ne' h]
  exact div_le_div_of_nonneg_left hτ.2.det_pos.le (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le hd 2)

end ArithmeticCore.AbelianHeights2
