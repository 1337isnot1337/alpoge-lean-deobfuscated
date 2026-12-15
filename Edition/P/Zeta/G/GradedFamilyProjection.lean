/- Reading edition
Projects a graded family on a product to its second factor by choosing a nondegenerate
first coordinate and applying stabilizer projection, verifying equivariance, zero mean,
fixedness, and an explicit evaluation formula.
-/

module

public import P.Zeta.G.GradedFamilyConstructions
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace StructuralData

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

open Classical in
def hProjNormSq (y : StructuralData w (Γ × Δ)) (X : SampleDomain → Δ) : w.A.M.F :=
  if h : ∃ C : SampleDomain → Γ, Uniform2 (pair2 C X) then stabilizerProj X (y.Y (pair2 h.choose X)) else 0

theorem projY_eq (y : StructuralData w (Γ × Δ)) (C : SampleDomain → Γ) (X : SampleDomain → Δ) (h : Uniform2 (pair2 C X)) :
    hProjNormSq y X = stabilizerProj X (y.Y (pair2 C X)) := by
  have hex : ∃ C : SampleDomain → Γ, Uniform2 (pair2 C X) := ⟨C, h⟩
  rw [hProjNormSq, dif_pos hex]
  obtain ⟨g, hGSpec, hConjPair⟩ := Uniform2.conj_pair hex.choose_spec h
  have hfix : Invariant2 X (stabilizerProj X (y.Y (pair2 hex.choose X))) := ForwardStep.fixed_proj X _
  have hp : rename2 g (pair2 hex.choose X) = pair2 (rename2 g hex.choose) (rename2 g X) := rfl
  calc stabilizerProj X (y.Y (pair2 hex.choose X))
      = g • stabilizerProj X (y.Y (pair2 hex.choose X)) := (hfix g hConjPair).symm
    _ = stabilizerProj (rename2 g X) (g • y.Y (pair2 hex.choose X)) := smul_stabilizer_proj g X _
    _ = stabilizerProj X (y.Y (pair2 C X)) := by rw [y.eqv g _ hex.choose_spec, hp, hGSpec, hConjPair]

theorem projY_eqv (y : StructuralData w (Γ × Δ)) : Eqv (hProjNormSq y) := by
  intro g X hX
  by_cases hex : ∃ C : SampleDomain → Γ, Uniform2 (pair2 C X)
  · obtain ⟨C, hC⟩ := hex
    have hp : rename2 g (pair2 C X) = pair2 (rename2 g C) (rename2 g X) := rfl
    have hC' : Uniform2 (pair2 (rename2 g C) (rename2 g X)) := by rw [← hp]; exact hC.rename2 g
    rw [projY_eq y C X hC, projY_eq y _ _ hC', smul_stabilizer_proj, y.eqv g _ hC, hp]
  · have hex' : ¬ ∃ C : SampleDomain → Γ, Uniform2 (pair2 C (rename2 g X)) := by
      rintro ⟨C', hC'⟩
      apply hex
      refine ⟨rename2 g⁻¹ C', ?_⟩
      have hu := hC'.rename2 g⁻¹
      have hp : rename2 g⁻¹ (pair2 C' (rename2 g X)) = pair2 (rename2 g⁻¹ C') (rename2 g⁻¹ (rename2 g X)) := rfl
      rwa [hp, RenamingInvariance.rename_inv_rename] at hu
    rw [hProjNormSq, dif_neg hex, hProjNormSq, dif_neg hex', action_zero]

theorem projY_mean_zero (y : StructuralData w (Γ × Δ)) (X : SampleDomain → Δ) (hX : Uniform2 X) : (hProjNormSq y X).mean2 = 0 := by
  by_cases hex : ∃ C : SampleDomain → Γ, Uniform2 (pair2 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [projY_eq y C X hC]
    exact ForwardStep.firstMoment_stabilizerProj_eq_zero X (y.mean _ hC)
  · rw [hProjNormSq, dif_neg hex]
    exact Filtration2.first_moment_eq_zero2

theorem projY_fixed (y : StructuralData w (Γ × Δ)) (X : SampleDomain → Δ) (hX : Uniform2 X) : Invariant2 X (hProjNormSq y X) := by
  by_cases hex : ∃ C : SampleDomain → Γ, Uniform2 (pair2 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [projY_eq y C X hC]
    exact ForwardStep.fixed_proj X _
  · rw [hProjNormSq, dif_neg hex]
    intro g _
    exact action_zero g

def proj (y : StructuralData w (Γ × Δ)) : StructuralData w Δ where
  Y := hProjNormSq y
  eqv := projY_eqv y
  mean := projY_mean_zero y
  fix := projY_fixed y

theorem proj_Y_eq (y : StructuralData w (Γ × Δ)) (C : SampleDomain → Γ) (X : SampleDomain → Δ) (h : Uniform2 (pair2 C X)) :
    (proj y).Y X = stabilizerProj X (y.Y (pair2 C X)) :=
  projY_eq y C X h

end StructuralData

end ZetaTheory
