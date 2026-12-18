/- Reading edition
Packages shearCoordinates dep y as an additive endomorphism of PairedCoordinateIndex dep → A,
proves surjectivity via shearCoordinates dep (-y), and shows digitDepth β < n if ∀ l, dep l ≤ n.
-/

import P.Arithmetic.S.SignedDigitScaleLatticeEncoding
import P.CoordinateModels.P.PairedShearsAndLogarithmicBudgets

open scoped NNReal
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def shearAddHom2 {A : Type} [CommRing A] (y : ι → A) : (PairedCoordinateIndex dep → A) →+ (PairedCoordinateIndex dep → A) where
  toFun := shearCoordinates dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [shearCoordinates]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [shearCoordinates, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem shear_add_hom_surjective {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (shearAddHom2 (dep := dep) y) := fun v =>
  ⟨shearCoordinates dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [shearAddHom2, shearCoordinates]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem digitDepth_lt_of_dep_le (hd : ∀ l, dep l ≤ n) (β : WittCoordinateIndex dep) : WittCoordinateIndex.digitDepth β < n :=
    lt_of_lt_of_le β.2 (hd _)

end Weights

end ArithmeticCore.G
