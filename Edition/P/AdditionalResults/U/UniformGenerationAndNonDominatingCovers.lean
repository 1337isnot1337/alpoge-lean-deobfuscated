/- Reading edition
Formulates uniform threshold generation of general-type function fields by ratios of
derivation-bounded elements and uniform bounded coverings of rational points by
degree-bounded irreducible subvarieties dominating no general-type field in any degree.
-/

import P.AdditionalResults.U.UniformGeneralTypePointBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.GeneralPosition2
open MvPolynomial IntermediateField Coordinates4 GT

def Bounded2 : Prop := ∀ n : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  FinitenessOverClosure k K → GeneralType2 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    adjoin k {a | ∃ g g', Regular2 D m g ∧ Regular2 D m g' ∧ a = g / g'} = ⊤
def Lang2 : Prop := Uniformly2 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ CutOutInWeight2 B Z ∧ ∀ e, ¬ Dominates2 e Z

end UniformBounds2.GeneralPosition2
