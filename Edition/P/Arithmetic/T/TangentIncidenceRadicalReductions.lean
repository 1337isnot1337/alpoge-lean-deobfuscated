/- Reading edition
Formulates how tangent separation leads to radical membership and uniform homogeneous
ideal generation, and specifies substitution identities under changes of tangent frame.
-/

module
public import P.Arithmetic.H.HomogeneousInterpolationAndDeterminantLaws

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial

def RestrictedTangentFormHomogeneity : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : LogTangentForms ρ) (n : ℕ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b : Fin (r + 1)) (a : Fin s.N),
    (restrictedTangentForm s z y b a).IsHomogeneous s.m

def TangentSeparationForcesZeroCoefficients : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : LogTangentForms ρ), s.SeparatesTangentDirections g → ∀ (L : Type) [Field L] [Algebra F L] (n : ℕ) (z : Fin (r + 1) → L)
    (y : Fin n → Fin (r + 1) → L) (b : Fin (r + 1)) (t : Fin n → L), (∀ j, IsTangentVectorAt3 ρ z (y j)) → aeval z g ≠ 0 →
    z b ≠ 0 → augmentedMinor z y ≠ 0 → (∀ a, aeval (Sum.elim z (∑ j, t j • y j)) (s.σ a b) = 0) → t = 0

def TangentIncidenceRadicalMembership : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : LogTangentForms ρ), s.SeparatesTangentDirections g → ∀ (n : ℕ) (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
    parameterVar2 r j * rename Sum.inl g * pointCoordinateVar n b * augmentedMinor (pointCoordinateVar n) tangentCoordinateVar I ∈
      (tangentIncidenceIdeal s n b).radical

def RadicalMembershipFromSeparation : Prop := TangentSeparationForcesZeroCoefficients → TangentIncidenceRadicalMembership

def HomogeneousFormsInTangentIdeal : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : LogTangentForms ρ) (n : ℕ), 0 < n →
    (∀ (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
      parameterVar2 r j * rename Sum.inl g * pointCoordinateVar n b * augmentedMinor (pointCoordinateVar n) tangentCoordinateVar I ∈
        (tangentIncidenceIdeal s n b).radical) →
    ∃ N₀ : ℕ, ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, IsTangentVectorAt3 ρ z (y j)) →
      eval z g ≠ 0 → z b ≠ 0 → augmentedMinor z y ≠ 0 → ∀ q : MvPolynomial (Fin n) F, q.IsHomogeneous N₀ →
        q ∈ Ideal.span (Set.range (restrictedTangentForm s z y b))

def TangentIdealContainmentReduction : Prop := VariablePowersIdealContainment → HomogeneousFormsInTangentIdeal

def TangentFrameSubstitution : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : LogTangentForms ρ) (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (G : Matrix (Fin n) (Fin n) F)
    (c : Fin n → F) (b : Fin (r + 1)), (∀ j, IsTangentVectorAt3 ρ z (y j)) →
    (∀ a, restrictedTangentForm s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (restrictedTangentForm s z y b a)) ∧
      ∀ p, tangentWedgeForm z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (tangentWedgeForm z y p)

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
