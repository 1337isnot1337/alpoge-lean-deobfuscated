/- Reading edition
States a computably bounded general case assertion where smooth general type ideals with
good reduction outside S admit bounded algebraic descriptions and finitely many
isomorphism classes, counted exponentially in the conductor.
-/

import P.Varieties.A.AdmissibleVarietyFinitenessStatements

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2.EffectiveCase2 ProjectiveVarieties2.BirationalCase2 ProjectiveVarieties2.FieldCase2 ProjectiveVarieties2.GeneralTypeCase2

namespace ProjectiveVarieties2.GeneralCaseStatement

def ImportedGeneralCase : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = (2 * finrank ℚ K) ^ G (N + d) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), ImportedIsGeneral n d I → GoodOutside2 n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsHomogeneousGenericPoint (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * discriminantBound5 S) ∧
  (∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * discriminantBound5 S) ∧
    ∀ I, ImportedIsGeneral n d I → GoodOutside2 n S I → ∃ J ∈ T, Birational2 K I J) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * discriminantBound5 S) ∧
    ∀ I, ImportedIsRigid n d I → GoodOutside2 n S I → ∃ J ∈ T, AreModelEquivalent I J

end ProjectiveVarieties2.GeneralCaseStatement
