-- Project 04 · P.M93769 · lines 28–60 · adapted
import P.AdditionalResults.U.UniformGeneralTypePointBounds
import UniformBombieriLang.GenericTuple
import UniformBombieriLang.LinearPullback
import UniformBombieriLang.RatioFieldTransport

/-!
The linear image closure has the equations inherited from the source family.
A generic tuple for that family gives the same evaluation kernel as any
generic tuple for the image closure, after polynomial pullback. The common
ratio field transports a dominance witness back unchanged in degree.
-/

set_option autoImplicit false

noncomputable section

open GT IntermediateField MvPolynomial Set UniformBounds2.GeneralPosition2
open Coordinates4 (Irred2)

namespace ProjectionDominance

variable {k : Type} [Field k] {N M c : ℕ} {X : Set (Fin N → k)}

def imageClosure (f : (Fin M → k) → Fin N → k) (Z : Set (Fin M → k)) : Set (Fin N → k) :=
  {y | ∀ P, (∀ x ∈ Z, eval (f x) P = 0) → eval y P = 0}

theorem irreducibleImageAndDominance
    (transferGeneralType : ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L]
      (j : K →ₐ[k] L), GeneralType2 k K → GeneralType2 k (adjoin k (range j)))
    (f : (Fin M → k) →ₗ[k] Fin N → k) (cutOut : CutOutInWeight2 c X)
    {Z : Set (Fin M → k)} (irreducible : Irred2 (f ⁻¹' X) Z) :
    Irred2 X (imageClosure f Z) ∧ ∀ e, Dominates2 e (imageClosure f Z) → Dominates2 e Z := by
  obtain ⟨u, pullback⟩ := LinearPolynomialPullback.existsLinearPullback f
  obtain ⟨equations, -, rfl⟩ := cutOut
  obtain ⟨⟨sourceEquations, sourceClosed⟩, ⟨x₀, x₀InZ⟩, factorTest⟩ := irreducible
  have pointMapsIntoClosure (x : Fin M → k) (inZ : x ∈ Z) : f x ∈ imageClosure f Z :=
    fun P vanishes => vanishes x inZ
  have compareVanishing (P : MvPolynomial (Fin N) k) :
      (∀ y ∈ imageClosure f Z, eval y P = 0) ↔ ∀ x ∈ Z, eval x (u P) = 0 := by
    constructor
    · intro vanishes x inZ
      exact ((pullback P).2 x).trans (vanishes (f x) (pointMapsIntoClosure x inZ))
    · intro vanishes y inClosure
      exact inClosure P fun x inZ => ((pullback P).2 x).symm.trans (vanishes x inZ)
  constructor
  · let imageEquations : Set (MvPolynomial (Fin N) k) :=
      {P | ∀ x ∈ Z, eval (f x) P = 0}
    refine ⟨⟨imageEquations, ?_⟩, ⟨f x₀, pointMapsIntoClosure x₀ x₀InZ⟩, ?_⟩
    · ext y
      constructor
      · intro liesInClosure
        refine ⟨?_, liesInClosure⟩
        intro P equationOfX
        exact liesInClosure P fun x inZ => (sourceClosed.le inZ).1 P equationOfX
      · exact fun lies => lies.2
    · intro P Q productZero
      have pullbackProductZero : ∀ x ∈ Z, eval x (u P * u Q) = 0 := by
        rw [← map_mul]
        exact (compareVanishing (P * Q)).mp productZero
      exact (factorTest (u P) (u Q) pullbackProductZero).imp
        (compareVanishing P).mpr (compareVanishing Q).mpr
  · rintro e ⟨L, _, _, ξ, a, b, _, ξRelations, numeratorDegree, denominatorDegree, rfl,
      nontrivialField, generalType⟩
    obtain ⟨L', _, _, η, ηRelations⟩ :=
      GenericTupleTeaching.existsTupleWithExactRelations Z ⟨x₀, x₀InZ⟩ factorTest
    let atImage : MvPolynomial (Fin N) k →ₐ[k] L := aeval ξ
    let afterPullback : MvPolynomial (Fin N) k →ₐ[k] L' := (aeval η).comp u
    have sameKernel (P : MvPolynomial (Fin N) k) : afterPullback P = 0 ↔ atImage P = 0 := by
      change aeval η (u P) = 0 ↔ aeval ξ P = 0
      rw [ηRelations, ξRelations, compareVanishing]
    obtain ⟨embed, exactFieldImage, reflectsBase⟩ :=
      RatioFieldTransport.existsRatioFieldTransport atImage afterPullback sameKernel a b
    have newGeneralType := transferGeneralType _ _ embed generalType
    rw [exactFieldImage] at newGeneralType
    refine ⟨L', inferInstance, inferInstance, η, u ∘ a, u b,
      adjoin k (range fun i => aeval η (u (a i)) / aeval η (u b)),
      ηRelations, fun i => (pullback _).1.trans (numeratorDegree i),
      (pullback _).1.trans denominatorDegree, rfl, ?_, newGeneralType⟩
    exact fun isBase => nontrivialField (reflectsBase isBase)

end ProjectionDominance
