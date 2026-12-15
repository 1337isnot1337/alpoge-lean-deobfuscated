/- Reading edition
Defines minor ratios on a chart and states their determinant identity, a Jacobian formula
for derivations, existence of model derivation data, and transport and scaling behaviour
under patch morphisms.
-/

module
public import P.AbelianHeights.A.AdmissibleRelationInterfaces
public import P.AbelianHeights.L.LocalPatchExistenceAndAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists

open MvPolynomial SlotRelation Matrix ArithmeticCore.VarietyChartAndMorphismExistence LogChartPatching

def minorRatio2 {R K E : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
    {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : PolynomialFrameModel F B) (ι : E → F.Target5) (e : E)
    (a : Fin g) : B :=
  algebraMap R B (F.minor (Function.update π.base a (ι e))) * Ring.inverse (π.lossWeight a)

def MinorRatioDetIdentity : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] (π : PolynomialFrameModel F B), 0 < g → ∀ I : Fin g → F.Target5,
      (Matrix.of fun i a => minorRatio2 π id (I i) a).det = algebraMap R B (F.minor I)

def DerivationJacobianFormula : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : PolynomialFrameModel F B) (f : F.Frame)
    (i : F.Member) (d : Derivation ℤ K K), algebraMap R K (F.jacobian f) ≠ 0 →
    (∀ j, d (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) →
      ∀ b : B, d (algebraMap B K b) = algebraMap B K ((π.polynomialJacobianCoords f).part i b)

def ModelDerivationExists : Prop :=
  ∀ (R K E Θ : Type) [CommRing R] [Field K] [Algebra R K] [Fintype Θ] (g : ℕ)
    (F : ScaledDerivationSetup R K g) (ι : E → F.Target5) (Λ : FrameRelations R E Θ g) (k : Type) [Field k]
    (ρ : F.GradedReduction2 k) (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : LocalPatch ρ h T), 0 < g → h ≠ 0 → (∃ o, F.den o ∣ h) → isFactorizationCompatible F ι Λ →
      ∃ c : ModelDerivationData P.transportModel Λ, c.η = minorRatio2 P.patch ι

def MinorRatioTransport : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (ι : E → F.Target5) (k : Type) [Field k] (ρ : F.GradedReduction2 k) (h h' : R) (T T' : Type)
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : LocalPatch ρ h T)
    (P' : LocalPatch ρ h' T') (φ : P.transportModel.Restriction2 P'.transportModel) (e : E),
      φ.matrix *ᵥ (fun i => φ.onBase2 (P.transportModel.dualNumberDatum.base (minorRatio2 P.patch ι e i))) =
        fun i => P'.transportModel.dualNumberDatum.base (minorRatio2 P'.patch ι e i)

def MinorRatioScaling : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (ι : E → F.Target5) (k : Type) [Field k] (ρ : F.GradedReduction2 k) (h : R)
    (P : LocalPatch ρ h (FractionRing ρ.Red)) (Γ : P.transportModel.dualNumberDatum.Grading3),
    (letI := P.algebra; gradingMatchesScale (𝒟 := P.dualNumberDatum) Γ) → F.dimension3 = 1 →
    ∀ (t : kˣ) (φ : P.transportModel.GradedTorusAction Γ t) (e : E),
      φ.matrix *ᵥ (fun i => φ.onBase2 (P.transportModel.dualNumberDatum.base (minorRatio2 P.patch ι e i))) =
        fun i => (t : k) • P.transportModel.dualNumberDatum.base (minorRatio2 P.patch ι e i)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists
