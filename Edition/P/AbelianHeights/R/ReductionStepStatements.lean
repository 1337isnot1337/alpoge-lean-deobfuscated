/- Reading edition
Defines propositions for the reduction steps, including patch data on principal opens,
nonzero divisors on reductions, denominator powers in minor ideals, compatible and split
forms, and Weierstrass independence.
-/

module
public import P.AbelianHeights.S.SmoothChartsToLogChartPatches

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

def patchDatumOnPrincipalOpen : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (i : F.Open) (E : Fin g → F.Target5) (h : R), h ≠ 0 → F.den i * F.minor E ∣ h →
      ∃ π : PolynomialFrameModel F (adjoinInverse K h), π.base = E

def patchDatumReduction : Prop :=
  principalOpenLocalizes → chartLocalizationProperties → frameLocalizes → relationIdealLocalizes → gradedFormsLocalize →
    gradedRankLocalizes → jacobianCoordsLocalize → cechExactnessBaseChanges → patchDatumOnPrincipalOpen

def nonzeroDivisorOnReduction : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (k : Type) [Field k] (ρ : F.GradedReduction2 k) (i : F.Open) (h : R) (L : Type) [Field L]
    [Algebra ρ.Red L] [IsFractionRing ρ.Red L] [Algebra (adjoinInverse K h) L], h ≠ 0 → F.den i ∣ h →
    (∀ r, algebraMap (adjoinInverse K h) L (algebraMap R _ r) = algebraMap ρ.Red L (ρ.red r)) →
      oneIsNonzeroDivisor (adjoinInverse K h) L F.coord

def nonzeroDivisorReduction : Prop := principalOpenLocalizes → chartLocalizationProperties → nonzeroDivisorOnReduction

def denominatorPowerInMinorIdeal : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (i : F.Open), ∃ m : ℕ, F.den i ^ m ∈ Ideal.span (Set.range F.minor)

def denominatorPowerReduction : Prop := principalOpenLocalizes → denominatorPowerInMinorIdeal

def reductionIntegralityCriterion : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (k : Type) [Field k] (ρ : F.GradedReduction2 k) (L : Type) [Field L] [Algebra ρ.Red L]
    [IsFractionRing ρ.Red L] (z : L), (∀ i E, ρ.red (F.minor E) ≠ 0 → ∃ (n : ℕ) (w : ρ.Red),
      algebraMap ρ.Red L (ρ.red (F.den i * F.minor E)) ^ n * z = algebraMap ρ.Red L w) →
      ∃ w, algebraMap ρ.Red L w = z

def integralityFromMinorIdeal : Prop := denominatorPowerInMinorIdeal → reductionIntegralityCriterion

def scaleHypothesesDatumExists : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : PolynomialFrameModel F B), isGoodPatch F B T → ∃ 𝒟 : PatchDatum F B T, π.IsNormalized 𝒟

def scaleDatumReduction : Prop :=
  torusChartProperties → chartDetectionExtendsToTorus → kaehlerBasisFromMinor → existsDatumFromCharts → scaleHypothesesDatumExists

def compatibleFormsExist : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : PolynomialFrameModel F B) (𝒟 : PatchDatum F B T), isGoodPatch F B T → π.IsNormalized 𝒟 →
      ∃ μ : PatchFormData 𝒟, π.formsCompatible μ

def compatibleFormsSplit : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : PolynomialFrameModel F B) (𝒟 : PatchDatum F B T) (μ : PatchFormData 𝒟), isGoodPatch F B T →
    π.IsNormalized 𝒟 → π.formsCompatible μ → μ.HasDualBasis

def formsSplitReduction : Prop := minorIdentities → compatibleFormsSplit

def formsMatchDerivatives : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : PolynomialFrameModel F B) (𝒟 : PatchDatum F B T) (μ : PatchFormData 𝒟),
    π.IsNormalized 𝒟 → π.formsCompatible μ → ∀ (s : gradedPiece B F.coord F.order)
      (z : 𝒟.poleBoundedSubmodule2 F.order), (z : T ⊗[B] ratioAlgebra B F.coord) =
        (1 : T) ⊗ₜ[B] gradedPieceToTorus B F.coord F.origin F.order s → ∀ E j l,
      μ.form (E, j, l) (𝒟.derivVector z) = algebraMap B T (π.form l
        ⟨_, π.polynomial2.scaled_field_div_mem_graded_piece F.genericCoord_ne_zero E j F.origin s.2⟩)

def formsMatchReduction : Prop := minorIdentities → formsMatchDerivatives

def orthonormalColumnsExist : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : PolynomialFrameModel F B) (𝒟 : PatchDatum F B T) (μ : PatchFormData 𝒟), isGoodPatch F B T →
    π.IsNormalized 𝒟 → π.formsCompatible μ → μ.FormRankAtMost F.rank

def orthonormalColumnsReduction : Prop := formsMatchDerivatives → orthonormalColumnsExist

def weierstrassIndependence : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : PolynomialFrameModel F B) (𝒟 : PatchDatum F B T) (μ : PatchFormData 𝒟), isGoodPatch F B T →
    π.IsNormalized 𝒟 → π.formsCompatible μ → ∀ (A : Type) [Field A] (x : T →+* A),
      (F.badLocus : A) ≠ 0 → (∃ e : 𝒟.chart2 𝒟.origin →+* A, ∀ w, e (algebraMap _ _ w) = x w) ∧
        ∃ β : Fin F.rank → Fin F.order → F.Source2,
          LinearIndependent A fun b => μ.evalForm2 x (𝒟.derivVector (μ.func (β b)))

def weierstrassIndependenceReduction : Prop := formsMatchDerivatives → ChartBaseChangeExtension → weierstrassIndependence

end ArithmeticCore.AbelianHeights2.LogChartPatching
