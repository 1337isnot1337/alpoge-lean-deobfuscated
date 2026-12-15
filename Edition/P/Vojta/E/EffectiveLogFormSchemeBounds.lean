/- Reading edition
Defines effective height bounds for top forms with a separate boundary hypothesis and
specifies reductions from logarithmic estimates to computable and specialized scheme
inequalities.
-/

module
public import P.Vojta.E.EffectiveSchemeHeightStatements
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2
def sharpLogFormConstant : ℕ → ℕ := Vojta.jump2 EffectiveDerivationBounds.strongEffectiveBound
def logFormConstant : ℕ → ℕ := Vojta.jump2 EffectiveDerivationBounds.weakEffectiveBound
end ArithmeticCore.V.SchemeSetting2

noncomputable section
namespace ArithmeticCore.V.SchemeSetting2
open AlgebraicGeometry NumberField Module MvPolynomial ArithmeticCore.V.Vojta SmoothProjModel

def LogFormDataBounded {k : Type} [Field k] [NumberField k] {V : SmoothProjModel k} {D : V.X.IdealSheafData} (g : ℕ)
    (d : V.ArithmeticData D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ} (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  PairBounded2 g d.toPair2 (fun l => evenCoordIndex (T l)) ∧ N ≤ g ∧
    ∀ i, ∃ f : V.K, QuotOfSize2 g (V.thetaInterleavedCoords d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)

def LogFormHeightBoundWith (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k) (D : V.X.IdealSheafData)
    (d : V.ArithmeticData D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    IsStrictNormalCrossingsDivisor D → (∀ i, V.IsSaturatedForm D a (ω i)) → a ≤ g → LogFormDataBounded g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), IsProjectiveReduction P V.coord y → IsProjectiveReduction P ω z → y 0 ≠ 0 →
        (Exceptional2 (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.truncatedCount2 D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def SharpLogFormHeightBound : Prop := LogFormHeightBoundWith (growthValue G) fun g r L L₀ => L / r - L₀ + G (g + r)
def LogFormHeightBound2 : Prop := LogFormHeightBoundWith (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def LogFormHeightBoundReduction : Prop := DetPairingExists → NonvanishingFormAtPoint → TopFormLogEstimate →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → IntegralGeneratorBounds G → PairHeightCountComparison G →
    (EffectiveDerivationBounds.ShiftedErrorHeightBound G → SharpLogFormHeightBound G') ∧ (EffectiveDerivationBounds.LinearErrorHeightBound G → LogFormHeightBound2 G')
def LogFormHeightSpecialization : Prop := BoundedSchemeDataExists → ∀ G, SharpLogFormHeightBound G → SchemeTopFormHeightBound

def ComputableLogFormHeightBounds : Prop := (Computable sharpLogFormConstant ∧ SharpLogFormHeightBound sharpLogFormConstant) ∧
  Computable logFormConstant ∧ LogFormHeightBound2 logFormConstant

end ArithmeticCore.V.SchemeSetting2
