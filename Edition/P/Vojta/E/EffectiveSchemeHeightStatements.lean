/- Reading edition
Defines bounded presentations of differential forms, two effective height inequalities and
the intermediate reductions linking arithmetic estimates to scheme height bounds.
-/

module
public import P.Vojta.S.SchemeTopFormHeightInequality
public import P.Vojta.A.ArithmeticHeightReductionStatements
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2
def sharpSchemeConstant : ℕ → ℕ := Vojta.jump2 EffectiveHeights.sharpHeightConstant
def schemeConstant : ℕ → ℕ := Vojta.jump2 EffectiveHeights.weakAckermannJump
end ArithmeticCore.V.SchemeSetting2

noncomputable section
namespace ArithmeticCore.V.SchemeSetting2
open AlgebraicGeometry NumberField Module MvPolynomial ArithmeticCore.V.Vojta SmoothProjModel

section Defs
variable {k : Type} [Field k] [NumberField k] {V : SmoothProjModel k} {D : V.X.IdealSheafData}

def AdaptedDifferentialGenerators (D : V.X.IdealSheafData) {t : ℕ} (u : Fin t → V.K) : Prop :=
  ∀ x : V.X, ∃ (y : Fin V.dim → V.X.presheaf.stalk x) (J : Finset (Fin V.dim)) (U : V.X.affineOpens) (hx : x ∈ U.1)
    (h : Γ(V.X, U.1)), (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (y i))) ∧
      D.ideal U = Ideal.span {h} ∧ Associated (V.X.presheaf.germ U.1 x hx h) (∏ i ∈ J, y i) ∧
      ∀ i ∈ J, algebraMap _ V.K (y i) ∈ Set.range u

def evenCoordIndex {M : ℕ} (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) := ⟨2 * i, by omega⟩

def SchemeFormsBounded (g : ℕ) (d : V.ArithmeticData D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ}
    (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  PairBounded2 g d.toPair2 (fun l => evenCoordIndex (T l)) ∧ N ≤ g ∧
    (∃ t ≤ g, ∃ u : Fin t → V.K, (∀ l, QuotOfSize2 g (V.thetaInterleavedCoords d.θ) (u l)) ∧ AdaptedDifferentialGenerators D u) ∧
    ∀ i, ∃ f : V.K, QuotOfSize2 g (V.thetaInterleavedCoords d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)
end Defs

def SchemeHeightBoundWith (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k) (D : V.X.IdealSheafData)
    (d : V.ArithmeticData D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.IsSaturatedForm D a (ω i)) → a ≤ g → SchemeFormsBounded g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), IsProjectiveReduction P V.coord y → IsProjectiveReduction P ω z → y 0 ≠ 0 →
        (Exceptional2 (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.truncatedCount2 D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def SharpSchemeHeightBound : Prop := SchemeHeightBoundWith (growthValue G) fun g r L L₀ => L / r - L₀ + G (g + r)
def SchemeHeightBound : Prop := SchemeHeightBoundWith (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def IntegralGeneratorBounds : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 →
  IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → (Exceptional2 g fun _ : Unit => (θ : k)) →
    finrank ℚ k ≤ g ∧ |discr k| ≤ G g ∧ Height.logHeight₁ (θ : k) ≤ G g ∧
      ∃ R : ℕ, 0 < R ∧ R ≤ G g ∧ θ ∣ R ∧ ∀ c : 𝓞 k, R * c ∈ Algebra.adjoin ℤ {θ}
def PairHeightCountComparison : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
  (D : V.X.IdealSheafData) (d : V.ArithmeticData D), (Exceptional2 g fun _ : Unit => (d.θ : k)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), H.IsHomogeneous e ∧
        V.HomogeneousLocallyVanishing D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0) → y ≠ 0 →
      (finrank ℚ k : ℝ) * d.toPair2.truncCount2 (interleaveWithTheta V.M d.θ y) ≤ V.truncatedCount2 D y + G g ∧
        Height.logHeight (interleaveWithTheta V.M d.θ y) ≤ Height.logHeight y + G g * finrank k F
def FormPairingGaussianRank : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
  (D : V.X.IdealSheafData) (d : V.ArithmeticData D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ)
  (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), IsDetPairing d.basisOfQDerivations E →
    (∀ i, V.IsSaturatedForm D a (ω i)) → SchemeFormsBounded g d T ω →
      EffectiveHeights.HasBoundedGaussianWitness (g + 2 * (g + 1) ^ 2) d.toPair2 1 a fun i => E (ω i)
def BoundedSchemeDataExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
  (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (N : ℕ) (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    ∃ (g : ℕ) (d : V.ArithmeticData D) (T : Fin V.dim → Fin (V.M + 1)), SchemeFormsBounded g d T ω

def IntegralGeneratorBoundsReduction : Prop := ∀ G G', Lift G G' → IntegralGeneratorBounds G'
def PairComparisonReduction : Prop := ∀ G G', Lift G G' → IntegralGeneratorBounds G → PairHeightCountComparison G'
def GaussianRankReduction : Prop := PairChartLocalRings → WedgeSumCollapse → FormPairingGaussianRank
def SchemeHeightBoundReduction : Prop := DetPairingExists → SpecializationHomExists → NonvanishingFormAtPoint → FormPairingGaussianRank →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → IntegralGeneratorBounds G → PairHeightCountComparison G →
    (EffectiveHeights.chartBoundsStatement G → SharpSchemeHeightBound G') ∧ (EffectiveHeights.ImportedPairHeightWith G → SchemeHeightBound G')
def BoundedSchemeDataReduction : Prop := ArithmeticDataExists → DifferentialRankEqDim → AffineChartLocalRings → ClosedPointSpecialization →
  RegularParamsSpanDifferentials → BoundedSchemeDataExists
def SchemeHeightSpecialization : Prop := BoundedSchemeDataExists → ∀ G, SharpSchemeHeightBound G → SchemeTopFormHeightBound

def ComputableSchemeHeightBounds : Prop := (Computable sharpSchemeConstant ∧ SharpSchemeHeightBound sharpSchemeConstant) ∧
  Computable schemeConstant ∧ SchemeHeightBound schemeConstant

end ArithmeticCore.V.SchemeSetting2
