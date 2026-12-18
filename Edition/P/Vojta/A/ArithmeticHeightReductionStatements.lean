/- Reading edition
States the intermediate propositions of the arithmetic argument, including primitive
elements, derivation bases, local regularity of forms, theta form lifts, truncated
counting bounds, and the discriminant height inequality, with implication chains linking
them.
-/

module
public import P.Vojta.T.ThetaInterleavedArithmeticData

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField Module MvPolynomial SmoothProjModel

def ExistsIntegralPrimitiveElement : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    ∃ θ : 𝓞 k, θ ≠ 0 ∧ IntermediateField.adjoin ℚ {(θ : k)} = ⊤

def ThetaCoordsGenerate : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    IntermediateField.adjoin ℚ (Set.range (V.thetaInterleavedCoords θ)) = ⊤

def DifferentialRankEqDim : Prop :=
  ∀ (k : Type) [Field k] (V : SmoothProjModel k), Module.rank V.K Ω[V.K⁄k] = V.dim

def DerivationBasisExists : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def DetPairingExists : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → ∀ shiftDerivation : Basis (Fin n) K (Derivation ℚ K K),
    ∃ E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K, IsDetPairing shiftDerivation E ∧ Function.Injective E

def ThetaChartAdjoinEq : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → ∀ j : Fin (2 * V.M + 1 + 1),
    ((Algebra.adjoin ℚ (Set.range fun i => V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j) : Subalgebra ℚ V.K) :
        Set V.K) =
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)

def AffineChartLocalRings : Prop :=
  ∀ (k : Type) [Field k] (V : SmoothProjModel k) (b : Fin (V.M + 1))
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b))),
    ∃ x ∈ (V.chart2 b).1, ∀ y : V.K,
      (∃ s : Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b), s ∉ q.asIdeal ∧
        (s : V.K) * y ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) ↔
      IsRegularAt2 x y

def PairChartLocalRings : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData) (d : V.ArithmeticData D) (j : Fin (2 * V.M + 1 + 1))
    (q : PrimeSpectrum (d.toPair2.chart2 j)),
    ∃ x ∈ (V.chart2 ⟨j / 2, by have := j.isLt; omega⟩).1, ∀ y : V.K,
      d.toPair2.RegularAt2 j q y ↔ IsRegularAt2 x y

def PairChartReduction : Prop := ThetaChartAdjoinEq → AffineChartLocalRings → PairChartLocalRings

def ClosedPointSpecialization : Prop :=
  ∀ (k : Type) [Field k] (V : SmoothProjModel k) (x : V.X) (U : V.X.Opens), x ∈ U →
    ∃ x' ∈ U, x ⤳ x' ∧ IsClosed ({x'} : Set V.X)

def StalkDifferentialBasis : Prop :=
  ∀ (k : Type) [Field k] (V : SmoothProjModel k) (x : V.X),
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))

def RegularParamsSpanDifferentials : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    isRegularSystemOfParameters (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ a : V.X.presheaf.stalk x, ∃ e : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (e i) •
          KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i)))

def WedgeSumCollapse : Prop :=
  ∀ (k K O : Type) [Field k] [Field K] [Algebra k K] [CommRing O] [Algebra O K] (n : ℕ)
    (y : Fin n → O), (∀ a : O, ∃ c : Fin n → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (c i) • KaehlerDifferential.D k K (algebraMap O K (y i))) →
    ∀ (T : ℕ) (c : Fin T → O) (a : Fin T → Fin n → O), ∃ s : O,
      ∑ τ, algebraMap O K (c τ) • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
        algebraMap O K s • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (y i)))

def RegularFormLocalGenerator : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    isRegularSystemOfParameters (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ ω, V.IsRegularFormAt2 x ω → ∃ s : V.X.presheaf.stalk x,
      ω = algebraMap _ V.K s • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i))))

def RegularFormReduction : Prop :=
  StalkDifferentialBasis → RegularParamsSpanDifferentials → WedgeSumCollapse → RegularFormLocalGenerator

def LogFormLocalExpansion : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]),
    V.IsSaturatedForm D a ω → ∀ (x : V.X) (b : Fin (V.M + 1)),
    IsClosed ({x} : Set V.X) → x ∈ (V.chart2 b).1 →
    ∃ (T : ℕ) (c : Fin T → V.K) (u : Fin T → Fin V.dim → V.K),
      (∀ τ, IsRegularAt2 x (c τ)) ∧ (∀ τ i, V.IsLocalUnitAlong D x (u τ i)) ∧
      (V.coord 0 / V.coord b) ^ a • ω = ∑ τ, c τ • exteriorPower.ιMulti V.K V.dim
        (fun i => (u τ i)⁻¹ • KaehlerDifferential.D k V.K (u τ i))

def LogFormReduction : Prop := RegularFormLocalGenerator → LogFormLocalExpansion

def TopFormLogEstimate : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (d : V.ArithmeticData D)
    (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), IsDetPairing d.basisOfQDerivations E →
    ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]), V.IsSaturatedForm D a ω →
    d.toPair2.IsLogForm2 1 a (E ω)

def TopFormLogReduction : Prop :=
  PairChartLocalRings → ClosedPointSpecialization → LogFormLocalExpansion → TopFormLogEstimate

def NonvanishingFormOffSupport : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData) (x : V.X), x ∉ D.support →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.HomogeneousLocallyVanishing D G ∧
      ∀ b, x ∈ (V.chart2 b).1 → ∃ c : V.X.presheaf.stalk x, IsUnit c ∧
        algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))

def ThetaFormLift : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k), θ ≠ 0 → IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    ∃ (N L : ℕ), 0 < N ∧ ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      G.IsHomogeneous e → V.HomogeneousLocallyVanishing D G → ∀ b : Fin (V.M + 1),
      ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
        V.VanishesOnSupport θ D g ∧ ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
          aeval (interleaveWithTheta V.M θ y) g = N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

def VanishingIdealFinGen : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k),
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, V.VanishesOnSupport θ D (g j)) ∧
      ∀ G e, G.IsHomogeneous e → V.VanishesOnSupport θ D G → G ∈ Ideal.span (Set.range g)

def ArithmeticDataExists : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → Nonempty (V.ArithmeticData D)

def ArithmeticDataReduction : Prop :=
  ExistsIntegralPrimitiveElement → ThetaCoordsGenerate → DifferentialRankEqDim → DerivationBasisExists →
    NonvanishingFormOffSupport → ThetaFormLift → VanishingIdealFinGen → ArithmeticDataExists

def TruncCountBound2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData) (d : V.ArithmeticData D), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧
        V.HomogeneousLocallyVanishing D G ∧ aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) →
      (finrank ℚ k : ℝ) * d.toPair2.truncCount2 (interleaveWithTheta V.M d.θ y) ≤
        V.truncatedCount2 D y + C

def TruncCountReduction : Prop := ThetaFormLift → TruncCountBound2

def NonvanishingFormAtPoint : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F)
    (y : Fin (V.M + 1) → F), P.pt ∉ D.support → IsProjectiveReduction P V.coord y →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.HomogeneousLocallyVanishing D G ∧
      aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0

def NonvanishingPointReduction : Prop := NonvanishingFormOffSupport → NonvanishingFormAtPoint

def LogFormCurveExample : Prop :=
  ∃ V : SmoothProjModel ℚ, V.dim = 1 ∧ Nonempty (V.RationalPoint2 ℚ) ∧
    ∃ ω, ω ≠ 0 ∧ V.IsSaturatedForm ⊤ 2 ω

def ThetaHeightBound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F), y ≠ 0 →
      Height.logHeight (interleaveWithTheta M θ y) ≤ Height.logHeight y + C * finrank k F

def FGAlgebraRegularOffClosed : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k) (A : Subalgebra ℚ V.K),
    A.FG → ∃ Z : TopologicalSpace.Closeds V.X, Z ≠ ⊤ ∧ ∀ x : V.X, x ∉ Z → ∀ a ∈ A, IsRegularAt2 x a

def SpecializationHomExists : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k) (A : Subalgebra ℚ V.K)
    (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F),
    (∀ a ∈ A, IsRegularAt2 P.pt a) → ∃ φ : A →ₐ[ℚ] F, ∀ (a : A) (c : V.X.presheaf.stalk P.pt),
      algebraMap _ V.K c = (a : V.K) → φ a = P.iso ((V.X.residue P.pt).hom c)

def DiscriminantHeightInequality : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (d : V.ArithmeticData D) (a N : ℕ)
    (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]), (∀ i, V.IsSaturatedForm D a (ω i)) →
    ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
    ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
    ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), IsProjectiveReduction P V.coord y → IsProjectiveReduction P ω z →
      Height.logHeight z / finrank k F ≤
        (finrank ℚ k : ℝ) * d.toPair2.truncCount2 (interleaveWithTheta V.M d.θ y) +
        Real.log |(discr F : ℝ)| / finrank k F +
        (a + ε) * (Height.logHeight (interleaveWithTheta V.M d.θ y) / finrank k F) + C

def DiscriminantHeightReduction : Prop :=
  DifferentialRankEqDim → DetPairingExists → TopFormLogEstimate → FGAlgebraRegularOffClosed →
    SpecializationHomExists → StatementData.SharpDiscriminantPairHeightBound → DiscriminantHeightInequality

end ArithmeticCore.V.SchemeSetting2
