/- Reading edition
Packages the hypotheses of the p-adic transfer argument as propositions over prime-level
universes, including universe existence, power-series specializations, étale lifting,
p-adic representations and continuity, and chains them into implications toward the main
statement.
-/

import P.PureShimura.P.PadicPeriodComparisonAxioms
import P.PureShimura.H.HeckeTubeRelationAxioms
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch
open Matrix MvPolynomial
open Transfer4 (RulePiece)

def forAllPrimeUniverses (Q : ∀ {p : ℕ} [Fact p.Prime], Upper p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : Upper p), Q u
def fixesAlgebraics {O : Subring ℂ} (s : O →+* ℂ) : Prop := ∀ a : O, IsAlgebraic ℚ a.1 → s a = a
variable {p : ℕ} [Fact p.Prime]
def ValuationCompatible (u : Upper p) (w : normProduct.Place2 p) : Prop := ∀ x, x ∈ w.V ↔ u.v.ν x ≤ 1
def EquivariantBasisChanges (u u' : Upper p) (τ : IsIntegralAutomorph) : Prop := (∀ a, u'.v.ν (τ a) = u.v.ν a) ∧ ∀ a, τ a ∈ u'.K ↔ a ∈ u.K
def universeConstructionInputs : Prop := (∀ (p : ℕ) [Fact p.Prime] (e : LatticeModel.Loc p), ∃ u : Upper p, u.v = e.v ∧ u.K = e.K) ∧
  (forAllPrimeUniverses fun {p _} u => (∀ τ : IsIntegralAutomorph, ∃ u', EquivariantBasisChanges u' u τ) ∧ ∃ w, ValuationCompatible u w ∧ IsAdicComplete (Ideal.span {(p : w.V)}) w.V) ∧
  (∀ s : ℂ →+* ℂ, ∃ τ : IsIntegralAutomorph, ∀ a, IsAlgebraic ℚ a → τ a = s a) ∧ ∀ V : ValuationSubring ℂ, (∀ q : ℚ, (q : ℂ) ∈ V) →
    ∃ s : V.toSubring →+* ℂ, fixesAlgebraics s ∧ ∀ a, s a = 0 ↔ V.valuation a.1 < 1
def powerSeriesSpecializationExists : Prop := forAllPrimeUniverses fun u => ∃ (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (V : ValuationSubring ℂ) (l : O ≤ V.toSubring)
  (s : V.toSubring →+* ℂ), LocalModelGrowth u e O ∧ fixesAlgebraics s ∧ (∀ f (a : V.toSubring), a.1 = e f → s a = (PowerSeries.constantCoeff f : u.W).1) ∧
    ∀ a, a ∈ V ↔ ∃ b c : O, s (Subring.inclusion l c) ≠ 0 ∧ a * c = b
def specializationLiftsToAutomorphism : Prop := forAllPrimeUniverses fun {p _} u => ∀ e (u' u'' : Upper p) s' s'' (κ : Type) [Fintype κ] (a b : κ → ℂ), ReductionCompatible2 u e u' s' → ReductionCompatible2 u e u'' s'' →
  (∀ i, u'.v.ν (a i) ≤ 1 ∧ u''.v.ν (b i) ≤ 1) → (∀ h : MvPolynomial κ ℤ, u'.v.ν (aeval a h) < 1 ↔ u''.v.ν (aeval b h) < 1) →
  ∃ τ, EquivariantBasisChanges u' u'' τ ∧ ∀ i, u''.v.ν (τ (a i) - b i) < 1
def etaleLiftingProperty : Prop := forAllPrimeUniverses fun {p _} u => ∀ w, ValuationCompatible u w → ∀ m (R : Type) [CommRing R] (t : Fin m → R), LatticeModel.TorsionApproximation p R →
  IsDomain (R ⧸ Ideal.span {(p : R)}) → (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (X i) = Ideal.Quotient.mk _ (t i)) →
  (∀ x : R →+* IsLocalRing.ResidueField w.V, ∃ x' : R →+* w.V, (∀ f, (x' f).1 ∈ u.K) ∧ (IsLocalRing.residue w.V).comp x' = x) ∧
  ∀ x : R →+* u.W, ∃ F : R →+* PowerSeries u.W, PowerSeries.constantCoeff.comp F = x ∧
    ∀ f, (p : PowerSeries u.W) ∣ F f → (p : R) ∣ f

variable {D : Datum2} (C : D.ThetaFamilyData)
def InvarianceCondition (D : Datum2) {F : Type} [Field F] [CharZero F] (g : SquareMatrix D.n F) : Prop := ∀ Q, IsAdmissible14 D Q → ∀ (A : Type) [CommRing A] [Algebra ℚ A]
  (f : F →+* A) (x : Vec2 D.n A), aeval (g.map f *ᵥ x) Q = aeval x Q
def HasRatioCoordsIn (F : Subfield ℂ) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ C.ζ 3 ∈ F ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ F
def ForAllDataPrimes (Q : ∀ {D : Datum2}, D.ThetaFamilyData → ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (p : ℕ) [Fact p.Prime], Q C p
def boundedFrameRescaling : Prop := ForAllDataPrimes fun {D} C p _ => (∀ σ y y' w, C.GaloisCompatibleData σ y y' w → ∃! a : SquareMatrix D.n ℤ_[p], CombinedMaskIndex C σ y y' a) ∧
  (∀ σ y y' (a : SquareMatrix D.n ℤ_[p]), CombinedMaskIndex C σ y y' a → Lie.isAutomorphismMatrix D.L a) ∧ ∀ F y, HasRatioCoordsIn C F y → ∃ ρ : IsIntegralAutomorph → SquareMatrix D.n ℤ_[p],
    (∀ σ, (∀ z ∈ F, σ z = z) → CombinedMaskIndex C σ y y (ρ σ)) ∧ IsCompatibleRepresentation {σ | ∀ z ∈ F, σ z = z} (fun b => ∀ a ∈ b, IsAlgebraic F a) ρ
def invariantPreservationInputs : Prop := ForAllDataPrimes fun {D} C p _ => (∀ γ ∈ D.level2 3, InvarianceCondition D (normProduct.queryKey γ.1)) ∧ ∀ 𝔱 c, D.IsAdmissibleExtension 𝔱 c →
  (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) → (∀ δ, D.EquivariantBasisChanges D δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → InvarianceCondition D δ) ∧
    ∀ σ w y y' (a : SquareMatrix D.n ℤ_[p]), C.GaloisCompatibleData σ c c w → CombinedMaskIndex C σ y y' a → InvarianceCondition D (cartan_form_lie_y a)
def SpecializationCompatibility : Prop := ForAllDataPrimes fun {D} C p _ => ∀ (V : ValuationSubring ℂ) (s : V.toSubring →+* ℂ) y y' i (r : Fin (C.r 3) → V.toSubring),
  fixesAlgebraics s → (∀ q : ℚ, (q : ℂ) ∈ V) → y ∈ D.X → y' ∈ D.X → (∀ j, C.θ 3 y j = r j * C.θ 3 y i ∧ C.θ 3 y' j = s (r j) * C.θ 3 y' i) →
  ∃ g : SquareMatrix D.n ℤ_[p], (∀ j, ∃ γ ∈ D.level2 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])) ∧ ∀ (σ σ' : IsIntegralAutomorph) a a',
    (∀ z, σ z ∈ V ↔ z ∈ V) → (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → CombinedMaskIndex C σ y y a → CombinedMaskIndex C σ' y' y' a' → a' * g = g * a
def padicContinuityOfAction : Prop := ForAllDataPrimes fun {D} C p _ => ∀ (v : RulePiece p) y i (η : ℝ), y ∈ D.X → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' ∈ D.X,
  (∀ j, v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → ∃ γ ∈ D.level2 3, ∀ (σ : IsIntegralAutomorph) (a a' : SquareMatrix D.n ℤ_[p]),
    (∀ z, v.ν (σ z) = v.ν z) → CombinedMaskIndex C σ y y a → CombinedMaskIndex C σ (act2 γ y') (act2 γ y') a' → ∀ k k', ‖(a' - a) k k'‖ < η
variable (S : Upper p → (IsIntegralAutomorph → SquareMatrix D.n ℤ_[p]) → SquareMatrix D.n ℂ)
def Val (u : Upper p) (y : Vec2 D.n ℝ) (θ : Vec2 D.n ℂ) : Prop := HasRatioCoordsIn C u.K y ∧ ∃ ρ, (∀ σ ∈ u.G ∅, CombinedMaskIndex C σ y y (ρ σ)) ∧ u.DegreeCompatible ∅ ρ ∧
  S u ρ = ad D.L ℂ θ
def transferAcrossDomain : Prop := ForAllDataPrimes fun {D} C p _ => ∀ S, MainAssembly2 S → (∀ (u : Upper p) y, HasRatioCoordsIn C u.K y → ∃! θ, Val C S u y θ) ∧ ∀ Q, IsAdmissible14 D Q →
  (∀ (u u' : Upper p) τ y y' θ θ' (a : SquareMatrix D.n ℤ_[p]), EquivariantBasisChanges u u' τ → CombinedMaskIndex C τ y y' a → InvarianceCondition D (cartan_form_lie_y a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)) ∧
  (∀ (u : Upper p) j α y θ θ', normProduct.IsBoundedIsogeny D D (p ^ j) α → InvarianceCondition D α → Val C S u y θ → Val C S u (normProduct.translateWitt α y) θ' → aeval θ' Q = aeval θ Q) ∧
  ∀ (u : Upper p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
def transferFromInputs : Prop := GaloisTransportOfHomomorphisms → LinearGroup.FrobeniusNorm → boundedFrameRescaling → invariantPreservationInputs → padicContinuityOfAction → transferAcrossDomain

variable {C} in
def Sub (u : Upper p) (g : LatticeModel.DominatesLogIterates D C) : Prop := (∀ a ∈ g.K₁, a ∈ u.j.range) ∧ ∀ i j, g.P₀ i j ∈ u.j.range
def forLargePrimeFrames (Q : ∀ {D : Datum2} (C : D.ThetaFamilyData) {p : ℕ} [Fact p.Prime] (_ : Upper p) (w : normProduct.Place2 p) {s : normProduct.GradedPairingData}
    (_ : ∀ M, Set (normProduct.GaussianRayAgreement w C s M)) (_ : ∀ {M} (a : normProduct.GaussianRayAgreement w C s M), (a.R →+* a.R) → SquareMatrix s.N a.R), Prop) : Prop :=
  ∀ (D : Datum2) (C : D.ThetaFamilyData) (g : LatticeModel.DominatesLogIterates D C), ∃ c, ∀ (p : ℕ) [Fact p.Prime] (u : Upper p) w δ 𝒜 Φ, c < p → ValuationCompatible u w → Sub u g →
    normProduct.ReductionSplitData w C g.r 3 D.y₀ g.𝔱 δ → normProduct.FrobeniusLiftData w C g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ → Q C u w 𝒜 Φ
def residueUnitAt (w : normProduct.Place2 p) (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : Vec2 D.n ℝ) : Prop := normProduct.UniformResiduesBelowDepth w C (h.map (Int.castRingHom _)) y
def LatticeIndexBound : Prop := forLargePrimeFrames fun C p _ _ w _ 𝒜 _ => ∀ a ∈ 𝒜 3, ∀ i f, normProduct.ThetaRatioCoordinates a i f → ∀ k h, h.IsHomogeneous k →
  ((p : a.R) ∣ aeval f h ↔ ¬ ∃ y, residueUnitAt C w h y)
def triangularLiftedChartExists : Prop := forLargePrimeFrames fun {D} _ _ _ _ _ _ 𝒜 Φ => ∃ a ∈ 𝒜 3, ∃ φ x E, normProduct.Lift a φ ∧ normProduct.isWeightTriangular (Φ a φ) ∧ a.On2 x D.y₀ E
def BoundedRepresentation (w : normProduct.Place2 p) (y : Vec2 D.n ℝ) : Prop := normProduct.inSomeLocalChart w C y ∧ ∀ k h, h.IsHomogeneous k → (∃ y', residueUnitAt C w h y') → residueUnitAt C w h y
def InvariantValueRationality : Prop := forLargePrimeFrames fun {D} C _ _ u w _ _ _ => ∀ S, MainAssembly2 S → ∀ Q y y' θ θ', IsAdmissible14 D Q → BoundedRepresentation C w y → normProduct.SubFamily w C 3 0 y y' →
  Val C S u y θ → Val C S u y' θ' → aeval θ' Q = aeval θ Q ∧ aeval θ Q ∈ u.j.range
def localConstancyFromInputs : Prop := LinearGroup.FrobeniusNorm → GaloisFixedFieldDescent → etaleLiftingProperty → boundedFrameRescaling → invariantPreservationInputs → transferAcrossDomain → LatticeIndexBound → triangularLiftedChartExists → InvariantValueRationality
def cyclotomicActionAtBasepoint : Prop := LatticeModel.forAllLargePrimeData fun {D C p _} e _ => ∃ ε : ℤˣ, ∀ (u : Upper p), u.v = e.v → u.K = e.K → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : SquareMatrix D.n ℤ_[p]),
  IsCyclotomicCharacter2 σ z → CombinedMaskIndex C σ D.y₀ D.y₀ a → (cartan_form_lie_y a).map u.j =
    1 + (u.j z.1.1 ^ ε.1 - 1) • D.bracket2 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀
def goodReductionDataExists (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∃ (g : LatticeModel.DominatesLogIterates D (S.C D)) (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime], c < p →
  (∀ v : RulePiece p, PadicFrobeniusLift.tailComplementSum v → v.σ ζ = ζ → ∃ e : LatticeModel.Environment D (S.C D) p, e.v = v ∧ e.toDominatesLogIterates = g) ∧ ∀ (u : Upper p) w, ValuationCompatible u w → ζ ∈ u.j.range →
    Sub u g ∧ ∃ δ 𝒜 Φ, normProduct.ReductionSplitData w (S.C D) g.r 3 D.y₀ g.𝔱 δ ∧ normProduct.FrobeniusLiftData w (S.C D) g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ
def boundedRepresentatives (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (u : Upper p) w bound25 Q y y' θ θ',
  c < p → PadicFrobeniusLift.tailComplementSum u.v → ζ ∈ u.j.range → ValuationCompatible u w → MainAssembly2 bound25 → IsAdmissible14 D Q → normProduct.inSomeLocalChart w (S.C D) y → normProduct.inSomeLocalChart w (S.C D) y' →
    Val (S.C D) bound25 u y θ → Val (S.C D) bound25 u y' θ' → aeval θ' Q = aeval θ Q
def BoundedRepresentativesImplication : Prop := LinearGroup.FrobeniusNorm → GaloisFixedFieldDescent → universeConstructionInputs → powerSeriesSpecializationExists → specializationLiftsToAutomorphism → etaleLiftingProperty → boundedFrameRescaling → invariantPreservationInputs → SpecializationCompatibility → transferAcrossDomain → LatticeIndexBound → InvariantValueRationality → ∀ S, goodReductionDataExists S → boundedRepresentatives S
def mainTheoremFromInputs : Prop := hasTranslationInvariantSize.PlaceExistenceHypothesis → hasTranslationInvariantSize.unipotentGrowth → PadicComparisonExists → universeConstructionInputs → boundedFrameRescaling → transferAcrossDomain → cyclotomicActionAtBasepoint → ∀ S, goodReductionDataExists S → boundedRepresentatives S → TangentFrameCondition S

end PureShimura2.AdicBranch
