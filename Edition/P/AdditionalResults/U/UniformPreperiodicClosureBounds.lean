/- Reading edition
States the ingredients and assembly showing that, for bounded polynomial self-maps and
bounded subvarieties, computable bounds describe a Zariski closure of preperiodic points
containing every point of small canonical height.
-/

import P.AdditionalResults.P.PreperiodicDensityReductionSteps
import P.AdditionalResults.B.BoundedComplexityPreperiodicStatements
import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
import P.AdditionalResults.A.ArithmeticHeightRelationsForGaloisStableData
set_option autoImplicit false
noncomputable section
namespace Complexes
open MvPolynomial Filter Coordinates4 Bound2.A PairingMatrix
abbrev CoordinateFamily (N : ℕ) := Fin (N + 1) → ℂ
abbrev PairedData (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
section cmFieldPropertiesProof
variable {ι : Type} (b : ℕ)
def IsBoundedZeroLocus (U Z : Set (ι → ℂ)) : Prop := ∃ A : Fin b → Place2 ι, (∀ i, (A i).totalDegree ≤ b) ∧ Z = {x ∈ U | ∀ i, eval x (A i) = 0}
def dimLtWithDegree (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∀ π : Fin r → Place2 ι, (∀ i, (π i).totalDegree ≤ 1) →
  ∃ A : Place2 (Fin r), A ≠ 0 ∧ A.totalDegree ≤ b ∧ ∀ x ∈ S, eval (ev π x) A = 0
def dimGeWithDegree (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∃ (π : Fin r → Place2 ι) (B : Place2 (Fin r)), (∀ i, (π i).totalDegree ≤ 1) ∧ B ≠ 0 ∧ B.totalDegree ≤ b ∧
  ∀ t, eval t B ≠ 0 → ∃ x ∈ S, ev π x = t
def IsBoundedIrreducible (Z : Set (ι → ℂ)) : Prop := ∃ r ≤ b, ∃ a ≤ b, dimGeWithDegree b r Z ∧ dimLtWithDegree a (r + 1) Z ∧
  ∀ A : Place2 ι, A.totalDegree ≤ a → (∀ x ∈ Z, eval x A = 0) ∨ dimLtWithDegree b r {x ∈ Z | eval x A = 0}
variable {N M d : ℕ}
def JetCoordIdx (Y : Set (CoordinateFamily N)) : Prop := IsBoundedZeroLocus b {x | x ≠ 0} Y ∧ IsBoundedIrreducible b Y ∧ ∀ x ∈ Y, ∀ c : ℂ, c ≠ 0 → c • x ∈ Y
def IsBoundedBiconeVariety (Γ : Set (PairedData N M)) : Prop := IsBoundedZeroLocus b (input_bound_double_exp ℂ N M) Γ ∧ IsBoundedIrreducible b Γ ∧
  ∀ p ∈ Γ, ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (p ∘ .inl)) (t • (p ∘ .inr)) ∈ Γ
def IsTwistedInvariantGraph (θ : ProjectiveEndomorphism ℂ M d) (q : ℕ) (κ : ℂ) (R : Set (PairedData M M)) : Prop := κ ≠ 0 ∧ (∀ x : CoordinateFamily M, Sum.elim x (0 : CoordinateFamily M) ∈ R → x = 0) ∧
  ∀ x y, Sum.elim x y ∈ R → (∀ c : ℂ, Sum.elim (c • x) (c ^ q • y) ∈ R) ∧ Sum.elim (θ.map_mem2 x) (κ • θ.map_mem2 y) ∈ R
def hasScalingCorrespondence (θ : ProjectiveEndomorphism ℂ M d) (S : Set (CoordinateFamily M)) : Prop := ∃ q ≤ b, ∃ κ R, ∃ g : Place2 (Fin (M + 1)), 2 ≤ q ∧ IsBoundedZeroLocus b Set.univ R ∧ IsTwistedInvariantGraph θ q κ R ∧ g.totalDegree ≤ b ∧
  (∃ x ∈ S, eval x g ≠ 0) ∧ ∀ x ∈ S, eval x g ≠ 0 → ∃ y ∈ S, Sum.elim x y ∈ R
def IsBoundedPreperiodicPiece (f : ProjectiveEndomorphism ℂ N d) (Y : Set (CoordinateFamily N)) : Prop := JetCoordIdx b Y ∧ ∃ n ≤ b, ∃ j ≤ b, ∃ M ≤ b, ∃ (θ : ProjectiveEndomorphism ℂ M (d ^ j)) (S : Set (CoordinateFamily M)) (Γ Z : Set (PairedData N M)) (g : Place2 _),
  1 ≤ j ∧ JetCoordIdx b S ∧ hasScalingCorrespondence b θ S ∧ IsBoundedBiconeVariety b Γ ∧ IsBoundedBiconeVariety b Z ∧ Z ⊆ Γ ∧ (∀ p ∈ Γ, Sum.elim (f.map_mem2^[j] (p ∘ .inl)) (θ.map_mem2 (p ∘ .inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.map_mem2^[n] '' Y ∧ g.totalDegree ≤ b ∧ (∃ p ∈ Z, eval p g ≠ 0) ∧
      ∀ p ∈ Γ, p ∘ .inr ∈ S → eval p g ≠ 0 → p ∈ Z
def IsLocallyBoundedCovered (f : ProjectiveEndomorphism ℂ N d) (Z : Set (CoordinateFamily N)) : Prop := ∀ x ∈ Z, ∃ V, x ∈ V ∧ V ⊆ Z ∧ IsBoundedPreperiodicPiece b f V
def HasSmallMonomialRelation [Fintype ι] (Λ : ℕ) (y : ι → ℂ) : Prop := ∃ e ≤ b, ∃ q ≤ b, ∃ a a' : (Fin e → ι) → ℤ, 0 < e ∧ intNormSum a ≤ b ∧ 0 < q ∧ 3 ^ (Λ * e) * intNormSum a' ≤ q ∧
  q * intLinearCombination a (fun u => ∏ i, y (u i)) = intLinearCombination a' (fun u => ∏ i, y (u i)) ∧ intLinearCombination a (fun u => ∏ i, y (u i)) ≠ 0
def HasNullstellensatzCertificate (f : ProjectiveEndomorphism ℂ N d) : Prop := N ≤ b ∧ ∃ m ≤ b, ∃ G : Fin (N + 1) → Fin (N + 1) → Place2 (Fin (N + 1)),
  (∀ i j, isBoundedPoly b (G i j) ∧ (G i j).IsHomogeneous m) ∧ ∀ x i, x i ^ (m + d) = ∑ j, eval x (G i j) * f.map_mem2 x j
def isGoodExceptionalSubvariety (f : ProjectiveEndomorphism ℂ N d) (Y Z : Set (CoordinateFamily N)) : Prop := IsBoundedProjectiveVariety b Z ∧ Z ⊆ Y ∧ IsLocallyBoundedCovered b f Z ∧
  ∃ v ≤ b, HasNullstellensatzCertificate v f ∧ ∀ x ∈ Y, x ∈ Z ∨ ∃ l ≤ b, HasSmallMonomialRelation b ((v + 2) ^ (v + 5) + 1) (f.map_mem2^[l] x)
def IsAlgebraicHomogeneous (g : Place2 ι) : Prop := (∀ m, IsAlgebraic ℚ (g.coeff m)) ∧ ∃ e, g.IsHomogeneous e
def compare_of_coordinate_dependence (x : ι → ℂ) : Set (ι → ℂ) := {y | y ≠ 0 ∧ ∀ g, IsAlgebraicHomogeneous g → eval x g = 0 → eval y g = 0}
def isAlgebraicPoint (y : ι → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (y i)
end cmFieldPropertiesProof
def ForAllAdmissibleSystems (k : ℕ) (P : ∀ {N d : ℕ}, ProjectiveEndomorphism ℂ N d → Set (CoordinateFamily N) → Prop) : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) Y, isBoundedMap k f → IsBoundedProjectiveVariety k Y → P f Y
def EquationHeightBound : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (Place2 ι)) r, CoordIndex p r → ∀ x ∉ zeroLocus6 p, ∃ (π : Fin (r + 1) → Place2 ι) (A₀ : Place2 (Fin (r + 1))), (∀ i, (π i).totalDegree ≤ 1) ∧
  eval (ev π x) A₀ ≠ 0 ∧ ∀ A, bind₁ π A ∈ p ↔ A₀ ∣ A
def BoundedPresentationIrreducible : Prop := ∀ (ι : Type) [Fintype ι] b (Z : Set (ι → ℂ)), IsBoundedIrreducible b Z → Z.Nonempty ∧ ∀ A B : Place2 ι, (∀ x ∈ Z, eval x (A * B) = 0) →
  (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def GenericSetEventuallyBounded : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (Place2 ι)) (Z : Set (ι → ℂ)), p.IsPrime → Z ⊆ zeroLocus6 p → Z ∈ gen p → ∀ᶠ b in atTop, IsBoundedIrreducible b Z
def BoundedPresentationEquivalence : Prop := ∀ N M, (∀ Y : Set (CoordinateFamily N), (∀ b, JetCoordIdx b Y → IsConeVariety Y) ∧ (IsConeVariety Y → ∀ᶠ b in atTop, JetCoordIdx b Y)) ∧
  (∀ Γ : Set (PairedData N M), (∀ b, IsBoundedBiconeVariety b Γ → BiProjectiveVariety Γ) ∧ (BiProjectiveVariety Γ → ∀ᶠ b in atTop, IsBoundedBiconeVariety b Γ)) ∧ ∀ R : Set (PairedData N M), Closed2 Set.univ R → ∀ᶠ b in atTop, IsBoundedZeroLocus b Set.univ R
def CorrespondenceHeightIntegrality : Prop := ∀ M d (θ : ProjectiveEndomorphism ℂ M d) q κ R, 2 ≤ d → 0 < q → Closed2 Set.univ R → IsTwistedInvariantGraph θ q κ R →
  (∀ A x y, x ≠ 0 → Sum.elim x y ∈ R → q * logHeight2 A (toConeEndomorphism θ) x ≤ logHeight2 A (toConeEndomorphism θ) y) ∧
    ∀ i, ∃ P : Polynomial (Place2 (Fin (M + 1))), P.Monic ∧ ∀ x y, Sum.elim x y ∈ R → P.eval₂ (eval y) (x i) = 0
def CorrespondenceGivesDenseSmallPoints : Prop := ∀ A M d (θ : ProjectiveEndomorphism ℂ M d) S b, 2 ≤ d → IsConeVariety S → hasScalingCorrespondence b θ S → hasDenseSmallPoints A θ S
def BlockImpliesPreperiodicDense : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) Y b, 2 ≤ d → IsBoundedPreperiodicPiece b f Y → IsDenseIn f.preperiodicPoints Y
section hom
variable {M D : ℕ} {θ : ProjectiveEndomorphism ℂ M D} {B : Set (CoordinateFamily M)} (H : AbelianUniformization θ B) (l : ℕ) (c : Bound2.V.V H →ₗ[ℂ] ℂ)
def segmentProfile (p : Bound2.V.V H × Bound2.V.U H) : CoordinateFamily M := Complex.exp (c p.1) • H.Φ ((l : ℂ) • p.1, (l : ℂ) ^ 2 • p.2)
def IsQuasiPeriodic : Prop := ∀ z₀ ∈ periodLattice5 H, ∀ (a : Bound2.V.V H →ᵃ[ℂ] Bound2.V.U H) (b : Bound2.V.V H →ᵃ[ℂ] ℂ), Bound2.V.HasExponentialMultiplier H z₀ a b → ∃ χ : ℂ, ∀ z u,
  segmentProfile H l c (z + z₀, u + a z) = (χ * Complex.exp (l ^ 2 * b z)) • segmentProfile H l c (z, u)
def IsTwistedEquivariant (κ : ℂ) : Prop := κ ≠ 0 ∧ ∀ p (t : ℂ), θ.map_mem2 (H.Φ p) = t • H.Φ (Bound2.V.analyticDynamics H p) → κ • θ.map_mem2 (segmentProfile H l c p) = t ^ l ^ 2 • segmentProfile H l c (Bound2.V.analyticDynamics H p)
def IsMultiplePeriodic : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z₀ ∈ periodLattice5 H, ∀ (a : Bound2.V.V H →ᵃ[ℂ] Bound2.V.U H) (b : Bound2.V.V H →ᵃ[ℂ] ℂ), Bound2.V.HasExponentialMultiplier H (m • z₀) a b → ∀ z u,
  segmentProfile H l c (z + m • z₀, u + a z) = Complex.exp (l ^ 2 * b z) • segmentProfile H l c (z, u)
def profileGraph : Set (PairedData M M) := {w | ∃ p, ∃ t : ℂ, w = Sum.elim (t • H.Φ p) (t ^ l ^ 2 • segmentProfile H l c p)}
end hom
def ExistsQuasiPeriodicLevel : Prop := ForAllHomogeneousData fun H => ∃ n > 0, ∀ k c, IsQuasiPeriodic H (1 + n * k) c
def ExistsTwistedEquivariance : Prop := ForAllHomogeneousData fun H => ∀ l, ∃ c κ, IsTwistedEquivariant H l c κ
def PeriodicOfQuasiPeriodic : Prop := ForAllHomogeneousData fun H => ∀ l c κ, IsQuasiPeriodic H l c → IsTwistedEquivariant H l c κ → IsMultiplePeriodic H l c
def TorsionCosetProfileMembership : Prop := ForAllHomogeneousData fun H => ∀ S p₀ L, Bound2.V.IsDensePreperiodicTranslate H S p₀ L → ∃ n > 0, ∀ k c, ∀ v ∈ L, segmentProfile H (1 + n * k) c (p₀ + v) ∈ S
def GraphFiberTrivial : Prop := ForAllHomogeneousData fun {M _ _ _} H => Std H → ∀ l c, 0 < l → IsMultiplePeriodic H l c → ∀ x : CoordinateFamily M, Sum.elim x (0 : CoordinateFamily M) ∈ Bound2.V.polynomialZeroLocus (profileGraph H l c) → x = 0
def TorsionEventuallyBounded : Prop := ForAllHomogeneousData fun {_ _ θ _} H => Std H → ∀ S, H.Torsion2 S → ∀ᶠ b in atTop, hasScalingCorrespondence b θ S
def EventualHeightComparison : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) Y, 2 ≤ d → IsConeVariety Y → IsDenseIn f.preperiodicPoints Y → ∀ᶠ b in atTop, IsBoundedPreperiodicPiece b f Y
def SupportPointHeightLowerBound : Prop := ∀ (A : HeightStructure) (ι : Type) [Fintype ι] b Λ (y : ι → ℂ), HasSmallMonomialRelation b Λ y → Λ ≤ A.h y
def CanonicalHeightComparison2 : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d), 2 ≤ d → (∀ A b x, HasNullstellensatzCertificate b f → x ≠ 0 → A.h x ≤ logHeight2 A (toConeEndomorphism f) x + ((b + 2) ^ (b + 5) : ℕ)) ∧ ((∀ i, IsAlgebraicHomogeneous (f.F i)) → ∃ b, HasNullstellensatzCertificate b f)
def EffectiveSmallHeightDichotomy : Prop := ∀ n, ∃ c : ℝ, ∀ A, PairingMatrix.IsGaloisInvariantHeight A → ∀ (x : Fin n → ℂ) (Λ : ℕ), x ≠ 0 → (∃ b, HasSmallMonomialRelation b Λ x) ∨
  ∀ g, IsAlgebraicHomogeneous g → eval x g ≠ 0 → ∃ y ∈ compare_of_coordinate_dependence x, isAlgebraicPoint y ∧ eval y g ≠ 0 ∧ A.h y ≤ c * (Λ + 1)
def PointClosureVarietyAndDensity : Prop := ∀ N (x : CoordinateFamily N), x ≠ 0 → IsConeVariety (compare_of_coordinate_dependence x) ∧ ∀ P : Set (CoordinateFamily N), (∀ y ∈ P, ∀ c : ℂ, c ≠ 0 → c • y ∈ P) →
  (∀ g, IsAlgebraicHomogeneous g → eval x g ≠ 0 → ∃ y ∈ P ∩ compare_of_coordinate_dependence x, isAlgebraicPoint y ∧ eval y g ≠ 0) → IsDenseIn P (compare_of_coordinate_dependence x)
def IterateSupportOrSmallPointsDense : Prop := ∀ A N d (f : ProjectiveEndomorphism ℂ N d) (x : CoordinateFamily N) Λ, PairingMatrix.IsGaloisInvariantHeight A → 2 ≤ d → (∀ i, IsAlgebraicHomogeneous (f.F i)) → x ≠ 0 → (∃ l b, HasSmallMonomialRelation b Λ (f.map_mem2^[l] x)) ∨ hasDenseSmallPoints A f (compare_of_coordinate_dependence x)
def EventuallyUniformOfLocal : Prop := ∀ n (P : ℕ → (Fin n → ℂ) → Prop), (∀ x ≠ 0, ∃ g, IsAlgebraicHomogeneous g ∧ eval x g ≠ 0 ∧ ∀ᶠ b in atTop, ∀ y ∈ compare_of_coordinate_dependence x, eval y g ≠ 0 → P b y) →
  ∀ᶠ b in atTop, ∀ x ≠ 0, P b x
def PreperiodicPointsAlgebraicBounded : Prop := (∀ N d (f : ProjectiveEndomorphism ℂ N d), 2 ≤ d → (∀ i, IsAlgebraicHomogeneous (f.F i)) → ∀ x ∈ f.preperiodicPoints, ∃ y, ∃ c : ℂ, isAlgebraicPoint y ∧ x = c • y) ∧
  ∀ N (T : Set (CoordinateFamily N)), (∀ x ∈ T, (∀ c : ℂ, c ≠ 0 → c • x ∈ T) ∧ ∃ y, ∃ c : ℂ, isAlgebraicPoint y ∧ x = c • y) → ∀ᶠ b in atTop, IsBoundedProjectiveVariety b (Bound2.V.polynomialZeroLocus T \ {0})
def UniformDecompositionExists : Prop := ∀ k, ForAllAdmissibleSystems k fun f Y => ∀ᶠ b in atTop, ∃ Z, isGoodExceptionalSubvariety b f Y Z
def PreperiodicCoverProperties : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) (Y Z : Set (CoordinateFamily N)) b, 2 ≤ d → (IsLocallyBoundedCovered b f Z → IsDenseIn f.preperiodicPoints Z) ∧ (0 ∉ Y → isGoodExceptionalSubvariety b f Y Z → ∀ A, ∀ x ∈ Y, d ^ b * logHeight2 A (toConeEndomorphism f) x < 1 → x ∈ Z)
def EventualHullInclusion : Prop := (∀ k (P : ℕ → ∀ {N d : ℕ}, ProjectiveEndomorphism ℂ N d → Set (CoordinateFamily N) → Prop), (ForAllAdmissibleSystems k fun f Y => ∀ᶠ b in atTop, P b f Y) → ∀ᶠ b in atTop, ForAllAdmissibleSystems k (P b)) ∧
  ∀ N d (f : ProjectiveEndomorphism ℂ N d) (Z : Set (CoordinateFamily N)) k, 0 ∉ Z → IsDenseIn f.preperiodicPoints Z → ∀ᶠ b in atTop, Z ⊆ degreeClosure3 k (Z ∩ preperiodicUpTo f b)
def PairRelationDefinable : Prop := ∀ L : FirstOrder3.DefinabilityLogic, L.G fun a _ => ForAllAdmissibleSystems a.unpair.1 fun f Y => ∃ Z, isGoodExceptionalSubvariety a.unpair.2 f Y Z
def HullContainmentDefinable : Prop := ∀ L : FirstOrder3.DefinabilityLogic, L.G fun a _ => ForAllAdmissibleSystems a.unpair.1 fun f Z => (∃ b ≤ a.unpair.1, IsLocallyBoundedCovered b f Z) → Z ⊆ degreeClosure3 a.unpair.1 (Z ∩ preperiodicUpTo f a.unpair.2)
def ComputableBoundsOverComplex : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ ∀ σ, σ ≤ G σ ∧ ForAllAdmissibleSystems σ fun f Y => let Z := degreeClosure3 (G σ) (Y ∩ preperiodicUpTo f (T σ))
  IsBoundedProjectiveVariety (G σ) Z ∧ Z ⊆ Y ∧ IsDenseIn f.preperiodicPoints Z ∧ ∀ A, ∀ x ∈ Y, logHeight2 A (toConeEndomorphism f) x < 1 / (G σ + 1) → x ∈ Z
def ComplexBoundsFromIngredients : Prop := CanonicalHeightAndIterateProperties → ExistsNormalizedNumberFieldHeight → FirstOrder3.JacobianOrPowerRatioBasis → PairRelationDefinable → HullContainmentDefinable → UniformDecompositionExists → PreperiodicCoverProperties → EventualHullInclusion → ComputableBoundsOverComplex
def ComputableBoundsOverQbar : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ (∀ σ, σ ≤ G σ) ∧
  ∀ (σ N d : ℕ) (f : ProjectiveEndomorphism Qbar N d) (Y : Set (Fin (N + 1) → Qbar)), isBoundedMap σ f → IsBoundedProjectiveVariety σ Y →
    let Z := degreeClosure3 (G σ) (Y ∩ preperiodicUpTo f (T σ))
    IsBoundedProjectiveVariety (G σ) Z ∧ Z ⊆ Y ∧ IsDenseIn f.preperiodicPoints Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def QbarBoundsFromIngredients : Prop := CanonicalHeightAndIterateProperties → ExistsNormalizedNumberFieldHeight → PreperiodicPointsAlgebraicBounded → ComputableBoundsOverComplex → ComputableBoundsOverQbar
def SingleMapBoundsImplyPairBounds : Prop := ComputableBoundsOverQbar → EffectiveCommonSmallHull
theorem reduction_main (h : ComputableBoundsOverQbar) : Quantitative2 := by
  obtain ⟨G, T, a, b, -, c⟩ := h
  exact ⟨G, T, a, b, c⟩
end Complexes
