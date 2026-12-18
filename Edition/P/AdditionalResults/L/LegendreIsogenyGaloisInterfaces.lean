/- Reading edition
Defines Galois conjugation of Legendre curve points, cyclic lattice extensions and
statements on isogeny coefficients, CM discriminants and stable cyclic subgroups that
assemble a uniform modular level bound.
-/

import Mathlib
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.J.JFunctionModularRelationSpecs
import P.AdditionalResults.B.BivariateDescentToAlgebraicNumbers
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.E.ExplicitIsogenyOrderConstants
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework
import P.AdditionalResults.W.WeierstrassUniformizationAndIsogenies
import P.AdditionalResults.P.PeriodIndexBoundsFromVanishing
import P.AdditionalResults.C.CyclicTorsionOverlattice
import P.AdditionalResults.I.IsogenyHeightBoundAssembly
import P.AdditionalResults.S.StableSubgroupCubicFieldDescent
import P.AdditionalResults.E.ExplicitIsogenyHeightReduction
import P.AdditionalResults.L.LatticeQuotientIsogenyFormulas
import P.AdditionalResults.L.LegendreTorsionCoordinateAlgebraicity
import P.AdditionalResults.M.ModularConstructionOfLegendrePeriods
import P.AdditionalResults.W.WeierstrassUniformizationGroupLaw
import P.AdditionalResults.L.LegendrePointFieldEmbedding
import P.AdditionalResults.S.SubgroupBaseChangeAndSplittingDegree
import P.AdditionalResults.E.EliminatingTheIsogenyHeightTerm
import P.AdditionalResults.E.ExplicitCyclicIsogenyOrderBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G

open WeierstrassCurve.Affine

noncomputable section

def mapAffinePoints (σ : ℂ →+* ℂ) (l : ℂ) :
    (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point →+ (CyclicIsogenyBounds.legendreCurveAt (σ l)).toAffine.Point :=
  Classical.choose (CyclicIsogenyBounds.C.exists_injective_legendre_point_map ℂ ℂ σ l)

theorem pointConj_injective (σ : ℂ →+* ℂ) (l : ℂ) : Function.Injective (mapAffinePoints σ l) :=
  (Classical.choose_spec (CyclicIsogenyBounds.C.exists_injective_legendre_point_map ℂ ℂ σ l)).1

theorem pointConj_some (σ : ℂ →+* ℂ) (l x y : ℂ) (h : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Nonsingular x y) :
    ∃ h' : (CyclicIsogenyBounds.legendreCurveAt (σ l)).toAffine.Nonsingular (σ x) (σ y),
      mapAffinePoints σ l (.some x y h) = .some (σ x) (σ y) h' :=
  (Classical.choose_spec (CyclicIsogenyBounds.C.exists_injective_legendre_point_map ℂ ℂ σ l)).2 x y h

def pointConjFixed (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point) :
    (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point :=
  cast (congrArg (fun m : ℂ => (CyclicIsogenyBounds.legendreCurveAt m).toAffine.Point) h) (mapAffinePoints σ l P)

def uniformizedPoint (L : PeriodPair) (l z : ℂ) : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point :=
  CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L (CyclicIsogenyBounds.legendreA2Coeff l) (CyclicIsogenyBounds.legendreCurveAt l) z

def IsCyclicExtension (L L' : PeriodPair) (w : ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def HasNoExtraEndomorphisms {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) : Prop :=
  ∀ l' : AlgebraicClosure K, CyclicIsogenyBounds.PeriodMethod.HasLegendreParameter W l' →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair),
      CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff (ι l')) = CyclicIsogenyBounds.f (ι l') →
        ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n

def boundConstant (A : ℝ) (B d : ℕ) : ℝ :=
  6 * CyclicIsogenyBounds.isogenyHeightConstant ^ 2 * (2 * CyclicIsogenyBounds.isogenyHeightExponent * (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * d) : ℝ) ^ (CyclicIsogenyBounds.k1_2 + 2)) ^ (2 * CyclicIsogenyBounds.isogenyHeightExponent)

def hTwoLeX2 (A : ℝ) (B d : ℕ) (C : ℝ) : ℝ :=
  (8 * (72 * (d : ℝ)) * (CyclicIsogenyBounds.isogenyBoundFactor A B (72 * d) : ℝ) ^ CyclicIsogenyBounds.k1_2 + C) ^ 4

def IsogenyCoefficientsConjugate : Prop :=
  ∀ (σ : ℂ →+* ℂ) (l : ℂ) (L BoxOutputIndex : PeriodPair),
    CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l → CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast BoxOutputIndex (CyclicIsogenyBounds.legendreA2Coeff (σ l)) = CyclicIsogenyBounds.f (σ l) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice →
    ∀ L' : PeriodPair, IsCyclicExtension L L' w →
    ∀ w'' : ℂ, uniformizedPoint BoxOutputIndex (σ l) w'' = mapAffinePoints σ l (uniformizedPoint L l w) →
    ∀ L'' : PeriodPair, IsCyclicExtension BoxOutputIndex L'' w'' →
      L''.g₂ = σ L'.g₂ ∧ L''.g₃ = σ L'.g₃

def HeckeRelationGaloisEquivariant : Prop :=
  ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), IsModularRelated N x y → IsModularRelated N (σ x) (σ y)

def IsogenousCoefficientsAlgebraic : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), IsAlgebraic ℚ l → CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, IsCyclicExtension L L' w →
      IsAlgebraic ℚ L'.g₂ ∧ IsAlgebraic ℚ L'.g₃

def hOneLe11 : Prop := IsogenyCoefficientsConjugate ∧ HeckeRelationGaloisEquivariant ∧ IsogenousCoefficientsAlgebraic

def HodgeDecomposition : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F, (l : ℂ) ≠ 0 → (l : ℂ) ≠ 1 →
    ∀ (T : (CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).toAffine.Point) (N : ℕ), 1 ≤ N → addOrderOf T = N →
      (∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          pointConjFixed σ (l : ℂ) (hF (l : ℂ) l.2) T ∈ AddSubgroup.zmultiples T) →
        CyclicIsogenyBounds.HasStableCyclicSubgroup (CyclicIsogenyBounds.legendreCurveAt l) N

def LegendreParameterDegreeBound : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x ∈ F,
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ = x ∧
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ l ∈ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 6 * Module.finrank ℚ F

def CyclicSubgroupGaloisStable : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l : ℂ) (hl : l ∈ F) (L : PeriodPair),
    CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l →
    (∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, IsCyclicExtension L L' w →
      ModularUnlikelyIntersections.P.periodJInvariant L' ∈ F →
        ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          pointConjFixed σ l (hF l hl) (uniformizedPoint L l w) ∈ AddSubgroup.zmultiples (uniformizedPoint L l w)

def LegendreJInvariantMatches : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l' : AlgebraicClosure K), CyclicIsogenyBounds.PeriodMethod.HasLegendreParameter W l' →
      (CyclicIsogenyBounds.legendreCurveAt l').c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l').Δ = algebraMap K (AlgebraicClosure K) W.j

def NonCMHasNoExtraEndomorphisms : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F,
    ¬ IsCM2 ((CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).Δ) → HasNoExtraEndomorphisms (CyclicIsogenyBounds.legendreCurveAt l)

def StableSubgroupOrderBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), CyclicIsogenyBounds.PeriodMethod.HasLegendreParameter W l → HasNoExtraEndomorphisms W → CyclicIsogenyBounds.HasStableCyclicSubgroup W N →
      N ≤ CyclicIsogenyBounds.PeriodMethod.isogenyHeightScale (Module.finrank ℚ K) (CyclicIsogenyBounds.affineHeight2 l) N ^ 90

def UniformStableSubgroupBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      HasNoExtraEndomorphisms W → CyclicIsogenyBounds.HasStableCyclicSubgroup W N →
        (N : ℝ) ≤ 6 * CyclicIsogenyBounds.isogenyHeightConstant ^ 2 *
          (2 * CyclicIsogenyBounds.isogenyHeightExponent * (CyclicIsogenyBounds.isogenyBoundFactor A B (Module.finrank ℚ K) : ℝ) ^ (CyclicIsogenyBounds.k1_2 + 2)) ^ (2 * CyclicIsogenyBounds.isogenyHeightExponent)

def NumberFieldIsogenyDegreeBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      ∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCM2 x → IsModularRelated N x y →
        (N : ℝ) ≤ boundConstant A B (Module.finrank ℚ F)

def CMDiscriminantFieldBound : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ (τ : ℂ) (a b c : ℤ), τ ∈ upperHalf → 0 < a →
    (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 → jComplex τ ∈ F →
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 12 * Module.finrank ℚ F ∧ jComplex ((a : ℂ) * τ) ∈ F' ∧
          ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ)

def EndomorphismKernelStable : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l β : ℂ) (hl : l ∈ F), β ∈ F → β ≠ 0 →
    ∀ L : PeriodPair, CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∀ w : ℂ, (∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice) →
      ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
        pointConjFixed σ l (hF l hl) (uniformizedPoint L l w) ∈ AddSubgroup.zmultiples (uniformizedPoint L l w)

def CMDiscriminantBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ hFirstFamily : IntermediateField ℚ ℂ, FiniteDimensional ℚ hFirstFamily → ∀ (tauPoint : ℂ) (b c : ℤ), tauPoint ∈ upperHalf →
      tauPoint ^ 2 + (b : ℂ) * tauPoint + (c : ℂ) = 0 → jComplex tauPoint ∈ hFirstFamily →
      (∃ r ∈ hFirstFamily, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) →
        ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
          (8 * (6 * (Module.finrank ℚ hFirstFamily : ℝ)) *
            (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ hFirstFamily) : ℝ) ^ CyclicIsogenyBounds.k1_2 + C) ^ 4

def hTwoLeShift : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : ℂ, x ∈ F → IsCM2 x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ hTwoLeX2 A B (Module.finrank ℚ F) C ∧ IsModularRelated N x x

def UniformBoundAssembly2 : Prop := NumberFieldIsogenyDegreeBound → hTwoLeShift → ModularUnlikelyIntersections.unitCombination

def IsogenyInputs : Prop :=
  hOneLe11 ∧ HodgeDecomposition ∧ LegendreParameterDegreeBound ∧ CyclicSubgroupGaloisStable ∧ LegendreJInvariantMatches ∧ NonCMHasNoExtraEndomorphisms ∧ StableSubgroupOrderBound ∧ UniformStableSubgroupBound ∧ NumberFieldIsogenyDegreeBound ∧
    CMDiscriminantFieldBound ∧ EndomorphismKernelStable ∧ CMDiscriminantBound ∧ hTwoLeShift ∧ UniformBoundAssembly2

def IsogenyInputStep : Prop := ModularUnlikelyIntersections.C.hG7 → ModularUnlikelyIntersections.P.JInvariantProperties → ModularUnlikelyIntersections.P.LatticeAndJFiberProperties → ModularUnlikelyIntersections.J.hProj4 → IsogenyInputs

theorem isCyclicExtension_self_zero (L : PeriodPair) : IsCyclicExtension L L 0 := fun z =>
  ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨k, hk⟩ => by simpa using hk⟩

theorem modular_related_id (N : ℕ) (x y : ℂ) (h : IsModularRelated N x y) :
    IsModularRelated N ((RingHom.id ℂ) x) ((RingHom.id ℂ) y) := h

theorem pointConj_zero (σ : ℂ →+* ℂ) (l : ℂ) : mapAffinePoints σ l 0 = 0 := map_zero _

theorem cmLevelBound_nonneg (A : ℝ) (B d : ℕ) (C : ℝ) : 0 ≤ hTwoLeX2 A B d C := by
  unfold hTwoLeX2
  positivity

end

end ModularUnlikelyIntersections.G
