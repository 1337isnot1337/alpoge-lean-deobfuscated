/- Reading edition
Formulates local degree sums, coprime divisor selection, evaluation defect bounds, and
fiber reduction estimates, then combines existence and reduction hypotheses to obtain jet
extension.
-/

import P.NumberFields.A.ArithmeticModelExistenceInterfaces
import P.NumberFields.J.JetExtensionProperties

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination

def PrescribedPairingFiltration (A : LocalExpansionData) : Prop := ModelOperatorLaws A.B ∧ satisfiesDegreeBound A.dg

def degreeWithLocalHeight (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.localHeight q S n

def degreeMapError (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * degreeErrorConstant2 F + 2 * (sizeLogCost m + m * (1 + Real.log (Module.finrank ℚ F)))

def IsCoprimeAt {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop :=
  ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m

def DividesAt {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u

def EvalShiftChangeOfBasis : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ LocalModels.evalRow (s, Q) e =
      LocalModels.evalRow ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * LocalModels.shiftMatrix Q (-s) e = LocalModels.shiftMatrix (1 : R) 0 e * t e

def ScaledShiftLeftInverse : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r :
    Matrix (Fin e) (Fin (e + 1)) R,
  r * LocalModels.shiftMatrix Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e,
      r i j = s ^ a * Q ^ (e - 1 - a)

def LocalValueDegreeSum : Prop := ∀ (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ),
    (A.bracket2 q).relativeVolume n = 0 → A.isFiniteBasic y →
  LocalModels.IsIntegerStep y R → A.localFiltrationValue q n y = -∑ j ∈ Finset.range (2 * R),
      degreeWithLocalHeight A q n (y.step ((R : ℝ) - j))

def SectionAdjustedDegreeLowerBound : Prop := ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k)
    (q : Nat.Primes) (n : A.X q),
    (A.bracket2 q).relativeVolume n = 0 →
  ∑ v, -A.localFiltrationValue q n (E.z v) - 720 * (E.totalRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalRadius) ≤
      degreeWithLocalHeight A q n (E.sectionSpace (2 * E.totalRadius))

def ShiftAdjustedDegreeBound : Prop := ∀ (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) (s : A.CoordPolynomial) (Q e : ℕ)
    (S : A.M.Sub (Fin e)), PrescribedPairingFiltration A →
  A.B.IsStableUnderIntegers q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toEquivariantModel.Generated S →
  degreeWithLocalHeight A q n (S.map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    degreeWithLocalHeight A q n S - FiniteRankModel.relativeDimension S * Real.log Q + degreeMapError A.F (2 * e + 1) e

def EvalAdjustedDegreeBound : Prop := ∀ (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) (s : A.CoordPolynomial) (Q j : ℕ)
    (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), PrescribedPairingFiltration A → A.B.IsStableUnderIntegers q n → 0 < Q → IsCoprime s Q →
      house (s : A.F) ≤ Q →
  A.B.toEquivariantModel.Generated S → q ∉ 𝔓 → let t := LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)
  degreeWithLocalHeight A q n S - degreeWithLocalHeight A q n (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) (⊥ : A.M.Sub Unit)) -
      degreeWithLocalHeight A q n (S.map (toFieldMatrix t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓,
          Real.log ℓ * (A.B.opDefect ℓ t S).toReal ≤
    j * Real.log Q * FiniteRankModel.relativeDimension (S.map (toFieldMatrix t) : A.M.Sub Unit) + degreeMapError A.F (j + 2) 1

def weightedLiftSup (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.placeImage ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.bracket2 ℓ).T.o

def WeightedLiftRelLowerBound : Prop := ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (Z : ℕ → A.M.Sub Unit) (r : ℕ)
    (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (FiniteRankModel.relativeDimension U - FiniteRankModel.relativeDimension (Z i)) 0) ≤
        (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (weightedLiftSup A ℓ a Z r)

def CoprimeRelSumBound : Prop := ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.CoordPolynomial)
    (Y : Fin k → (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit)
  (X : (A.bracket2 ℓ).T.toSubmoduleModel.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => IsCoprimeAt ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.bracket2 ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (Y v) ≤ (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) X

def EvalLiftLeWeightedSup : Prop := ∀ (A : LocalExpansionData) {k R H N z} (C : A.SaturatedFiltration k R H N z) (ℓ : Nat.Primes)
    (s a : A.CoordPolynomial) (Q e : ℕ) (v : Fin k),
  DividesAt ℓ a (s - N v * Q) → A.B.op ℓ (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e) (A.B.placeImage ℓ
      (C.E.sectionSpace e)) ≤
    weightedLiftSup A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)

def LocalCoprimeDivisorSelection : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ),
    (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F),
      (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ DividesAt ℓ (a ℓ v) (u v)) ∧
        (∀ ℓ : Nat.Primes, Pairwise fun v w => IsCoprimeAt ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ
               (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      logNorm2 (u v) - k * X ≤ x ∧ x ≤ logNorm2 (u v)

def StepDimDifferenceLowerBound : Prop := ∀ (A : LocalExpansionData) (y z : A.M.F) (R' R : ℕ), LocalModels.IsIntegerStep y R' →
    LocalModels.IsIntegerStep z R →
  (R' + y.firstMoment) * (R - z.firstMoment) - norm2 y.centerByFirstMoment * norm2 z.centerByFirstMoment ≤ ∑ j ∈ Finset.range (2 * R'),
      ∑ i ∈ Finset.range (2 * R),
    max (FiniteRankModel.relativeDimension (y.step ((R' : ℝ) - j)) - FiniteRankModel.relativeDimension (z.step ((R : ℝ) - i))) 0

def AdaptedFiberIdentities : Prop := ∀ (A : LocalExpansionData) {k R H N z} (C : A.SaturatedFiltration k R H N z)
    (s : A.CoordPolynomial) (Q : ℕ),
    (∀ v, s ≠ N v * Q) → 0 < Q →
  A.isFiniteBasic (vectorJet C s Q) ∧ LocalModels.IsIntegerStep (vectorJet C s Q) (k * R) ∧ (vectorJet C s Q).firstMoment = ∑ v, (z v).firstMoment ∧
  (∀ j : ℕ, C.E.sectionSpace (j + 1) ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix (LocalModels.evalRow (s,
      (Q : A.CoordPolynomial)) (j + 1)))
      (⊥ : A.M.Sub Unit) =
      (C.E.sectionSpace j).map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) j)) ∧
    (C.E.sectionSpace (j + 1)).map (toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1))) =
        (vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (FiniteRankModel.relativeDimension (C.E.sectionSpace j) - j * FiniteRankModel.relativeDimension
      ((vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    norm2 (vectorJet C s Q) ^ 2 - (k * R : ℝ) ^ 2

def WeightedEvalDefectLowerBound : Prop := ∀ (A : LocalExpansionData) {k R H N z} (C : A.SaturatedFiltration k R H N z)
    (s : A.CoordPolynomial) (Q : ℕ),
    PrescribedPairingFiltration A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, logNorm2 (s - (N v : A.CoordPolynomial) * (Q : A.CoordPolynomial)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤
        logNorm2 (s - (N v : A.CoordPolynomial) * (Q : A.CoordPolynomial))) ∧
    ∑ v, x v * ((k * R + (vectorJet C s Q).firstMoment) * (R - (z v).firstMoment) - norm2 (vectorJet C s Q).centerByFirstMoment * norm2
        (z v).centerByFirstMoment) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.opDefect ℓ (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) (C.E.sectionSpace (j + 1))).toReal

def FiberReductionEstimates : Prop := ∀ (A : LocalExpansionData) {k R H N z} (C : A.SaturatedFiltration k R H N z),
    ∃ (f : A.pairConsistencyIndicator → ℝ) (g : Nat.Primes → ℝ),
  A.ImportedBelow f g ∧ logWeightedSumBound g (2 * (k * R) * (∑ v, A.D (z v) + boxErrorTerm 2000 k R H)) ∧
  ∀ (P : A.pairConsistencyIndicator) (s : A.CoordPolynomial) (Q : ℕ) (σ : ResidueClosureWittVectors P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : ResidueClosureWittVectors P.1) →
      Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : ResidueClosureWittVectors P.1))) → dist (A.reduceFiltration P (vectorJet C s Q))
      (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v =>
          A.reduceFiltration P (z v)) (wittResiduePoint σ)) ^ 2 ≤
               4 * (k * R) * f P

def ShiftDegreeReduction : Prop := EvalShiftChangeOfBasis → ScaledShiftLeftInverse → ShiftAdjustedDegreeBound
def LocalHeightBound2 : Prop := EvalShiftChangeOfBasis → EvalAdjustedDegreeBound
def CoprimeCongruenceBound : Prop := WeightedLiftRelLowerBound → CoprimeRelSumBound → EvalLiftLeWeightedSup →
    LocalCoprimeDivisorSelection →
    StepDimDifferenceLowerBound → AdaptedFiberIdentities →
  WeightedEvalDefectLowerBound
def ArithmeticReductionEstimates : Prop := LocalValueDegreeSum → SectionAdjustedDegreeLowerBound →
    ShiftAdjustedDegreeBound → EvalAdjustedDegreeBound →
    AdaptedFiberIdentities →
  WeightedEvalDefectLowerBound → FiberReductionEstimates → ∀ A : LocalExpansionData, PrescribedPairingFiltration A →
      JetReductionProperties A 2000

theorem jet_extension_of_jet_reduction (h : ArithmeticModelExistence) (additionLawsExistIff : ∀ A : LocalExpansionData,
    PrescribedPairingFiltration A → JetReductionProperties A 2000) :
    jetExtensionStatement :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, additionLawsExistIff _ ⟨h₁, h₂⟩⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
