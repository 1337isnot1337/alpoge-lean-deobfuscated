/- Reading edition
Adapts branching data to matrices over a number field ring of integers, reducing entries
modulo selected primes into algebraic closures, and states threshold, averaging and shear
conditions with Galois twists.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.ZeroEstimates.T.ThresholdIterationDefinitions
public import P.AuxiliaryBounds.I.IntegerShearBranchingData
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

open Classical in
def reduceModPrime2 (P : Nat.Primes) : 𝓞 L → algClosureZMod P :=
  if hP : P ∈ w.SubFamily then w.ι P hP else fun _ => 0

end Setup2

structure ModularBranchData {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) (Hn : ℕ)
    (t₀ lam σ : ℝ) where
  k : ℕ
  mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  det_eq : ∀ v, (mappedLift v).det = 1
  pairwise_first_rows_independent : Pairwise fun v v' : Fin k => mappedLift v 0 0 * mappedLift v' 0 1 ≠ mappedLift v 0 1 * mappedLift v' 0 0
  houseBound3 : ∀ v i j, NumberField.house ((mappedLift v i j : 𝓞 L) : L) ≤ Hn
  pathIdentity : (k : ℝ) * t₀ = lam
  scaledPartitionFamily : Fin k → PartitionPath CoordSlot
  secondPath : Fin k → PartitionPath CoordSlot
  plus : ∀ v, (scaledPartitionFamily v).IsFinitelyAdapted ∧ (secondPath v).IsFinitelyAdapted
  norm_le_of_boundedBy : ∀ v, norm2 (w.W.F (scaledPartitionFamily v)) ≤ σ ∧ norm2 (w.W.F (secondPath v)) ≤ σ
  read : ∀ v, mappedLift v 0 1 ≠ 0

namespace ModularBranchData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {Hn : ℕ} {t₀ lam σ : ℝ}
  (D : ModularBranchData w Hn t₀ lam σ)

open Classical in
def branchSpace (P : Nat.Primes) (v : Fin D.k) : OnePoint (algClosureZMod P) :=
  if w.reduceModPrime2 P (D.mappedLift v 0 0) = 0 then OnePoint.infty
  else ((-(w.reduceModPrime2 P (D.mappedLift v 0 1)) / w.reduceModPrime2 P (D.mappedLift v 0 0) : algClosureZMod P) : OnePoint (algClosureZMod P))

def Good (P : Nat.Primes) : Prop :=
  Function.Injective (D.branchSpace P) ∧ ∀ v, D.branchSpace P v ≠ ((0 : algClosureZMod P) : OnePoint (algClosureZMod P))

open Classical in
def branchAverage (P : Nat.Primes) (W : EquivariantModel (algClosureZMod P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • supportFiberLimit (P : ℕ) (Finset.univ.image (D.branchSpace P))
    (fun x => if h : ∃ v, D.branchSpace P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.scaledPartitionFamily h.choose)) ⊞₂ W.F (D.secondPath h.choose)) else 0)
    ((0 : algClosureZMod P) : OnePoint (algClosureZMod P))

end ModularBranchData

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

open Classical in
def HasMeanWeightTransformBound (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (V : Fin 2 → SampleDomain → 𝓞 L) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, IsDecreasingProfile i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → ModularBranchData w Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).Good P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V ∧
        (∑ θ, if (D θ).Good P then
            dist ((D θ).branchAverage P (w.A.res P) (w.toBase5.coneSum2 P n ![om, om] E))
              (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 γ e om, ZeroEstimates.lowerThreshold2 e om] E)
          else 0) / Fintype.card Θ ≤ o

def midpointAveragingStep (ω : PrimeWeights2) (S G : ℝ) (n : ℕ) (V : Fin 2 → SampleDomain → 𝓞 L) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), IsDecreasingProfile n a → IsDecreasingProfile n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.HasWeightedApprox ω S n (fun _ => ![a, c]) V B e →
      w.HasWeightedApprox ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V
        (B + S ^ 30) (e + 2 / S)

def pairToSingleModulus (ω : PrimeWeights2) (S G : ℝ) (n : ℕ) (V : Fin 2 → SampleDomain → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), IsDecreasingProfile n a → IsDecreasingProfile n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.HasWeightedApprox ω S n (fun _ => ![a, c]) V B e →
      w.Has2 ω S n (fun _ _ => a) β (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def shearCompatiblePair (ω : PrimeWeights2) (S : ℝ) (n : ℕ) (V : Fin 2 → SampleDomain → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  (∀ i, Loc (V i)) ∧ (∃ U : SampleDomain → ResidueVector w.D q, Uniform2 U ∧ V 0 = w.galoisIntegerLift β U) ∧
    (∃ g : RenamingGroup, rename2 g (V 0) = (fun o => V 0 o + V 1 o) ∧ rename2 g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V ∧
      Indep (E 1) (pair2 (V 0) (E 0))

end Setup2

end ZeroEstimates.Field.Quantitative2
