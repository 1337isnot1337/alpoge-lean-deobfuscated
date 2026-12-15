/- Reading edition
States the propositions used in the extension reduction, covering étale derivation
lifting, prime divisors of homogeneous polynomials, integrality of lifted values and
weighted homogeneous numerator representations.
-/

module
public import P.AbelianHeights.P.ProjectionLiftInterfaces
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.extensionImpliesReduction
open MvPolynomial ArithmeticCore.V.Vojta Fintype

def EtaleDerivationExtends : Prop := ∀ (p : ℕ) [Fact p.Prime] (σ S : Type) [CommRing S] [CharP S p]
  (P : StandardEtalePair (MvPolynomial σ ℤ)) (x : P.Ring →+* S) (ξ : σ → S),
    ∃ δ, SlotRelation.IsPDerivation p x 1 δ ∧ ∀ j, δ (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)) = ξ j

def HomogeneousDivisorAvoidsTail : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Δ f : MvPolynomial (Fin (n + 1)) k)
  (g : MvPolynomial (Fin n) k), Δ.IsHomogeneous Δ.totalDegree → Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    g ≠ 0 → Prime f → f ∣ Δ → ¬ f ∣ rename Fin.succ g

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Field K] [CharZero K]

def presentationCoordinate {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : WeightedAlgebraicPresentation s ρ w θ u v n)
    {S : Type} [Field S] (t : Fin (n + 2) → S) (y : S) (o : Option ι) : S :=
  (aeval t π.Δ)⁻¹ * (π.num o).eval₂ (aeval t).toRingHom y

def IsValuationAtDenominatorPrime {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : WeightedAlgebraicPresentation s ρ w θ u v n)
    {k S : Type} [Field k] [Field S] [Algebra k S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) k) : Prop :=
  Function.Injective (aeval (R := k) t) ∧ Prime f ∧ f ∣ map (Int.castRingHom k) π.Δ ∧
    (∀ a, aeval t a ∈ O ∧ (O.valuation (aeval t a) < 1 ↔ f ∣ a)) ∧ π.F.eval₂ (aeval t).toRingHom y = 0

def LiftedValuesIntegral : Prop := integralDerivationExtends → EtaleDerivationExtends → HomogeneousDivisorAvoidsTail →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ b n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : WeightedAlgebraicPresentation s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  (∃ a, w (θ a) = 1) → ∀ c : MvPolynomial ι (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
  (∀ (S : Type) [Field S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S] (O : ValuationSubring S) (x : ι → S) δ a,
    Specialises2 w x → IsConeDerivation p (Specialization12.differenceChartEquations w) x δ → isIntegralWittPoint p O (x ∘ θ) (fun b => δ (X (θ b))) a →
      ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))) →
  ∀ (S : Type) [Field S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)), IsValuationAtDenominatorPrime π O t y f → ∀ i j a,
    aeval (presentationCoordinate π t y ∘ some) c * (presentationCoordinate π t y (some (v j)) * presentationCoordinate π t y (some (θ a))) ^ p *
      presentationCoordinate π t y (some (u i)) ^ b * presentationCoordinate π t y none ^ (p + b) ∈ O

def IsDerivativeWeightedPullback {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : WeightedAlgebraicPresentation s ρ w θ u v n)
    {k : Type} [Field k] (G : MvPolynomial (Option ι) k) (P : MvPolynomial (Option (Fin (n + 2))) k) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra k S] (t : Fin (n + 2) → S) (y : S) (D : Sˣ), aeval t π.Δ = D →
    π.F.eval₂ (aeval t).toRingHom y = 0 →
    aeval (fun o : Option _ => o.elim y t) P = π.F.derivative.eval₂ (aeval t).toRingHom y *
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G

def IntegralLiftHasNumerator : Prop := discriminantDividesNumerator →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : WeightedAlgebraicPresentation s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ G : MvPolynomial (Option ι) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
  (∀ (S : Type) [Field S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)), IsValuationAtDenominatorPrime π O t y f → aeval (presentationCoordinate π t y) G ∈ O) →
    ∃ P, IsDerivativeWeightedPullback π G P

def WeightedNumeratorExists : Prop :=
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : WeightedAlgebraicPresentation s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ (G : MvPolynomial (Option ι) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (e : ℕ) P,
    G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) e → IsDerivativeWeightedPullback π G P →
    ∃ P', P'.IsWeightedHomogeneous (fun o => o.elim π.wt fun _ => 1) (e + (π.F.natDegree - 1) * π.wt) ∧
      IsDerivativeWeightedPullback π G P'

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.extensionImpliesReduction
