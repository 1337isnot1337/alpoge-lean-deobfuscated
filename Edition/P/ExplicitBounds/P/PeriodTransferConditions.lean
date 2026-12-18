/- Reading edition
Defines weighted polynomial transfer conditions on Witt graphs, integral presentation
bounds, homogeneous relations of bounded height, auxiliary graph and presentation
definitions, and arithmetic approximation and denominator clearing statements. The
namespace name `QuotientAndDeterminantSizeBounds` overclaims: no quotient or determinant
object is defined in this file.
-/

import P.ExplicitBounds.T.TruncatedWittPolynomialRelationToolkit
import P.ExplicitBounds.W.WittRelationsAndHeightCriteria

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module _root_.StatementData
open ArithBounds.Construction6 (TruncWittPoly vanishesOnGraph renameWittVariables denominatorPower coordinatePower
    clearedFractionVector)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def BoundedFrobeniusLiftReduction (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (TruncWittPoly K n (α ⊕ β)), 𝒳 ≤ weightAtMost p _ K 1 k ∧ 𝒳 ≤ weightAtMost p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 k,
      denominatorPower p K n den ^ E * (Q - coordinatePower p K n u ^ a * B) ∈
        ArithmeticCore.relationSpace p K n k (clearedFractionVector p K n den num) * weightAtMost p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      denominatorPower p K n den ^ E * wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ ArithmeticCore.relationSpace p K n k (clearedFractionVector p K n den num)) * weightAtMost p _ K 1 k

def CoordinateDualityTransfer (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → TruncWittPoly K n (α ⊕ β)) (A : Fin m → TruncWittPoly K n α)
      (h : MvPolynomial σ K),
    (∀ i, P i ∈ weightAtMost p _ K τ γ ∧ P i ∈ weightAtMost p _ K 1 k ∧ R i ∈ weightAtMost p _ K 1 k ∧ A i ∈ weightAtMost p _ K 1 k ∧
      vanishesOnGraph p K n den num (P i - coordinatePower p K n u * R i)) ∧
    h ≠ 0 ∧ h.IsHomogeneous κ ∧
    vanishesOnGraph p K n den num
      (denominatorPower p K n den * wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) -
        ∑ i, renameWittVariables p K n .inl (A i) * P i)

structure IntegralPresentationBounds {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) : Prop where
  discr : ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ ρ * J
  small : ∀ g, ArithmeticCore.HeightElimination.logHouse (c g) ≤ ρ * J
  size : ∀ l, ArithmeticCore.HeightElimination.logHouse (z l) ≤ τ l * J ∧ τ l ≤ k
  den_ne_zero6 : evalParamsAndVars c (z ∘ .inl) den ≠ 0
  rel : ∀ l, evalParamsAndVars c (z ∘ .inl) den * z (.inr l) = evalParamsAndVars c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ ArithmeticCore.integerLogHeight M ≤ k * J

def HasSmallHomogeneousRelation {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧
    (∀ a, ArithmeticCore.HeightElimination.logHouse (H.coeff a) ≤ r) ∧ eval y H = 0

abbrev AuxiliaryGraphVariable (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def auxiliaryRelations2 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    β ⊕ Bool ⊕ μ × μ → MvPolynomial (AuxiliaryGraphVariable α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev AuxiliaryVariable (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2

abbrev ChartOutputIndex (ζ φ : Type) : Type := Option (φ × Bool × ζ)

def AuxiliaryVariable.sideVariable {ι φ : Type} (f : φ) (s : Bool) : AuxiliaryVariable ι φ :=
  .inr (.inl (f, if s then 1 else 0))

def AuxiliaryVariable.baseVariable2 {σ ν φ : Type} (o : Option σ) : AuxiliaryVariable (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def clearedWeightedSum {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : AuxiliaryVariable ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4) (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (AuxiliaryVariable.sideVariable f s) ^ A * D *
    ∏ f' ∈ Finset.univ.erase f, β f'

def AuxiliaryPresentationCondition {γ ι ζ φ : Type} [Fintype φ] (𝒜 : MonicEquationData γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ AuxiliaryVariable ι φ) ℤ)
    (num : ChartOutputIndex ζ φ → MvPolynomial (Option γ ⊕ AuxiliaryVariable ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : AuxiliaryVariable ι φ → R),
    (IsUnit (evalParamsAndVars c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalAtRoot c t Θ 𝒜.W = 0 →
      let D := evalParamsAndVars c t 𝒜.D
      let β := fun f => evalAtRoot c t Θ (𝒜.β f)
      (IsUnit (evalParamsAndVars c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
        (∀ f, IsUnit (β f)) ∧ (∀ f s, IsUnit (x (AuxiliaryVariable.sideVariable f s))) ∧
        (∀ j, IsUnit (x (.inr (.inr j)))) ∧ IsUnit (clearedWeightedSum A x D β 2 true)) ∧
      evalParamsAndVars c' x den * x (.inl none) ^ e * ∏ f, β f =
        evalParamsAndVars c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) *
          clearedWeightedSum A x D β 2 true ∧
      (IsUnit (evalParamsAndVars c' x den) → ∀ w : ChartOutputIndex ζ φ → R,
        (∀ l, evalParamsAndVars c' x den * w l = evalParamsAndVars c' x (num l)) ↔
          (∀ f s i, D * w (some (f, s, i)) =
              x (AuxiliaryVariable.sideVariable f s) * evalAtRoot c t Θ (𝒜.z f i)) ∧
          x (.inr (.inr 1)) * clearedWeightedSum A x D β 2 true =
            x (.inr (.inr 0)) *
              (clearedWeightedSum A x D β 3 false + w none * clearedWeightedSum A x D β 2 true))

def IdealLogApproximationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F

def BoundedDenominatorClearingStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ ArithmeticCore.HeightElimination.logHouse (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
