/- Reading edition
Introduces weighted ℓ¹ norms on complex multivariate power series, convergent series,
evaluation, slicing and renaming, and states the analytic and algebraic facts later
assembled into analytic finiteness consequences.
-/

import Mathlib
import P.AdditionalResults.T.TowerArgumentStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.B

open scoped NNReal ENNReal Topology
open Filter

noncomputable section

def monomialValue5 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (α : σ →₀ ℕ) : A :=
  ∏ i, x i ^ α i

def wt {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : ℝ≥0∞ :=
  ∏ i, (ρ i : ℝ≥0∞) ^ α i

def weightedNorm2 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' α : σ →₀ ℕ, (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α

def boundedSeries {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : Set (MvPowerSeries σ ℂ) :=
  {f | weightedNorm2 ρ f < ⊤}

def radiiPos {σ : Type} (ρ : σ → ℝ≥0) : Prop := ∀ i, 0 < ρ i

def convergentSeries (σ : Type) [Fintype σ] : Set (MvPowerSeries σ ℂ) :=
  {f | ∃ ρ : σ → ℝ≥0, radiiPos ρ ∧ weightedNorm2 ρ f < ⊤}

def evalPowerSeries {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] (y : σ → A)
    (f : MvPowerSeries σ ℂ) : A :=
  ∑' α : σ →₀ ℕ, MvPowerSeries.coeff α f • monomialValue5 y α

def ev {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) (x : σ → ℂ) : ℂ := evalPowerSeries x f

def sumMultiIndex {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : Λ ⊕ X →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, β)

def slice {Λ X : Type} (f : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) : MvPowerSeries Λ ℂ :=
  fun γ => MvPowerSeries.coeff (sumMultiIndex γ β) f

open Classical in
def embedLeft {Λ X : Type} (a : MvPowerSeries Λ ℂ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  fun γ => if (Finsupp.sumFinsuppEquivProdFinsupp γ).2 = 0 then
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp γ).1 a else 0

def monomialSeries {Λ X : Type} (β : X →₀ ℕ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  MvPowerSeries.monomial (sumMultiIndex 0 β) 1

open Classical in
def truncateOn {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  fun α => if (∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0 then MvPowerSeries.coeff α f else 0

def optionPoint {Y : Type} (s : ℂ) (y : Y → ℂ) : Option Y → ℂ := fun o => Option.elim o s y

def lastExponent {Y R Index12 : Type} (γ : Y ⊕ (R ⊕ Index12) →₀ ℕ) : Index12 →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp γ).2).2

def inConvergentIdeal {σ : Type} [Fintype σ] {J : Type} [Fintype J] (a : J → MvPowerSeries σ ℂ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ h : J → MvPowerSeries σ ℂ, (∀ j, h j ∈ convergentSeries σ) ∧ f = ∑ j, h j * a j

def base_scale_input {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ))
    (x : D → ℂ) : Matrix R D ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))

def transversePrimes {V : Type} (hJ8 : Finset V) (G : V → MvPolynomial V ℂ) :
    Set (Ideal (MvPolynomial V ℂ)) :=
  {𝔭 | 𝔭.IsPrime ∧ (∀ j, j ∉ hJ8 → G j ∈ 𝔭) ∧
    ∀ f ∈ MvPolynomial.supported ℂ (hJ8 : Set V), f ∈ 𝔭 → f = 0}

def normSeminormProps : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) (c : ℂ),
    weightedNorm2 ρ (f + g) ≤ weightedNorm2 ρ f + weightedNorm2 ρ g ∧
      weightedNorm2 ρ (c • f) = (‖c‖₊ : ℝ≥0∞) * weightedNorm2 ρ f ∧ weightedNorm2 ρ 1 = 1

def normSubmultiplicative : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ),
    weightedNorm2 ρ (f * g) ≤ weightedNorm2 ρ f * weightedNorm2 ρ g

def normMonotone : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ ρ' : σ → ℝ≥0), (∀ i, ρ i ≤ ρ' i) →
    ∀ f : MvPowerSeries σ ℂ, weightedNorm2 ρ f ≤ weightedNorm2 ρ' f

def WeightedSeriesSummation : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0), radiiPos ρ → ∀ F : ℕ → MvPowerSeries σ ℂ,
    ∑' k, weightedNorm2 ρ (F k) < ⊤ → ∃ f : MvPowerSeries σ ℂ,
      (∀ α, HasSum (fun k => MvPowerSeries.coeff α (F k)) (MvPowerSeries.coeff α f)) ∧
        weightedNorm2 ρ f ≤ ∑' k, weightedNorm2 ρ (F k)

def evalHomomorphismProps : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ‖(1 : A)‖ ≤ 1 → ∀ (ρ : σ → ℝ≥0) (y : σ → A), (∀ i, ‖y i‖ ≤ (ρ i : ℝ)) →
      ∀ f ∈ boundedSeries ρ, ∀ g ∈ boundedSeries ρ,
        HasSum (fun α => MvPowerSeries.coeff α f • monomialValue5 y α) (evalPowerSeries y f) ∧
          ‖evalPowerSeries y f‖ ≤ (weightedNorm2 ρ f).toReal ∧ evalPowerSeries y (f + g) = evalPowerSeries y f + evalPowerSeries y g ∧
          evalPowerSeries y (f * g) = evalPowerSeries y f * evalPowerSeries y g ∧ evalPowerSeries y (1 : MvPowerSeries σ ℂ) = 1 ∧
          ∀ c : ℂ, evalPowerSeries y (c • f) = c • evalPowerSeries y f

def analyticIffConvergent : Prop :=
  ∀ (σ : Type) [Fintype σ] (Φ : (σ → ℂ) → ℂ),
    AnalyticAt ℂ Φ 0 ↔ ∃ f ∈ convergentSeries σ, Φ =ᶠ[𝓝 0] ev f

def seriesUniqueOneVar : Prop :=
  ∀ f ∈ convergentSeries Unit, ∀ g ∈ convergentSeries Unit, ev f =ᶠ[𝓝 0] ev g → f = g

def truncationTailBound : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Finset σ) (ρ r₁ r₂ : ℝ≥0) (n : ℕ) (f : MvPowerSeries σ ℂ)
    (x : σ → ℂ), 0 < ρ → r₁ ≤ ρ → r₂ ≤ ρ → weightedNorm2 (fun _ => ρ) f < ⊤ →
    (∀ i ∈ S, ‖x i‖ ≤ (r₁ : ℝ)) → (∀ i, i ∉ S → ‖x i‖ ≤ (r₂ : ℝ)) →
    ‖ev (f - truncateOn S n f) x‖ ≤
      (weightedNorm2 (fun _ => ρ) f).toReal * (((r₁ : ℝ) / ρ) ^ n + (r₂ : ℝ) / ρ)

def normSliceDecomposition : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (rho7 : Λ → ℝ≥0) (rhoRight : X → ℝ≥0)
    (f : MvPowerSeries (Λ ⊕ X) ℂ),
    weightedNorm2 (Sum.elim rho7 rhoRight) f = ∑' β : X →₀ ℕ, weightedNorm2 rho7 (slice f β) * wt rhoRight β

def normReindexLe : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (ρ : σ → ℝ≥0) (ρ' : τ → ℝ≥0)
    (e : (σ →₀ ℕ) → (τ →₀ ℕ)), Function.Injective e → (∀ α, wt ρ' (e α) ≤ wt ρ α) →
    ∀ (f : MvPowerSeries σ ℂ) (g : MvPowerSeries τ ℂ),
      (∀ α, MvPowerSeries.coeff (e α) g = MvPowerSeries.coeff α f) →
      (∀ β, β ∉ Set.range e → MvPowerSeries.coeff β g = 0) → weightedNorm2 ρ' g ≤ weightedNorm2 ρ f

def renameSeries {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  fun β => MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm β) f

def evalSliceCompat : Prop :=
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (rho7 : Λ → ℝ≥0) (rhoRight : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), weightedNorm2 (Sum.elim rho7 rhoRight) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (rho7 i : ℝ)) → (∀ i, ‖x i‖ ≤ (rhoRight i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * monomialValue5 x β) (ev f (Sum.elim lam x))) ∧
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ) (lam : Λ → ℂ) (x : X → ℂ),
      ev (embedLeft (X := X) a) (Sum.elim lam x) = ev a lam) ∧
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (renameSeries e f) y = ev f (fun i => y (e i)))

def SubstitutionDerivativeSystem : Prop :=
  ∀ (σ J : Type) [Fintype σ] [Fintype J] (ρ : σ → ℝ≥0), radiiPos ρ →
    ∀ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ), (∀ j, weightedNorm2 ρ (u j) ≤ wt ρ (α j) / 2) →
    ∀ f ∈ boundedSeries ρ, ∃ (h : J → MvPowerSeries σ ℂ) (r : MvPowerSeries σ ℂ),
      f = ∑ j, h j * (MvPowerSeries.monomial (α j) 1 + u j) + r ∧
        ∑ j, weightedNorm2 ρ (h j) * wt ρ (α j) ≤ 2 * weightedNorm2 ρ f ∧
        ∀ β, MvPowerSeries.coeff β r ≠ 0 → ∀ j, ¬ α j ≤ β

def leadingMonomialDominates : Prop :=
  ∀ (σ : Type) [Fintype σ] (ω : σ → ℕ), (∀ i, 0 < ω i) →
    ∀ (g : MvPowerSeries σ ℂ) (α₀ : σ →₀ ℕ), g ∈ convergentSeries σ → MvPowerSeries.coeff α₀ g = 1 →
    (∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 → ∑ i, ω i * α₀ i < ∑ i, ω i * α i) →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0),
      weightedNorm2 (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1) ≤ wt (fun i => θ ^ ω i) α₀ / 2

def weierstrassDivision : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (μ : ℕ), P ∈ convergentSeries (Option Y) →
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) P = 0) →
    MvPowerSeries.coeff (Finsupp.single none μ) P ≠ 0 →
    ∀ f ∈ convergentSeries (Option Y), ∃ h ∈ convergentSeries (Option Y),
      ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α (f - h * P) = 0

def genericLineNonvanishing : Prop :=
  ∀ (Y : Type) [Fintype Y] (f : (Option Y → ℂ) → ℂ), AnalyticAt ℂ f 0 → ¬ (f =ᶠ[𝓝 0] 0) →
    ∃ c : Y → ℤ, ¬ ((fun s : ℂ => f (optionPoint s (fun i => s * (c i : ℂ)))) =ᶠ[𝓝 0] 0)

def idealMembershipBounds : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (a : ∀ k, J k → MvPowerSeries σ ℂ), (∀ k j, a k j ∈ convergentSeries σ) →
    ∀ ε : ℝ≥0, 0 < ε → ∃ ρ : σ → ℝ≥0, radiiPos ρ ∧ (∀ i, ρ i < ε) ∧ ∃ C : ℝ≥0,
      ∀ k, ∀ f ∈ boundedSeries ρ, inConvergentIdeal (a k) f →
        ∃ h : J k → MvPowerSeries σ ℂ, f = ∑ j, h j * a k j ∧
          ∀ j, weightedNorm2 ρ (h j) ≤ (C : ℝ≥0∞) * weightedNorm2 ρ f

def convergentIdealFinitelyGenerated : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Set (MvPowerSeries σ ℂ)), S ⊆ convergentSeries σ →
    ∃ F : Finset (MvPowerSeries σ ℂ), (↑F : Set (MvPowerSeries σ ℂ)) ⊆ S ∧
      ∀ f ∈ S, inConvergentIdeal (fun x : F => (x : MvPowerSeries σ ℂ)) f

def AuxiliaryHypothesis : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (Φ : MvPowerSeries (Λ ⊕ X) ℂ), Φ ∈ convergentSeries (Λ ⊕ X) →
    ∃ (A : Finset (X →₀ ℕ)) (U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ),
      (∀ β ∈ A, slice Φ β ≠ 0) ∧ (∀ β ∈ A, U β ∈ convergentSeries (Λ ⊕ X) ∧ slice (U β) 0 = 1) ∧
        Φ = ∑ β ∈ A, embedLeft (slice Φ β) * monomialSeries β * U β

def MonomialReductionPrinciple : Prop :=
  ∀ (Y Index12 : Type) [Fintype Y] [Fintype Index12] (ℓ : ℕ)
    (lt : (Index12 →₀ ℕ) → (Index12 →₀ ℕ) → Prop), IsStrictTotalOrder (Index12 →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : Index12 → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → Index12 →₀ ℕ),
      (∀ i, lt (β' i) (β i) ∧ ModularFiniteness.F.ackermannBound2 κ (β i) = ModularFiniteness.F.ackermannBound2 κ (β' i)) ∧
      ∀ Φ ∈ convergentSeries (Y ⊕ Index12), ∃ series ∈ convergentSeries (Y ⊕ (Fin r ⊕ Index12)),
        (∀ γ γ' : Y ⊕ (Fin r ⊕ Index12) →₀ ℕ, MvPowerSeries.coeff γ series ≠ 0 →
          MvPowerSeries.coeff γ' series ≠ 0 → ModularFiniteness.F.ackermannBound2 κ (lastExponent γ) = ModularFiniteness.F.ackermannBound2 κ (lastExponent γ') →
          lastExponent γ = lastExponent γ') ∧
        ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ C : ℕ, ∀ (y : Y → ℂ) (lam : Fin r → ℂ) (ν : Index12 → ℂ),
          (∀ i, ‖y i‖ < (ρ : ℝ)) → (∀ j, ‖ν j‖ < (ρ : ℝ)) → (∀ i, ‖lam i‖ ≤ (ρ : ℝ) ^ C) →
          (∀ i, monomialValue5 ν (β i) = lam i * monomialValue5 ν (β' i)) →
          ev series (Sum.elim y (Sum.elim lam ν)) = ev Φ (Sum.elim y ν)

def constantRankCurve : Prop :=
  ∀ (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ)),
    ContDiffAt ℂ 1 h 0 →
    (∀ (k : ℕ) (e₁ : Fin k → R) (e₂ : Fin k → D), ((base_scale_input h 0).submatrix e₁ e₂).det = 0 →
      ∀ᶠ x in 𝓝 0, ((base_scale_input h x).submatrix e₁ e₂).det = 0) →
    (base_scale_input h 0).rank < Fintype.card D →
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0

def primeCountBound : Prop :=
  ∀ (V : Type) [Fintype V] (hJ8 : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ),
    (∀ j, j ∉ hJ8 → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑hJ8 : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ) →
    (transversePrimes hJ8 G).Finite ∧ (transversePrimes hJ8 G).ncard ≤ δ ^ (Fintype.card V - hJ8.card)

def MainReduction : Prop :=
  normSeminormProps → normSubmultiplicative → normMonotone → WeightedSeriesSummation → evalHomomorphismProps → analyticIffConvergent → seriesUniqueOneVar → truncationTailBound → normSliceDecomposition → normReindexLe → evalSliceCompat → SubstitutionDerivativeSystem → leadingMonomialDominates → weierstrassDivision → idealMembershipBounds → convergentIdealFinitelyGenerated →
    AuxiliaryHypothesis → MonomialReductionPrinciple → constantRankCurve → primeCountBound →
      ModularFiniteness.F.weierstrassDivisionStmt ∧ ModularFiniteness.F.monomialRelationReduction ∧ ModularFiniteness.F.taylorApproximationBound ∧ ModularFiniteness.F.constantRankCurveStmt ∧ primeCountBound

theorem weightedNorm_zero2 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : weightedNorm2 ρ 0 = 0 := by
  simp [weightedNorm2]

theorem univ_degree_hyp_vacuous (V : Type) [Fintype V] (δ : ℕ) (G : V → MvPolynomial V ℂ) :
    ∀ j, j ∉ (Finset.univ : Finset V) → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑(Finset.univ : Finset V) : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ :=
  fun j hj => absurd (Finset.mem_univ j) hj

theorem empty_monomial_order_trivial :
    IsStrictTotalOrder (Empty →₀ ℕ) (fun _ _ => False) ∧
      (∀ a b c : Empty →₀ ℕ, False → (fun _ _ => False) (a + c) (b + c)) ∧
      ∀ b : Empty →₀ ℕ, b ≠ 0 → False :=
  ⟨{ trichotomous := fun a b _ _ => Subsingleton.elim a b,
     irrefl := fun _ h => h, trans := fun _ _ _ h _ => h },
   fun _ _ _ h => h, fun _ hb => hb (Subsingleton.elim _ _)⟩

end

end ModularFiniteness.B
