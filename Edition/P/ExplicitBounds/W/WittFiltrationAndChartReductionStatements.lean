/- Reading edition
Defines the evaluated Witt filtration, formulates root and denominator bounds, proves
splitting with distinct residues, and specifies a reduction to charts with defining
polynomial X.
-/

import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.ExplicitBounds.W.WittSimpleRootLiftingAndSplitting
import P.ExplicitBounds.W.WittRelationsAndHeightCriteria

section

noncomputable section

namespace ArithBounds.WittChartReduction

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def evaluatedFiltration {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (weightAtMost p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def wittWeightAtMost {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ evaluatedFiltration p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)

end

def filtrationLawsStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S),
    Monotone (evaluatedFiltration p K n x) ∧ (1 : S) ∈ evaluatedFiltration p K n x 0 ∧
    (∀ a b y z, y ∈ evaluatedFiltration p K n x a → z ∈ evaluatedFiltration p K n x b → y * z ∈ evaluatedFiltration p K n x (a + b)) ∧
    (∀ l, wittWeightAtMost p K n x 1 (x l)) ∧ (∀ m : ℤ, wittWeightAtMost p K n x 0 m) ∧
    (∀ (c : ℕ) a b, wittWeightAtMost p K n x c a → wittWeightAtMost p K n x c b →
      wittWeightAtMost p K n x c (a + b) ∧ wittWeightAtMost p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, wittWeightAtMost p K n x c a → wittWeightAtMost p K n x c' b →
      wittWeightAtMost p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, wittWeightAtMost p K n x c (y l)) →
      evaluatedFiltration p K n y k ≤ evaluatedFiltration p K n x (c * k)

def simpleRootWeightStatement2 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
      [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, wittWeightAtMost p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    wittWeightAtMost p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    wittWeightAtMost p K n x c (WittVector.teichmuller p u) → wittWeightAtMost p K n x c' θ

def clearInverseWeightStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ),
    0 < n → v * u = 1 →
    wittWeightAtMost p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ evaluatedFiltration p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ evaluatedFiltration p K n x ((c + 1) * k : ℕ)

def rootDerivativeProduct {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def distinctResidueSplittingStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧
      Function.Injective fun i => (Θ i).coeff 0

theorem distinct_residue_splitting : distinctResidueSplittingStatement := fun _ _ _ _ _ _ W hW hs =>
  ArithBounds.WittRootLifting.splits_with_distinct_residues W hW hs

def trivialChartDescentStatement : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (p : ℕ)
  [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ)
  (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeCoordinates.PrimeFieldClosure p) Ω] (x : CoordinateFamily p (σ ⊕ ν) Ω)
      (β : WittVector p Ω) (Z : CoordinateFamily p ζ Ω),
      let c' := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω) (c g)
      Function.Injective (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x) →
      (evalParamsAndVars c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, evalParamsAndVars c' x 𝒜.D * Z i = evalAtRoot c' x 0 (𝒜.z f i)) →
      evalParamsAndVars c' x 𝒜.D * β = evalAtRoot c' x 0 (𝒜.β f) →
      ∃ y ∈ evaluatedFiltration p (PrimeCoordinates.PrimeFieldClosure p) n Z k,
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k, 𝒜.wittEvaluationIdentity p n c f Q₀ R

abbrev ReducedChartIndex (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure ChartReduction {γ σ ν ζ φ : Type} (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : MonicEquationData γ (σ ⊕ Option ν) (ReducedChartIndex 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (evalParamsAndVars c x
      ℬ.D) →
    let χ := evalParamsAndVars c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, evalParamsAndVars c x ℬ.D * β = evalAtRoot c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map
          χ).eval ϑ) ∧
      ∀ Z : ReducedChartIndex 𝒜.W.natDegree M ζ → S,
          (∀ w, evalParamsAndVars c x ℬ.D * Z w = evalAtRoot c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
          (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ * η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
          (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := evalParamsAndVars c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree =>
          if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      evalParamsAndVars c x ℬ.D ≠ 0

def RepresentsRootDerivativePowerSum {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, rootDerivativeProduct ε i ^ E

def pointwiseBoundedRepresentation {γ σ ν ζ φ : Type} (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k :
    ℕ)
    (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ)
    (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)
    (evalParamsAndVars c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ weightAtMost p (fun _ : ζ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : CoordinateFamily p ζ S), evalAtRoot c' x Θ 𝒜.W = 0 →
        (∀ i, evalParamsAndVars c' x 𝒜.D * Z i = evalAtRoot c' x Θ (𝒜.z f i)) →
        evalParamsAndVars c' x 𝒜.D * β = evalAtRoot c' x Θ (𝒜.β f) →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev
            (PrimeCoordinates.PrimeFieldClosure p) _ Z R

end ArithBounds.WittChartReduction
