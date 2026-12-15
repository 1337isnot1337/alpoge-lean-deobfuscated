/- Reading edition
Defines bounded derivation conditions, stable chart covers and statements about lifting
residue maps to places and rescaling functions over algebraic numbers, with implication
steps toward a core independence claim.
-/

import P.SurfaceInequalities.A.AmpleSingularMassVariants
import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice

open Module ValuedFunctionFields Coordinates4 SmoothCurveData Scheme IsLocalRing

set_option linter.unusedVariables false

def IntegralityCriterion {B E : Type} [CommRing B] [Field E] (c : Set B) (δ : B → B) (Q : ValuationSubring E) : Prop :=
  ∀ (P : B →+* Q) (R : E) (ρ : B → Q), (∃ b, P (δ b) ≠ 0) → (∀ b, (ρ b : E) = R * P (δ b)) →
    (∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ a b, D (a * b) = P a • D b + P b • D a) →
      (∀ a ∈ c, D a = 0) → ∀ b b', ρ b • D b' = ρ b' • D b) → R ∈ Q

def Reduction2 : Prop := ∀ (A B E : Type) [CommRing A] [CommRing B] [Field E] [Algebra A B] (δ : Derivation A B B)
  (Q : ValuationSubring E), IsDualising2 δ → IsNodal2 δ → IntegralityCriterion (.range (algebraMap A B)) δ Q

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def HasLocalDenominatorsIn (A B : Set K) : Prop := ∀ W : ValuationSubring K, A ⊆ W → B ⊆ W → ∀ a ∈ A, ∃ s ∈ B, s ∉ W.nonunits ∧ s * a ∈ B

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (δ : ∀ i, B i → B i)

structure IsStable2 : Prop where
  patch : ∀ i, IsLogChart O d (B i) (θ i)
  cover : ∀ W : ValuationSubring K, Scheme.IsCompatible6 O W → ∃ i, (B i : Set K) ⊆ W
  exists_dualising_nodal_derivation2 : ∀ i b, (δ i b : K) = d b / θ i
  bound : ∀ i (Q : ValuationSubring Qbar), IntegralityCriterion (.range (algebraMap O (B i))) (δ i) Q
  gen : ∀ i (W : ValuationSubring K), SmoothCurveData.Over F W → (B i : Set K) ⊆ W → ∃ b ∈ B i, d b / θ i ∉ W.nonunits
  regular_functions_locally_clear_denoms : ∀ i j, HasLocalDenominatorsIn (B i : Set K) (B j) ∧
    ∀ W : ValuationSubring K, (B i : Set K) ⊆ W → (B j : Set K) ⊆ W → θ i / θ j ∈ W
  is_ample_iff_is_stable_of_nodal_cover : ∀ W : ValuationSubring K, Scheme.IsCompatible6 O W → ∃ (w : ℕ) (s : K) (A : Subring K),
    (∀ i, s / θ i ^ w ∈ B i ∧ HasLocalDenominatorsIn (B i) (A : Set K)) ∧
    (A : Set K) ⊆ W ∧ ∀ (V : ValuationSubring K) i, (B i : Set K) ⊆ V → ((A : Set K) ⊆ V ↔ s / θ i ^ w ∉ V.nonunits)

end

def ForAllValuationExtensions (p : ∀ {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F Qbar] [Algebra K₀ K]
    [Algebra Qbar K] (_ : Frame Qbar K) (_ : Derivation F K₀ K₀) (O : ValuationSubring F) (Q : ValuationSubring Qbar),
    (O →+* Q) → Prop) : Prop := forAllDescendedFrames fun {F _ _} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F)
  (Q : ValuationSubring Qbar) (ι : O →+* Q), O ≠ ⊤ → (∀ a, algebraMap F Qbar a ∈ Q ↔ a ∈ O) →
    (∀ a, (ι a : Qbar) = algebraMap F Qbar a) → p X d O Q ι

def ResidueHomLifting : Prop := ForAllValuationExtensions fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, IsLogChart O d B θ →
  ∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) → ∃ (P : Place5 Qbar K) (π : B →+* Q),
    ∀ b : B, P.OrderAtLeast3 0 (algebraMap K₀ K b) ∧ P.val (algebraMap K₀ K b) = π b ∧ residue Q (π b) = e b

def ring {K₀ : Type} (K : Type) [Field K₀] [Field K] [Algebra K₀ K] [Algebra Qbar K] (B : Set K₀)
    (Q : ValuationSubring Qbar) : Subring K := .closure (algebraMap K₀ K '' B ∪ algebraMap Qbar K '' Q)

def InfiniteDepthScaling : Prop := ForAllValuationExtensions fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, IsLogChart O d B θ →
  ((∃ W : ValuationSubring K₀, Scheme.IsCompatible6 O W ∧ (B : Set K₀) ⊆ W) → ∀ h : K, h ≠ 0 →
    (∀ P : Place5 Qbar K, (∀ b ∈ B, P.OrderAtLeast3 0 (algebraMap K₀ K b)) → P.OrderAtLeast3 0 h) → ∃ (κ : Qbar)
      (_ : κ • h ∈ ring K (B : Set K₀) Q), (∃ e : ring K (B : Set K₀) Q →+* ResidueField Q,
        (∀ (a : Q) ha, e ⟨algebraMap Qbar K a, ha⟩ = residue Q a) ∧ e ⟨κ • h, ‹_›⟩ ≠ 0) ∧
      ∃ W : ValuationSubring K, (∀ a, algebraMap Qbar K a ∈ W ↔ a ∈ Q) ∧ (∀ b ∈ B, algebraMap K₀ K b ∈ W) ∧
        κ • h ∉ W.nonunits ∧ ∃ b ∈ B, ∀ a ∈ Q, algebraMap K₀ K b - algebraMap Qbar K a ∉ W.nonunits) ∧
  ∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ (a : O) b, D (a • b) = ι a • D b) →
    ∀ (r : ℕ) (a : Fin r → Q) (b : Fin r → B), ∑ l, (a l : Qbar) • algebraMap K₀ K (b l) = 0 → ∑ l, a l • D (b l) = 0

def Core : Prop := ForAllValuationExtensions fun {_ K₀ K} _ _ _ _ _ _ _ X d O Q ι => ∀ (n : ℕ) (B : Fin n → Subalgebra O K₀) θ δ,
  IsStable2 O d B θ δ →
  ∀ (N : ℕ) (G : Fin N → K₀) (g : ∀ i, Fin N → B i), IsSectionBasis O d B θ 2 G → (∀ i j, (g i j : K₀) = G j / θ i ^ 2) →
  ∀ (r : ℕ) (i : Fin r → Fin n) (e : ∀ l, B (i l) →+* ResidueField Q),
    (∀ l, (∀ a, e l (algebraMap O _ a) = residue Q (ι a)) ∧ ∀ b, e l (δ _ b) = 0) →
    (∀ l l', (∀ b : B (i l), ∃ s a : B (i l'), e l' s ≠ 0 ∧ (s : K₀) * b = a ∧ e l' s * e l b = e l' a) → l = l') →
      LinearIndependent (ResidueField Q) fun l j => e l (g (i l) j)

def ReductionOfStandardCharts : Prop := Reduction2
def PlaceLiftStep : Prop := SchemeInputs → FunctionFieldInputs → ResidueHomLifting
def InfiniteDepthScalingReduction : Prop := SchemeInputs → FunctionFieldInputs → InfiniteDepthScaling
def CoreReduction2 : Prop := SchemeInputs → FunctionFieldInputs → ResidueHomLifting → InfiniteDepthScaling → Core

end ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice
