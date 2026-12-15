/- Reading edition
Defines p-adic Galois systems with cyclotomic characters, matrix norm bounds and Sen-type
operators, and states the decomposition, approximation, naturality and comparison
properties together with their implication chain.
-/

import P.PureShimura.P.PadicPeriodComparisonAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MainAssembly2
open Matrix
variable (p : ℕ) [Fact p.Prime]
structure GaloisBanachAlgebraData where
  Λ : Type
  [r : NormedCommRing Λ]
  [al : NormedAlgebra ℚ_[p] Λ]
  [ultrametric : IsUltrametricDist Λ]
  [on : NormOneClass Λ]
  G : Type
  [inducedMap : Group G]
  a : G →* Λ ≃ₐ[ℚ_[p]] Λ
  χ : G →* ℤ_[p]ˣ
  𝒪 : Set (Subgroup G)
attribute [instance] GaloisBanachAlgebraData.r GaloisBanachAlgebraData.al GaloisBanachAlgebraData.ultrametric GaloisBanachAlgebraData.on GaloisBanachAlgebraData.inducedMap
variable {p} (S : GaloisBanachAlgebraData p) {κ κ' : Type} [Fintype κ] [DecidableEq κ]
def EntriesBoundedBy2 {R : Type} [Norm R] (r : ℝ) (A : Matrix κ' κ R) : Prop := ∀ i j, ‖A i j‖ ≤ r
namespace GaloisBanachAlgebraData
def up (A : Matrix κ' κ ℚ_[p]) : Matrix κ' κ S.Λ := A.map (algebraMap ℚ_[p] S.Λ)
def z (g : S.G) : ℚ_[p] := ((S.χ g : ℤ_[p]) : ℚ_[p]) - 1
def IsTrivialOn (N : Subgroup S.G) (x : S.Λ) : Prop := ∀ g ∈ N, S.a g x = x
def IsContinuousRep (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, EntriesBoundedBy2 ε (ρ g - 1)
def rowProfile (N : Subgroup S.G) (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ρ 1 = 1 ∧ ∀ g ∈ N, ∀ h ∈ N, ρ (g * h) = ρ g * ρ h
def MainAssembly2 (ρ : S.G → Matrix κ κ ℚ_[p]) (Θ : Matrix κ κ S.Λ) : Prop := ∃ (B B' : Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, B * B' = 1 ∧
  ∀ g ∈ N, (∀ i j, S.IsTrivialOn N ((B' * S.up (ρ g) * B.map (S.a g)) i j)) ∧
    EntriesBoundedBy2 (C * ‖S.z g‖ ^ 2) (S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • Θ)
open Classical in
structure ThetaSpecialSetSpecification (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) : Prop where
  odd : 2 < p
  iso : ∀ g x, ‖S.a g x‖ = ‖x‖
  normal_of_mem : ∀ N ∈ S.𝒪, N.Normal ∧ N.FiniteIndex ∧ (∀ N' ∈ S.𝒪, ∃ N'' ∈ S.𝒪, N'' ≤ N ⊓ N') ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℤ_[p]ˣ, ‖u.1 - 1‖ ≤ ε → ∃ g ∈ N, S.χ g = u
  ratIndicator : ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, ‖S.z g‖ ≤ ε
  scaleChain : Dense (A : Set S.Λ) ∧ ∀ y ∈ A, (∀ g, S.a g y ∈ A) ∧ ∃ N ∈ S.𝒪, S.IsTrivialOn N y
  bas : ∀ N ∈ S.𝒪, ∃ (n : ℕ) (x y : Fin n → S.Λ) (α : S.Λ),
    (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) → w ∈ A ∧ S.IsTrivialOn (N ⊓ S.χ.ker) w ∧ ‖w‖ ≤ p) ∧
    (∀ h ∈ S.χ.ker, ∑ i, x i * S.a h (y i) = if h ∈ N then 1 else 0) ∧
    ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 α = 1
  mem_roots_map_of_eval_eq_zero : ζ 0 = 1 ∧ ∑ i ∈ Finset.range p, ζ 1 ^ i = 0 ∧ ∀ j, ζ (j + 1) ^ p = ζ j ∧ ‖ζ j‖ ≤ 1 ∧
    ∀ g, S.a g (ζ j) = ζ j ^ (S.χ g).1.appr j
  cyc : ∀ x ∈ A, S.IsTrivialOn S.χ.ker x → ‖x‖ ≤ 1 →
    x ∈ AddSubgroup.closure {w | ∃ c ∈ A, ∃ j i, S.IsTrivialOn ⊤ c ∧ ‖c‖ ≤ p ∧ w = c * ζ j ^ i}
end GaloisBanachAlgebraData
def ForAllSystems (Q : ∀ {p : ℕ} [Fact p.Prime], GaloisBanachAlgebraData p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : GaloisBanachAlgebraData p) ζ A,
  CompleteSpace S.Λ → S.ThetaSpecialSetSpecification ζ A → Q S
def ForAllRepresentations (Q : ∀ {p : ℕ} [Fact p.Prime] (S : GaloisBanachAlgebraData p) {κ : Type} [Fintype κ] [DecidableEq κ], (S.G → Matrix κ κ ℚ_[p]) → Prop) :
    Prop := ForAllSystems fun S => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ _), Q S ρ

def CyclotomicDecompositionBound2 : Prop := ForAllSystems fun {p _} S => ∀ N ∈ S.𝒪, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ γ ∈ N', S.χ γ ≠ 1 → ∀ x, S.IsTrivialOn (N ⊓ S.χ.ker) x →
  (∃ x₀ y, S.IsTrivialOn (N ⊓ S.χ.ker) y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧ ‖x₀‖ ≤ p ^ 5 * ‖x‖ ∧ ‖y‖ ≤ p ^ 5 * ‖x‖) ∧
  (S.a γ (S.a γ x - x) = S.a γ x - x → S.a γ x = x) ∧
  (S.a γ x = x → ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → S.a g x = x)
def DenseInvariantElements : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : GaloisBanachAlgebraData p) ζ A, S.ThetaSpecialSetSpecification ζ A → ∀ x, S.IsTrivialOn ⊤ x → x ∈ closure {y | y ∈ A ∧ S.IsTrivialOn ⊤ y}
def SmallPerturbationTrivializes : Prop := ForAllRepresentations fun {p _} S κ _ _ ρ => S.IsContinuousRep ρ → ∀ N ∈ S.𝒪, ∀ r : ℝ, S.rowProfile N ρ → 0 ≤ r → r * p < 1 → (∀ g ∈ N, EntriesBoundedBy2 r (ρ g - 1)) →
  ∃ B : Matrix κ κ S.Λ, EntriesBoundedBy2 (r * p) (B - 1) ∧ ∀ h ∈ N ⊓ S.χ.ker, S.up (ρ h) * B.map (S.a h) = B
def boundedQuotientFamily : Prop := ∀ (A : Type) [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] (γ : A →+* A) (c r : ℝ),
  1 ≤ c → 0 ≤ r → r * c ^ 3 < 1 → (∀ x, ‖γ x‖ = ‖x‖) →
  (∀ x, ∃ x₀ y, γ x₀ = x₀ ∧ x = x₀ + (γ y - y) ∧ ‖x₀‖ ≤ c * ‖x‖ ∧ ‖y‖ ≤ c * ‖x‖) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ A), EntriesBoundedBy2 r (U - 1) → ∃ B U' : Matrix κ κ A, EntriesBoundedBy2 (r * c) (B - 1) ∧ EntriesBoundedBy2 (r * c) (U' - 1) ∧ U'.map γ = U' ∧ U * B.map γ = B * U'
def MatrixPowerLogApproximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : GaloisBanachAlgebraData p) (κ : Type) [Fintype κ] [DecidableEq κ] (U : Matrix κ κ S.Λ) (z : ℚ_[p]),
  CompleteSpace S.Λ → 2 < p → EntriesBoundedBy2 (p : ℝ)⁻¹ (U - 1) → ‖z - 1‖ < 1 → z ≠ 1 → (∃ Θ, EntriesBoundedBy2 ‖z - 1‖⁻¹ Θ ∧ ∀ k : ℕ,
    EntriesBoundedBy2 (‖z ^ k - 1‖ ^ 2 / ‖z - 1‖ ^ 2) (U ^ k - 1 - (z ^ k - 1) • Θ)) ∧
  ∀ (w : ℚ_[p]) (ε : ℝ), ‖w - 1‖ ≤ ‖z - 1‖ → 0 < ε → ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
def BoundedSolutionExists : Prop := ForAllSystems fun {p _} S => ∀ N ∈ S.𝒪, ∃ C : ℝ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ ℚ_[p]),
  S.IsContinuousRep ρ → S.rowProfile N ρ → (∀ g ∈ N, EntriesBoundedBy2 ((p : ℝ)⁻¹ ^ 20) (ρ g - 1)) → ∃ Θ, S.MainAssembly2 ρ Θ ∧ EntriesBoundedBy2 C Θ
def TransportNaturalUnderChartMaps : Prop := ForAllRepresentations fun {p _} S κ _ _ ρ => ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (ρ' : S.G → Matrix κ' κ' ℚ_[p])
  (T : Matrix κ' κ ℚ_[p]) Θ formMatrix,
  S.MainAssembly2 ρ Θ → S.MainAssembly2 ρ' formMatrix → (∃ N ∈ S.𝒪, ∀ g ∈ N, T * ρ g = ρ' g * T) → S.up T * Θ = formMatrix * S.up T
def SenOperatorEquivariance : Prop := ForAllRepresentations fun S _ _ _ ρ => ∀ Θ g, S.rowProfile ⊤ ρ → S.MainAssembly2 ρ Θ → S.up (ρ g) * Θ.map (S.a g) = Θ * S.up (ρ g)
def boundedRepresentatives : Prop := ForAllRepresentations fun S _ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (ε : ℝ), S.IsContinuousRep ρ → S.rowProfile N ρ → S.MainAssembly2 ρ Θ → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ ρ' formMatrix, S.IsContinuousRep ρ' → S.rowProfile N ρ' → S.MainAssembly2 ρ' formMatrix → (∀ g ∈ N, EntriesBoundedBy2 δ (ρ' g - ρ g)) → EntriesBoundedBy2 ε (formMatrix - Θ)
def SolutionTransfersAlongMaps : Prop := ∀ (p : ℕ) [Fact p.Prime] (S S' : GaloisBanachAlgebraData p) (f : S.Λ →ₐ[ℚ_[p]] S'.Λ) (κ : Type) [Fintype κ] [DecidableEq κ] ρ ρ'
  (Θ : Matrix κ κ S.Λ), (∀ x, ‖f x‖ ≤ ‖x‖) → (∀ N ∈ S.𝒪, ∃ N' ∈ S'.𝒪, ∀ σ ∈ N', ∃ g ∈ N, ρ' σ = ρ g ∧ S'.χ σ = S.χ g ∧
    ∀ x, f (S.a g x) = S'.a σ (f x)) → S.MainAssembly2 ρ Θ → S'.MainAssembly2 ρ' (Θ.map f)
def DiagonalCharacterSenOperator : Prop := ForAllRepresentations fun S κ _ _ ρ => ∀ w : κ → ℤ, (∃ N ∈ S.𝒪, ∀ g ∈ N, ρ g = diagonal fun i => (S.z g + 1) ^ w i) →
  S.MainAssembly2 ρ (diagonal fun i => (w i : S.Λ))
def LocalLogApproximationAndSeparation : Prop := ForAllRepresentations fun {p _} S κ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (Q : MvPolynomial (κ × κ) ℚ_[p]), S.IsContinuousRep ρ → S.rowProfile N ρ → S.MainAssembly2 ρ Θ →
  (∀ g ∈ N, MvPolynomial.eval (fun i => ρ g i.1 i.2) Q = 0) → ∀ M, Polynomial.X ^ M ∣ MvPolynomial.aeval (fun i =>
    (∑ k ∈ Finset.range M, (Polynomial.X : Polynomial S.Λ) ^ k • (((k.factorial : ℚ_[p])⁻¹ • Θ ^ k).map Polynomial.C)) i.1 i.2) Q
def UniversalLiftExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : GaloisBanachAlgebraData p) ζ, S.ThetaSpecialSetSpecification ζ ⊤ → ∃ (S' : GaloisBanachAlgebraData p) (ι : S.Λ →ₐ[ℚ_[p]] S'.Λ) (e : S'.G ≃* S.G),
  CompleteSpace S'.Λ ∧ S'.ThetaSpecialSetSpecification (ι ∘ ζ) ι.range ∧ (∀ x, ‖ι x‖ = ‖x‖) ∧ (∀ g, S'.χ g = S.χ (e g) ∧ ∀ x, S'.a g (ι x) = ι (S.a (e g) x)) ∧
    (∀ N, N ∈ S'.𝒪 ↔ N.map e.toMonoidHom ∈ S.𝒪) ∧ ∀ (S₀ : GaloisBanachAlgebraData p) (f : S.Λ →ₐ[ℚ_[p]] S₀.Λ), CompleteSpace S₀.Λ →
      (∀ x, ‖f x‖ ≤ ‖x‖) → ∃ f' : S'.Λ →ₐ[ℚ_[p]] S₀.Λ, f'.comp ι = f ∧ ∀ x, ‖f' x‖ ≤ ‖x‖

open AdicBranch (IsIntegralAutomorph Upper IsCyclotomicCharacter2 TransportCompatible fixingAutomorphisms ReductionCompatible2 IsCompatibleRepresentation cartan_form_lie_y)
def GaloisSeparatingElementExists : Prop := ∀ (p : ℕ) (ν : AbsoluteValue ℂ ℝ) (K : Subfield ℂ) (b : Finset ℂ) (r : ℝ), p.Prime → IsNonarchimedean ν →
  ν p < 1 → (∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1)) →
  (∀ σ : IsIntegralAutomorph, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) → (∀ a ∈ b, IsAlgebraic K a) → r < 1 →
  ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), ν y ≤ 1 ∧ ∀ σ : IsIntegralAutomorph, (∀ a ∈ K, σ a = a) →
    (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y)
structure ComplexRealization (u : Upper p) (S : GaloisBanachAlgebraData p) (ι : ℂ ≃+* S.Λ) (k : S.G →* IsIntegralAutomorph) : Prop where
  cp : CompleteSpace S.Λ ∧ (∀ x, ‖ι x‖ = u.v.ν x) ∧ ∀ c, algebraMap ℚ_[p] S.Λ c = ι (u.j c)
  is_galois_of_algebraic_alg_closed : Function.Injective k ∧ Set.range k = u.G ∅ ∧ ∀ g, IsCyclotomicCharacter2 (k g) (S.χ g) ∧ ∀ x, S.a g (ι x) = ι (k g x)
  exists_finite_valuation_conditions : (∀ N ∈ S.𝒪, ∃ b, u.AllAlgebraic b ∧ ∀ g, g ∈ N ↔ k g ∈ u.G b) ∧ ∀ b, u.AllAlgebraic b → ∃ N ∈ S.𝒪, ∀ g ∈ N, k g ∈ u.G b
def GaloisActionOnDomainPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : Upper p), (∀ σ : IsIntegralAutomorph, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a) ∧
  (∀ z : ℤ_[p]ˣ, ∃ σ ∈ u.G ∅, IsCyclotomicCharacter2 σ z) ∧ ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 →
    (∀ x ∈ Subfield.closure (insert ζ u.K), u.v.ν x ≤ 1 → x ∈ Subring.closure (insert ζ u.W)) ∧
    IsDiscreteValuationRing (Subring.closure (insert ζ u.W : Set ℂ))
def boundedPrimitiveElementStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : Upper p), 2 < p → ∃ S ι k ζ A, ComplexRealization u S ι k ∧ S.ThetaSpecialSetSpecification ζ A ∧ ∀ x, ι x ∈ A → IsAlgebraic u.K x

def explicitStabilizerConstants : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : PowerSeries O →+* ℂ) (b : Finset ℂ),
  Function.Injective e → (∀ x ∈ b, IsAlgebraic e.range x) → IsIntegrallyClosed (PowerSeries O) ∧
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x 0 = 1 ∧ LinearIndependent e.range x ∧ ∀ y, y ∈ Submodule.span e.range (Set.range x) ↔
      y ∈ Subfield.closure (e.range ∪ b : Set ℂ) ∧ IsIntegral e.range y
variable (u : Upper p) (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ)
def firstRadius : Prop := t 0 = e .X ∧ ∀ j, t (j + 1) ^ p = t j
def fixingTowerSet : Set IsIntegralAutomorph := {σ | σ ∈ fixingAutomorphisms e ∧ ∀ j, σ (t j) = t j}
def ForAllPowerSeriesTowers (Q : ∀ {p : ℕ} [Fact p.Prime] (u : Upper p), (PowerSeries u.W →+* ℂ) → (ℕ → ℂ) → Subring ℂ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u : Upper p) e t O, 2 < p → AdicBranch.LocalModelGrowth u e O → firstRadius u e t → Q u e t O
def SpecializationKeepsTowerInField : Prop := ForAllPowerSeriesTowers fun u e t _ => ∃ u' s, ReductionCompatible2 u e u' s ∧ ∀ j, s (t j) ∈ u'.K
def CyclotomicPowerSeriesExtension : Prop := ForAllPowerSeriesTowers fun {p _} u e t _ => ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 → ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O')
  (_ : IsDiscreteValuationRing O') (e' : PowerSeries O' →+* ℂ), Function.Injective e' ∧
    e'.range = Subring.closure (e.range ∪ {t j, ζ} : Set ℂ)
def GaloisEquivThetaRatios : Prop := ForAllPowerSeriesTowers fun {p _} u e t O => ∀ u' s x (m : ℕ), ReductionCompatible2 u e u' s → (∀ j, s (t j) ∈ u'.K) → (p : ℂ) ^ m * x ∈ O →
  (∀ σ ∈ fixingTowerSet u e t, u'.v.ν (s (σ x)) ≤ 1) → x ∈ O
def BoundedResidueBasisDegree : Prop := ForAllPowerSeriesTowers fun u e t O => ∀ s s' : O →+* ℂ, (∀ a : O, (∀ σ ∈ fixingTowerSet u e t, σ a = a) → s a = s' a) →
  ∃ σ ∈ fixingTowerSet u e t, ∀ a a' : O, σ a = a' → s a' = s' a
def TorsionReductionRigidity : Prop := ForAllPowerSeriesTowers fun {p _} u e t O => ∀ u' s (b : Finset ℂ) (r : ℝ), ReductionCompatible2 u e u' s → (∀ j, s (t j) ∈ u'.K) → r < 1 →
  (∀ σ ∈ fixingTowerSet u e t, ∀ a ∈ b, σ a ∈ b) → ∀ h ∈ fixingTowerSet u e t, IsCyclotomicCharacter2 (p := p) h 1 → (∃ a ∈ b, h a ≠ a) → ∃ y ∈ O,
    (∀ σ ∈ fixingTowerSet u e t, IsCyclotomicCharacter2 (p := p) σ 1 → (∀ a ∈ b, σ a = a) → σ y = y) ∧ r < u'.v.ν (s (h y - y))
def IsUnramifiedRepresentation {n : ℕ} (ρ : IsIntegralAutomorph → SquareMatrix n ℤ_[p]) : Prop := IsCompatibleRepresentation (fixingAutomorphisms e) (fun _ => True) ρ ∧ ∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) →
  (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ fixingAutomorphisms e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1
def uniformPeriodConsequence : Prop := ForAllPowerSeriesTowers fun {p _} u e _ O => ∀ n (ρ : IsIntegralAutomorph → SquareMatrix n ℤ_[p]) (ε : ℝ), IsUnramifiedRepresentation u e ρ → 0 < ε → ∀ h ∈ fixingAutomorphisms e, ¬ EntriesBoundedBy2 ε (ρ h - 1) →
  ∃ (m k : ℕ) (x y : Fin k → O), (∀ σ ∈ fixingAutomorphisms e, EntriesBoundedBy2 ε (ρ σ - 1) → ∀ i, σ (x i) = x i ∧ σ (y i) = y i) ∧
    ∑ i, x i * (h (y i) - y i) = (p : ℂ) ^ m
def GaloisRepresentationSystemExists : Prop := ForAllPowerSeriesTowers fun {p _} u e t O => ∀ n (ρ : IsIntegralAutomorph → SquareMatrix n ℤ_[p]) u' s, IsUnramifiedRepresentation u e ρ → ReductionCompatible2 u e u' s → (∀ j, s (t j) ∈ u'.K) →
  ∃ (S : GaloisBanachAlgebraData p) (k : S.G →* IsIntegralAutomorph), (∃ ζ A, S.ThetaSpecialSetSpecification ζ A) ∧ CompleteSpace S.Λ ∧ Set.range k = fixingTowerSet u e t ∧ (S.IsContinuousRep fun g => cartan_form_lie_y (ρ (k g))) ∧
    ∀ (u₀ : Upper p) S₀ ι₀ k₀ (s₀ : O →+* ℂ), ComplexRealization u₀ S₀ ι₀ k₀ → (∀ a : O, a.1 ∈ e.range ∨ a.1 ∈ Set.range t → s₀ a ∈ u₀.W) →
      ∃ f : S.Λ →ₐ[ℚ_[p]] S₀.Λ, (∀ x, ‖f x‖ ≤ ‖x‖) ∧ (∀ N ∈ S.𝒪, ∃ N' ∈ S₀.𝒪, ∀ σ ∈ N', ∃ g ∈ N, S₀.χ σ = S.χ g ∧
        (∀ a a' : O, k g a = a' → k₀ σ (s₀ a) = s₀ a') ∧ ∀ x, f (S.a g x) = S₀.a σ (f x)) ∧
        (u₀ = u' → (∀ a, s₀ a = s a) → ∀ x, (∀ g, f (S.a g x) = 0) → x = 0)
def DecompositionFromPowerApproximation : Prop := MatrixPowerLogApproximation → CyclotomicDecompositionBound2
def LiftStepFromInputs : Prop := CyclotomicDecompositionBound2 → SmallPerturbationTrivializes → boundedQuotientFamily → MatrixPowerLogApproximation → BoundedSolutionExists
def NaturalityFromDecomposition : Prop := CyclotomicDecompositionBound2 → TransportNaturalUnderChartMaps
def EquivarianceFromNaturality : Prop := TransportNaturalUnderChartMaps → SenOperatorEquivariance
def BoundedRepresentativesImplication : Prop := BoundedSolutionExists → TransportNaturalUnderChartMaps → boundedRepresentatives
def ImpliesLocalLogApproximation : Prop := BoundedSolutionExists → TransportNaturalUnderChartMaps → LocalLogApproximationAndSeparation
def ImpliesBoundedPrimitiveElement : Prop := GaloisSeparatingElementExists → GaloisActionOnDomainPoints → boundedPrimitiveElementStatement
def PowerSeriesExtensionFromGalois : Prop := GaloisActionOnDomainPoints → CyclotomicPowerSeriesExtension
def ImpliesGaloisEquivThetaRatios : Prop := CyclotomicPowerSeriesExtension → explicitStabilizerConstants → GaloisEquivThetaRatios
def ImpliesTorsionReductionRigidity : Prop := GaloisSeparatingElementExists → GaloisActionOnDomainPoints → CyclotomicPowerSeriesExtension → TorsionReductionRigidity
def RepresentationSystemFromInputs : Prop := UniversalLiftExists → GaloisActionOnDomainPoints → explicitStabilizerConstants → CyclotomicPowerSeriesExtension → GaloisEquivThetaRatios → BoundedResidueBasisDegree → TorsionReductionRigidity → uniformPeriodConsequence → GaloisRepresentationSystemExists
def PadicComparisonFromInputs : Prop := BoundedSolutionExists → TransportNaturalUnderChartMaps → SenOperatorEquivariance → boundedRepresentatives → SolutionTransfersAlongMaps → DiagonalCharacterSenOperator → LocalLogApproximationAndSeparation → GaloisActionOnDomainPoints → boundedPrimitiveElementStatement → SpecializationKeepsTowerInField → GaloisRepresentationSystemExists → AdicBranch.PadicComparisonExists
def FixedFieldDescentFromInputs : Prop := DenseInvariantElements → GaloisActionOnDomainPoints → boundedPrimitiveElementStatement → AdicBranch.GaloisFixedFieldDescent
end PureShimura2.MainAssembly2
