/- Reading edition
Introduces a field of meromorphic germs at zero with a discrete valuation and evaluation,
and states interface propositions on pullbacks, growth of specialisations, complete
families and integral reduction of curves.
-/

import P.GeometricBounds.G.GenusSystemsAndPointHeightBounds
import P.GeometricBounds.R.RootBraidingFramesAndTransport

noncomputable section

open Set Filter Topology Metric IsLocalRing
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
open Cone

structure GermFieldModel : Type 1 where
  K : Type
  [field : Field K]
  [char : CharZero K]
  ι : K →+* Germ (𝓝[≠] (0 : ℂ)) ℂ
  range : ∀ f : ℂ → ℂ, (∃ a, ι a = f) ↔ MeromorphicAt f 0
  O : ValuationSubring K
  mem : ∀ a, a ∈ O ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ι a = f
  s : Kˣ
  coord : ι s = (id : ℂ → ℂ)
  ev : O →+* ℂ
  value : ∀ (a : O) (f : ℂ → ℂ), AnalyticAt ℂ f 0 → ι a = f → ev a = f 0

attribute [instance] GermFieldModel.field GermFieldModel.char

def GermFieldModel.UsesStepsOf (G : GermFieldModel) {R : Type} [CommRing R] (ρ : ℂ → R →+* ℂ) (N : ℕ) (ρ' : R →+* G.K) : Prop :=
  ∀ a, G.ι (ρ' a) = (fun s => ρ (s ^ N) a : ℂ → ℂ)

def GermFieldModel.IsPowerSubstitution (G : GermFieldModel) (N : ℕ) (τ : G.K → G.K) : Prop :=
  ∀ a (f : ℂ → ℂ), G.ι a = f → G.ι (τ a) = (fun s => f (s ^ N) : ℂ → ℂ)

def AttainsValuationPower {K ι : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (a : ι → K) (n : ℤ) : Prop :=
  (∀ l, O.valuation (a l) ≤ O.valuation (s ^ n : Kˣ)) ∧ ∃ l, O.valuation (a l) = O.valuation (s ^ n : Kˣ)

def IsFieldPlace {K : Type} [Field K] (O : ValuationSubring K) (ev : O →+* ℂ) : Prop :=
  IsDiscreteValuationRing O ∧ (∀ c : ℚ, (c : K) ∈ O) ∧ Function.Surjective ev ∧ RingHom.ker ev = maximalIdeal O

def MeromorphicGermFieldExists : Prop := Nonempty GermFieldModel

def MeromorphicGermFieldProperties : Prop := ∀ G : GermFieldModel, IsFieldPlace G.O G.ev ∧ G.O.valuation G.s < 1 ∧
  (∀ a ≠ (0 : G.K), ∃ n : ℤ, G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ)) ∧
  (∀ N > 0, ∃ τ : G.K →+* G.K, G.IsPowerSubstitution N τ ∧ ∀ a, G.O.valuation (τ a) = G.O.valuation a ^ N) ∧
  ∀ (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ), (∀ a, MeromorphicAt (fun s => ρ s a) 0) → ∃ ρ', G.UsesStepsOf ρ 1 ρ'

def LogGrowthOfLift : Prop := ∀ (G : GermFieldModel) (R X : Type) [CommRing R] (ρ : X → R →+* ℂ) (σ : ℂ → X) (N len : ℕ) ρ'
  (w : Fin len → R), 0 < N → G.UsesStepsOf (ρ ∘ σ) N ρ' → (∃ l, ρ' (w l) ≠ 0) →
    ∃ n, AttainsValuationPower G.O G.s (ρ' ∘ w) n ∧ HasLogGrowth σ (lossWeight ρ w) (n / N)

def FiniteExtensionRamifies : Prop := ∀ (G : GermFieldModel) (L : Type) [Field L] [Algebra G.K L], FiniteDimensional G.K L →
  ∃ N > 0, ∃ τ : L →+* G.K, G.IsPowerSubstitution N (τ ∘ algebraMap G.K L)

def FiniteTypeHolomorphicRealization : Prop := ∀ (G : GermFieldModel) (S : Subalgebra ℚ G.K), S.FG → ∃ r > (0 : ℝ), ∃ e : ℂ → S →+* ℂ, ∀ a,
  DifferentiableOn ℂ (fun s => e s a) (ball 0 r \ {0}) ∧ G.ι a = (fun s => e s a : ℂ → ℂ) ∧
    ∀ h : a.1 ∈ G.O, DifferentiableOn ℂ (Function.update (fun s => e s a) 0 (G.ev ⟨a, h⟩)) (ball 0 r)

def BasisChangeSpecialises : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C D : SaturatedFiltration K g) (μ : Kˣ) Φ, 0 < g → C.EquivariantBasisChanges D μ Φ →
  D.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∃ T : Finset K, ∀ (S : Type) [CommRing S] (ρ : S →+* K)
    (C₀ D₀ : SaturatedFiltration S g) (μ₀ : Sˣ), Function.Injective ρ → ↑T ⊆ range ρ → IsUnit (small g : S) → C₀.IsStandard → D₀.IsStandard →
      C₀.map ρ = C → D₀.map ρ = D → ρ μ₀ = μ → ∃ Φ₀, C₀.EquivariantBasisChanges D₀ μ₀ Φ₀

def ImportedModelRealization : Prop := ∀ (G : GermFieldModel) (g N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
  (C : SaturatedFiltration R g) (ρ : ℂ → R →+* ℂ) ρ' (D : SaturatedFiltration G.O g) Φ, 0 < g → 0 < N → C.IsStandard → G.UsesStepsOf ρ N ρ' → D.IsStandard → D.MatchedGenerated →
  (C.map ρ').EquivariantBasisChanges (D.map G.O.subtype) (G.s ^ e) Φ → ∃ C', importedIsModel (fun s => C.map (ρ s)) N e C' ∧ C' 0 = D.map G.ev

def CompleteFamilyStable : Prop := ∀ g > 0, (∀ (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (C : SaturatedFiltration R g)
    (C' : ι → SaturatedFiltration R g), IsUnit (small g : R) → C.IsStandard → C.IsCompleteSectionFamily C' → (C.map ρ).IsCompleteSectionFamily fun a => (C' a).map ρ) ∧
  ∀ (G : GermFieldModel) (C : SaturatedFiltration G.K g), C.IsStandard → ∃ N > 0, ∃ (τ : G.K →+* G.K) (r : ℕ) (C' : Fin r → SaturatedFiltration G.K g),
    G.IsPowerSubstitution N τ ∧ (C.map τ).IsCompleteSectionFamily C'

def ForallMarkedSystems (P : ∀ {g r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → ℕ × ℤ) → SaturatedFiltration K g → (Fin r → SaturatedFiltration K g) →
    Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → MarkedSystemPresentation g S₀ Q co cell → ∀ (K : Type) [Field K] [CharZero K] (r : ℕ)
  (C : SaturatedFiltration K g) (C' : Fin r → SaturatedFiltration K g), C.IsForm2 S₀ → Q.IsPoint2 (C.coordValue3 co) → C.IsCompleteSectionFamily C' → P Q co C C'

def Approximation3 : Prop := ForallMarkedSystems fun {g r _} _ Q co C C' => Q.IsSplitAlong (C.coordValue3 co) ∧ 0 < r ∧
  Prod.snd '' Q.forms2 (C.coordValue3 co) = range (fun a => (C' a).coordValue3 co) ∧ ∀ a, ∃ p ∈ scalingBox g, (C' a).c p.1 p.2 ≠ 0

def Size2 : Prop := ForallMarkedSystems fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a j w, (C' a).c j w ≠ 0 → ∃ n : ℤ, O.valuation ((C' a).c j w) = O.valuation (s ^ n : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.ImportedBelow (C.coordValue3 co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ scalingBox g, ((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) ∧
    ∀ a, ∃ p ∈ scalingBox g, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2)

def ScaledIntegralModelExists : Prop := ForallMarkedSystems fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  IsFieldPlace O ev → (∃ a, ∀ p ∈ scalingBox g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) →
  (∀ a, ∃ p ∈ scalingBox g, 1 ≤ O.valuation ((μ : K) ^ p.2 * (C' a).c p.1 p.2)) → ∃ (D : SaturatedFiltration O g) (Φ : _), D.IsStandard ∧
    D.MatchedGenerated ∧ C.EquivariantBasisChanges (D.map O.subtype) μ Φ ∧ ¬(D.map ev).errorSubspace ∧
    (μ = 1 → IsIntegrallyClosed (D.map ev).ring → Q.Good (C.coordValue3 co) O)

def GrowthGivesSmoothReduction : Prop := ForallMarkedSystems fun {g _ K} _ Q co C _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), IsFieldPlace O ev →
  Q.Good (C.coordValue3 co) O → ∃ (D : SaturatedFiltration O g) (Φ : _), D.IsStandard ∧ D.MatchedGenerated ∧ C.EquivariantBasisChanges (D.map O.subtype) 1 Φ ∧
    IsIntegrallyClosed (D.map ev).ring

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
