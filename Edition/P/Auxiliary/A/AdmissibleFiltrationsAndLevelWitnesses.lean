/- Reading edition
Defines admissible filtration sequences, their ultralimit representatives, bounded step
sets, infimal heights, and approximation by reductions, then packages the required scale
and lifting data.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLaws
public import P.AdditionalResults.N.NineModuleAggregateImport

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

section AdmissibleFiltrations
variable {A : ArithmeticModel} (d : DegreeTheory A) (R : GrowthScale) (lam : ℕ → ℕ)

structure IsAdmissibleSeq (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.isFiniteBasic (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, LocalModels.IsIntegerStep (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev ambientCone (A : ArithmeticModel) := MetricUltralimit R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def IsAdmissibleRep (y : ℕ → A.M.F) (x : ambientCone R lam A) : Prop := IsAdmissibleSeq d R lam y ∧
    ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def boundedStepSet (a : ℝ≥0) : Set (ambientCone R lam A) :=
  {x | ∃ y, IsAdmissibleRep d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) ⌈(a : ℝ) * lam i⌉₊}
def admissibleLimitSet : Set (ambientCone R lam A) := {x | ∃ y, IsAdmissibleRep d R lam y x} ∩ closure (⋃ a, boundedStepSet d R lam a)
noncomputable def infimalHeight (x : ambientCone R lam A) : ℝ :=
  sInf {r | ∃ y, IsAdmissibleRep d R lam y x ∧ r = ultrafilterLimit R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def RepresentsResidueFiltrations (x : ambientCone R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, IsAdmissibleRep d R lam y x ∧ (fun p => dist (A.reduceFiltration p.2 (y p.1)) (w p)) =o[R.indexedPrimeFilter] fun p => (lam p.1 : ℝ)
end AdmissibleFiltrations

structure AdmissibleModelData (R : GrowthScale) where
  A : ArithmeticModel
  d : DegreeTheory A
  c₀ : ℝ
  hA : d.DegreeEstimates c₀
  lam : ℕ → ℕ
  tendsto_lambda_atTop : Tendsto lam atTop atTop
  logEventually : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  eventualGrowthBound : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  kappa_pos : 0 < κ
  numerator : ℕ → ℝ
  kappa1Seq : ℕ → ℝ
  tendstoKappa : Tendsto (fun i => numerator i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  tendstoRatio : Tendsto (fun i => kappa1Seq i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, PrimePowerCombination (p := p.2) (A.res p.2) R.n
  eventually_combinationLaws : ∀ᶠ p in R.indexedPrimeFilter, PrimePowerCombinationLaws (ζ p) (numerator p.1) (kappa1Seq p.1) (lam p.1)
  eventually_gramBound : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.indexedPrimeFilter, CoordinateUpdateGramBound (ζ p) (numerator p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.AdmissibleLogWidth z → ∀ j : Fin R.n, ∃ (L : IntegerProcess) (y : ℕ → A.M.F) (E : _), R.BoxLaw L z ∧
      IsAdmissibleSeq d R lam y ∧
    ultrafilterLimit R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.budget z ∧
        R.PrimePowerApproximation (fun _ : Unit => L) E ∧
    (fun p => dist (A.reduceFiltration p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter] fun p => (lam p.1 : ℝ)

end AuxiliaryTheory.GrowthScaleModels
