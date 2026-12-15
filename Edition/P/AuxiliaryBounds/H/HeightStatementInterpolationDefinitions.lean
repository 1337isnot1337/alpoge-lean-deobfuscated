/- Reading edition
Defines generic fibre interpolations, perfect-field filtrations at nodes, the points 0, 1,
∞, truncation rules, shifted steps, reduction mod p, and prime-power digit combination
structures with additivity and gram axioms.
-/

module

public import P.Auxiliary.H.HeightModelAndLocalPointAxiomsPart2
public import P.AuxiliaryBounds.C.CombinationSystemStructure
public import P.PrimeCoordinates.P.ProjectiveTripleSupportFibreSplitting

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
export _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm (finiteRenamingGroup blockMinGram level2 mass2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

section FieldSection4
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}
open Classical in
def genericFiberInterp [Infinite K] (hM : M.mass2 = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : LocalModels.Data2 M k, (∀ v, D.g v = LocalModels.chartMatrix (N v)) ∧ D.z = z then (h.choose.h hM).eval2 s else 0
open Classical in
def projectiveInterp [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  PrimeCoordinates.supportFiberLimit p (Finset.univ.image N) (Function.extend N z 0) s
def zeroOneInfinity (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def normalizedFiltration (ρ : ℕ) (x : M.F) : M.F := (x.discretize 1 0 one_pos).truncate2 ρ
def component2 (W : EquivariantModel K) (l : ℝ≥0) {Γ : Type} (Z : SampleDomain → Γ) : W.M.F := l • W.F (PartitionPath.F (Setoid.ker Z))
end FieldSection4

variable {p : ℕ} [Fact p.Prime] [NeZero p]
def embedAlgClosure (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
def reduceModPrime {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

def PrimePowerCombination (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → SampleDomain → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

structure CombinationAxioms {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} (ζ : PrimePowerCombination W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a b,
    Uniform2 (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (t : ℝ≥0) a,
    Uniform2 (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a b, Uniform2 (fun ω α => E α ω) →
    MetricCone.pairing2 (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → SampleDomain → ZMod (p ^ n)) (i : τ ↪ σ) a,
    Uniform2 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  hEquivariant : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (g : finiteRenamingGroup),
    Uniform2 (fun ω α => E α ω) → g • ζ E a = ζ (fun α => rename2 g (E α)) a
  shearMatrix : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → Uniform2 (fun ω α => E α ω) → (∀ m, level2 (fun j => a (α, j)) m ≤ level2 (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  indepComp : ∀ {Δ : Type} (E : SampleDomain → ZMod (p ^ n)) (Z : SampleDomain → Δ) (f : Δ → ZMod (p ^ n)) a, Uniform2 E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ component2 W l Z = ζ (fun _ : Unit => E) a ⊞₂ component2 W l Z
  mod : ∀ (E E' : SampleDomain → ZMod (p ^ n)) a, Uniform2 E → Uniform2 E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(PrimeCoordinates.H fun ω => E ω - E' ω)
  indepProperty : ∀ {Δ : Type} (E : SampleDomain → ZMod (p ^ n)) (Z : SampleDomain → Δ) a, Uniform2 E → Indep E Z →
    MetricCone.pairing2 (ζ (fun _ : Unit => E) a) (component2 W 1 fun ω => (E ω, Z ω)) = mass2 n κ₁ fun j => a ((), j)
  multProd : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a,
    Uniform2 (fun ω α => E α ω) → PrimeCoordinates.IsGenerated W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (Z : SampleDomain → Δ) a b
    (y y' : W.M.F), Uniform2 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → PrimeCoordinates.FixedByStabilizerInCone W Z y → PrimeCoordinates.FixedByStabilizerInCone W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a,
    Uniform2 (fun ω α => E α ω) → (ζ E a).mean2 = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (A : ℝ≥0),
    Uniform2 (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).truncate2 A)) ^ 2 ≤ 3 * MetricCone.norm2 (ζ E a) ^ 4

def ShearInterpolationBound {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} (ζ : PrimePowerCombination W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → SampleDomain → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    Uniform2 (fun ω α => E α ω) → Function.Injective (fun v => reduceModPrime (N v)) → IsUnit β → s * reduceModPrime β = reduceModPrime χ →
    k * MetricCone.norm2 (ζ E a) ^ 2 - (mass2 n κ (fun j => a (α, j)) - mass2 n κ fun j => a (γ, j)) - e ≤
      MetricCone.pairing2 (projectiveInterp p (fun v => embedAlgClosure (reduceModPrime (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (embedAlgClosure s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

def windowBand {W : PrimeCoordinates.ResidueClosureModel p} {n η Λ} (𝒥 : PrimeCoordinates.WeightedLevelCombination W n η Λ) : PrimePowerCombination W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2) * (PrimeCoordinates.lo η q.2.1).toNNReal

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
