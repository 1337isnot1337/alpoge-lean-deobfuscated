/- Reading edition
Defines data for exceptional abc triples, including power factorizations of a, b, c,
seven-coordinate height vectors and lists of lattice constraint pairs built from these
factorizations and parameter positivity conditions.
-/

module

public import P.CoordinateModels.P.PrimeLatticeDistanceConstraintsPart2
public import P.Auxiliary.S.SignTableDiagonalApproxHardness
public import P.Auxiliary.A.AbcConjectureStatement

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm

abbrev withDimension (R : GrowthScale) (n : ℕ) : GrowthScale := { R with n := n }

structure errorSubspace (R : GrowthScale) (δ : ℝ) (a b c : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i ∧ a i < b i
  add : ∀ i, a i + b i = c i
  wittAdditionPullback : ∀ i, Nat.Coprime (a i) (b i)
  scale : ∀ i, R.J i = 2 * Real.log (c i)
  log_radical_le : ∀ i, Real.log (UniqueFactorizationMonoid.radical (a i * b i * c i) : ℕ) ≤ (1 - δ) * Real.log (c i)

structure PowerFactorization (R : GrowthScale) (r₀ : ℕ) (a b c : ℕ → ℕ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  v : ι → Fin 3
  e : ι → ℕ
  u : ι → ℕ → ℕ
  u' : ι → ℕ → ℕ
  he : ∀ f, 1 ≤ e f ∧ e f ≤ r₀ ^ 2
  eq : ∀ f i, ![a, b, c] (v f) i = u f i ^ e f * u' f i
  ok : ∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 < (Place2.fin (u f)).depth R
  hDisjoint7 : Pairwise fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f'))

attribute [instance] PowerFactorization.fin

def EstimateParameters.τ (k : EstimateParameters) : Fin 7 → ℝ≥0 := ![k.alpha, k.exponent9, k.alpha, k.exponent9, 1, 1, 3 / 2]

section Points
variable (a b c : ℕ → ℕ)
def z₁ : CoordinateFamily IntegerSequence := ![constantLift a, constantLift b, 0, 0, 0, 0, 0]
def z₂ : CoordinateFamily IntegerSequence := ![constantLift a, constantLift b, constantLift a, constantLift b, 0, 0, 0]
def alternatingTailWittFamily (u u' : ℕ → ℕ) : CoordinateFamily IntegerSequence := ![constantLift a, constantLift b, 0, 0, constantLift u, constantLift u', constantLift u]
def repeatedPairWittFamily (u : ℕ → ℕ) : CoordinateFamily IntegerSequence := ![constantLift a, constantLift b, constantLift a, constantLift b, 0, 0, constantLift u]
end Points

abbrev ConstraintPair (V : Type) := LatticeExpression (Constraint V) × LatticeExpression (Constraint V)

namespace EstimateParameters
variable (k : EstimateParameters) {R : GrowthScale} {a b c : ℕ → ℕ}
def S₁ (a b : ℕ → ℕ) : LatticeExpression (Constraint (CoordinateFamily IntegerSequence)) := .atom (.t (z₁ a b) one2 (3 * k.θ))
def S₂ (a b : ℕ → ℕ) : LatticeExpression (Constraint (CoordinateFamily IntegerSequence)) := .atom (.t (z₂ a b) Finset.univ k.θ)
def factorConstraints (F : PowerFactorization R k.r₀ a b c) (f : F.ι) : List (ConstraintPair (CoordinateFamily IntegerSequence)) :=
  let z := alternatingTailWittFamily a b (F.u f) (F.u' f)
  [(k.S₁ a b, .atom (.t z one2 (3 * k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z one2 (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))),
    (.atom (.t z one2 (3 * k.θ + k.θ)), .atom (.t z {6} (3 * k.θ + k.θ)))]
def termConstraints (a b c : ℕ → ℕ) (v : Fin 3) : List (ConstraintPair (CoordinateFamily IntegerSequence)) :=
  let z := repeatedPairWittFamily a b (![a, b, c] v)
  [(k.S₂ a b, .atom (.t z Finset.univ (k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t (z₁ a b) one2 (k.θ + k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), up _ (k.d v)),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t z {6} (k.θ + k.θ)))]
open Classical in
def auxiliaryConstraintPairs (F : PowerFactorization R k.r₀ a b c) : List (ConstraintPair (CoordinateFamily IntegerSequence)) :=
  ((Finset.univ.filter fun f => 0 < k.g (F.e f)).toList.flatMap (k.factorConstraints F)) ++ k.termConstraints a b c 1 ++ k.termConstraints a b c 2
def mainConstraintPair (a b : ℕ → ℕ) : ConstraintPair (CoordinateFamily IntegerSequence) := (k.S₂ a b, up _ k.k₂)
structure ValidParams : Prop where
  θ : 0 < k.θ
  alpha : 0 < k.alpha ∧ k.alpha ≤ 1
  exponent9 : 1 / 2 < k.exponent9 ∧ k.exponent9 ≤ 1
  γ₁ : 0 ≤ k.γ₁
  γ₂ : 0 ≤ k.γ₂ ∧ k.γ₂ < k.g₂
end EstimateParameters

def Constraint.IsAdmissibleExtension (R : GrowthScale) (τ : Fin 7 → ℝ≥0) : Constraint (CoordinateFamily IntegerSequence) → Prop
  | .t z _ _ => CoordinateModels.IsAdmissibleExtension R τ z
  | .c _ _ => True

def LatticeModel.ev {X : ExponentVector} {R : GrowthScale} {τ} (W : LatticeModel X R τ) (s : InfiniteDepthScaling) (x : LatticeExpression (Constraint (CoordinateFamily IntegerSequence))) : W.𝔏 :=
  (x.compose_sum (s.S R.n)).eval W.val

end AuxiliaryTheory.CoordinateModels
