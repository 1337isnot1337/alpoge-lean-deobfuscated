/- Reading edition
Defines kernel inequalities, signed transition counts on reduced words in involutions,
permutation lifts, and residual group actions used to construct covering spaces.
-/

import Mathlib

noncomputable section

open Set Filter Topology Equiv

namespace ArithmeticCore.MilnorWood2.Order

def cyclicSum {T : Type} (c : T → T → ℝ) (r s t : T) : ℝ := c r s + c s t + c t r

def HasFiniteKernelAreaBound {T : Type} (c : T → T → ℝ) : Prop := ∀ (k : ℕ) (x : Fin k → T) (v : Fin k → ℂ), ∑ i, v i = 0 →
  4 * Real.pi * |∑ i, ∑ j, c (x i) (x j) * (v i).re * (v j).im| ≤ (∑ i, ‖v i‖) ^ 2

structure OrderKernel {T : Type} (c : T → T → ℝ) : Prop where
  anti : ∀ s t, c s t = -c t s
  bound : ∀ r s t, |cyclicSum c r s t| ≤ 1 / 2
  lowDegreePacking : HasFiniteKernelAreaBound c

def PolygonIsoperimetricInequality : Prop := ∀ (k : ℕ) (v : Fin k → ℂ), ∑ i, v i = 0 →
  2 * Real.pi * |∑ j, ∑ i with i < j, (star (v i) * v j).im| ≤ (∑ i, ‖v i‖) ^ 2

def OrderedShiftKernelExistence : Prop := ∀ (T : Type) [LinearOrder T] (z : T ≃o T), (∀ s t, ∃ n : ℕ, t < z^[n] s) →
  ∃ c : T → T → ℝ, OrderKernel c ∧ (∀ s t, c s (z t) = c s t + 1) ∧
    ∀ g : T → T, StrictMono g → (∀ t, g (z t) = z (g t)) → ∀ s t, c (g s) (g t) = c s t

def weightDefect {Γ : Type} [Group Γ] (W : Γ → ℤ) (g h : Γ) : ℤ := W g + W (g⁻¹ * h) - W h

structure CofinalWeight {Γ : Type} [Group Γ] (W : Γ → ℤ) (δ : Γ) : Prop where
  inv : ∀ g, W g⁻¹ = -W g
  unit : ∀ g h, g ≠ 1 → h ≠ 1 → g ≠ h → weightDefect W g h = 1 ∨ weightDefect W g h = -1
  least : ∀ g, g ≠ 1 → g ≠ δ → weightDefect W δ g = 1
  normalBranch : ∀ g ∉ Subgroup.zpowers δ, ∀ h ∉ Subgroup.zpowers δ, ∃ n : ℕ, weightDefect W (δ ^ n * g) h = 1

def ConjugationShiftKernelExistence : Prop := ∀ (Γ : Type) [Group Γ] (W : Γ → ℤ) (δ : Γ), CofinalWeight W δ →
  ∃ c : {g // g ∉ Subgroup.zpowers δ} → {g // g ∉ Subgroup.zpowers δ} → ℝ, OrderKernel c ∧
    (∀ s t t', t'.1 = δ⁻¹ * t.1 * δ → c s t' = c s t + 1) ∧ ∀ φ : MulAut Γ, φ δ = δ → (∀ g, W (φ g) = W g) →
      ∀ s t s' t', s'.1 = φ s.1 → t'.1 = φ t.1 → c s' t' = c s t

abbrev InvolutionGroup (d : ℕ) : Type := PresentedGroup (range fun i : Fin d => FreeGroup.of i * FreeGroup.of i)

variable {d : ℕ}

def gen (i : Fin d) : InvolutionGroup d := PresentedGroup.of i

def wordProduct2 (l : List (Fin d)) : InvolutionGroup d := (l.map gen).prod

def IsReducedWord (l : List (Fin d)) : Prop := l.IsChain (· ≠ ·)

def exists_power_series_correction : Option (Fin d) → Option (Fin d) → ℤ
  | some a, some b => Int.sign (((b : ℕ) : ℤ) - (a : ℕ))
  | _, _ => 0

def wordWeight : List (Fin d) → ℤ
  | a :: b :: l => exists_power_series_correction (some a) (some b) + wordWeight (b :: l)
  | _ => 0

def reducedWordWeight (g : InvolutionGroup d) : ℤ := wordWeight (Classical.epsilon fun l => IsReducedWord l ∧ wordProduct2 l = g)

def subsetWord (P : Finset (Fin d)) : InvolutionGroup d := wordProduct2 ((List.finRange d).filter (· ∈ P))

def UniqueNormalization : Prop := ∀ (d : ℕ) (g : InvolutionGroup d), ∃! l, IsReducedWord l ∧ wordProduct2 l = g

def ReducedWordWeightProperties : Prop := ∀ d : ℕ, (∀ l : List (Fin d), IsReducedWord l → reducedWordWeight (wordProduct2 l) = wordWeight l) ∧
  (∀ u v : List (Fin d), wordWeight (u ++ v) = wordWeight u + exists_power_series_correction u.getLast? v.head? + wordWeight v) ∧
  (∀ g : InvolutionGroup d, reducedWordWeight g⁻¹ = -reducedWordWeight g) ∧
  (∀ l l' : List (Fin d), ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a) ∧
  ∀ u v w : List (Fin d), IsReducedWord (u ++ v) → IsReducedWord (u ++ w) → (∀ a, v.head? = some a → w.head? ≠ some a) →
    weightDefect reducedWordWeight (wordProduct2 (u ++ v)) (wordProduct2 (u ++ w)) =
      exists_power_series_correction u.getLast? v.head? + exists_power_series_correction v.head? w.head? - exists_power_series_correction u.getLast? w.head?

def FullWordPowerCofinality : Prop := ∀ (d : ℕ) (g : InvolutionGroup (d + 2)), ∀ h ∉ Subgroup.zpowers (subsetWord (d := d + 2) Finset.univ),
  ∃ n : ℕ, weightDefect reducedWordWeight (subsetWord Finset.univ ^ n * g) h = 1

def ReducedWordCofinalWeight : Prop := ∀ d : ℕ, CofinalWeight (reducedWordWeight (d := d + 2)) (subsetWord Finset.univ)

def SubsetWordProperties : Prop := ∀ (d : ℕ) (P : Finset (Fin d)),
  (P.Nonempty → P ≠ Finset.univ → subsetWord P ∉ Subgroup.zpowers (subsetWord (d := d) Finset.univ)) ∧
  ((∀ p ∈ P, ∀ q ∉ P, p < q) → subsetWord Finset.univ = subsetWord P * subsetWord Pᶜ)

def IsAdjacentSwapLift (a b : Fin d) (φ : MulAut (InvolutionGroup d)) : Prop := (b : ℕ) = a + 1 ∧ φ (gen a) = gen b ∧
  φ (gen b) = gen b * gen a * gen b ∧ ∀ i, i ≠ a → i ≠ b → φ (gen i) = gen i

def IsPermutationLift (π : Perm (Fin d)) (φ : MulAut (InvolutionGroup d)) : Prop := ∀ p, φ (gen p) =
  (subsetWord {q | π p < q ∧ π⁻¹ q < p})⁻¹ * gen (π p) * subsetWord {q | π p < q ∧ π⁻¹ q < p}

def AdjacentSwapLiftProperties : Prop := ∀ (d : ℕ) (a b : Fin d), ((b : ℕ) = a + 1 → ∃ φ, IsAdjacentSwapLift a b φ) ∧ ∀ φ, IsAdjacentSwapLift a b φ →
  (∀ P : Finset (Fin d), (b ∈ P → a ∈ P) → φ (subsetWord P) = subsetWord (P.map (swap a b).toEmbedding)) ∧
  ∀ π ψ, π⁻¹ a < π⁻¹ b → IsPermutationLift π ψ → IsPermutationLift (swap a b * π) (φ * ψ)

def AdjacentLiftPreservesWeight : Prop := ∀ (d : ℕ) (a b : Fin d) (φ : MulAut (InvolutionGroup d)), IsAdjacentSwapLift a b φ → ∀ g, reducedWordWeight (φ g) = reducedWordWeight g

def AdjacentInversionInduction : Prop := ∀ (d : ℕ) (P : Perm (Fin d) → Prop), P 1 →
  (∀ (π : Perm (Fin d)) (a b : Fin d), (b : ℕ) = a + 1 → π⁻¹ a < π⁻¹ b → P π → P (swap a b * π)) → ∀ π, P π

def PreservesInversions (π π' : Perm (Fin d)) : Prop := ∀ p q, p < q → π q < π p → π' (π q) < π' (π p)

def CompatiblePermutationLifts : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (InvolutionGroup d),
  (∀ π π', PreservesInversions π π' → lift (π' * π) = lift π' * lift π) ∧ (∀ π g, reducedWordWeight (lift π g) = reducedWordWeight g) ∧
  ∀ (π : Perm (Fin d)) (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
    lift π (subsetWord P) = subsetWord (P.map π.toEmbedding)

def IsResidualSequence {G : Type} [Group G] (N : ℕ → Subgroup G) : Prop :=
  (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ g ≠ (1 : G), ∀ᶠ j in atTop, g ∉ N j

def AutomorphismResidualSequence : Prop := ∀ d : ℕ, ∃ N : ℕ → Subgroup (MulAut (InvolutionGroup d)), IsResidualSequence N

structure PermutationLiftSystem (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : IsResidualSequence N
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  orderLaws : OrderKernel c
  compose2 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  z : Perm T
  equivariant2 : ∀ (g : G) t, z (g • t) = g • z t
  shiftLaw : ∀ s t, c s (z t) = c s t + 1
  lift : Perm (Fin d) → G
  lift_mul : ∀ π π', PreservesInversions π π' → lift (π' * π) = lift π' * lift π
  low : Finset (Fin d) → T
  high : Finset (Fin d) → T
  lift_low : ∀ P : Finset (Fin d), P.Nonempty → P ≠ Finset.univ →
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π • low P = low (P.map π.toEmbedding)) ∧
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, p < q → π p < π q) → lift π • high P = high (P.map π.toEmbedding)) ∧
    ((∀ p ∈ P, ∀ q ∉ P, q < p) → high P = low P) ∧ ((∀ p ∈ P, ∀ q ∉ P, p < q) → high P = z (low P))

attribute [instance] PermutationLiftSystem.grp PermutationLiftSystem.act

def PermutationLiftSystemExistence : Prop := ∀ d : ℕ, Nonempty (PermutationLiftSystem (d + 2))

def HasWeightedTransitions {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G) : Prop :=
  (∀ x, K x x = 1) ∧ ∀ x, ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'

def LocalTransportCoverExistence : Prop := ∀ (B G F : Type) [TopologicalSpace B] [Group G] [MulAction G F] [Nonempty F]
  (K : B → B → G), HasWeightedTransitions K → ∃ t : TopologicalSpace (B × F), @IsCoveringMap (B × F) B t _ Prod.fst ∧
    ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)

end ArithmeticCore.MilnorWood2.Order
