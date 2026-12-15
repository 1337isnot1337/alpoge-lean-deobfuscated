/- Reading edition
Defines edge reflections, word traces, vertex actions and retractions, then formulates
compatibility, cycle counting, colored twists and ordered group existence conditions.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Equiv

namespace ArithmeticCore.MilnorWood2.Monodromy
open Order

variable {d : ℕ} {V : Type} [DecidableEq V]

def edgeSwap (e : Sym2 V) : Perm V := Sym2.lift ⟨fun p q => swap p q, swap_comm⟩ e

def walkTrace (ε : Fin d → Sym2 V) : V → List (Fin d) → V × List (Fin d)
  | v, [] => (v, [])
  | v, i :: l => if v ∈ ε i then ((walkTrace ε (edgeSwap (ε i) v) l).1, i :: (walkTrace ε (edgeSwap (ε i) v) l).2) else walkTrace ε v l

def normalFormWord (g : Order.InvolutionGroup d) : List (Fin d) := Classical.epsilon fun l => IsReducedWord l ∧ wordProduct2 l = g

def walkEndpoint (ε : Fin d → Sym2 V) (v : V) (g : Order.InvolutionGroup d) : V := (walkTrace ε v (normalFormWord g)).1

def exists_conjugating (ε : Fin d → Sym2 V) (v : V) (g : Order.InvolutionGroup d) : Order.InvolutionGroup d := wordProduct2 (walkTrace ε v (normalFormWord g)).2

def sub2 (S : Finset (Fin d)) : Subgroup (Order.InvolutionGroup d) := Subgroup.closure (gen '' S)

def NotInPowerOrbit (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (g : Order.InvolutionGroup d) : Prop :=
  ∀ n : ℤ, exists_conjugating ε v g ≠ exists_conjugating ε v (subsetWord S ^ n)

def IsPeriodic2 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) : Prop := ∃ n : ℕ, 0 < n ∧ exists_conjugating ε v (subsetWord S ^ n) = 1

def coxeterCycleCount (ε : Fin d → Sym2 V) (S : Finset (Fin d)) : ℕ := Nat.card (Quot fun v w => walkEndpoint ε v (subsetWord S) = w)

def IsLabelingIsomorphism (φ : MulAut (Order.InvolutionGroup d)) (ε ε' : Fin d → Sym2 V) : Prop := φ (subsetWord .univ) = subsetWord .univ ∧ ∀ v g,
  walkEndpoint ε' v (φ g) = walkEndpoint ε v g ∧ (exists_conjugating ε' v (φ g) = 1 ↔ exists_conjugating ε v g = 1) ∧
    ∀ h, weightDefect reducedWordWeight (exists_conjugating ε' v (φ g)) (exists_conjugating ε' v (φ h)) = weightDefect reducedWordWeight (exists_conjugating ε v g) (exists_conjugating ε v h)

def FixesLifts (φ : MulAut (Order.InvolutionGroup d)) (ε : Fin d → Sym2 V) : Prop := ∀ v g, exists_conjugating ε v (φ g) = exists_conjugating ε v g

def colorClass (col : Fin d → ℕ) (i : Fin d) : Finset (Fin d) := {j | col j = col i}

def isColorTwist (col : Fin d → ℕ) (m : ℕ) (φ : MulAut (Order.InvolutionGroup d)) : Prop :=
  ∀ i, φ (gen i) = (subsetWord (colorClass col i) ^ m)⁻¹ * gen i * subsetWord (colorClass col i) ^ m

def isTransitiveLoopless (ε : Fin d → Sym2 V) : Prop := (∀ i, ¬(ε i).IsDiag) ∧ ∀ v w, ∃ n : ℕ, walkEndpoint ε v (subsetWord .univ ^ n) = w

def ForAllEdgeLabelings (P : ∀ {d : ℕ} {V : Type} [DecidableEq V] [Fintype V], (Fin (d + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V), P ε

def wordActionLaws : Prop := ForAllEdgeLabelings fun {_ V} _ _ ε => ∀ v,
  (∀ l, walkEndpoint ε v (wordProduct2 l) = (walkTrace ε v l).1 ∧ exists_conjugating ε v (wordProduct2 l) = wordProduct2 (walkTrace ε v l).2) ∧
  walkEndpoint ε v 1 = v ∧ exists_conjugating ε v 1 = 1 ∧
  (∀ i, walkEndpoint ε v (gen i) = edgeSwap (ε i) v ∧ exists_conjugating ε v (gen i) = if v ∈ ε i then gen i else 1) ∧ ∀ g,
    (∀ h, walkEndpoint ε v (g * h) = walkEndpoint ε (walkEndpoint ε v g) h ∧ exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) h) ∧
    walkEndpoint ε v (exists_conjugating ε v g) = walkEndpoint ε v g ∧ exists_conjugating ε v (exists_conjugating ε v g) = exists_conjugating ε v g ∧
    (walkTrace ε v (normalFormWord (exists_conjugating ε v g))).2 = normalFormWord (exists_conjugating ε v g) ∧ walkEndpoint ε v (g ^ (Fintype.card V).factorial) = v ∧
    ∀ S, g ∈ sub2 S → exists_conjugating ε v g ∈ sub2 S ∧ ∀ i ∈ normalFormWord g, i ∈ S

def ConjugacyGroupoidLaws : Prop := ForAllEdgeLabelings fun ε => IsLabelingIsomorphism 1 ε ε ∧
  (∀ φ ε', IsLabelingIsomorphism φ ε ε' → IsLabelingIsomorphism φ⁻¹ ε' ε ∧ (∀ ψ ε'', IsLabelingIsomorphism ψ ε' ε'' → IsLabelingIsomorphism (ψ * φ) ε ε'') ∧
    ∀ v g, (∀ h, exists_conjugating ε' v (φ g) = exists_conjugating ε' v (φ h) ↔ exists_conjugating ε v g = exists_conjugating ε v h) ∧ (NotInPowerOrbit ε' .univ v (φ g) ↔ NotInPowerOrbit ε .univ v g)) ∧
  ∀ ε', (∀ i, ¬(ε i).IsDiag) → (∀ i, edgeSwap (ε' i) = edgeSwap (ε i)) → ε' = ε

def adjacentPairWeightChange : Prop := ForAllEdgeLabelings fun ε => ∀ a b φ ε', IsAdjacentSwapLift a b φ → ε' b = ε a → ε' a = (ε b).map (edgeSwap (ε a)) →
  ∃ u : _ → ℤ, ∀ v, ∀ g ∈ sub2 {a, b}, walkEndpoint ε' v (φ g) = walkEndpoint ε v g ∧ (exists_conjugating ε' v (φ g) = 1 ↔ exists_conjugating ε v g = 1) ∧
    reducedWordWeight (exists_conjugating ε' v (φ g)) = reducedWordWeight (exists_conjugating ε v g) + u (walkEndpoint ε v g) - u v

def adjacentSwapCompatibility : Prop := ForAllEdgeLabelings fun ε => ∀ a b φ ε', IsAdjacentSwapLift a b φ → ε' b = ε a → ε' a = (ε b).map (edgeSwap (ε a)) →
  (∀ i, i ≠ a → i ≠ b → ε' i = ε i) → IsLabelingIsomorphism φ ε ε'

def permutationLiftCompatibility : Prop := ForAllEdgeLabelings fun ε => ∀ π φ ε', IsPermutationLift π φ → (∀ i, ¬(ε i).IsDiag) →
  (∀ v i, walkEndpoint ε' v (φ (gen i)) = edgeSwap (ε i) v) → IsLabelingIsomorphism φ ε ε'

def StepWeightPositivity : Prop := ForAllEdgeLabelings fun ε => ∀ S v, ∀ h ∈ sub2 S, exists_conjugating ε v h ≠ 1 → exists_conjugating ε v h ≠ exists_conjugating ε v (subsetWord S) →
  weightDefect reducedWordWeight (exists_conjugating ε v (subsetWord S)) (exists_conjugating ε v h) = 1

def OrbitWeightDichotomy : Prop := ForAllEdgeLabelings fun ε => ∀ S v,
  (¬IsPeriodic2 ε S v → (Function.Injective fun n : ℤ => exists_conjugating ε v (subsetWord S ^ n)) ∧ ∀ m n : ℤ, m < n → 0 < m ∨ n < 0 →
    weightDefect reducedWordWeight (exists_conjugating ε v (subsetWord S ^ m)) (exists_conjugating ε v (subsetWord S ^ n)) = 1) ∧
  ∀ h ∈ sub2 S, NotInPowerOrbit ε S v h → ¬IsPeriodic2 ε S v ∧ ¬IsPeriodic2 ε S (walkEndpoint ε v h) ∧
    (∀ n : ℕ, 0 < n → weightDefect reducedWordWeight (exists_conjugating ε v (subsetWord S ^ n)) (exists_conjugating ε v h) = 1 ∧
      weightDefect reducedWordWeight (exists_conjugating ε v h) (exists_conjugating ε v (h * subsetWord S ^ n)) = 1) ∧
    (∀ g, ∀ᶠ n : ℕ in atTop, weightDefect reducedWordWeight (exists_conjugating ε v (subsetWord S ^ n * g)) (exists_conjugating ε v h) = 1) ∧
    ∀ g ∈ sub2 S, NotInPowerOrbit ε S v g → ∀ (n : ℤ) w, walkEndpoint ε w (subsetWord S ^ n) = v →
      weightDefect reducedWordWeight (exists_conjugating ε w (subsetWord S ^ n * g)) (exists_conjugating ε w (subsetWord S ^ n * h)) = weightDefect reducedWordWeight (exists_conjugating ε v g) (exists_conjugating ε v h)

def adaptedPowerSeparation : Prop := ForAllEdgeLabelings fun ε => ∀ S v, ∀ h ∈ sub2 S, NotInPowerOrbit ε S v h → ∀ r r' : ℕ, 0 < r → walkEndpoint ε v (subsetWord S ^ r) = v →
  exists_conjugating ε v (subsetWord S ^ r * h) ≠ exists_conjugating ε v (h * subsetWord S ^ r')

def cycleCountClosedIff : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V)
  (S : Finset (Fin (d + 2))), (∀ i, ¬(ε i).IsDiag) → (S.card + coxeterCycleCount ε S = Fintype.card V ↔ ∀ v, IsPeriodic2 ε S v)

def closedColorsImplyFixed : Prop := ForAllEdgeLabelings fun ε => ∀ φ col, IsLabelingIsomorphism φ ε ε →
  (∀ i, φ (subsetWord (colorClass col i)) = subsetWord (colorClass col i) ∧ ∀ v, IsPeriodic2 ε (colorClass col i) v) → FixesLifts φ ε

def coxeterTraceLengthLaws : Prop := ForAllEdgeLabelings fun ε => ∀ S, (∀ v (n : ℕ), (∀ j ∈ Icc 1 (n + 1), exists_conjugating ε v (subsetWord S ^ j) ≠ 1) →
    reducedWordWeight (exists_conjugating ε v (subsetWord S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
      ((normalFormWord (exists_conjugating ε (walkEndpoint ε v (subsetWord S ^ j)) (subsetWord S))).length : ℤ) - 2 * n - 1) ∧
  ((∀ i, ¬(ε i).IsDiag) → ∀ A : Finset _, (∀ i ∈ S, ∀ v ∈ A, edgeSwap (ε i) v ∈ A) →
    ∑ v ∈ A, (normalFormWord (exists_conjugating ε v (subsetWord S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i})

def Invariant2 : Prop := ForAllEdgeLabelings fun {d _} _ _ ε => ∀ col v, isTransitiveLoopless ε → Monotone col → ¬IsPeriodic2 ε .univ v →
  (∃ n t : ℕ, NotInPowerOrbit ε .univ v (subsetWord .univ ^ n * subsetWord {j | col j ≤ t})) ∨ ∃ i,
    (∀ j, col j ≠ col i → ∀ w, IsPeriodic2 ε (colorClass col j) w) ∧ (colorClass col i).card + coxeterCycleCount ε (colorClass col i) = d + 3 ∧
      ∀ w, ∀ g ∈ sub2 (colorClass col i), ∃ n : ℕ, walkEndpoint ε w g = walkEndpoint ε w (subsetWord (colorClass col i) ^ n)

def existsAdaptedOfNotClosed : Prop := ForAllEdgeLabelings fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → ¬IsPeriodic2 ε S v → ∃ g ∈ sub2 S, NotInPowerOrbit ε S v g

def colorTwistMonotonicity : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.InvolutionGroup (d + 2))), (Fintype.card V).factorial ∣ m → Monotone col →
  isColorTwist col m φ → ∀ v g, (exists_conjugating ε v (φ g) = 1 ↔ exists_conjugating ε v g = 1) ∧
    (exists_conjugating ε v (φ g) = exists_conjugating ε v g ∨ weightDefect reducedWordWeight (exists_conjugating ε v g) (exists_conjugating ε v (φ g)) = 1)

def MonotoneColoringPeriodicity : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.InvolutionGroup (d + 2))) (l : List (MulAut (Order.InvolutionGroup (d + 2)))), (∀ i, ¬(ε i).IsDiag) →
  0 < m → (Fintype.card V).factorial ∣ m → Monotone col → isColorTwist col m φ →
  (∀ ψ ∈ l, ∃ col', Monotone col' ∧ isColorTwist col' m ψ) → FixesLifts (l.prod * φ) ε → ∀ i v, IsPeriodic2 ε (colorClass col i) v

structure MonodromyGroupData [Fintype V] (ε₀ : Fin d → Sym2 V) (v : V) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : IsResidualSequence N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  orderLaws : OrderKernel c
  compose2 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  κ : (Fin d → Sym2 V) → MulAut (Order.InvolutionGroup d) → (Fin d → Sym2 V) → G
  pt : (Fin d → Sym2 V) → Order.InvolutionGroup d → T
  additionLawsExistIff : ∀ ε, (∃ β, IsLabelingIsomorphism β ε ε₀) →
    (∀ φ ε', IsLabelingIsomorphism φ ε ε' → (∀ ψ ε'', IsLabelingIsomorphism ψ ε' ε'' → κ ε (ψ * φ) ε'' = κ ε' ψ ε'' * κ ε φ ε') ∧
      ∀ g, NotInPowerOrbit ε .univ v g → κ ε φ ε' • pt ε g = pt ε' (φ g)) ∧
    (∀ φ, IsLabelingIsomorphism φ ε ε → (κ ε φ ε = 1 ↔ FixesLifts φ ε)) ∧ ∀ g, NotInPowerOrbit ε .univ v g → ∀ (n : ℤ) s,
      c s (pt ε ((subsetWord .univ ^ (Fintype.card V * n))⁻¹ * g * subsetWord .univ ^ (Fintype.card V * n))) = c s (pt ε g) + n

attribute [instance] MonodromyGroupData.grp MonodromyGroupData.act

def invariantShiftKernelExistence : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  isTransitiveLoopless ε → ∃ c : {t // exists_conjugating ε v t = t ∧ NotInPowerOrbit ε .univ v t} → {t // exists_conjugating ε v t = t ∧ NotInPowerOrbit ε .univ v t} → ℝ, OrderKernel c ∧
    (∀ s t t', t'.1 = exists_conjugating ε v ((subsetWord .univ ^ Fintype.card V)⁻¹ * t.1 * subsetWord .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, IsLabelingIsomorphism φ ε ε → ∀ s t s' t', s'.1 = exists_conjugating ε v (φ s.1) → t'.1 = exists_conjugating ε v (φ t.1) → c s' t' = c s t

def fixedSubgroupResidualSeparation : Prop := ForAllEdgeLabelings fun {d _} _ _ ε => ∀ H : Subgroup (MulAut (Order.InvolutionGroup (d + 2))), (∀ φ ∈ H, IsLabelingIsomorphism φ ε ε) →
  ∃ N : ℕ → Subgroup H, Antitone N ∧ (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ φ : H, FixesLifts φ.1 ε ↔ ∀ j, φ ∈ N j

def monodromyGroupDataExistence : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  isTransitiveLoopless ε → ¬IsPeriodic2 ε .univ v → Nonempty (MonodromyGroupData ε v)

end ArithmeticCore.MilnorWood2.Monodromy
