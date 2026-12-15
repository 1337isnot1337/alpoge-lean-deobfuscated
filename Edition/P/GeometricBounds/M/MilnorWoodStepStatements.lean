/- Reading edition
States the intermediate claims about words acting on vertices via symmetric-pair
labellings, such as transitivity, closedness lifting, adaptedness descent, invariant shift
cocycles and nonempty monodromy data, each phrased as a standalone proposition.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

noncomputable section

open Set Filter Equiv

namespace ArithmeticCore.MilnorWood2.StepBounds
open Order Monodromy

section
variable {d D : ℕ} {V : Type} [DecidableEq V]

def IsFullPowerTransitive (ε : Fin d → Sym2 V) : Prop := ∀ v w, ∃ n : ℕ, walkEndpoint ε v (subsetWord .univ ^ n) = w

def IsDiagonalExtension (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V) : Prop :=
  (∀ i, ε' (j i) = ε i ∧ ¬(ε i).IsDiag) ∧ ∀ p ∉ range j, (ε' p).IsDiag

end

def ForallDiagonalPadding (P : ∀ {d D : ℕ} {V : Type} [DecidableEq V],
    (Fin (d + 2) ↪o Fin (D + 2)) → (Fin (d + 2) → Sym2 V) → (Fin (D + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d D : ℕ) (V : Type) [DecidableEq V] [Fintype V] (j : Fin (d + 2) ↪o Fin (D + 2)) (ε : Fin (d + 2) → Sym2 V) ε',
    IsDiagonalExtension j ε ε' → P j ε ε'

def ProjectionSectionCompatible : Prop := ForallDiagonalPadding fun {d D _} _ j ε ε' => ∃ (π : Order.InvolutionGroup (D + 2) →* Order.InvolutionGroup (d + 2))
  (σ : Order.InvolutionGroup (d + 2) →* Order.InvolutionGroup (D + 2)), (∀ i, π (gen (j i)) = gen i ∧ σ (gen i) = gen (j i)) ∧
  (∀ p ∉ range j, π (gen p) = 1) ∧ (∀ S, π (subsetWord S) = subsetWord {i | j i ∈ S}) ∧ ∀ v,
    (∀ g, walkEndpoint ε v (π g) = walkEndpoint ε' v g ∧ exists_conjugating ε v (π g) = π (exists_conjugating ε' v g)) ∧
    ∀ g, walkEndpoint ε' v (σ g) = walkEndpoint ε v g ∧ exists_conjugating ε' v (σ g) = σ (exists_conjugating ε v g)

def FixedPointTrivialHolonomy : Prop := ForAllEdgeLabelings fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → IsPeriodic2 ε S v → ∀ g ∈ sub2 S, walkEndpoint ε v g = v → exists_conjugating ε v g = 1

def ClosedLiftsToExtension : Prop := ForallDiagonalPadding fun j ε ε' => ∀ S, (∀ v, IsPeriodic2 ε {i | j i ∈ S} v) →
  (∀ p ∈ S, ∀ q ∈ S, p ∉ range j → q ∉ range j → ∀ v ∈ ε' p, ∀ g ∈ sub2 S, walkEndpoint ε' v g ∈ ε' q → p = q) → ∀ v, IsPeriodic2 ε' S v

def TwoLoopsNotClosed : Prop := ForAllEdgeLabelings fun ε => ∀ S v, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ε p = s(v, v) → ε q = s(v, v) → ¬IsPeriodic2 ε S v

def NonAdaptedDescends : Prop := ForallDiagonalPadding fun j ε ε' => ∀ (col : _ → ℕ) v, IsFullPowerTransitive ε → ¬IsPeriodic2 ε .univ v → Monotone col →
  (∀ n t : ℕ, ¬NotInPowerOrbit ε' .univ v (subsetWord .univ ^ n * subsetWord {p | col p ≤ t})) →
    (∀ n t : ℕ, ¬NotInPowerOrbit ε .univ v (subsetWord .univ ^ n * subsetWord {i | col (j i) ≤ t})) ∧
      ∀ p ∉ range j, ∃ w, ¬IsPeriodic2 ε {i | col (j i) = col p} w

def ExistsAdaptedOfNotClosed : Prop := ForAllEdgeLabelings fun ε => ∀ S v, ¬IsPeriodic2 ε S v → ∃ g ∈ sub2 S, NotInPowerOrbit ε S v g

def ColorTwistFixedImpliesClosed : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.InvolutionGroup (d + 2))) (l : List (MulAut (Order.InvolutionGroup (d + 2)))), 0 < m →
  (Fintype.card V).factorial ∣ m → Monotone col → isColorTwist col m φ → (∀ ψ ∈ l, ∃ col', Monotone col' ∧ isColorTwist col' m ψ) →
    FixesLifts (l.prod * φ) ε → ∀ i v, IsPeriodic2 ε (colorClass col i) v

def GoodApproxAffineCompatible : Prop := ForAllEdgeLabelings fun ε => ∀ π φ ε', IsPermutationLift π φ → (∀ v i, walkEndpoint ε' v (φ (gen i)) = edgeSwap (ε i) v) →
  (∀ i, (ε i).IsDiag → ∀ v ∈ ε i, exists_conjugating ε' v (φ (gen i)) ≠ 1) → IsLabelingIsomorphism φ ε ε'

def ExistsInvariantShiftCocycle : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  IsFullPowerTransitive ε → ∃ c : {t // exists_conjugating ε v t = t ∧ NotInPowerOrbit ε .univ v t} → {t // exists_conjugating ε v t = t ∧ NotInPowerOrbit ε .univ v t} → ℝ, OrderKernel c ∧
    (∀ s t t', t'.1 = exists_conjugating ε v ((subsetWord .univ ^ Fintype.card V)⁻¹ * t.1 * subsetWord .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, IsLabelingIsomorphism φ ε ε → ∀ s t s' t', s'.1 = exists_conjugating ε v (φ s.1) → t'.1 = exists_conjugating ε v (φ t.1) → c s' t' = c s t

def MonodromyDataNonempty : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  IsFullPowerTransitive ε → ¬IsPeriodic2 ε .univ v → Nonempty (MonodromyGroupData ε v)

end ArithmeticCore.MilnorWood2.StepBounds
