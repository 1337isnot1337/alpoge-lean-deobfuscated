/- Reading edition
Encode partitions of configurations as equivalence relations. Use the entropy of
a path of partitions to define its quantiles. State the axioms on functionals of
schemes of paths, including the prime defects and the Gaussian pairing law.
-/

module

public import Mathlib

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

namespace AuxiliaryTheory

class SizedIndex (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def BinaryIndex : Type := ℕ
instance : DecidableEq BinaryIndex := inferInstanceAs (DecidableEq ℕ)
instance : SizedIndex BinaryIndex := ⟨fun _ => 2, fun _ => le_rfl⟩

def CoordSlot : Type := ℕ × ℕ
instance : DecidableEq CoordSlot := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : SizedIndex CoordSlot := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [SizedIndex N] [DecidableEq N]

abbrev Config : Type := (n : N) → Fin (SizedIndex.size n)

abbrev ConfigPartition : Type := Setoid (Config N)

variable {N}

instance (n : N) : NeZero (SizedIndex.size n) := ⟨by have := SizedIndex.two_le n; omega⟩

def agreeOn (I : Finset N) : ConfigPartition N := Setoid.ker fun (ω : Config N) (n : I) => ω n

def agreeOff (I : Finset N) : ConfigPartition N := Setoid.ker fun (ω : Config N) (n : {n // n ∉ I}) => ω n

def ConfigPartition.DependsOnlyOn (Y : ConfigPartition N) (I : Finset N) : Prop := agreeOn I ≤ Y

def Renaming (g : Equiv.Perm (Config N)) (I : Finset N) : Prop :=
  (∀ ω, (agreeOff I) (g ω) ω) ∧ ∀ ω ω', (agreeOn I) ω ω' → (agreeOn I) (g ω) (g ω')

def IsLocalRenaming (g : Equiv.Perm (Config N)) : Prop := ∃ I, Renaming g I

def ConfigPartition.move (g : Equiv.Perm (Config N)) (Y : ConfigPartition N) : ConfigPartition N := Setoid.comap g.symm Y

def extend2 (I : Finset N) (a : (n : I) → Fin (SizedIndex.size (n : N))) : Config N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
noncomputable def partitionEntropy (I : Finset N) (Y : ConfigPartition N) : ℝ :=
  𝔼 a : (n : I) → Fin (SizedIndex.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (SizedIndex.size (n : N)) =>
      Y (extend2 I a) (extend2 I b)) : ℝ)

abbrev PartitionPath (N : Type) [SizedIndex N] : Type := ℝ → Setoid ((n : N) → Fin (SizedIndex.size n))

namespace PartitionPath

def joinAt (x : PartitionPath N) (I : Finset N) (t : ℝ) : ConfigPartition N := x t ⊔ agreeOn I

structure AdaptedTo (x : PartitionPath N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → ConfigPartition.DependsOnlyOn (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.joinAt I t ⊓ agreeOff I

def IsFinitelyAdapted (x : PartitionPath N) : Prop := ∃ I, x.AdaptedTo I
def IsPosAdapted (x : PartitionPath N) : Prop := x.IsFinitelyAdapted ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : ConfigPartition N) : PartitionPath N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
noncomputable def negStep (Y : ConfigPartition N) (I : Finset N) : PartitionPath N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ agreeOff I else ⊤
noncomputable def zeroPath : PartitionPath N := F ⊤
noncomputable def rescaleTime (ξ : ℝ) (x : PartitionPath N) : PartitionPath N := fun t => x (t / ξ)
noncomputable def add (x x' : PartitionPath N) : PartitionPath N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (Config N)) (x : PartitionPath N) : PartitionPath N := fun t => ConfigPartition.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : PartitionPath N) : PartitionPath N :=
  fun t => if t ≤ 0 then x.joinAt I (t - ϱ) ⊓ agreeOff I else x.joinAt I (t - ϱ)

def ComparableOn (I : Finset N) (x x' : PartitionPath N) : Prop :=
  x.AdaptedTo I ∧ x'.AdaptedTo I ∧ ∀ s t, x.joinAt I s ≤ x'.joinAt I t ∨ x'.joinAt I t ≤ x.joinAt I s

noncomputable def entropyQuantile (x : PartitionPath N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ partitionEntropy I (x.joinAt I t)}

noncomputable def quantileInner (I : Finset N) (x x' : PartitionPath N) : ℝ :=
  ∫ h in (0 : ℝ)..partitionEntropy I (agreeOn I), x.entropyQuantile I h * x'.entropyQuantile I h

noncomputable def quantileDist (I : Finset N) (x x' : PartitionPath N) : ℝ :=
  √(∫ h in (0 : ℝ)..partitionEntropy I (agreeOn I), (x.entropyQuantile I h - x'.entropyQuantile I h) ^ 2)

end PartitionPath

structure PathScheme (N : Type) [SizedIndex N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → PartitionPath N
  β : κ → ℝ

namespace PathScheme
variable {ρ κ ρ' κ' : Type}

def IsStandard [DecidableEq ρ] (Q : PartitionPath N → Prop) (s : PathScheme N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def AllPathsAdaptedTo (s : PathScheme N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).AdaptedTo I

def glueWith (s : PathScheme N ρ κ) (u : Matrix ρ κ' ℤ) (s' : PathScheme N ρ' κ') : PathScheme N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def directSum (s : PathScheme N ρ κ) (s' : PathScheme N ρ' κ') : PathScheme N (ρ ⊕ ρ') (κ ⊕ κ') := s.glueWith 0 s'

def diagonal [DecidableEq ρ] (x : ρ → PartitionPath N) (β : ρ → ℝ) : PathScheme N ρ ρ := ⟨1, x, β⟩

def mapPaths (f : PartitionPath N → PartitionPath N) (s : PathScheme N ρ κ) : PathScheme N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩

def withShifts (s : PathScheme N ρ κ) (β : κ → ℝ) : PathScheme N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def rescaleTime (ξ : ℝ) (s : PathScheme N ρ κ) : PathScheme N ρ κ :=
  ⟨s.v, fun i => (s.x i).rescaleTime ξ, fun i => ξ * s.β i⟩

def scaleColumn [DecidableEq κ] (s : PathScheme N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : PathScheme N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i' + c else s.β i'⟩

def pairOfPaths (x x' : PartitionPath N) (ϑ : ℝ) : PathScheme N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩

end PathScheme

abbrev Functional (N : Type) [SizedIndex N] : Type 1 := ∀ {ρ κ : Type}, PathScheme N ρ κ → ℝ

structure IsTransport {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

noncomputable def transportEntropy {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

def IsSubgradient {ρ κ : Type} [Fintype κ] (J : Functional N) (s : PathScheme N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.withShifts β)

structure IsAdmissibleFunctional (Q : PartitionPath N → Prop) (f : Functional N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : PathScheme N ρ κ) (s' : PathScheme N ρ' κ'), s.IsStandard Q → s'.IsStandard Q →
    f (s.directSum s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → PartitionPath N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (PathScheme.diagonal x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : PathScheme N ρ κ) (s' : PathScheme N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.IsStandard Q → s'.IsStandard Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  sum_le_glue : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : PathScheme N ρ κ) (u : Matrix ρ κ' ℤ) (s' : PathScheme N ρ' κ'), s.IsStandard Q → s'.IsStandard Q →
    (s.glueWith u s').IsStandard Q → f (s.directSum s') ≤ f (s.glueWith u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ)
    (g : Equiv.Perm (Config N)), s.IsStandard Q → IsLocalRenaming g → f (s.mapPaths (PartitionPath.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ) (I I' : Finset N)
    (x' : PartitionPath N), s.IsStandard Q → s.AllPathsAdaptedTo I → Q x' → x'.AdaptedTo I' → Disjoint I I' →
    f (s.mapPaths fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ) (c : ℝ),
    s.IsStandard Q → f (s.withShifts fun i => s.β i + c) = f s + Fintype.card ρ * c

structure PrimeDefects (Q : PartitionPath N → Prop) (J : Functional N) (Δ : ℕ → Functional N) : Prop where
  prime_functional_axioms : ∀ ℓ, ℓ.Prime → IsAdmissibleFunctional Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : PathScheme N ρ κ) (i : κ), s.IsStandard Q → (s.scaleColumn i ℓ 1).IsStandard Q → Δ ℓ (s.scaleColumn i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ),
    s.IsStandard Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ), s.IsStandard Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, IsSubgradient J s sh ∧ IsTransport s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ transportEntropy s.v w + ε

noncomputable def gaussianHinge (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

structure IsPartitionModel (Q : PartitionPath N → Prop) (J : Functional N) (Δ : ℕ → Functional N) : Prop where
  functional_axioms : IsAdmissibleFunctional Q J
  primeDefects : PrimeDefects Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : PathScheme N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.IsStandard Q → (s.scaleColumn i q 0).IsStandard Q → J (s.scaleColumn i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ) (ξ : ℝ), 0 < ξ →
    s.IsStandard Q → J (s.rescaleTime ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ), s.IsStandard Q →
    ConvexOn ℝ Set.univ fun β => J (s.withShifts β)
  pair : ∀ (I : Finset N) (x x' : PartitionPath N) (ϑ : ℝ), Q x → Q x' → PartitionPath.ComparableOn I x x' →
    J (PathScheme.pairOfPaths x x' ϑ) = ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ

noncomputable def gaussianQuadrant (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end AuxiliaryTheory
