/- Reading edition
Shows that equivariant, mean-zero, stabilizer-fixed vector families are closed under
products, pairs, nonnegative scaling, pullback along label maps and sums, and packages
each construction as a new graded family.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.ZeroEstimates.C.CenteredFiltrationsAndAdjustedCostBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (w : ZeroEstimates.Setup2)

structure StructuralData (Γ : Type) [Fintype Γ] where
  Y : (SampleDomain → Γ) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, Uniform2 X → (Y X).mean2 = 0
  fix : ∀ X, Uniform2 X → Invariant2 X (Y X)

namespace StructuralData

variable {w}

section Aux

theorem proj_component_compatible {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (α : σ) : isBalancedMap (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

theorem nondegenerate_fst_of_pair {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : SampleDomain → Γ × Δ} (hDataZ : Uniform2 Z) :
    Uniform2 fun o => (Z o).1 :=
  Uniform2.toPaired (E := fun o => (Z o).1) (E' := fun o => (Z o).2) hDataZ

theorem nondegenerate_snd_of_pair {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : SampleDomain → Γ × Δ} (hDataZ : Uniform2 Z) :
    Uniform2 fun o => (Z o).2 :=
  Uniform2.snd (E := fun o => (Z o).1) (E' := fun o => (Z o).2) hDataZ

theorem fixed_add {Δ : Type} {Z : SampleDomain → Δ} {x y : w.A.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) :
    Invariant2 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box2, hx g hg, hy g hg]

theorem fixed_smul3 {Δ : Type} {Z : SampleDomain → Δ} {x : w.A.M.F} (hx : Invariant2 Z x) (c : ℝ≥0) : Invariant2 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem fixed_boxSum {Δ τ : Type} {Z : SampleDomain → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, Invariant2 Z (u i)) : Invariant2 Z (coneSum s u) := by
  intro g hg
  rw [smul_finset_box_sum]
  exact finsetBoxSum_congr fun i hi => hu i hi g hg

end Aux

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

def lowerProfile (F : ∀ α, StructuralData w (Γ α)) (X : SampleDomain → ∀ α, Γ α) : w.A.M.F :=
  coneSum Finset.univ fun α => (F α).Y fun o => X o α

theorem piFamily_equivariant (F : ∀ α, StructuralData w (Γ α)) : Eqv (lowerProfile F) := by
  intro g X hX
  simp only [lowerProfile]
  rw [smul_finset_box_sum]
  exact finsetBoxSum_congr fun α _ => (F α).eqv g _ (hX.comp (proj_component_compatible α))

theorem piFamily_mean_zero (F : ∀ α, StructuralData w (Γ α)) (X : SampleDomain → ∀ α, Γ α) (hX : Uniform2 X) : (lowerProfile F X).mean2 = 0 := by
  simp only [lowerProfile]
  rw [ZeroEstimates.firstMoment_finsetBoxSum]
  exact Finset.sum_eq_zero fun α _ => (F α).mean _ (hX.comp (proj_component_compatible α))

theorem piFamily_fixed (F : ∀ α, StructuralData w (Γ α)) (X : SampleDomain → ∀ α, Γ α) (hX : Uniform2 X) : Invariant2 X (lowerProfile F X) := by
  simp only [lowerProfile]
  exact fixed_boxSum _ fun α _ =>
    ((F α).fix _ (hX.comp (proj_component_compatible α))).mono fun ω ω' h => congrFun h α

def stack (F : ∀ α, StructuralData w (Γ α)) : StructuralData w (∀ α, Γ α) where
  Y := lowerProfile F
  eqv := piFamily_equivariant F
  mean := piFamily_mean_zero F
  fix := piFamily_fixed F

end Pi

section Box

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def pairValue3 (ξ : StructuralData w Γ) (y : StructuralData w Δ) (Z : SampleDomain → Γ × Δ) : w.A.M.F :=
  ξ.Y (fun o => (Z o).1) ⊞₂ y.Y (fun o => (Z o).2)

theorem pair_equivariant (ξ : StructuralData w Γ) (y : StructuralData w Δ) : Eqv (pairValue3 ξ y) := by
  intro g Z hDataZ
  simp only [pairValue3]
  rw [smul_box2, ξ.eqv g _ (nondegenerate_fst_of_pair hDataZ), y.eqv g _ (nondegenerate_snd_of_pair hDataZ)]
  rfl

theorem pair_mean_zero (ξ : StructuralData w Γ) (y : StructuralData w Δ) (Z : SampleDomain → Γ × Δ) (hDataZ : Uniform2 Z) :
    (pairValue3 ξ y Z).mean2 = 0 := by
  simp only [pairValue3]
  rw [Filtration2.degree_box, ξ.mean _ (nondegenerate_fst_of_pair hDataZ), y.mean _ (nondegenerate_snd_of_pair hDataZ), add_zero]

theorem pair_fixed (ξ : StructuralData w Γ) (y : StructuralData w Δ) (Z : SampleDomain → Γ × Δ) (hDataZ : Uniform2 Z) : Invariant2 Z (pairValue3 ξ y Z) := by
  simp only [pairValue3]
  exact fixed_add ((ξ.fix _ (nondegenerate_fst_of_pair hDataZ)).mono fun ω ω' h => congrArg Prod.fst h)
    ((y.fix _ (nondegenerate_snd_of_pair hDataZ)).mono fun ω ω' h => congrArg Prod.snd h)

def box (ξ : StructuralData w Γ) (y : StructuralData w Δ) : StructuralData w (Γ × Δ) where
  Y := pairValue3 ξ y
  eqv := pair_equivariant ξ y
  mean := pair_mean_zero ξ y
  fix := pair_fixed ξ y

end Box

section Auxiliary8

variable {Γ : Type} [Fintype Γ]

theorem smul_equivariant (c : ℝ≥0) (ξ : StructuralData w Γ) : Eqv fun X => c • ξ.Y X := by
  intro g X hX
  rw [smul_comm, ξ.eqv g X hX]

theorem smul_mean_zero (c : ℝ≥0) (ξ : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) : (c • ξ.Y X).mean2 = 0 := by
  rw [Filtration2.degree_smul, ξ.mean X hX, mul_zero]

theorem smul_fixed (c : ℝ≥0) (ξ : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) : Invariant2 X (c • ξ.Y X) := by
  exact fixed_smul3 (ξ.fix X hX) c

def smul (c : ℝ≥0) (ξ : StructuralData w Γ) : StructuralData w Γ where
  Y X := c • ξ.Y X
  eqv := smul_equivariant c ξ
  mean := smul_mean_zero c ξ
  fix := smul_fixed c ξ

theorem scaledPartition_equivariant (c : ℝ≥0) : Eqv fun X : SampleDomain → Γ => c • partitionValue w.A.toEquivariantModel X := by
  intro g X hX
  rw [smul_comm, smul_partitionElement g hX.1]

theorem scaledPartition_mean_zero (c : ℝ≥0) (X : SampleDomain → Γ) (hX : Uniform2 X) : (c • partitionValue w.A.toEquivariantModel X).mean2 = 0 := by
  rw [Filtration2.degree_smul, (polar_partitionElement hX.1).mean2, mul_zero]

theorem scaledPartition_fixed (c : ℝ≥0) (X : SampleDomain → Γ) (hX : Uniform2 X) : Invariant2 X (c • partitionValue w.A.toEquivariantModel X) := by
  exact fixed_smul3 (partitionElement_fixedByStabilizer hX.1) c

def scaledPartitionFamily (c : ℝ≥0) : StructuralData w Γ where
  Y X := c • partitionValue w.A.toEquivariantModel X
  eqv := scaledPartition_equivariant c
  mean := scaledPartition_mean_zero c
  fix := scaledPartition_fixed c

end Auxiliary8

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem pullback_equivariant (ξ : StructuralData w Γ) (f : Γ' → Γ) (hf : ∀ X : SampleDomain → Γ', Uniform2 X → Uniform2 fun o => f (X o)) :
    Eqv fun X : SampleDomain → Γ' => ξ.Y fun o => f (X o) := by
  intro g X hX
  exact ξ.eqv g _ (hf X hX)

theorem pullback_mean_zero (ξ : StructuralData w Γ) (f : Γ' → Γ) (hf : ∀ X : SampleDomain → Γ', Uniform2 X → Uniform2 fun o => f (X o))
    (X : SampleDomain → Γ') (hX : Uniform2 X) : (ξ.Y fun o => f (X o)).mean2 = 0 :=
  ξ.mean _ (hf X hX)

theorem pullback_fixed (ξ : StructuralData w Γ) (f : Γ' → Γ) (hf : ∀ X : SampleDomain → Γ', Uniform2 X → Uniform2 fun o => f (X o))
    (X : SampleDomain → Γ') (hX : Uniform2 X) : Invariant2 X (ξ.Y fun o => f (X o)) := by
  exact (ξ.fix _ (hf X hX)).mono fun ω ω' h => congrArg f h

def comap2 (ξ : StructuralData w Γ) (f : Γ' → Γ) (hf : ∀ X : SampleDomain → Γ', Uniform2 X → Uniform2 fun o => f (X o)) :
    StructuralData w Γ' where
  Y X := ξ.Y fun o => f (X o)
  eqv := pullback_equivariant ξ f hf
  mean := pullback_mean_zero ξ f hf
  fix := pullback_fixed ξ f hf

end Comap

section Estimates13

variable {Γ : Type} [Fintype Γ]

theorem add_equivariant (ξ y : StructuralData w Γ) : Eqv fun X => ξ.Y X ⊞₂ y.Y X := by
  intro g X hX
  rw [smul_box2, ξ.eqv g X hX, y.eqv g X hX]

theorem add_mean_zero (ξ y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) : (ξ.Y X ⊞₂ y.Y X).mean2 = 0 := by
  rw [Filtration2.degree_box, ξ.mean X hX, y.mean X hX, add_zero]

theorem add_fixed (ξ y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) : Invariant2 X (ξ.Y X ⊞₂ y.Y X) := by
  exact fixed_add (ξ.fix X hX) (y.fix X hX)

def addFamily (ξ y : StructuralData w Γ) : StructuralData w Γ where
  Y X := ξ.Y X ⊞₂ y.Y X
  eqv := add_equivariant ξ y
  mean := add_mean_zero ξ y
  fix := add_fixed ξ y

end Estimates13

end StructuralData

def _root_.ZeroEstimates.Setup2.RationalApproximantFamily.toStructuralData {ω : PrimeWeights2} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (J : w.RationalApproximantFamily ω q n a R B e τ ε) : StructuralData w (ZMod q) where
  Y := J.Y
  eqv := J.eqv
  mean := J.mean
  fix := J.fix

end ZetaTheory
