/- Reading edition
Proves that elements in the fixed polar stabilized by independent coordinates of a jointly
nondegenerate family have vanishing Gram inner product between one coordinate and the box
sum of the remaining coordinates.
-/

module

public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.F.FlatBoxSumDecomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FixedPolarOrthogonality
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L}

theorem nondegenerate_of_pi {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (i : ν) : Uniform2 (X i) :=
  (nondegenerate_family_iff.mp hX).1 i

theorem finset_box_sum_option_of_flat {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y : Option ι → w.W.M.F) (hy : ∀ i, InFixedPolar (y i))
    (hf : ∀ i, Invariant2 (X i) (y i)) :
    coneSum Finset.univ y = y none ⊞₂ coneSum Finset.univ (fun i => y (some i)) :=
  ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hX y hy hf

theorem gram_none_finsetBoxSum_some_zero {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y y' : Option ι → w.W.M.F) (hy : ∀ i, InFixedPolar (y i))
    (hy' : ∀ i, InFixedPolar (y' i)) (hf : ∀ i, Invariant2 (X i) (y i)) (hf' : ∀ i, Invariant2 (X i) (y' i)) :
    pairing2 (y none) (coneSum Finset.univ fun i => y' (some i)) = 0 := by
  have h0 : InFixedPolar (0 : w.W.M.F) := fun p _ => by simp
  let u : Option ι → w.W.M.F := fun i => Option.elim i (y none) fun _ => 0
  let u' : Option ι → w.W.M.F := fun i => Option.elim i 0 fun j => y' (some j)
  have hUInFixedPolar : ∀ i, InFixedPolar (u i) := by
    intro i; rcases i with _ | j
    · exact hy none
    · exact h0
  have hUAltInFixedPolar : ∀ i, InFixedPolar (u' i) := by
    intro i; rcases i with _ | j
    · exact h0
    · exact hy' (some j)
  have huf : ∀ i, Invariant2 (X i) (u i) := by
    intro i; rcases i with _ | j
    · exact hf none
    · exact fun g _ => action_zero g
  have hXFixesUAlt : ∀ i, Invariant2 (X i) (u' i) := by
    intro i; rcases i with _ | j
    · exact fun g _ => action_zero g
    · exact hf' (some j)
  have hb : coneSum Finset.univ u = y none :=
    DigitPartitions.finsetBoxSum_eq_single (Finset.mem_univ none) fun i _ hi => by
      rcases i with _ | j
      · exact absurd rfl hi
      · rfl
  have hb' : coneSum Finset.univ u' = coneSum Finset.univ fun i => y' (some i) := by
    rw [ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hX u' hUAltInFixedPolar hXFixesUAlt]
    show (0 : w.W.M.F) ⊞₂ coneSum Finset.univ (fun i => y' (some i)) = _
    simp
  have key := ZetaTheory.RealizationSystem.gram_finset_box_sum hX u u' hUInFixedPolar hUAltInFixedPolar huf hXFixesUAlt
  rw [hb, hb'] at key
  rw [key]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with _ | j
  · show pairing2 (y none) 0 = 0
    simp
  · show pairing2 0 (y' (some j)) = 0
    simp

end ZetaTheory.ZeroDensityData2.FixedPolarOrthogonality

end
