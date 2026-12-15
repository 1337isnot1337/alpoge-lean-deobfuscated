/- Reading edition
Under shift chain and admissible extension hypotheses, shows the projected shift splits as
seed output plus block output, lies in the fixed polar set, and has nonnegative double
lower threshold.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.Zeta.J.JointCoordinateLocalityAndMoments

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}

theorem projectedShift_eq_split_and_polar (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q)
    (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q') (hX : R.inputsNondegenerate X blockPoints)
    (hT : ∀ k, ShiftChainCondition Support2.w R.sc' R.depth6 R.B' Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k))) (hA : IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound Support2.q) :
    R.gatheredBoxSum X = seedOutput R X ⊞₂ blockOutput2 R X ∧ InFixedPolar (R.gatheredBoxSum X) ∧ 0 ≤ doubleLowerThreshold R.chain2 R.supp := by
  haveI := Support2.qNeZero
  have hU : Uniform2 fun o k => X k o := by
    have h1 : Uniform2 (pair2 (fun o k => X k o) (fun o b => blockPoints b o)) := hX
    exact Locality.nondegenerate_fst_of_pair h1
  have hN : ∀ k, InFixedPolar (R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S k)) Support2.q (X k)) := fun k =>
    R.ℛ.outputNode (X k) (hT k) hA (R.primary_coordinate_nondegenerate hX k)
  have hF : ∀ k, Invariant2 (X k) (R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S k)) Support2.q (X k)) := fun k =>
    R.ℛ.fix (X k) (hT k) hA (R.primary_coordinate_nondegenerate hX k)
  refine ⟨?_, ?_, ?_⟩
  · exact RealizationSystem.finset_box_sum_sum_type_of_flat (Γ := fun _ => ResidueVector Support2.w.D Support2.q) hU _ hN hF
  · exact RefinedSetup.in_fixed_polar_box_sum Support2.w _ _ fun k _ => hN k
  · refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.chain2 p).residue_count_nonneg
    simp only [Ext.logPrimeWeight]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

end OutputSplit

end ZetaTheory
