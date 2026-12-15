/- Reading edition
Shows any two regular families for the same weights and modulus are controlled
approximations of each other with error 2/T, given a suitable larger approximant.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PartitionElementBracketCalculus
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem regular_families_close (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.VanishingWeights sc Q a)
    (ζ ζ' : CellStableFamily w sc q a) : ControlledApprox ζ.toStructuralData ζ'.toStructuralData (2 / sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTPowLeHalf : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.sq_sqrt (le_trans zero_le_one hOneLeT)
    have hs0 := Real.sqrt_nonneg sc.T
    nlinarith
  have hLogQLe : Real.log Q ≤ sc.T / 2 := hLogQBound4.trans hTPowLeHalf
  intro X hX
  obtain ⟨B, hBIndep, hBX⟩ := PrimeCoordinates.exists_nondegenerate_indep (ZMod Q) hX.1
  have hBXNondeg : Uniform2 (pair2 B X) := nondegenerate_pair_iff.2 ⟨hBIndep, hX, hBX⟩
  have h1 := ζ.cell Q hQ hLogQLe _J B X hBXNondeg
  have h2 := ζ'.cell Q hQ hLogQLe _J B X hBXNondeg
  have hm : (ζ.Y X).mean2 = 0 := ζ.mean X hX
  have hm' : (ζ'.Y X).mean2 = 0 := ζ'.mean X hX
  have hmm : (ζ.Y X ⊞₂ ζ'.Y X).mean2 = 0 := by rw [Filtration2.degree_box, hm, hm', add_zero]
  have hc := ZetaTheory.SelectedCoordinatePairs.dist_add_smul_partition_eq w.A.toEquivariantModel hX.1 hBIndep.1 hBX.symm (polar_of_firstMoment_eq_zero (A := w.A) hm)
    (polar_of_firstMoment_eq_zero (A := w.A) hm') (polar_of_firstMoment_eq_zero (A := w.A) hmm) (ζ.fix X hX) (ζ'.fix X hX) 1
  simp only [one_smul] at hc
  show dist (ζ.Y X) (ζ'.Y X) ≤ 2 / sc.T
  rw [← hc]
  calc dist (ζ.Y X ⊞₂ partitionValue w.A.toEquivariantModel B) (ζ'.Y X ⊞₂ partitionValue w.A.toEquivariantModel B)
      ≤ dist (ζ.Y X ⊞₂ partitionValue w.A.toEquivariantModel B) (_J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B) +
        dist (_J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B) (ζ'.Y X ⊞₂ partitionValue w.A.toEquivariantModel B) :=
        dist_triangle _ _ _
    _ ≤ 1 / sc.T + 1 / sc.T := add_le_add (by rw [dist_comm]; exact h1) h2
    _ = 2 / sc.T := by ring

end ZetaTheory.PrimePowerApproximation
