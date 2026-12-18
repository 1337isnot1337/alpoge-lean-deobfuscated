/- Reading edition
gram_sum_le_profile_cost proves one bound by assembling four imported bounds. For every κ and k,
there are k' and a bound parameter such that the following holds for every
E : ZeroDensityData2 L satisfying E.withinBounds for that parameter. Here L is a Galois number
field, ι is a finite type with decidable equality, b and c are families of type
GaloisWeightFamily L, every q i is nonzero, and X i maps SampleDomain to ResidueVector E.w.D (q i).
Assume (Fintype.card ι : ℝ) ≤ E.Z ^ κ, (r : ℝ) ≤ E.Z ^ 3, E.SizeParams m (b i) (q i) and
E.SizeParams m (c i) (q i) for every i, E.liftStable m r (E.Z ^ k')⁻¹ (c i) for every i,
E.AdmissibleModulus m r (q i) for every i, q i * E.Υ ≤ E.top for every i, and
E.jointlyNondegenerate X. Then pairing2 applied to E.S.reduce2 (E.combinedOutput b q X) and
E.S.reduce2 (E.combinedOutput c q X) is at most ∑ i, totalWeightSum m (c i) + (E.Z ^ k)⁻¹. Only
the second family c needs liftStable, and only totalWeightSum for c appears on the right. The
bound parameter and the family c are both spelled c in the statement. Warning:
jointlyNondegenerate is a shared name not defined in this file; here it is used only through
exists_disjoint_uniform_copy to obtain a disjoint uniform copy, so do not read it as a proved
ordinary nondegeneracy statement about X.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.D.DisjointAuxiliaryDigitCopies
public import P.Zeta.G.GramShiftPartitionReduction
public import P.Zeta.S.ShiftedGatherDigitLiftComparison
public import P.Zeta.D.DropShiftedGatherGramBound
public import P.Zeta.P.PartitionReconstructedGramBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ApproximateMatrixComparison

theorem gram_sum_le_profile_cost : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → GaloisWeightFamily L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SizeParams m (b i) (q i)) → (∀ i, E.SizeParams m (c i) (q i)) → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.jointlyNondegenerate X →
      pairing2 (E.S.reduce2 (E.combinedOutput b q X)) (E.S.reduce2 (E.combinedOutput c q X)) ≤ ∑ i, totalWeightSum m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := DigitDecoupling.gram_le_shifted_gather_partition (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := DigitDecoupling.gram_shifted_le_digit_lift (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := DigitDecoupling.gram_le_partition_digit_lift (L := L) κ (k + 1)
  obtain ⟨c₄, h₄⟩ := DigitDecoupling.gram_partition_digit_lift_le (L := L) κ (k + 1)
  refine ⟨k₂, max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X hι hr hb hc hLiftStableC hAdmissibleModulusQ htop hJointlyNondegenerateX
  obtain ⟨D, H, hU⟩ := DigitDecoupling.exists_disjoint_uniform_copy E r q X hJointlyNondegenerateX
  have e₁ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc hAdmissibleModulusQ
    htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc hLiftStableC
    hAdmissibleModulusQ htop hU
  have e₃ := h₃ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc hAdmissibleModulusQ
    htop hU
  have e₄ := h₄ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc hAdmissibleModulusQ
    htop hU
  have hZPos : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
  have hInvZPowPos : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos hZPos k)
  have hInvZLeQuarter : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.hundred_le])
  have hFourInvZSuccLe : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  linarith

end ApproximateMatrixComparison

end ZetaTheory.ZeroDensityData2

end
