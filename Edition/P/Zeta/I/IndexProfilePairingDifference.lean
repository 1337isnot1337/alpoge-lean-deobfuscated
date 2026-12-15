/- Reading edition
Computes the difference between pairings of complementary and direct index scaled
indicator profiles against a weighted profile, using the integral inner product of scaled
indicator weights.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ReversedGram
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {n r : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0}

omit [Fact p.Prime] in
private lemma cut_out_eq_self_of_supported_on (hUI : U ⊆ admissibleWindow p) {f : ℝ → ℝ≥0} (hf : ∀ μ ∉ U, f μ = 0) :
    ZeroEstimates.cut2 p f = f := by
  funext μ
  unfold ZeroEstimates.cut2
  by_cases h : μ ∈ admissibleWindow p
  · exact Set.indicator_of_mem h f
  · rw [Set.indicator_of_notMem h, hf μ fun hu => h (hUI hu)]

omit [Fact p.Prime] in
private lemma scaled_indicator_zero_outside (x : ℝ≥0) : ∀ μ ∉ U, (x • indicatorWeight U) μ = 0 := by
  intro μ hμ
  simp [indicatorWeight, Set.indicator_of_notMem hμ]

private lemma log_inner_cut_out_smul_window (hUI : U ⊆ admissibleWindow p) (a b : ℝ≥0) :
    logInner p (ZeroEstimates.cut2 p (a • indicatorWeight U)) (ZeroEstimates.cut2 p (b • indicatorWeight U)) =
      (a : ℝ) * b * logInner p (indicatorWeight U) (indicatorWeight U) := by
  rw [cut_out_eq_self_of_supported_on hUI (scaled_indicator_zero_outside a), cut_out_eq_self_of_supported_on hUI (scaled_indicator_zero_outside b), logInner, logInner,
    ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private lemma log_inner_scaled_identity (hUI : U ⊆ admissibleWindow p) (b : ℝ≥0) :
    logInner p (ZeroEstimates.cut2 p (b • indicatorWeight U)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal) =
      (b : ℝ) * logInner p (indicatorWeight U) (indicatorWeight U) := by
  rw [cut_out_eq_self_of_supported_on hUI (scaled_indicator_zero_outside b), logInner, logInner, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · have hI : μ ∈ admissibleWindow p := hUI hμ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ZeroEstimates.cut2, Set.indicator_of_mem hI, indicatorWeight,
      Set.indicator_of_mem hμ]
    ring
  · simp [indicatorWeight, Set.indicator_of_notMem hμ]

theorem index_pairing_difference_eq (hU : MeasurableSet U) (hUI : U ⊆ admissibleWindow p) (hc : IsTruncatedAntitone n c) :
    tableGram p n (descendingProfileFamily r n (indicatorWeight U)) (windowProfileFamily2 c U) -
        tableGram p n (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) (windowProfileFamily2 c U) =
      rhoWeightedEnergy p n (windowProfileFamily2 c U) := by
  set I : ℝ := logInner p (indicatorWeight U) (indicatorWeight U) with hI
  unfold tableGram ZeroEstimates.Cone.blockMinGram descendingProfileFamily windowProfileFamily2 rhoWeightedEnergy
  have h1 : ∀ (k : ℕ) (i : Fin (r + 1)), ∑ j ∈ Finset.range n,
      logInner p (ZeroEstimates.cut2 p ((k • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) j)) (ZeroEstimates.cut2 p (c i j • indicatorWeight U)) =
        (k : ℝ) * ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro k i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hk : (k • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) j = (k : ℝ≥0) • indicatorWeight U := by
      simp [ZeroEstimates.Cone.prefixProfile, hjn, Nat.cast_smul_eq_nsmul]
    rw [hk, log_inner_cut_out_smul_window hUI]
    push_cast
    ring
  have h2 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n,
      logInner p (ZeroEstimates.cut2 p (c i j • indicatorWeight U)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal) =
        ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro i
    exact Finset.sum_congr rfl fun j _ => log_inner_scaled_identity hUI (c i j)
  simp only [h1, h2]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.is_lt
  rw [Nat.cast_sub hir, rho2]
  ring

end ZetaTheory.ProjectiveLineShells.ReversedGram
