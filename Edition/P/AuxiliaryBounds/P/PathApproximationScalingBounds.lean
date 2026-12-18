/- Reading edition
Proves that path approximation is stable under nonnegative scaling and group action. It
then establishes explicit approximation bounds for adapted paths, partition elements and
negated signed digit expansions, and shows filtration reduction commutes with mixed rows.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem Setup2.PathApproximation.smul {x : w.W.M.F} {R B e : ℝ} (h : w.PathApproximation x R B e) (c : ℝ≥0) :
    w.PathApproximation (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul c, ?_⟩
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem Setup2.PathApproximation.g {x : w.W.M.F} {R B e : ℝ} (h : w.PathApproximation x R B e) (g : RenamingGroup) : w.PathApproximation (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, Setup2.IsRat.g w hy g, by rw [_root_.dist_smul]; exact hd⟩

theorem pathApprox_of_adapted {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : norm2 (w.W.F x) ≤ N) : w.PathApproximation (w.W.F x) (10 * N ^ 2 / e) (w.supportedSet * (N + 1)) e := by
  set z := w.W.F x
  have hFirstMomentZero : z.mean2 = 0 := (w.W.degree_norm_embed hx).1
  have hm : mass2 (w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.W.mass
  have hWNonneg : 0 ≤ w.supportedSet := le_trans (by positivity) (Setup2.card_index_le_scale w)
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have hNPos : 0 < N := by linarith
  have hSevenNSqDivENonneg : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, hSevenNSqDivENonneg⟩
  have hACastEq : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, hACastEq]; positivity
  set u := (z.discretize (e / 4) 0 hδ).truncate2 a
  obtain ⟨hfin, hD⟩ := w.reduction8.scaledPartitionFamily x (e / 4) 0 hδ a hx
  have h1 : dist u (z.truncate2 a) ≤ e / 4 := by
    have hl := (Filtration2.lipschitz_truncate a).dist_le_mul (z.discretize (e / 4) 0 hδ) z
    have hr := Filtration2.dist_discretize_le hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.truncate2 a) ≤ dist (z.discretize (e / 4) 0 hδ) z := hl
      _ = dist z (z.discretize (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.truncate2 a) ≤ 4 * e / 7 := by
    have hc := (gaussian_moments_of_adapted (W := w.W) hx).dist_truncate_eq hn ha0 (k := 2) (by norm_num)
    have hScaledSqEq : (a : ℝ) ^ 2 * (2 * (2 : ℕ) * N ^ 2 / (a : ℝ) ^ 2) ^ 2 = (4 * e / 7) ^ 2 := by
      rw [hACastEq]; field_simp; ring
    rw [hScaledSqEq] at hc
    nlinarith [dist_nonneg (x := z) (y := z.truncate2 a)]
  have hdu : dist u z ≤ e / 4 + 4 * e / 7 := by
    calc dist u z ≤ dist u (z.truncate2 a) + dist (z.truncate2 a) z := dist_triangle _ _ _
      _ ≤ e / 4 + 4 * e / 7 := by rw [dist_comm (z.truncate2 a) z]; linarith
  obtain ⟨hc1, hSecondEstimate⟩ := dist_truncation_le hm u hFirstMomentZero
  have hELeThreeNSqDivE : e ≤ 3 * N ^ 2 / e := by
    rw [le_div_iff₀ he]; nlinarith
  refine ⟨u.center2, (Ext.IsRat.center2 hfin (isBoundedBy_truncate a _)).mono ?_ ?_, ?_⟩
  · rw [hACastEq]
    have : |u.mean2| ≤ e := by linarith
    have hSumDivEEq : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : norm2 z + e / 4 ≤ N + 1 := by linarith
    exact le_trans hD (mul_le_mul_of_nonneg_left this hWNonneg)
  · linarith

theorem pathApprox_partitionElement {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.PathApproximation (partitionValue w.W Z) (10 * N ^ 2 / e) (w.supportedSet * (N + 1)) e := by
  have hn : norm2 (partitionValue w.W Z) ≤ N := by
    have h2 := normFromZero_partitionElement_sq (W := w.W) hDataZ
    have h0 := normOf_nonneg (partitionValue w.W Z)
    nlinarith
  exact pathApprox_of_adapted w (partitionPath_isAdapted hDataZ) hN he he1 hn

theorem pathApprox_signedDigit_neg (B : SignedDigitExpansion) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : norm2 (B.neg2 w.W) ≤ N) :
    w.PathApproximation (B.neg2 w.W) (10 * N ^ 2 / e) (w.supportedSet * (N + 1)) e := by
  have hneg : B.neg2 w.W = B.g • w.W.F (PartitionPath.negStep ⊤ B.I) := rfl
  have hg : norm2 (B.g • w.W.F (PartitionPath.negStep ⊤ B.I)) = norm2 (w.W.F (PartitionPath.negStep ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.W.F (PartitionPath.negStep ⊤ B.I)) (0 : w.W.M.F)
    rw [action_zero] at h
    exact h
  have hn' : norm2 (w.W.F (PartitionPath.negStep ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact Setup2.PathApproximation.g w (pathApprox_of_adapted w (negStep_top_adapted B.I) hN he he1 hn') B.g

theorem reduceFiltration_mixRows (p : Place2 L) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, SampleDomain → Γ j} (hDataZ : mutuallyIndep Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.restrictValue p (mixRows w.W Z t) = mixRows (w.A.res p.1.P) Z t := by
  classical
  set W := w.W
  set ζ := mixRows W Z t
  set μ := mixRows (w.A.res p.1.P) Z t
  have hKL : ∃ α : L, α ≠ 0 ∧ α ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  have hKP : ∃ α : algClosureZMod p.1.P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod p.1.P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have hReducePartitionElement : ∀ j, w.restrictValue p (partitionValue W (Z j)) = partitionValue (w.A.res p.1.P) (Z j) := fun j =>
    LocalExpansionData.reduce_filtration_of_adapted w.toLocalExpansionData p _ (partitionPath_isAdapted (hL j))
  have hnr : ∀ y : W.M.F, norm2 (w.restrictValue p y) = norm2 y := fun y => (LocalExpansionData.degree_reduce w.toLocalExpansionData p y).2
  have hζ : norm2 ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← inner_self]; exact gram_mixed_rows W hKL hDataZ hL t t
  have hμ : norm2 μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← inner_self]; exact gram_mixed_rows (w.A.res p.1.P) hKP hDataZ hL t t
  have hj : ∀ j, pairing2 ζ (partitionValue W (Z j)) = t j * H (Z j) := by
    intro j
    have h := gram_mixed_rows W hKL hDataZ hL t (Pi.single j 1)
    rw [mix_rows_single, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ pairing2 (w.restrictValue p ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * pairing2 ζ (partitionValue W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * pairing2 (w.restrictValue p ζ) (w.restrictValue p (partitionValue W (Z j))) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (ReductionData6.inner_le_inner_reduce (w.res p) _ _) (t j).coe_nonneg
      _ = ∑ j, pairing2 (w.restrictValue p ζ) (t j • partitionValue (w.A.res p.1.P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hReducePartitionElement j, inner_smul_right2]
      _ ≤ pairing2 (w.restrictValue p ζ) μ := sum_inner_le_inner_finset_box_sum _ _ _
  have hd : dist (w.restrictValue p ζ) μ ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, hnr, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.restrictValue p ζ) (y := μ)])

end ZeroEstimates.Field.Quantitative2
