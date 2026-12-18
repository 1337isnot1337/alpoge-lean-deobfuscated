/- Reading edition
Records path approximation stability and explicit bounds with constant 2000 for the
rational ambient model, and shows that reducing the filtration at a prime commutes with
mixed rows of independent local partitions.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.AuxiliaryBounds.I.IndependentPartitionMixtures
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2)

theorem Setup2.PathApproximation.smul {x : w.A.M.F} {R B e : ℝ} (h : w.PathApproximation x R B e) (c : ℝ≥0) :
    w.PathApproximation (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul w.additionLawsExistIff c, ?_⟩
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem Setup2.PathApproximation.g {x : w.A.M.F} {R B e : ℝ} (h : w.PathApproximation x R B e) (g : RenamingGroup) : w.PathApproximation (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, hy.g w.additionLawsExistIff g, by rw [_root_.dist_smul]; exact hd⟩

theorem partition_path_approximation_bound {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : norm2 (w.A.F x) ≤ N) : w.PathApproximation (w.A.F x) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  set z := w.A.F x
  have hFirstMomentZero : z.mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed hx).1
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have hNPos : 0 < N := by linarith
  have hSevenNSqDivENonneg : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, hSevenNSqDivENonneg⟩
  have hACastEq : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, hACastEq]; positivity
  set u := (z.discretize (e / 4) 0 hδ).truncate2 a
  obtain ⟨hfin, hD⟩ := w.additionLawsExistIff.scaledPartitionFamily x (e / 4) 0 hδ a hx
  have h1 : dist u (z.truncate2 a) ≤ e / 4 := by
    have hl := (Filtration2.lipschitz_truncate a).dist_le_mul (z.discretize (e / 4) 0 hδ) z
    have hr := Filtration2.dist_discretize_le hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.truncate2 a) ≤ dist (z.discretize (e / 4) 0 hδ) z := hl
      _ = dist z (z.discretize (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.truncate2 a) ≤ 4 * e / 7 := by
    have hc := (gaussian_moments_of_adapted (W := w.A.toEquivariantModel) hx).dist_truncate_eq hn ha0 (k := 2) (by norm_num)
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
  refine ⟨u.center2, (IsRat.center2 w.additionLawsExistIff hfin (isBoundedBy_truncate a _)).mono ?_ ?_, ?_⟩
  · rw [hACastEq]
    have : |u.mean2| ≤ e := by linarith
    have hSumDivEEq : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : norm2 z + e / 4 ≤ N + 1 := by linarith
    nlinarith
  · linarith

theorem pathApprox_partitionElement {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.PathApproximation (partitionValue w.A.toEquivariantModel Z) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  have hn : norm2 (partitionValue w.A.toEquivariantModel Z) ≤ N := by
    have h2 := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hDataZ
    have h0 := normOf_nonneg (partitionValue w.A.toEquivariantModel Z)
    nlinarith
  exact partition_path_approximation_bound w (partitionPath_isAdapted hDataZ) hN he he1 hn

theorem pathApprox_signedDigit_neg (B : SignedDigitExpansion) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : norm2 (B.neg2 w.A.toEquivariantModel) ≤ N) :
    w.PathApproximation (B.neg2 w.A.toEquivariantModel) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  have hneg : B.neg2 w.A.toEquivariantModel = B.g • w.A.F (PartitionPath.negStep ⊤ B.I) := rfl
  have hg : norm2 (B.g • w.A.F (PartitionPath.negStep ⊤ B.I)) = norm2 (w.A.F (PartitionPath.negStep ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.A.F (PartitionPath.negStep ⊤ B.I)) (0 : w.A.M.F)
    rw [action_zero] at h
    exact h
  have hn' : norm2 (w.A.F (PartitionPath.negStep ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact Setup2.PathApproximation.g w (partition_path_approximation_bound w (negStep_top_adapted B.I) hN he he1 hn') B.g

theorem reduceFiltration_mixRows_prime (P : Nat.Primes) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, SampleDomain → Γ j} (hDataZ : mutuallyIndep Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.A.restrictValue P (mixRows w.A.toEquivariantModel Z t) = mixRows (w.A.res P) Z t := by
  classical
  set W := w.A.toEquivariantModel
  set ζ := mixRows W Z t
  set μ := mixRows (w.A.res P) Z t
  have hExistsRatNeZeroOne : ∃ α : ℚ, α ≠ 0 ∧ α ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hKP : ∃ α : algClosureZMod P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have hζ : norm2 ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← inner_self]; exact gram_mixed_rows W hExistsRatNeZeroOne hDataZ hL t t
  have hμ : norm2 μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← inner_self]; exact gram_mixed_rows (w.A.res P) hKP hDataZ hL t t
  have hj : ∀ j, pairing2 ζ (partitionValue W (Z j)) = t j * H (Z j) := by
    intro j
    have h := gram_mixed_rows W hExistsRatNeZeroOne hDataZ hL t (Pi.single j 1)
    rw [mix_rows_single, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ pairing2 (w.A.restrictValue P ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * pairing2 ζ (partitionValue W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * pairing2 (w.A.restrictValue P ζ) (w.A.restrictValue P (partitionValue W (Z j))) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ArithmeticModel.inner_le_inner_reduce P _ _) (t j).coe_nonneg
      _ = ∑ j, pairing2 (w.A.restrictValue P ζ) (t j • partitionValue (w.A.res P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [reduce_partitionElement P (hL j), inner_smul_right2]
      _ ≤ pairing2 (w.A.restrictValue P ζ) μ := sum_inner_le_inner_finset_box_sum _ _ _
  have hd : dist (w.A.restrictValue P ζ) μ ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, ArithmeticModel.norm_reduce, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.A.restrictValue P ζ) (y := μ)])

end ZeroEstimates
