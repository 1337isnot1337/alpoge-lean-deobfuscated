/- Reading edition
Bounds finite Gaussian sums over integers by 1 + 2/a, simplifies the constant to 1 + 4/c²,
and deduces the count bound (1 + 4/c²)ᵍ.
-/

import P.AbelianHeights.A.AckermannBoundStatementsPart2

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

private lemma has_sum_int_pow_nat_abs2 {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k : ℤ => x ^ k.natAbs) ((1 - x)⁻¹ + x * (1 - x)⁻¹) := by
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa using hasSum_geometric_of_lt_one h0 h1
  · refine ((hasSum_geometric_of_lt_one h0 h1).mul_left x).congr_fun fun n => ?_
    have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    simp only [hn, pow_succ']

private lemma exp_neg_mul_sq_le_exp_neg_pow_nat_abs2 {a : ℝ} (ha : 0 ≤ a) (k : ℤ) :
    Real.exp (-(a * (k : ℝ) ^ 2)) ≤ Real.exp (-a) ^ k.natAbs := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hAbsLeSq : |k| ≤ k ^ 2 := by
    simpa [Int.natCast_natAbs] using Int.natAbs_le_self_sq k
  have hk : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs]
    exact_mod_cast hAbsLeSq
  nlinarith

private lemma finset_gaussian_sum_le {a : ℝ} (ha : 0 < a) (T : Finset ℤ) :
    ∑ k ∈ T, Real.exp (-(a * (k : ℝ) ^ 2)) ≤ 1 + 2 / a := by
  have hx0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hx1 : Real.exp (-a) < 1 := by
    simpa using Real.exp_lt_exp.mpr (show -a < 0 by linarith)
  have hE : a + 1 ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hExpPos : 0 < Real.exp a := Real.exp_pos a
  have hExpSubPos : 0 < Real.exp a - 1 := by linarith
  have hGeomSum : (1 - Real.exp (-a))⁻¹ + Real.exp (-a) * (1 - Real.exp (-a))⁻¹ =
      1 + 2 / (Real.exp a - 1) := by
    rw [Real.exp_neg]
    field_simp
    ring
  calc ∑ k ∈ T, Real.exp (-(a * (k : ℝ) ^ 2))
      ≤ ∑ k ∈ T, Real.exp (-a) ^ k.natAbs :=
        Finset.sum_le_sum fun k _ => exp_neg_mul_sq_le_exp_neg_pow_nat_abs2 ha.le k
    _ ≤ (1 - Real.exp (-a))⁻¹ + Real.exp (-a) * (1 - Real.exp (-a))⁻¹ :=
        sum_le_hasSum T (fun _ _ => by positivity) (has_sum_int_pow_nat_abs2 hx0 hx1)
    _ = 1 + 2 / (Real.exp a - 1) := hGeomSum
    _ ≤ 1 + 2 / a := by gcongr; linarith

private lemma gaussian_constant_simplify {c : ℝ} (hc : 0 < c) :
    1 + 2 / (Real.pi * c ^ 2 / 4) ≤ 1 + 4 / c ^ 2 := by
  have hcSqPos : 0 < c ^ 2 := by positivity
  have hpi : 0 < Real.pi * c ^ 2 / 4 := by positivity
  rw [add_le_add_iff_left, div_le_div_iff₀ hpi hcSqPos]
  nlinarith [Real.pi_gt_three]

theorem count_bound2 : CountBound := by
  intro g c hc _
  unfold latticeGaussianSum
  set a := Real.pi * c ^ 2 / 4 with hDiagEq3
  have ha : 0 < a := by positivity
  have hB : ∀ T : Finset ℤ, ∑ k ∈ T, Real.exp (-(a * (k : ℝ) ^ 2)) ≤ 1 + 4 / c ^ 2 :=
    fun T => (finset_gaussian_sum_le ha T).trans (gaussian_constant_simplify hc)
  refine Real.tsum_le_of_sum_le (fun n => (Real.exp_pos _).le) fun s => ?_
  set T : Finset ℤ := Finset.univ.biUnion fun i : Fin g => s.image fun n => n i
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin g => T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hn⟩
  have hExpFactor : ∀ n : Fin g → ℤ, Real.exp (-(a * ∑ i, (n i : ℝ) ^ 2)) =
      ∏ i, Real.exp (-(a * (n i : ℝ) ^ 2)) := by
    intro n
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  calc ∑ n ∈ s, Real.exp (-(a * ∑ i, (n i : ℝ) ^ 2))
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin g => T), Real.exp (-(a * ∑ i, (n i : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ = (∑ k ∈ T, Real.exp (-(a * (k : ℝ) ^ 2))) ^ g := by
        simp_rw [hExpFactor]
        exact (Finset.sum_prod_piFinset T fun _ k => Real.exp (-(a * (k : ℝ) ^ 2))).trans
          (by simp)
    _ ≤ (1 + 4 / c ^ 2) ^ g :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (hB T) g

end ArithmeticCore.AbelianHeights2
