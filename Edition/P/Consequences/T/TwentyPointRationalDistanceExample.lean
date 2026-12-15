/- Reading edition
Constructs twenty planar points from (t²−1)/(2t) on an axis plus (0,1), proving all
pairwise distances rational, the points distinct, and the first three noncollinear.
-/

module
public import P.Consequences.F.FourPointHeightEstimateAssembly

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

private def halfDiffRatio (t : ℚ) : ℚ := (t ^ 2 - 1) / (2 * t)

private def rationalDistancePoint (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  if i = 2 then !₂[0, 1] else !₂[(halfDiffRatio ((i : ℕ) + 1) : ℝ), 0]

private theorem dist_axis_points2 (a b : ℚ) :
    dist (!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[(b : ℝ), 0] = ((|a - b| : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq, sq_abs]
  push_cast
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private theorem dist_axis_point_to_unit {t : ℚ} (ht : 0 < t) :
    dist (!₂[(halfDiffRatio t : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] =
      (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by
  have hpos : (0 : ℝ) ≤ (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by exact_mod_cast by positivity
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq hpos]
  congr 1
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, halfDiffRatio]
  push_cast
  field_simp
  ring

private theorem halfDiffRatio_injective_pos {s t : ℚ} (hs : 0 < s) (ht : 0 < t)
    (h : halfDiffRatio s = halfDiffRatio t) : s = t := by
  rw [halfDiffRatio, halfDiffRatio, div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : (s - t) * (s * t + 1) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.1 h' with h₀ | h₀
  · exact sub_eq_zero.1 h₀
  · nlinarith [mul_pos hs ht]

private theorem rational_pairwise_dist (i j : Fin 20) :
    ∃ q : ℚ, dist (rationalDistancePoint i) (rationalDistancePoint j) = q := by
  have hpos : ∀ k : Fin 20, (0 : ℚ) < (k : ℕ) + 1 := fun k ↦ by positivity
  unfold rationalDistancePoint
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨_, by rw [dist_comm, dist_axis_point_to_unit (hpos j)]⟩
  · exact ⟨_, dist_axis_point_to_unit (hpos i)⟩
  · exact ⟨_, dist_axis_points2 _ _⟩

private theorem rationalDistancePoint_injective : Function.Injective rationalDistancePoint := by
  intro i j h
  unfold rationalDistancePoint at h
  split_ifs at h with hi hj hj
  · rw [hi, hj]
  · simpa using congrArg (· 1) h
  · simpa using congrArg (· 1) h
  · have h₀ : halfDiffRatio ((i : ℕ) + 1) = halfDiffRatio ((j : ℕ) + 1) := by
      exact_mod_cast by simpa using congrArg (· 0) h
    have := halfDiffRatio_injective_pos (by positivity) (by positivity) h₀
    exact Fin.ext (by exact_mod_cast add_right_cancel this)

private theorem first_three_not_collinear :
    ¬ Collinear ℝ {rationalDistancePoint 0, rationalDistancePoint 1, rationalDistancePoint 2} := by
  rw [collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, hWitness⟩
  obtain ⟨r, hr⟩ := hWitness _ (by simp : rationalDistancePoint 1 ∈ _)
  obtain ⟨s, hs⟩ := hWitness _ (by simp : rationalDistancePoint 2 ∈ _)
  have h₀ : r * v 0 = 3 / 4 := by
    have h := congrArg (· 0) hr
    norm_num [rationalDistancePoint, halfDiffRatio] at h
    linarith
  have h₁ : r * v 1 = 0 := by simpa [rationalDistancePoint] using (congrArg (· 1) hr).symm
  have h₂ : s * v 1 = 1 := by simpa [rationalDistancePoint] using (congrArg (· 1) hs).symm
  rcases mul_eq_zero.1 h₁ with h | h
  · norm_num [h] at h₀
  · norm_num [h] at h₂

theorem exists_twenty_point_config : TwentyPointConfigurationExists := by
  choose d hd using rational_pairwise_dist
  have hle : ∀ (f : Fin 20 → Fin 20 → ℕ) i j, f i j ≤ ∑ i, ∑ j, f i j := fun f i j ↦
    (Finset.single_le_sum (f := f i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
  refine ⟨∑ i, ∑ j, ((d i j).num.natAbs + (d i j).den), Set.range rationalDistancePoint, rationalDistancePoint,
    ?_, ⟨rationalDistancePoint_injective, fun i ↦ ⟨i, rfl⟩, fun i j ↦ ⟨d i j, ?_, hd i j⟩⟩,
    first_three_not_collinear⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨d i j, hd i j⟩
  · have := hle (fun i j ↦ (d i j).num.natAbs + (d i j).den) i j
    exact ⟨(Nat.le_add_right _ _).trans this, (Nat.le_add_left _ _).trans this⟩

end ArithmeticResults.HomogeneousMap
