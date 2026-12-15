/- Reading edition
Bounds rational volumes of towers of antitone unit subspaces against geometric row vectors
by induction, then specializes to Laurent evaluation rows on integer-step filtrations with
a quadratic logarithmic error.
-/

module

public import P.Auxiliary.S.ShearDiagonalVolumeEstimates
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace DegreeEstimates2
open ArithmeticModel SubmoduleModel.Sub Matrix
open MetricCone (pairing2 inner_comm)
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem degree_shear_scale_le {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.Generated S) (hV : A.Generated V)
    (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : entriesBoundedBy g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rationalVolume (blockSum2 S V) (fromCols t (x • (t * g))) ≤ d.rationalVolume S t + FiniteRankModel.size2 V * Real.log |(x : ℝ)| +
      4 * sizeLogCost (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have hSubmoduleAux := generated_direct_sum hS hV
  have hle : (V.map (t * g) : A.M.Sub κ) ≤ S.map t := by
    rw [← SubmoduleModel.Sub.map_map2]; exact SubmoduleModel.Sub.map_mono2 t h
  have h1 := invFourRadius d hS hV hle hx
  have h2 := degree_le_of_unit_shear d hS hSubmoduleAux (t := t) (t' := fromCols t (t * g))
    (g := fromCols (1 : Matrix ι ι ℚ) g)
    (fun k j => by
      rcases j with i | i
      exacts [by simpa using entriesBoundedBy_one k i, by simpa using hg k i])
    (by rw [SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2]; exact sup_le le_rfl h)
    (by rw [Matrix.mul_fromCols, Matrix.mul_one, sub_self, SubmoduleModel.Sub.comap_zero2]; exact le_top)
    (by rw [SubmoduleModel.Sub.map_blockSum_fromCols]; exact sup_eq_left.2 hle)
  simp only [Fintype.card_sum, ← add_assoc, ← two_mul] at h2
  linarith [sizeLogCost_mono (Nat.add_le_add_right (Nat.le_mul_of_pos_left (Fintype.card ι) two_pos)
      (Fintype.card ι')),
    sizeLogCost_nonneg (2 * Fintype.card ι + Fintype.card ι')]
theorem degree_reindex (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι' ℚ) :
    d.rationalVolume (perm_matrix e S) t = d.rationalVolume S (t.submatrix id e) := by
  simpa [Matrix.submatrix_submatrix] using d.rationalVolume_reindex e (Equiv.refl κ) hS (t.submatrix id e)
def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev expTower (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := LocalModels.productSub fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

private def lastIndicatorColumn (n : ℕ) : Matrix (Fin (n + 1)) Unit ℚ :=
  fun i _ => if i = Fin.last n then 1 else 0

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem degree_tower_row_zero (hU : A.Generated (U 0)) (hr : r 0 ≠ 0) :
    d.rationalVolume (expTower U 0) (row r 0) = FiniteRankModel.size2 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e : expTower U 0 = perm_matrix (Equiv.ofUnique Unit (Fin 1)) (U 0) := ext2 fun y => by
    rw [mem_sigmaTensor_iff, mem_reindex]
    simp [Fin.forall_fin_one]
  have hRowEq2 : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by ext; simp [row]
  rw [e, degree_reindex d _ hU, hRowEq2, d.rationalVolume_smul hU _ hr, d.rationalVolume_one hU, SubmoduleModel.Sub.map_one2, zero_add]
theorem degree_tower_row_succ_le (hU : ∀ i, A.Generated (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) :
    d.rationalVolume (expTower U (n + 1)) (row r (n + 1)) ≤ d.rationalVolume (expTower U n) (row r n) +
      FiniteRankModel.size2 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * sizeLogCost (2 * (n + 1) + 1) := by
  classical
  have hS : A.Generated (expTower U n) := generated_sigma_tensor2 fun j => hU j
  have hTowerSuccEq : expTower U (n + 1) = perm_matrix (finSumUnitEquiv (n + 1)) (blockSum2 (expTower U n) (U (n + 1))) := by
    refine ext2 fun y => ?_
    rw [mem_sigmaTensor_iff, Fin.forall_fin_succ', mem_reindex]
    simp only [blockSum2, mem_prod2, mem_sigmaTensor_iff]
    simp [finSumUnitEquiv]
  have hRowEq2 : (row r (n + 1)).submatrix id (finSumUnitEquiv (n + 1)) =
      fromCols (row r n) (x • (row r n * lastIndicatorColumn n)) := by
    ext _ (i | _) <;> simp [row, finSumUnitEquiv, lastIndicatorColumn, Matrix.mul_apply, hr]
  have hnorm : entriesBoundedBy (lastIndicatorColumn n) 1 := fun i _ => by unfold lastIndicatorColumn; split_ifs <;> simp
  have hMapLeTower : ((U (n + 1)).map (lastIndicatorColumn n) : A.M.Sub (Fin (n + 1))) ≤ expTower U n := by
    rintro _ ⟨v, hVMem, rfl⟩
    refine mem_sigmaTensor_iff.2 fun j => ?_
    by_cases hj : j = Fin.last n
    · subst hj
      have e : (fun _ : Unit => act2 A.M.W (lastIndicatorColumn n) v (Fin.last n)) = v :=
        funext fun u => by cases u; simp [arithmeticAction_apply, lastIndicatorColumn]
      rw [e]
      simpa using anti (Nat.le_succ n) hVMem
    · have e : (fun _ : Unit => act2 A.M.W (lastIndicatorColumn n) v j) = 0 :=
        funext fun u => by simp [arithmeticAction_apply, lastIndicatorColumn, hj]
      rw [e]
      exact Submodule.zero_mem _
  rw [hTowerSuccEq, degree_reindex d _ (generated_direct_sum hS (hU _)), hRowEq2]
  have := degree_shear_scale_le d hS (hU (n + 1)) (row r n) hnorm hMapLeTower hx
  simp only [Fintype.card_fin, Fintype.card_unit] at this
  exact this
theorem degree_tower_row_le (hU : ∀ i, A.Generated (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0)
    (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rationalVolume (expTower U n) (row r n) ≤ FiniteRankModel.size2 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, FiniteRankModel.size2 (U (i + 1))) * Real.log |(x : ℝ)| +
      n * (4 * sizeLogCost (2 * n + 1)) := by
  induction n with
  | zero => rw [degree_tower_row_zero d (hU 0) hr₀]; simp
  | succ n ih =>
    have step := degree_tower_row_succ_le d hU anti hr hx n
    have hm : (n : ℝ) * (4 * sizeLogCost (2 * n + 1)) ≤ n * (4 * sizeLogCost (2 * (n + 1) + 1)) := by
      have := sizeLogCost_mono (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)
      gcongr
    rw [Finset.sum_range_succ]
    push_cast at step hm ⊢
    nlinarith [step, ih, hm]
theorem sum_rank_steps_eq {z : A.M.F} {R : ℕ} (hz : LocalModels.IsIntegerStep z R) :
    ∑ i ∈ Finset.range (2 * R), FiniteRankModel.size2 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.mean2 := by
  have h := hz.state_comparison_of_same_subset
  rw [A.mass, mul_one] at h
  rw [← Finset.sum_range_reflect, add_comm (R : ℝ), h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 2
  rw [show 2 * R - 1 - j + 1 = 2 * R - j by omega, Nat.cast_sub hj.le]
  push_cast
  ring
theorem tower_error_le (R : ℕ) :
    (2 * R : ℕ) * (4 * sizeLogCost (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  unfold sizeLogCost
  push_cast
  have hLogDoubleSuccNonneg : 0 ≤ Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) ≤ 4 * Real.log (2 * R) := by
    have e : 4 * Real.log (2 * (R : ℝ)) = Real.log ((2 * R) ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have h3 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ R)
    nlinarith
  have key := mul_le_mul (show 2 * (2 * (R : ℝ)) + 1 ≤ 5 * R by linarith) hL hLogDoubleSuccNonneg (by positivity)
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 8 * R)
  nlinarith
theorem degree_tower_le {z : A.M.F} {R : ℕ} (hfin : A.isFiniteBasic z) (hz : LocalModels.IsIntegerStep z R) (hx : 1 ≤ |x|) :
    d.rationalVolume (stepTensor z R) (laurentEvaluation x R) ≤
      z.mean2 * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  refine (degree_tower_row_le d (U := fun i => z.step (((i : ℕ) : ℝ) - R))
    (r := fun i => x ^ ((i : ℤ) - R)) (fun i => hfin.2 _)
    (fun i j hij => z.anti (sub_le_sub_right (Nat.cast_le.2 hij) _)) (zpow_ne_zero _ hx0)
    (fun i => by
      rw [show ((i + 1 : ℕ) : ℤ) - R = ((i : ℤ) - R) + 1 by push_cast; ring, zpow_add_one₀ hx0,
        mul_comm])
    hx (2 * R)).trans ?_
  have h0 : FiniteRankModel.size2 (z.step (((0 : ℕ) : ℝ) - R)) = 1 := by
    rw [Nat.cast_zero, zero_sub, hz.2.1, FiniteRankModel.dim_top, A.mass]; simp
  have hl : Real.log |((x ^ (((0 : ℕ) : ℤ) - R) : ℚ) : ℝ)| = -R * Real.log |(x : ℝ)| := by
    rw [Rat.cast_zpow, abs_zpow, Real.log_zpow]; push_cast; ring
  rw [h0, hl, sum_rank_steps_eq hz]
  linarith [tower_error_le R]
theorem map_tower_eq_top {z : A.M.F} {R : ℕ} (hz : LocalModels.IsIntegerStep z R) (hx : x ≠ 0) :
    ((stepTensor z R).map (laurentEvaluation x R) : A.M.Sub Unit) = ⊤ := by
  classical
  unfold ArithmeticModel.stepTensor
  refine le_antisymm (fun _ _ => mem_top2 _) fun w _ => ?_
  refine SubmoduleModel.Sub.mem_map2.2 ⟨fun i => if i = 0 then (x ^ (R : ℤ)) • w () else 0,
    mem_sigmaTensor_iff.2 fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      have e : (((0 : Fin (2 * R + 1)) : ℕ) : ℝ) - R = -R := by simp
      rw [e, hz.2.1]
      exact mem_top2 _
    · simp only [hj, ↓reduceIte]
      exact Submodule.zero_mem _
  · funext u
    cases u
    simp [arithmeticAction_apply, laurentEvaluation, smul_smul, inv_mul_cancel₀ (pow_ne_zero R hx)]
end DegreeEstimates2
end AuxiliaryTheory
