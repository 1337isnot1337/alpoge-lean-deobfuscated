/- Reading edition
Bounds the increase in adjusted degree when the radius doubles and uses telescoping
clipped squares to control weighted dyadic tails by the squared filtration norm.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import P.Zeta.A.AdjustedDegreeLipschitzEstimate
public import P.Zeta.P.PaddedStepFamilyJetPullback
public import P.Auxiliary.A.AsymptoticVolumeOfMatrixFamilies

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

private def clippedSquare (a x : ℝ) : ℝ := (max 0 (min x |a|)) ^ 2

private theorem clippedSquare_mono (a : ℝ) {x y : ℝ} (h : x ≤ y) : clippedSquare a x ≤ clippedSquare a y := by
  unfold clippedSquare
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (min_le_min h le_rfl)) 2

private theorem clippedSquare_le_sq (a x : ℝ) : clippedSquare a x ≤ a ^ 2 := by
  unfold clippedSquare
  rw [← sq_abs a]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg a) (min_le_right _ _)) 2

private theorem clippedSquare_zero (a : ℝ) : clippedSquare a 0 = 0 := by
  unfold clippedSquare
  rw [min_eq_left (abs_nonneg a)]
  simp

private theorem dyadic_indicator_le_clipped_square_sub (a : ℝ) (t i : ℕ) (hi : 2 ^ t < i) :
    (2 : ℝ) ^ t * ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤
      clippedSquare a ((i : ℝ) - 1) - clippedSquare a ((i : ℝ) - 2) := by
  have h1t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have h2t : (2 : ℝ) ^ t + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hi
  have hmono := clippedSquare_mono a (show (i : ℝ) - 2 ≤ (i : ℝ) - 1 by linarith)
  have hStepDiffLower : (i : ℝ) - 1 ≤ |a| → (2 : ℝ) ^ t ≤ clippedSquare a ((i : ℝ) - 1) - clippedSquare a ((i : ℝ) - 2) := by
    intro ha
    unfold clippedSquare
    rw [min_eq_left ha, min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Iio, Pi.one_apply]
  split_ifs with ha hb hb
  · linarith
  · have := hStepDiffLower (by rw [abs_of_pos (by linarith)]; linarith)
    linarith
  · have := hStepDiffLower (by rw [abs_of_neg (by linarith)]; linarith)
    linarith
  · linarith

private theorem sum_Ioc_shifted_sub_eq (f : ℝ → ℝ) (m n : ℕ) (h : m ≤ n) :
    ∑ i ∈ Finset.Ioc m n, (f ((i : ℝ) - 1) - f ((i : ℝ) - 2)) = f ((n : ℝ) - 1) - f ((m : ℝ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, ih]
    push_cast
    ring_nf

private theorem dyadic_indicator_sum_le_sq (a : ℝ) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤ a ^ 2 := by
  calc _ ≤ ∑ t ∈ Finset.range ν, ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          (clippedSquare a ((i : ℝ) - 1) - clippedSquare a ((i : ℝ) - 2)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => dyadic_indicator_le_clipped_square_sub a t i (Finset.mem_Ioc.1 hi).1
    _ = ∑ t ∈ Finset.range ν, (clippedSquare a ((2 : ℝ) ^ (t + 1) - 1) - clippedSquare a ((2 : ℝ) ^ t - 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sum_Ioc_shifted_sub_eq _ _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))]
        push_cast
        rfl
    _ = clippedSquare a ((2 : ℝ) ^ ν - 1) - clippedSquare a ((2 : ℝ) ^ 0 - 1) :=
        Finset.sum_range_sub (fun t => clippedSquare a ((2 : ℝ) ^ t - 1)) ν
    _ ≤ a ^ 2 := by
        rw [pow_zero, sub_self, clippedSquare_zero, sub_zero]
        exact clippedSquare_le_sq a _

private theorem sum_outer_blocks_eq_sum_ioc (F : ℝ → ℝ) (b : ℕ) :
    ∑ m : Fin (2 * (2 * b)), (if (m : ℕ) < b then F (2 * (b : ℝ) - m) else
      if (m : ℕ) < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) := by
  have hfin := Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) (2 * (2 * b))
  rw [hfin, ← Finset.sum_range_add_sum_Ico _ (show b ≤ 2 * (2 * b) by omega),
    ← Finset.sum_Ico_consecutive _ (show b ≤ 3 * b by omega) (show 3 * b ≤ 2 * (2 * b) by omega)]
  have h1 : ∑ m ∈ Finset.range b, (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = ∑ m ∈ Finset.range b, F (2 * (b : ℝ) - m) :=
    Finset.sum_congr rfl fun m hm => by simp only [Finset.mem_range.1 hm, ↓reduceIte]
  have h2 : ∑ m ∈ Finset.Ico b (3 * b), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, h', ↓reduceIte]
  have h3 : ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (1 - F (2 * (b : ℝ) - m)) :=
    Finset.sum_congr rfl fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, show ¬ m < 3 * b by omega, ↓reduceIte]
  rw [h1, h2, h3, zero_add]
  have hsplit : ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) =
      ∑ i ∈ Finset.Ioc b (2 * b), F i + ∑ i ∈ Finset.Ioc b (2 * b), (1 - F (1 - i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij' (fun m => 2 * b - m) (fun i => 2 * b - i) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      rw [Nat.cast_sub (by omega : a ≤ 2 * b)]
      push_cast
      ring_nf
  · refine Finset.sum_nbij' (fun m => m + 1 - 2 * b) (fun i => i + 2 * b - 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Nat.cast_sub (by omega : 2 * b ≤ a + 1)]
      push_cast
      ring_nf

theorem adjustedDegree_double_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (z : Fin k → A.M.F),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b → (∀ v, A.isFiniteBasic (z v)) →
      pullDegreeDefect node d (2 * b) (stackedShiftedSteps z (2 * b)) ≤ pullDegreeDefect node d b (stackedShiftedSteps z b) +
        C * k * b * Real.log (2 * H) * ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
          (FiniteRankModel.size2 ((z v).step (i : ℝ)) + 1 - FiniteRankModel.size2 ((z v).step (1 - (i : ℝ)))) +
        C * sizeLogCost (12 * k * b) := by
  classical
  obtain ⟨C, hC⟩ := exists_degree_difference_bound
  refine ⟨2 * |C|, by positivity, ?_⟩
  intro A d k node H b z hinj hH hParamBound hb hz
  let stepSub : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => (z v).step (2 * (b : ℝ) - m)
  let upperSub : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤
  let infSub : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => stepSub v m ⊓ upperSub v m
  have e2 : stackedShiftedSteps z (2 * b) = stackJetSubspaces stepSub := by
    simp only [stackedShiftedSteps, stackJetSubspaces, stepSub, Nat.cast_mul, Nat.cast_ofNat]
  have e1 : paddedStepFamily z b = stackJetSubspaces upperSub := rfl
  have hStepSubMono : ∀ v, Monotone (stepSub v) := fun v m m' h => (z v).anti (by
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h
    linarith)
  have hm1 : ∀ v, Monotone (upperSub v) := by
    intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    have hr : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h'
    simp only [upperSub]
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | exact (z v).anti (by linarith) | omega
  have hm0 : ∀ v, Monotone (infSub v) := fun v => (hStepSubMono v).inf (hm1 v)
  have hStepSubProp : ∀ v m, A.Generated (stepSub v m) := fun v m => (hz v).2 _
  have hw1 : ∀ v m, A.Generated (upperSub v m) := by
    intro v m
    simp only [upperSub]
    split_ifs
    exacts [generated_bot, (hz v).2 _, generated_top]
  have hw0 : ∀ v m, A.Generated (infSub v m) := fun v m => generated_inf (hStepSubProp v m) (hw1 v m)
  have hb2 : 1 ≤ 2 * b := by omega
  have l1 := hC A d k node H (2 * b) stepSub infSub hinj hH hParamBound hb2 hStepSubMono hm0 (fun v m => inf_le_left) hStepSubProp hw0
  have hApplyC := hC A d k node H (2 * b) upperSub infSub hinj hH hParamBound hb2 hm1 hm0 (fun v m => inf_le_right) hw1 hw0
  obtain ⟨xThird2, hWitness⟩ := padded_pull_degrees_eq node d hinj hb hz
  have hAdjustedDegreeEq : pullDegreeDefect node d (2 * b) (stackJetSubspaces upperSub) = pullDegreeDefect node d b (stackedShiftedSteps z b) := by
    rw [← e1]
    unfold pullDegreeDefect
    rw [xThird2, hWitness]
  have hlg : ∀ U : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit,
      FiniteRankModel.size2 (stackJetSubspaces U) = ∑ v, ∑ m, FiniteRankModel.size2 (U v m) := by
    intro U
    unfold stackJetSubspaces
    rw [FiniteRankModel.dim_prod]
    simp only [LocalModels.rank_sigmaTensor]
  have hDimSumBound : ∀ v, ∑ m, FiniteRankModel.size2 (stepSub v m) - ∑ m, FiniteRankModel.size2 (infSub v m) +
      (∑ m, FiniteRankModel.size2 (upperSub v m) - ∑ m, FiniteRankModel.size2 (infSub v m)) = ∑ i ∈ Finset.Ioc b (2 * b),
        (FiniteRankModel.size2 ((z v).step (i : ℝ)) + 1 - FiniteRankModel.size2 ((z v).step (1 - (i : ℝ)))) := by
    intro v
    rw [← sum_outer_blocks_eq_sum_ioc (fun x => FiniteRankModel.size2 ((z v).step x)) b, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [infSub, upperSub, stepSub]
    split_ifs
    · rw [inf_bot_eq, FiniteRankModel.dim_bot]
      ring
    · rw [inf_idem]
      ring
    · rw [inf_top_eq, ConeMatrices.dim_top A Unit]
      simp
  have hS : FiniteRankModel.size2 (stackJetSubspaces stepSub) - FiniteRankModel.size2 (stackJetSubspaces infSub) + (FiniteRankModel.size2 (stackJetSubspaces upperSub) - FiniteRankModel.size2 (stackJetSubspaces infSub)) =
      ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
        (FiniteRankModel.size2 ((z v).step (i : ℝ)) + 1 - FiniteRankModel.size2 ((z v).step (1 - (i : ℝ)))) := by
    rw [hlg, hlg, hlg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hDimSumBound v
  have hS0 : 0 ≤ ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (FiniteRankModel.size2 ((z v).step (i : ℝ)) + 1 - FiniteRankModel.size2 ((z v).step (1 - (i : ℝ)))) := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => ?_
    have h0 := FiniteRankModel.dim_nonneg ((z v).step (i : ℝ))
    have h1 : FiniteRankModel.size2 ((z v).step (1 - (i : ℝ))) ≤ 1 := by
      have := FiniteRankModel.dim_mono (le_top : (z v).step (1 - (i : ℝ)) ≤ ⊤)
      rw [ConeMatrices.dim_top A Unit] at this
      simpa using this
    linarith
  rw [e2, ← hAdjustedDegreeEq]
  rw [show 6 * k * (2 * b) = 12 * k * b by ring] at l1 hApplyC
  push_cast at l1 hApplyC
  set S := ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (FiniteRankModel.size2 ((z v).step (i : ℝ)) + 1 - FiniteRankModel.size2 ((z v).step (1 - (i : ℝ)))) with hSEq3
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  have hL : 0 ≤ (k : ℝ) * b * Real.log (2 * (H : ℝ)) * S := by positivity
  have hTermNonneg : 0 ≤ sizeLogCost (12 * k * b) := sizeLogCost_nonneg _
  have hCLeAbs := le_abs_self C
  have a1 := le_trans (le_abs_self _) l1
  have a2 := le_trans (neg_le_abs _) hApplyC
  have p1 : 0 ≤ (|C| - C) * ((k : ℝ) * b * Real.log (2 * (H : ℝ)) * S) := mul_nonneg (by linarith) hL
  have p2 : 0 ≤ (|C| - C) * sizeLogCost (12 * k * b) := mul_nonneg (by linarith) hTermNonneg
  have key : (FiniteRankModel.size2 (stackJetSubspaces stepSub) - FiniteRankModel.size2 (stackJetSubspaces infSub)) * (C * k * (2 * b) * Real.log (2 * H)) +
      (FiniteRankModel.size2 (stackJetSubspaces upperSub) - FiniteRankModel.size2 (stackJetSubspaces infSub)) * (C * k * (2 * b) * Real.log (2 * H)) =
      2 * C * k * b * Real.log (2 * H) * S := by
    rw [← hS]
    ring
  nlinarith

theorem dyadic_step_dim_sum_le_norm_from_zero_sq {A : ArithmeticModel} {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      (FiniteRankModel.size2 (z.step (i : ℝ)) + 1 - FiniteRankModel.size2 (z.step (1 - (i : ℝ)))) ≤ norm2 z ^ 2 := by
  classical
  have hValEq : ∀ S : A.M.Sub Unit, AuxiliaryTheory.val S = FiniteRankModel.size2 S := fun S => FiniteRankModel.val_eq_dim S
  have hDimOne : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := by
    rw [AuxiliaryTheory.mass2, hValEq, ConeMatrices.dim_top A Unit]
    simp
  have hT : ∀ i : ℕ, FiniteRankModel.size2 (z.step (i : ℝ)) + 1 - FiniteRankModel.size2 (z.step (1 - (i : ℝ))) =
      ∫ a, ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.extendedGroupLaw := by
    intro i
    have hI1 : MeasureTheory.Integrable ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ)) z.extendedGroupLaw :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (1 - (i : ℝ))).indicator (1 : ℝ → ℝ)) z.extendedGroupLaw :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_indicator_one measurableSet_Ici,
      MeasureTheory.integral_indicator_one measurableSet_Iio, Filtration2.distribution_Ici, Filtration2.distribution_Iio, hDimOne, hValEq, hValEq]
    ring
  have hint : ∀ t i : ℕ, MeasureTheory.Integrable
      (fun a => (Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) z.extendedGroupLaw :=
    fun t i => ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).add
      ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.extendedGroupLaw := (Filtration2.memLp_two_id2 z).integrable_sq
  rw [Filtration2.norm_sq_eq_integral_sq]
  calc _ = ∫ a, ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.extendedGroupLaw := by
        rw [MeasureTheory.integral_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hint t i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => hT i)
    _ ≤ ∫ a, a ^ 2 ∂z.extendedGroupLaw :=
        MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _) hsq fun a => dyadic_indicator_sum_le_sq a ν

end NodeDegreeBounds

end ZetaTheory.Probabilistic
