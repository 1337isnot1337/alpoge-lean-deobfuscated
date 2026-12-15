/- Reading edition
Shows scalar multiplication distributes over box sums, distances of box sums add, and the
cross energy is bilinear, then bounds the error of adding two families by a multiple of
√(eT).
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.L.LevelOneShiftComparison
public import P.Zeta.A.ActionComparisonCalculus
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.BoxSumLinearity

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

section Box

theorem smul_foldr_box (c : ℝ≥0) (l : List w.A.M.F) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, List.map_cons, smul_box, ih]

theorem smul_box_sum {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) (c : ℝ≥0) :
    c • coneSum s u = coneSum s fun α => c • u α := by
  unfold coneSum
  rw [smul_foldr_box, List.map_map]
  rfl

theorem dist_foldr_box_le_length_mul2 {σ : Type} (l : List σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    push_cast
    linarith [dist_box_eq_of_compatible (u x) ((l.map u).foldr (· ⊞₂ ·) 0) (v x) ((l.map v).foldr (· ⊞₂ ·) 0), hd x]

theorem dist_finset_box_sum_le_card_mul {σ : Type} (s : Finset σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) : dist (coneSum s u) (coneSum s v) ≤ s.card * d := by
  unfold coneSum
  rw [← Finset.length_toList]
  exact dist_foldr_box_le_length_mul2 _ u v hd

end Box

section SupportingLemmas2

theorem log_inner_smul_left2 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    crossEnergy n (c • a) b = c * crossEnergy n a b := by
  unfold crossEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem log_inner_comm2 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : crossEnergy n a b = crossEnergy n b a := by
  unfold crossEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem log_inner_smul_right2 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    crossEnergy n a (c • b) = c * crossEnergy n a b := by
  rw [log_inner_comm2, log_inner_smul_left2, log_inner_comm2]

theorem integrableOn_weight_product_div {a b : ℕ → ℝ → ℝ≥0} {lo : ℝ} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (hOneLeA3 : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hf : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ :=
    (((ha m).coe_nnreal_real).mul (hb m).coe_nnreal_real).div measurable_id
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioo 1 lo) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ1 : (1 : ℝ) < μ := hμ.1
    have h0 : 0 ≤ (a m μ : ℝ) * b m μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]
    have h2 : (a m μ : ℝ) * b m μ ≤ 1 * 1 :=
      mul_le_mul (by exact_mod_cast hOneLeA3 m μ) (by exact_mod_cast hb1 m μ) (NNReal.coe_nonneg _) zero_le_one
    linarith
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have h0 : a m μ = 0 := by
    by_contra h
    exact hμ.2 (hs m μ h)
  simp [h0]

theorem log_inner_add_left (n : ℕ) (a a' b : ℕ → ℝ → ℝ≥0)
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0))
    (ha' : ∀ m, IntegrableOn (fun μ => (a' m μ : ℝ) * b m μ / μ) (Set.Ioi 0)) :
    crossEnergy n (a + a') b = crossEnergy n a b + crossEnergy n a' b := by
  unfold crossEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (ha m) (ha' m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end SupportingLemmas2

section CombinationSystem

variable {sc : InfiniteDepthScaling}

theorem dist_smul_eval_eval_smul_weights_le {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (c : ℝ≥0) (J : w.VanishingWeights sc q a)
    (J' : w.VanishingWeights sc q (c • a)) {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    dist (c • J.Y X) (J'.Y X) ≤ (1 + c) * (10 * √(sc.e * sc.T)) := by
  have h1 := abs_le.1 (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w J hX)
  have h2 := abs_le.1 (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w J' hX)
  have h3 := abs_le.1 (Setup2.VanishingWeights.abs_inner_sub_le_norm_mul_dist w J J' hX)
  rw [log_inner_smul_left2, log_inner_smul_right2] at h2
  rw [log_inner_smul_right2] at h3
  have he : 0 < sc.e := sc.tPowInvPos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hc : (0 : ℝ) ≤ c := c.2
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ (1 + (c : ℝ)) * (10 * √(sc.e * sc.T)) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, mul_pow, mul_pow, mul_pow, hs]
  set G := crossEnergy sc.n a a
  set n1 := norm2 (J.Y X) ^ 2
  set normSq5 := norm2 (J'.Y X) ^ 2
  set i := pairing2 (J.Y X) (J'.Y X)
  have hScaledN1Le : (c : ℝ) ^ 2 * n1 ≤ (c : ℝ) ^ 2 * (G + 100 * sc.e * sc.T) :=
    mul_le_mul_of_nonneg_left (by linarith [h1.2]) (sq_nonneg _)
  have hScaledLe : (c : ℝ) * ((c : ℝ) * G - 100 * sc.e * sc.T) ≤ (c : ℝ) * i :=
    mul_le_mul_of_nonneg_left (by linarith [h3.1]) hc
  nlinarith [hScaledN1Le, hScaledLe, h2.2]

theorem log_inner_add_right (n : ℕ) (a b b' : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * a m μ / μ) (Set.Ioi 0))
    (hb' : ∀ m, IntegrableOn (fun μ => (b' m μ : ℝ) * a m μ / μ) (Set.Ioi 0)) :
    crossEnergy n a (b + b') = crossEnergy n a b + crossEnergy n a b' := by
  rw [log_inner_comm2, log_inner_add_left n b b' a hb hb', log_inner_comm2 n b a, log_inner_comm2 n b' a]

theorem add_families_dist_le {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (hVanishA : w.VanishingWeights sc q a) (hVanishB : w.VanishingWeights sc q b)
    (J : w.VanishingWeights sc q (a + b)) {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    dist (hVanishA.Y X ⊞₂ hVanishB.Y X) (J.Y X) ≤ 30 * √(sc.e * sc.T) := by
  have ia := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrableOn_weight_product_div (a := a) (b := c) hVanishA.toBoundedStep.1 hc hVanishA.le_one hc1 hVanishA.supp
  have ib := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrableOn_weight_product_div (a := b) (b := c) hVanishB.toBoundedStep.1 hc hVanishB.le_one hc1 hVanishB.supp
  have hExpandSum : crossEnergy sc.n (a + b) (a + b) =
      crossEnergy sc.n a a + crossEnergy sc.n a b + (crossEnergy sc.n b a + crossEnergy sc.n b b) := by
    rw [log_inner_add_left _ _ _ _ (ia _ J.toBoundedStep.1 J.le_one) (ib _ J.toBoundedStep.1 J.le_one),
      log_inner_add_right _ _ _ _ (ia _ hVanishA.toBoundedStep.1 hVanishA.le_one) (ib _ hVanishA.toBoundedStep.1 hVanishA.le_one),
      log_inner_add_right _ _ _ _ (ia _ hVanishB.toBoundedStep.1 hVanishB.le_one) (ib _ hVanishB.toBoundedStep.1 hVanishB.le_one)]
  have hExpandLeft : crossEnergy sc.n (a + b) a = crossEnergy sc.n a a + crossEnergy sc.n b a :=
    log_inner_add_left _ _ _ _ (ia _ hVanishA.toBoundedStep.1 hVanishA.le_one) (ib _ hVanishA.toBoundedStep.1 hVanishA.le_one)
  have hExpandRight : crossEnergy sc.n (a + b) b = crossEnergy sc.n a b + crossEnergy sc.n b b :=
    log_inner_add_left _ _ _ _ (ia _ hVanishB.toBoundedStep.1 hVanishB.le_one) (ib _ hVanishB.toBoundedStep.1 hVanishB.le_one)
  have hBilinear := log_inner_comm2 sc.n a b
  have n1 := abs_le.1 (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w hVanishA hX)
  have normSq5 := abs_le.1 (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w hVanishB hX)
  have hInnerBound := abs_le.1 (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w J hX)
  have hDistBound := abs_le.1 (Setup2.VanishingWeights.abs_inner_sub_le_norm_mul_dist w hVanishA hVanishB hX)
  have hInnerSubBounds := abs_le.1 (Setup2.VanishingWeights.abs_inner_sub_le_norm_mul_dist w J hVanishA hX)
  have hInnerSubBoundsPrime := abs_le.1 (Setup2.VanishingWeights.abs_inner_sub_le_norm_mul_dist w J hVanishB hX)
  have hTriangle := inner_box_left_of_compatible (J.Y X) (hVanishA.Y X) (hVanishB.Y X)
  have he : 0 < sc.e := sc.tPowInvPos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ 30 * √(sc.e * sc.T) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, inner_comm (hVanishA.Y X ⊞₂ hVanishB.Y X), mul_pow, hs]
  linarith [n1.2, normSq5.2, hInnerBound.2, hDistBound.2, hInnerSubBounds.1, hInnerSubBoundsPrime.1]

theorem sqrt_error_le_lowDigitSum (hT : isAdmissible2 sc) {n : ℝ} (hnNonneg : 0 ≤ n) (hn : n ≤ sc.T ^ (1 / 1000 : ℝ)) :
    60 * n * √(sc.e * sc.T) ≤ lowDigitSum sc 1 * √n := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have he : 0 < sc.e := sc.tPowInvPos
  have hNLeT : n ≤ sc.T := by
    refine hn.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hETPow20Le : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := hT.2.2
    rw [Real.rpow_neg hTPos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hp : 0 < sc.T ^ 20 := by positivity
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have hT5LeT20 : sc.T ^ 5 ≤ sc.T ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hETPow5Le : sc.e * sc.T ^ 5 ≤ 1 := (mul_le_mul_of_nonneg_left hT5LeT20 he.le).trans hETPow20Le
  have hSqrtSqLe : (60 * √n * √(sc.e * sc.T)) ^ 2 ≤ (32 / sc.T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hnNonneg, Real.sq_sqrt (by positivity), div_pow]
    rw [le_div_iff₀ (by positivity)]
    have h1 : n * (sc.e * sc.T) * sc.T ^ 2 ≤ sc.e * sc.T ^ 4 := by
      have : n * (sc.e * sc.T) * sc.T ^ 2 = n * (sc.e * sc.T ^ 3) := by ring
      rw [this, show sc.e * sc.T ^ 4 = sc.T * (sc.e * sc.T ^ 3) by ring]
      exact mul_le_mul_of_nonneg_right hNLeT (by positivity)
    have h2 : sc.e * sc.T ^ 4 * 100 ≤ 1 := by
      have : sc.e * sc.T ^ 4 * 100 ≤ sc.e * sc.T ^ 4 * sc.T := mul_le_mul_of_nonneg_left hHundredLeT (by positivity)
      have e' : sc.e * sc.T ^ 4 * sc.T = sc.e * sc.T ^ 5 := by ring
      linarith
    nlinarith [h1, h2]
  have hle : 60 * √n * √(sc.e * sc.T) ≤ 32 / sc.T :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hSqrtSqLe
  have hAuxBound := ShiftLevelOne.thirty_two_div_T_le_level_one hT
  have hsn : 0 ≤ √n := Real.sqrt_nonneg n
  calc 60 * n * √(sc.e * sc.T) = √n * (60 * √n * √(sc.e * sc.T)) := by
        linear_combination (-60 * √(sc.e * sc.T)) * Real.mul_self_sqrt hnNonneg
    _ ≤ √n * lowDigitSum sc 1 := mul_le_mul_of_nonneg_left (hle.trans hAuxBound) hsn
    _ = lowDigitSum sc 1 * √n := mul_comm _ _

end CombinationSystem

end ZetaTheory.PrimePowerApproximation.BoxSumLinearity
