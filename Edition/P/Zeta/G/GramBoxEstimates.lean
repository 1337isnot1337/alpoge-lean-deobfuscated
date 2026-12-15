/- Reading edition
Relates the norm to distance from zero, bounds squared norm differences, controls Gram
expansions of box sums, and proves symmetry, midpoint linearity and a self bound for the
weighted cross energy.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.GramBoxEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

section Cone

variable {E : Type*} [MetricSpace E] [MetricCone E] [CompleteCATZeroSpace E]

theorem normFromZero_eq_dist_zero3 (p : E) : norm2 p = dist p 0 := by
  rw [← dist_self_box (0 : E) p, zero_box, dist_comm]

theorem norm_from_zero_box_le4 (p r : E) : norm2 (p ⊞₂ r) ≤ norm2 p + norm2 r := by
  have h := dist_box_eq_of_compatible p r (0 : E) 0
  rw [box_zero] at h
  simpa only [← normFromZero_eq_dist_zero3] using h

theorem abs_sq_normFromZero_sub_le (p r : E) :
    |norm2 p ^ 2 - norm2 r ^ 2| ≤ dist p r * (norm2 p + norm2 r) := by
  have h : |norm2 p - norm2 r| ≤ dist p r := by
    rw [normFromZero_eq_dist_zero3 p, normFromZero_eq_dist_zero3 r]
    exact abs_dist_sub_le p r 0
  have e : norm2 p ^ 2 - norm2 r ^ 2 = (norm2 p - norm2 r) * (norm2 p + norm2 r) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (normOf_nonneg _) (normOf_nonneg _))]
  exact mul_le_mul_of_nonneg_right h (add_nonneg (normOf_nonneg _) (normOf_nonneg _))

theorem box_assoc_defect_bounds (f g Θ : E) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (pairing2 (f ⊞₂ g) Θ - pairing2 f Θ - pairing2 g Θ) ∧
    |pairing2 f (g ⊞₂ Θ) - pairing2 f g - pairing2 f Θ - (pairing2 (f ⊞₂ g) Θ - pairing2 f Θ - pairing2 g Θ)| ≤
      dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) * (norm2 ((f ⊞₂ g) ⊞₂ Θ) + norm2 (f ⊞₂ (g ⊞₂ Θ))) / 2 := by
  have n1 := normOf_box_sq (f ⊞₂ g) Θ
  have hNormBoxFG := normOf_box_sq f g
  have hNormFBoxGThetaSq := normOf_box_sq f (g ⊞₂ Θ)
  have hNormBoxGTheta := normOf_box_sq g Θ
  have one_le_I_two := inner_box_left_of_compatible ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have hInnerFWithFGBoxTheta := inner_box_left_of_compatible f (f ⊞₂ g) Θ
  have e2 := MetricCone2.gram_box_self_right f g
  have hInnerGThetaWithFGBoxTheta := inner_box_left_of_compatible (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have hInnerGThetaWithFBoxG := inner_box_left_of_compatible (g ⊞₂ Θ) f g
  have hGramGThetaBoxSelfRight := MetricCone2.gram_box_self_right g Θ
  have hGramThetaGThetaBoxEq2 : pairing2 Θ (g ⊞₂ Θ) = norm2 Θ ^ 2 + pairing2 Θ g := by
    rw [box_comm g Θ]; exact MetricCone2.gram_box_self_right Θ g
  have c1 := inner_comm ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := inner_comm ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have hInnerComm := inner_comm (g ⊞₂ Θ) f
  have hInnerCommGThetaBoxG := inner_comm (g ⊞₂ Θ) g
  have hInnerCommGThetaBoxTheta := inner_comm (g ⊞₂ Θ) Θ
  have hInnerCommThetaG := inner_comm Θ g
  have hd := dist_sq_eq_norm_sq_sub_inner ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  refine ⟨by linarith, ?_⟩
  have hA : pairing2 f (g ⊞₂ Θ) - pairing2 f g - pairing2 f Θ - (pairing2 (f ⊞₂ g) Θ - pairing2 f Θ - pairing2 g Θ) =
      (norm2 (f ⊞₂ (g ⊞₂ Θ)) ^ 2 - norm2 ((f ⊞₂ g) ⊞₂ Θ) ^ 2) / 2 := by
    rw [n1, hNormBoxFG, hNormFBoxGThetaSq, hNormBoxGTheta]; ring
  rw [hA, abs_div, abs_two]
  have h3 := abs_sq_normFromZero_sub_le (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
  rw [dist_comm, add_comm] at h3
  exact div_le_div_of_nonneg_right h3 (by norm_num)

theorem gram_box_box_expansion_le (f g Θ : E) {K δ : ℝ} (hf : norm2 f ≤ K) (hg : norm2 g ≤ K) (hΘ : norm2 Θ ≤ K)
    (hδ : pairing2 (f ⊞₂ g) Θ - pairing2 f Θ - pairing2 g Θ ≤ δ) :
    |pairing2 (f ⊞₂ Θ) (g ⊞₂ Θ) - pairing2 f g - pairing2 f Θ - pairing2 g Θ - norm2 Θ ^ 2| ≤
      δ + 3 * K * √(2 * δ) + (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
  have hK : 0 ≤ K := (normOf_nonneg f).trans hf
  obtain ⟨d1, a1⟩ := box_assoc_defect_bounds f g Θ
  obtain ⟨d2, a2⟩ := box_assoc_defect_bounds (g ⊞₂ Θ) f Θ
  have hGramFGThetaGapNonneg : 0 ≤ pairing2 (f ⊞₂ g) Θ - pairing2 f Θ - pairing2 g Θ := by
    have := inner_box_left_of_compatible Θ f g
    rw [inner_comm Θ f, inner_comm Θ g, inner_comm Θ (f ⊞₂ g)] at this
    linarith
  have hs1 := Real.sqrt_nonneg (2 * δ)
  have hD1 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ≤ √(2 * δ) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hP1 : norm2 ((f ⊞₂ g) ⊞₂ Θ) ≤ 3 * K := by
    have := norm_from_zero_box_le4 (f ⊞₂ g) Θ; have := norm_from_zero_box_le4 f g; linarith
  have hP2 : norm2 (f ⊞₂ (g ⊞₂ Θ)) ≤ 3 * K := by
    have := norm_from_zero_box_le4 f (g ⊞₂ Θ); have := norm_from_zero_box_le4 g Θ; linarith
  have hNormNestedGThetaFThetaLe : norm2 (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ≤ 4 * K := by
    have := norm_from_zero_box_le4 ((g ⊞₂ Θ) ⊞₂ f) Θ; have := norm_from_zero_box_le4 (g ⊞₂ Θ) f
    have := norm_from_zero_box_le4 g Θ; linarith
  have hNormPairedGThetaFThetaLe : norm2 ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ 4 * K := by
    have := norm_from_zero_box_le4 (g ⊞₂ Θ) (f ⊞₂ Θ); have := norm_from_zero_box_le4 g Θ
    have := norm_from_zero_box_le4 f Θ; linarith
  have e1 : |pairing2 f (g ⊞₂ Θ) - pairing2 f g - pairing2 f Θ| ≤ δ + 3 * K * √(2 * δ) := by
    have hm : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) *
        (norm2 ((f ⊞₂ g) ⊞₂ Θ) + norm2 (f ⊞₂ (g ⊞₂ Θ))) ≤ √(2 * δ) * (6 * K) :=
      mul_le_mul hD1 (by linarith) (add_nonneg (normOf_nonneg _) (normOf_nonneg _)) hs1
    rw [abs_le] at a1 ⊢
    constructor <;> nlinarith [a1.1, a1.2]
  have hδ1 : pairing2 ((g ⊞₂ Θ) ⊞₂ f) Θ - pairing2 (g ⊞₂ Θ) Θ - pairing2 f Θ ≤ δ + K * √(2 * δ) := by
    have one_le_I_two := inner_sub_le_norm_mul_dist Θ (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
    have hGramThetaFGThetaBoxEq : pairing2 Θ ((f ⊞₂ g) ⊞₂ Θ) = norm2 Θ ^ 2 + pairing2 Θ (f ⊞₂ g) := by
      rw [box_comm (f ⊞₂ g) Θ]; exact MetricCone2.gram_box_self_right Θ (f ⊞₂ g)
    have hGramThetaGThetaBoxEq : pairing2 Θ (g ⊞₂ Θ) = norm2 Θ ^ 2 + pairing2 Θ g := by
      rw [box_comm g Θ]; exact MetricCone2.gram_box_self_right Θ g
    have hNormThetaMulAssocDistLe : norm2 Θ * dist (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ) ≤ K * √(2 * δ) := by
      rw [dist_comm]; exact mul_le_mul hΘ hD1 dist_nonneg hK
    rw [box_comm (g ⊞₂ Θ) f, inner_comm (f ⊞₂ (g ⊞₂ Θ)) Θ, inner_comm (g ⊞₂ Θ) Θ, hGramThetaGThetaBoxEq, inner_comm Θ g]
    rw [inner_comm Θ (f ⊞₂ g)] at hGramThetaFGThetaBoxEq
    linarith
  have hGramGThetaFThetaGapNonneg : 0 ≤ pairing2 ((g ⊞₂ Θ) ⊞₂ f) Θ - pairing2 (g ⊞₂ Θ) Θ - pairing2 f Θ := by
    have := inner_box_left_of_compatible Θ (g ⊞₂ Θ) f
    rw [inner_comm Θ (g ⊞₂ Θ), inner_comm Θ f, inner_comm Θ ((g ⊞₂ Θ) ⊞₂ f)] at this
    linarith
  have hSqrtErrorNonneg := Real.sqrt_nonneg (2 * (δ + K * √(2 * δ)))
  have hNestedAssocDistLe : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ √(2 * (δ + K * √(2 * δ))) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := ((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) (y := (g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have e2 : |pairing2 (g ⊞₂ Θ) (f ⊞₂ Θ) - pairing2 (g ⊞₂ Θ) f - pairing2 (g ⊞₂ Θ) Θ| ≤
      (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
    have hm : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) *
        (norm2 (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) + norm2 ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ))) ≤
          √(2 * (δ + K * √(2 * δ))) * (8 * K) :=
      mul_le_mul hNestedAssocDistLe (by linarith) (add_nonneg (normOf_nonneg _) (normOf_nonneg _)) hSqrtErrorNonneg
    rw [abs_le] at a2 ⊢
    constructor <;> nlinarith [a2.1, a2.2]
  have c1 := inner_comm (f ⊞₂ Θ) (g ⊞₂ Θ)
  have c2 := inner_comm (g ⊞₂ Θ) f
  have hInnerComm : pairing2 (g ⊞₂ Θ) Θ = norm2 Θ ^ 2 + pairing2 g Θ := by
    rw [inner_comm, box_comm g Θ, MetricCone2.gram_box_self_right, inner_comm Θ g]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem abs_gram_le_of_orthogonal (j c Θ : E) (hc : pairing2 c Θ = 0) :
    |pairing2 j Θ| ≤ (dist (j ⊞₂ Θ) (c ⊞₂ Θ) * (norm2 (j ⊞₂ Θ) + norm2 (c ⊞₂ Θ)) + |norm2 j ^ 2 - norm2 c ^ 2|) / 2 := by
  have h := abs_sq_normFromZero_sub_le (j ⊞₂ Θ) (c ⊞₂ Θ)
  rw [normOf_box_sq j Θ, normOf_box_sq c Θ, hc] at h
  have e : norm2 j ^ 2 + norm2 Θ ^ 2 + 2 * pairing2 j Θ - (norm2 c ^ 2 + norm2 Θ ^ 2 + 2 * 0) =
      2 * pairing2 j Θ + (norm2 j ^ 2 - norm2 c ^ 2) := by ring
  rw [e] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [neg_abs_le (norm2 j ^ 2 - norm2 c ^ 2), le_abs_self (norm2 j ^ 2 - norm2 c ^ 2)]

end Cone

section SupportingLemmas2

theorem integrable_weight_product_div {c d : ℕ → ℝ → ℝ≥0} (hc : ∀ m, Measurable (c m)) (hd : ∀ m, Measurable (d m))
    (hc1 : ∀ m μ, c m μ ≤ 1) (hDLeOne : ∀ m μ, d m μ ≤ 1) {Y : ℝ} (hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Y)
    (m : ℕ) : Integrable (fun μ => (c m μ : ℝ) * d m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact (((NNReal.continuous_coe.measurable.comp (hc m)).mul
      (NNReal.continuous_coe.measurable.comp (hd m))).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (c m μ : ℝ) * d m μ / μ := div_nonneg (mul_nonneg (c m μ).2 (d m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : c m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
      have h1 : (c m μ : ℝ) ≤ 1 := by exact_mod_cast hc1 m μ
      have h2 : (d m μ : ℝ) ≤ 1 := by exact_mod_cast hDLeOne m μ
      rw [div_eq_mul_inv]
      calc (c m μ : ℝ) * d m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
        _ = μ⁻¹ := by ring

theorem crossEnergy_comm (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : crossEnergy n a b = crossEnergy n b a := by
  unfold crossEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem crossEnergy_midpoint_right {n : ℕ} {c a b : ℕ → ℝ → ℝ≥0}
    (hIntegrableA : ∀ m, Integrable (fun μ => (c m μ : ℝ) * a m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))))
    (hIntegrableB : ∀ m, Integrable (fun μ => (c m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    crossEnergy n c ((1 / 2 : ℝ≥0) • (a + b)) = (crossEnergy n c a + crossEnergy n c b) / 2 := by
  unfold crossEnergy
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * (((1 / 2 : ℝ≥0) • (a + b)) m μ : ℝ) / μ =
      1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * a m μ / μ) +
        1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * b m μ / μ) := by
    intro m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hIntegrableA m).const_mul _) ((hIntegrableB m).const_mul _)]
    congr 1
    funext μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun m _ => key m, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem crossEnergy_self_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Q : ℕ} [NeZero Q] {c : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc Q c) {Z : SampleDomain → ZMod Q} (hDataZ : Uniform2 Z) : crossEnergy sc.n c c ≤ sc.n * Real.log sc.Y := by
  obtain ⟨P, hPGood, -⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω (J.names Z hDataZ) sc.e_lt_one
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.primeGe P hPGood
  have hOneLeY : 1 ≤ sc.Y := by linarith [(sc.bounded2 P hPGood).2]
  have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.bounded2 P hPGood).1, (sc.bounded2 P hPGood).2]⟩
  exact crossEnergy_le_log_Y J.toBoundedStep.1 J.le_one hOneLeY hs

end SupportingLemmas2

end ZetaTheory.PrimePowerApproximation.GramBoxEstimates
