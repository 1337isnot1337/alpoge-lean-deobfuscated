/- Reading edition
Defines a score by subtracting degree from summed local pairings and uses approximation
and truncation to establish supermodularity and monotonicity under dimension-preserving
pushforward.
-/

module

public import P.Auxiliary.F.FrobeniusFamilyScoreBounds
public import P.Auxiliary.I.IntegratedDegreeLinearity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
namespace FiltrationScoreEstimates
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : ApproximableFamily Λ M} {ε δ : ℝ}

def familyScore2 (x : ApproximableFamily Λ M) : ℝ := ∑ v ∈ N, ApproximableFamily.localPairing v (z v) x - x.degree4.toReal

theorem local_pairing_bot (s : OnePoint K) (y : M.F) : ApproximableFamily.localPairing s y (⊥ : ApproximableFamily Λ M) = 0 := by
  rw [← ApproximableFamily.const_bot, ApproximableFamily.extension_basic, Filtration2.indicator_bot, inner_zero_left2]
theorem local_pairing_top (s : OnePoint K) (y : M.F) : ApproximableFamily.localPairing s y (⊤ : ApproximableFamily Λ M) = y.mean2 := by
  rw [← ApproximableFamily.const_top, ApproximableFamily.extension_basic, Filtration2.inner_indicator_top]
theorem degree_bot : ApproximableFamily.degree4 (⊥ : ApproximableFamily Λ M) = 0 := by rw [← ApproximableFamily.const_bot, ApproximableFamily.energy_basic_eq_zero]
theorem degree_top : ApproximableFamily.degree4 (⊤ : ApproximableFamily Λ M) = 0 := by rw [← ApproximableFamily.const_top, ApproximableFamily.energy_basic_eq_zero]
theorem familyScore_bot : familyScore2 N z (⊥ : ApproximableFamily Λ M) = 0 := by simp [familyScore2, local_pairing_bot, degree_bot]
theorem familyScore_top : familyScore2 N z (⊤ : ApproximableFamily Λ M) = ∑ v ∈ N, (z v).mean2 := by simp [familyScore2, local_pairing_top, degree_top]

theorem degree_gen_ne_top (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : (ApproximableFamily.gen Λ f 𝔟 h).degree4 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ApproximableFamily.energy_gen_le f 𝔟 h)

theorem degree_sup_inf_ne_top (hx : x.degree4 ≠ ∞) (hy : y.degree4 ≠ ∞) : (x ⊔ y).degree4 ≠ ∞ ∧ (x ⊓ y).degree4 ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (ApproximableFamily.energy_sup_add_inf_le x y))

theorem stageScore_le_familyScore_gen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : frobeniusFamilyScore Λ N z f 𝔟 ≤ familyScore2 N z (ApproximableFamily.gen Λ f 𝔟 h) := by
  simp only [frobeniusFamilyScore, familyScore2, ApproximableFamily.extension_gen]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.degree_nonneg (Λ.Q f).coe_nonneg)
    (ApproximableFamily.energy_gen_le f 𝔟 h)) _

theorem sum_localPairing_uniform_upper (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ApproximableFamily Λ M, dist2 x y ≤ δ → ∑ v ∈ N, ApproximableFamily.localPairing v (z v) x ≤ ∑ v ∈ N, ApproximableFamily.localPairing v (z v) y + ε := by
  have hC : 0 ≤ ∑ v ∈ N, norm2 (z v) := Finset.sum_nonneg fun v _ => normOf_nonneg _
  refine ⟨(ε / (∑ v ∈ N, norm2 (z v) + 1)) ^ 2, by positivity, fun x y h => ?_⟩
  have h₁ : ∑ v ∈ N, (ApproximableFamily.localPairing v (z v) x - ApproximableFamily.localPairing v (z v) y) ≤ ∑ v ∈ N, norm2 (z v) * √(dist2 x y) :=
    Finset.sum_le_sum fun v _ => ApproximableFamily.extension_sub_le v (z v) x y
  have h₂ : √(dist2 x y) ≤ ε / (∑ v ∈ N, norm2 (z v) + 1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (dist2 x y)]

theorem degree_toReal_lower_semicontinuous (y : ApproximableFamily Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ApproximableFamily Λ M, x.degree4 ≠ ∞ → dist2 x y ≤ δ → y.degree4.toReal ≤ x.degree4.toReal + ε := by
  by_contra! badLocus
  choose x fin controlled_approx_of_same_point lt using fun n : ℕ => badLocus (1 / (n + 1)) Nat.one_div_pos_of_nat
  have le : y.degree4 ≤ ENNReal.ofReal (y.degree4.toReal - ε) :=
    ApproximableFamily.energy_le_of_tendsto x y _ (squeeze_zero (fun _ => valDist_nonneg _ _) controlled_approx_of_same_point tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).degree4)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).degree4)]) le
  linarith

theorem familyScore_upper_semicontinuous (y : ApproximableFamily Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ApproximableFamily Λ M, x.degree4 ≠ ∞ → dist2 x y ≤ δ → familyScore2 N z x ≤ familyScore2 N z y + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_localPairing_uniform_upper (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := degree_toReal_lower_semicontinuous y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [familyScore2]
  linarith

theorem eventually_gen_close_degree_le (hx : x.degree4 ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    dist2 (ApproximableFamily.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.degree4 / Λ.Q f ≤ x.degree4.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, controlled_approx_of_same_point, third_joint_of_generation_and_bounds⟩ := x.exists_approx_energy hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, controlled_approx_of_same_point.1, valDist_comm x _ ▸ (ApproximableFamily.dist_le_iff_forall _ _ ε).2 controlled_approx_of_same_point.2, third_joint_of_generation_and_bounds⟩ ?_⟩
  rintro f - ⟨𝔠, h, controlled_approx_of_same_point, third_joint_of_generation_and_bounds⟩
  refine ⟨𝔠.pull Λ, (𝔠.pull_growth_and_degree Λ).2.1.2 h, by rwa [ApproximableFamily.gen_succ_pull], third_joint_of_generation_and_bounds.trans_eq' ?_⟩
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.pull_growth_and_degree Λ).2.2, Q_succ, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem eventually_gen_close_score_ge (hx : x.degree4 ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    dist2 (ApproximableFamily.gen Λ f 𝔟 h) x ≤ δ ∧ familyScore2 N z x ≤ frobeniusFamilyScore Λ N z f 𝔟 + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_localPairing_uniform_upper (Λ := Λ) N z (half_pos hε)
  filter_upwards [eventually_gen_close_degree_le hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, controlled_approx_of_same_point, third_joint_of_generation_and_bounds⟩
  refine ⟨𝔟, h, controlled_approx_of_same_point.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have := con x _ (valDist_comm x _ ▸ controlled_approx_of_same_point.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [ApproximableFamily.extension_gen] at this
  simp only [familyScore2, frobeniusFamilyScore]
  linarith [min_le_right (min δ δ₁) (ε / 2)]

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).SupportedIn R)
include hz

theorem familyScore_supermodular_aux (hx : x.degree4 ≠ ∞) (hy : y.degree4 ≠ ∞) :
    familyScore2 N z x + familyScore2 N z y ≤ familyScore2 N z (x ⊔ y) + familyScore2 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := familyScore_upper_semicontinuous N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := familyScore_upper_semicontinuous N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, controlled_approx_of_same_point, low⟩, other2, h', hApproxBound2, hLowMul⟩ :=
    ((eventually_gen_close_score_ge N z hx hε' hδ).and (eventually_gen_close_score_ge N z hy hε' hδ)).exists
  have profile_le_add_abs := dist_sup_inf_le_add (ApproximableFamily.gen Λ f 𝔟 h) x (ApproximableFamily.gen Λ f other2 h') y
  rw [← ApproximableFamily.gen_sup, ← ApproximableFamily.gen_inf] at profile_le_add_abs
  have := sup _ (degree_gen_ne_top f _ (h.join2 h'))
    (by linarith [min_le_left δ₁ δ₂, valDist_nonneg (ApproximableFamily.gen Λ f _ (h.inf2 h')) (x ⊓ y)])
  have := inf _ (degree_gen_ne_top f _ (h.inf2 h'))
    (by linarith [min_le_right δ₁ δ₂, valDist_nonneg (ApproximableFamily.gen Λ f _ (h.join2 h')) (x ⊔ y)])
  linarith [frobeniusFamilyScore_supermodular Λ (N := N) hz f h h', stageScore_le_familyScore_gen (Λ := Λ) N z f (h.join2 h'),
    stageScore_le_familyScore_gen (Λ := Λ) N z f (h.inf2 h')]

theorem familyScore_le_pushforward_aux {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (hx : x.degree4 ≠ ∞) :
    familyScore2 N z x ≤ familyScore2 N (fun v => d.toFiltration3 (z v)) (ApproximableFamily.pushforward2 d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, closed2⟩ := familyScore_upper_semicontinuous N (fun v => d.toFiltration3 (z v)) (ApproximableFamily.pushforward2 d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, controlled_approx_of_same_point, low⟩ := (eventually_gen_close_score_ge N z hx (half_pos hε) hδ).exists
  have profile_le_add_abs := valDist_map_le (ApproximableFamily.pushforward2 (Λ := Λ) d).monotone (ApproximableFamily.val_pushforward d) (ApproximableFamily.gen Λ f 𝔟 h) x
  rw [ApproximableFamily.pushforward_gen] at profile_le_add_abs
  linarith [closed2 _ (degree_gen_ne_top f _ _) (profile_le_add_abs.trans controlled_approx_of_same_point), frobeniusFamilyScore_le_pushforward Λ (N := N) d hz f h,
    stageScore_le_familyScore_gen (Λ := Λ) N (fun v => d.toFiltration3 (z v)) f (𝔟.pushforward_degree_and_eval_limit d h).1]
end Bounded

theorem local_pairing_indicator (s : OnePoint K) (y : M.F) (x : ApproximableFamily Λ M) : ProjectiveFiltration.localPairing s y (Filtration2.indicator2 x) = ApproximableFamily.localPairing s y x :=
  Filtration2.integratedDegree_boolIndicator (local_pairing_bot s y) x

theorem continuous_localPairing (s : OnePoint K) (x : ApproximableFamily Λ M) : Continuous fun y : M.F => ApproximableFamily.localPairing s y x := by
  refine (LipschitzWith.of_le_add_mul' (norm2 (Filtration2.indicator2 x)) fun y y' => ?_).continuous
  have := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (Filtration2.indicator2 x) s y y'
  rw [local_pairing_indicator, local_pairing_indicator] at this
  linarith

theorem tendsto_familyScore_truncate (x : ApproximableFamily Λ M) :
    Tendsto (fun A : ℝ≥0 => familyScore2 N (fun v => (z v).truncate2 A) x) atTop (𝓝 (familyScore2 N z x)) :=
  (tendsto_finsetSum N fun v _ => ((continuous_localPairing v x).tendsto _).comp (z v).tendsto_truncate).sub_const _

theorem familyScore_supermodular (hx : x.degree4 ≠ ∞) (hy : y.degree4 ≠ ∞) :
    familyScore2 N z x + familyScore2 N z y ≤ familyScore2 N z (x ⊔ y) + familyScore2 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_familyScore_truncate N z x).add (tendsto_familyScore_truncate N z y))
    ((tendsto_familyScore_truncate N z _).add (tendsto_familyScore_truncate N z _))
    fun A => familyScore_supermodular_aux N (fun v => (z v).truncate_supportedIn A) hx hy

theorem familyScore_le_pushforward2 {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (hx : x.degree4 ≠ ∞) :
    familyScore2 N z x ≤ familyScore2 N (fun v => d.toFiltration3 (z v)) (ApproximableFamily.pushforward2 d x) := by
  refine le_of_tendsto_of_tendsto' (tendsto_familyScore_truncate N z x) (tendsto_familyScore_truncate N _ _) fun A => ?_
  simpa only [FiniteRankModel.DimensionPreservingMap.toFiltration3, Filtration2.map_truncate] using
    familyScore_le_pushforward_aux N (fun v => (z v).truncate_supportedIn A) d hx

end FiltrationScoreEstimates
end LocalModels
end AuxiliaryTheory
