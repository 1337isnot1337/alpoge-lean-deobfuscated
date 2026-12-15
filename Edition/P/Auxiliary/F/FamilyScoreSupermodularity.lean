/- Reading edition
Defines a score combining local pairings and degree for approximable families, evaluates
it at bottom and top, proves continuity and approximation bounds, supermodularity under
join and meet, and monotonicity under pushforward.
-/

module
public import P.Auxiliary.P.PairingScoreShiftAveraging
public import P.Auxiliary.I.IntegratedDegreeLinearityAndIntegrability

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
namespace ShiftDiscretize
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : ApproximableFamily Λ M} {ε δ : ℝ}

def familyScore2 (x : ApproximableFamily Λ M) : ℝ := ∑ v ∈ N, ApproximableFamily.localPairing v (z v) x - x.degree4.toReal

theorem local_pairing_bot (s : OnePoint K) (y : M.F) : ApproximableFamily.localPairing s y (⊥ : ApproximableFamily Λ M) = 0 := by
  rw [← ApproximableFamily.const_bot, ApproximableFamily.extension_basic, Filtration2.indicator_bot, gram_zero_left4]
theorem local_pairing_top (s : OnePoint K) (y : M.F) : ApproximableFamily.localPairing s y (⊤ : ApproximableFamily Λ M) = y.mean2 := by
  rw [← ApproximableFamily.const_top, ApproximableFamily.extension_basic, Filtration2.inner_indicator_top]
theorem degree_bot : ApproximableFamily.degree4 (⊥ : ApproximableFamily Λ M) = 0 := by rw [← ApproximableFamily.const_bot]; exact ApproximableFamily.energy_basic_eq_zero _
theorem degree_top : ApproximableFamily.degree4 (⊤ : ApproximableFamily Λ M) = 0 := by rw [← ApproximableFamily.const_top]; exact ApproximableFamily.energy_basic_eq_zero _
theorem familyScore_bot : familyScore2 N z (⊥ : ApproximableFamily Λ M) = 0 := by simp [familyScore2, local_pairing_bot, degree_bot]
theorem familyScore_top : familyScore2 N z (⊤ : ApproximableFamily Λ M) = ∑ v ∈ N, (z v).mean2 := by simp [familyScore2, local_pairing_top, degree_top]

theorem degree_gen_ne_top (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : (ApproximableFamily.gen Λ f 𝔟 h).degree4 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ApproximableFamily.energy_gen_le f 𝔟 h)

theorem degree_sup_inf_ne_top (hx : x.degree4 ≠ ∞) (hy : y.degree4 ≠ ∞) : (x ⊔ y).degree4 ≠ ∞ ∧ (x ⊓ y).degree4 ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (ApproximableFamily.energy_sup_add_inf_le x y))

theorem stageScore_le_familyScore_gen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : normalizedDegreeScore Λ N z f 𝔟 ≤ familyScore2 N z (ApproximableFamily.gen Λ f 𝔟 h) := by
  simp only [normalizedDegreeScore, familyScore2, ApproximableFamily.extension_gen]
  linarith [ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.degree_nonneg (Λ.Q f).coe_nonneg)
    (ApproximableFamily.energy_gen_le (Λ := Λ) f 𝔟 h)]

theorem sum_localPairing_uniform_upper (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ApproximableFamily Λ M, dist2 x y ≤ δ → ∑ v ∈ N, ApproximableFamily.localPairing v (z v) x ≤ ∑ v ∈ N, ApproximableFamily.localPairing v (z v) y + ε := by
  set S := ∑ v ∈ N, norm2 (z v)
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => normOf_nonneg _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy => ?_⟩
  have hr : √(dist2 x y) ≤ ε / (S + 1) := (Real.sqrt_le_sqrt hxy).trans_eq
      (Real.sqrt_sq (by positivity))
  have key := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    (ApproximableFamily.extension_sub_le v (z v) x y).trans (mul_le_mul_of_nonneg_left hr (normOf_nonneg _))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

theorem degree_toReal_lower_semicontinuous (y : ApproximableFamily Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ApproximableFamily Λ M, x.degree4 ≠ ∞ → dist2 x y ≤ δ → y.degree4.toReal ≤ x.degree4.toReal + ε := by
  by_contra hno
  push Not at hno
  choose u hu using fun n : ℕ => hno (1 / (n + 1)) Nat.one_div_pos_of_nat
  have pos : 0 ≤ y.degree4.toReal - ε := by linarith [(hu 0).2.2, ENNReal.toReal_nonneg (a := (u 0).degree4)]
  have hle := ApproximableFamily.energy_le_of_tendsto u y (ENNReal.ofReal (y.degree4.toReal - ε))
    (squeeze_zero (fun n => valDist_nonneg _ _) (fun n => (hu n).2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n => by
    rw [← ENNReal.ofReal_toReal (hu n).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hu n).2.2])
  linarith [ENNReal.toReal_le_of_le_ofReal pos hle]

theorem familyScore_upper_semicontinuous (y : ApproximableFamily Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ApproximableFamily Λ M, x.degree4 ≠ ∞ → dist2 x y ≤ δ → familyScore2 N z x ≤ familyScore2 N z y + ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := sum_localPairing_uniform_upper N z (half_pos hε)
  obtain ⟨δ₂, h₂, H₂⟩ := degree_toReal_lower_semicontinuous y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx hxy => ?_⟩
  simp only [familyScore2]
  linarith [H₁ x y (hxy.trans (min_le_left _ _)), H₂ x hx (hxy.trans (min_le_right _ _))]

private theorem exists_gen_eq_and_normalized_degree_eq (f n : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ∃ (𝔠 : SaturatedFamily M) (hc : 𝔠.HasFiniteDegree),
    ApproximableFamily.gen Λ (f + n) 𝔠 hc = ApproximableFamily.gen Λ f 𝔟 h ∧ 𝔠.degree4 / Λ.Q (f + n) = 𝔟.degree4 / Λ.Q f := by
  induction n with
  | zero => exact ⟨𝔟, h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨𝔠, hc, e, d⟩ := ih
    refine ⟨𝔠.pull Λ, (𝔠.pull_degree_eq Λ).2.1.2 hc, (ApproximableFamily.gen_succ_pull (f + n) hc).trans e, ?_⟩
    rw [← d, (𝔠.pull_degree_eq Λ).2.2, ← add_assoc, Q_succ, NNReal.coe_mul, NNReal.coe_natCast,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Λ.q_pos.ne')]

theorem eventually_gen_close_degree_le (hx : x.degree4 ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    dist2 (ApproximableFamily.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.degree4 / Λ.Q f ≤ x.degree4.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, ⟨h, controlled_approx_of_same_point⟩, hd⟩ := ApproximableFamily.exists_approx_energy x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨𝔠, hc, e, d⟩ := exists_gen_eq_and_normalized_degree_eq f₀ n 𝔟 h
  refine ⟨𝔠, hc, ?_, d.le.trans hd⟩
  rw [e, valDist_comm]
  exact (ApproximableFamily.dist_le_iff_forall _ _ _).2 controlled_approx_of_same_point

theorem eventually_gen_close_score_ge (hx : x.degree4 ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree),
    dist2 (ApproximableFamily.gen Λ f 𝔟 h) x ≤ δ ∧ familyScore2 N z x ≤ normalizedDegreeScore Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := sum_localPairing_uniform_upper N z (half_pos hε)
  have m := min_le_right δ (min η (ε / 2))
  filter_upwards [eventually_gen_close_degree_le hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, controlled_approx_of_same_point, hd⟩
  refine ⟨𝔟, h, controlled_approx_of_same_point.trans (min_le_left _ _), ?_⟩
  have c := H x _ ((valDist_comm _ _).le.trans (controlled_approx_of_same_point.trans (m.trans (min_le_left _ _))))
  simp only [familyScore2, normalizedDegreeScore, ApproximableFamily.extension_gen] at c ⊢
  linarith [m.trans (min_le_right η (ε / 2))]

private theorem dist_pushforward_le {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (a b : ApproximableFamily Λ M) :
    dist2 (ApproximableFamily.pushforward2 d a) (ApproximableFamily.pushforward2 d b) ≤ dist2 a b := by
  have h₁ := ValuedLattice.val_mono ((ApproximableFamily.pushforward2 d).mono.le_map_sup a b)
  have h₂ := ValuedLattice.val_mono ((ApproximableFamily.pushforward2 d).mono.map_inf_le a b)
  rw [ApproximableFamily.val_pushforward] at h₁ h₂
  simp only [ValuedLattice.dist2]
  linarith

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).SupportedIn R)
include hz

theorem familyScore_supermodular_aux (hx : x.degree4 ≠ ∞) (hy : y.degree4 ≠ ∞) :
    familyScore2 N z x + familyScore2 N z y ≤ familyScore2 N z (x ⊔ y) + familyScore2 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hQuarterPos : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, H₁⟩ := familyScore_upper_semicontinuous N z (x ⊔ y) hQuarterPos
  obtain ⟨δ₂, h₂, H₂⟩ := familyScore_upper_semicontinuous N z (x ⊓ y) hQuarterPos
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, hNormA, hBoundedA⟩, ⟨𝔟, hb, nb, hDistBound⟩⟩ :=
    ((eventually_gen_close_score_ge N z hx hQuarterPos hδ).and (eventually_gen_close_score_ge N z hy hQuarterPos hδ)).exists
  have j := ApproximableFamily.gen_sup f ha hb ▸ stageScore_le_familyScore_gen (Λ := Λ) N z f (ha.join2 hb)
  have i := ApproximableFamily.gen_inf f ha hb ▸ stageScore_le_familyScore_gen (Λ := Λ) N z f (ha.inf2 hb)
  set a := ApproximableFamily.gen Λ f 𝔞 ha
  set b := ApproximableFamily.gen Λ f 𝔟 hb
  have controlled_approx_of_same_point := dist_sup_inf_le_add a x b y
  have := valDist_nonneg (a ⊔ b) (x ⊔ y)
  have := valDist_nonneg (a ⊓ b) (x ⊓ y)
  have := min_le_left δ₁ δ₂
  have := min_le_right δ₁ δ₂
  have fab := degree_sup_inf_ne_top (degree_gen_ne_top (Λ := Λ) f 𝔞 ha) (degree_gen_ne_top (Λ := Λ) f 𝔟 hb)
  linarith [frobeniusFamilyScore_supermodular Λ (N := N) hz f ha hb, H₁ _ fab.1 (by linarith),
    H₂ _ fab.2 (by linarith)]

theorem familyScore_le_pushforward_aux {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (hx : x.degree4 ≠ ∞) :
    familyScore2 N z x ≤ familyScore2 N (fun v => d.toFiltration3 (z v)) (ApproximableFamily.pushforward2 d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := familyScore_upper_semicontinuous N (fun v => d.toFiltration3 (z v)) (ApproximableFamily.pushforward2 d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, controlled_approx_of_same_point, hd⟩ := (eventually_gen_close_score_ge N z hx (half_pos hε) hδ).exists
  have hLambdaAux := frobeniusFamilyScore_le_pushforward Λ (N := N) d hz f h
  have le := ApproximableFamily.pushforward_gen d f h ▸
    stageScore_le_familyScore_gen (Λ := Λ) N (fun v => d.toFiltration3 (z v)) f (𝔟.pushforward_degree_and_eval_limit d h).1
  linarith [H _ (ne_top_of_le_ne_top (degree_gen_ne_top f 𝔟 h) (ApproximableFamily.degree_pushforward_le d _))
    ((dist_pushforward_le d _ _).trans controlled_approx_of_same_point)]
end Bounded

theorem local_pairing_indicator (s : OnePoint K) (y : M.F) (x : ApproximableFamily Λ M) : ProjectiveFiltration.localPairing s y (Filtration2.indicator2 x) = ApproximableFamily.localPairing s y x :=
  Filtration2.integratedDegree_boolIndicator (local_pairing_bot s y) x

theorem continuous_local_pairing (s : OnePoint K) (x : ApproximableFamily Λ M) : Continuous fun y : M.F => ApproximableFamily.localPairing s y x := by
  refine (LipschitzWith.of_le_add_mul' (norm2 (Filtration2.indicator2 x : ProjectiveFiltration Λ M)) fun y y' => ?_).continuous
  rw [← local_pairing_indicator, ← local_pairing_indicator]
  linarith [ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (Filtration2.indicator2 x) s y y']

theorem tendsto_familyScore_truncate (x : ApproximableFamily Λ M) :
    Tendsto (fun A : ℝ≥0 => familyScore2 N (fun v => (z v).truncate2 A) x) atTop (𝓝 (familyScore2 N z x)) := by
  simp only [familyScore2]
  exact (tendsto_finsetSum _ fun v _ => ((continuous_local_pairing v x).tendsto (z v)).comp
      (Filtration2.tendsto_truncate (z v))).sub_const _

theorem familyScore_supermodular (hx : x.degree4 ≠ ∞) (hy : y.degree4 ≠ ∞) :
    familyScore2 N z x + familyScore2 N z y ≤ familyScore2 N z (x ⊔ y) + familyScore2 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_familyScore_truncate N z x).add (tendsto_familyScore_truncate N z y))
    ((tendsto_familyScore_truncate N z _).add (tendsto_familyScore_truncate N z _))
    fun A => familyScore_supermodular_aux N (fun v => Filtration2.truncate_supportedIn (z v) A) hx hy

theorem familyScore_le_pushforward2 {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (hx : x.degree4 ≠ ∞) :
    familyScore2 N z x ≤ familyScore2 N (fun v => d.toFiltration3 (z v)) (ApproximableFamily.pushforward2 d x) := by
  have clip (A : ℝ≥0) (y : M.F) : d.toFiltration3 (y.truncate2 A) = (d.toFiltration3 y).truncate2 A := Filtration2.map_truncate _ _ _ A y
  refine le_of_tendsto_of_tendsto' (tendsto_familyScore_truncate N z x) ?_
    fun A => familyScore_le_pushforward_aux N (fun v => Filtration2.truncate_supportedIn (z v) A) d hx
  simpa only [clip] using tendsto_familyScore_truncate N (fun v => d.toFiltration3 (z v)) (ApproximableFamily.pushforward2 d x)

end ShiftDiscretize
end LocalModels
end AuxiliaryTheory
