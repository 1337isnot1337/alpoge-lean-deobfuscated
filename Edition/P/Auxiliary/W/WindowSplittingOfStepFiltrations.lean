/- Reading edition
Splits a filtration into a clamped window part and a folded outer part summing to the
original. Computes their steps, boundedness and Lipschitz properties, and bounds distances
to indicator approximations and truncations.
-/

module

public import P.Auxiliary.L.LatticeUltralimitAndAdjustedDegrees
import P.Auxiliary.F.FiltrationSumAndProfileCalculus
import P.PrimeCoordinates.C.CenteredIndicatorsAndSymmetricLaws

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L] {a : ℝ} {k : ℝ≥0} {y u v : Filtration2 L}

def clampWindow (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def foldBelow (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem clamp_window_bounds (t : ℝ) : 0 ≤ clampWindow a k t ∧ clampWindow a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem fold_add_clamp : foldBelow a k + clampWindow a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, foldBelow, clampWindow, id, min_def, max_def]
  split_ifs <;> linarith

theorem admissible_id : FrobeniusData id := ⟨monotone_id, 1, fun t => by simp⟩

theorem admissible_clamp2 (a : ℝ) (k : ℝ≥0) : FrobeniusData (clampWindow a k) := by
  refine ⟨fun s t h => by unfold clampWindow; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (clamp_window_bounds t).1]
  exact (clamp_window_bounds t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

theorem admissible_fold (a : ℝ) (k : ℝ≥0) : FrobeniusData (foldBelow a k) := by
  refine ⟨fun s t h => by unfold foldBelow; gcongr, 1 + k, fun t => ?_⟩
  have sum : foldBelow a k t + clampWindow a k t = t := congrFun fold_add_clamp t
  obtain ⟨h₀, h₁⟩ := clamp_window_bounds (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem lipschitz_fold (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (foldBelow a k) := by
  have profile_le_add_abs := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at profile_le_add_abs

def mid (a : ℝ) (k : ℝ≥0) (y : Filtration2 L) : Filtration2 L := comp (clampWindow a k) (admissible_clamp2 a k) y

def combined_hypotheses (a : ℝ) (k : ℝ≥0) (y : Filtration2 L) : Filtration2 L := comp (foldBelow a k) (admissible_fold a k) y

theorem outer_add_mid (a : ℝ) (k : ℝ≥0) (y : Filtration2 L) : combined_hypotheses a k y ⊞₂ mid a k y = y := by
  rw [combined_hypotheses, mid, box_comp_comp _ _ _ _ (fold_add_clamp ▸ admissible_id)]
  simpa only [fold_add_clamp] using comp_id2 admissible_id y

theorem step_mid (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact FiltrationCalculus.step_comp_eq_top _ _ fun b => h₀.trans (clamp_window_bounds b).1
  · refine FiltrationCalculus.step_comp_of_iff _ _ fun b => ?_
    simp only [clampWindow, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact FiltrationCalculus.step_comp_eq_bot _ _ fun b => (clamp_window_bounds b).2.trans_lt (not_le.1 h₁)

theorem step_outer (c : ℝ) : (combined_hypotheses a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine FiltrationCalculus.step_comp_of_iff _ _ fun b => ?_
    simp only [foldBelow, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine FiltrationCalculus.step_comp_of_iff _ _ fun b => ?_
    simp only [foldBelow, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem step_smul_indicator (T : L) (c : ℝ) : (k • indicator2 T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [MetricCone.zero_smul2, zero_step]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [smul_step_of_ne_zero hk, step_indicator, div_le_iff₀ pos, zero_mul, one_mul]

theorem mid_bounded : (mid a k y).SupportedIn k where
  low c hc := by rw [step_mid, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [step_mid, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem outer_bounded {r : ℝ} (h : y.SupportedIn r) : (combined_hypotheses a k y).SupportedIn (r + k) where
  low c hc := by
    rw [step_outer]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [step_outer]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem translate_bounded {r c s : ℝ} (h : y.SupportedIn r) (hc : |c| ≤ s) : (y.translate2 c).SupportedIn (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

theorem dist_outer_le (u v : Filtration2 L) : dist (combined_hypotheses a k u) (combined_hypotheses a k v) ≤ dist u v := by
  simpa only [combined_hypotheses, NNReal.coe_one, one_mul] using
    (lipschitz_comp (admissible_fold a k) (lipschitz_fold a k)).dist_le_mul u v

theorem dist_mid_indicator_sq_le {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • indicator2 (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have level2 : FrobeniusData fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jump2 : k • indicator2 (y.step j) = comp _ level2 y := by
    ext c
    rw [step_smul_indicator]
    split_ifs with c₀ c₁
    · exact (FiltrationCalculus.step_comp_eq_top _ _ fun b => by split_ifs <;> linarith).symm
    · exact (FiltrationCalculus.step_comp_of_iff _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (FiltrationCalculus.step_comp_eq_bot _ _ fun b => by split_ifs <;> linarith).symm
  rw [jump2, mid, dist_comp_sq, ← PrimeCoordinates.ProjectiveTripleExtensions.law_real_Ico_eq_step_sub y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := clamp_window_bounds (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [clampWindow, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [clampWindow, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

def StepsFrom (y u : Filtration2 L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem steps_from_mid : StepsFrom y (mid a k y) := fun c => by
  rw [step_mid]
  split_ifs <;> simp

theorem steps_from_outer : StepsFrom y (combined_hypotheses a k y) := fun c => by
  rw [step_outer]
  split_ifs <;> simp

theorem StepsFrom.translate2 (h : StepsFrom y u) (c : ℝ) : StepsFrom y (u.translate2 c) := fun _ => h _

theorem StepsFrom.comparable_of_steps_from (h : StepsFrom y u) (h' : StepsFrom y v) : StepsComparable u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem dist_truncate_le_two_mul2 {r : ℝ≥0} (h : v.SupportedIn r) (u : Filtration2 L) : dist u (u.truncate2 r) ≤ 2 * dist u v := by
  have short := (lipschitz_truncate r).dist_le_mul u v
  rw [h.truncate_eq_self, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.truncate2 r) v]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
