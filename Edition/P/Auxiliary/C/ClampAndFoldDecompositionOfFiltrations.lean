/- Reading edition
Defines clamp and fold functions summing to the identity, uses them to split a filtration
into a bounded middle piece and outer piece, and proves support, step and distance
properties.
-/

module
public import P.Auxiliary.S.SubspaceUltralimitDegreeData
import P.Auxiliary.F.FiltrationCompositionAndJointMeasures
import P.PrimeCoordinates.S.SymmetricBernoulliAndCenteredIndicators

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GrowthScaleModels.UnitIntervalModel
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L] {a : ℝ} {k : ℝ≥0} {y u v : Filtration2 L}

def clampWindow (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def foldBelow (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem clamp_window_bounds (t : ℝ) : 0 ≤ clampWindow a k t ∧ clampWindow a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem fold_add_clamp : foldBelow a k + clampWindow a k = id := by
  funext t
  simp only [Pi.add_apply, id, foldBelow, clampWindow, max_def, min_def]
  split_ifs <;> linarith [k.coe_nonneg]

theorem admissible_id : MonotoneWithLinearGrowth id := ⟨monotone_id, 1, fun t => by simp⟩

theorem admissible_clamp2 (a : ℝ) (k : ℝ≥0) : MonotoneWithLinearGrowth (clampWindow a k) := by
  refine ⟨fun s t h => by unfold clampWindow; gcongr, k, fun t => ?_⟩
  have m := clamp_window_bounds (a := a) (k := k) t
  rw [abs_of_nonneg m.1]
  nlinarith [mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem admissible_fold (a : ℝ) (k : ℝ≥0) : MonotoneWithLinearGrowth (foldBelow a k) := by
  refine ⟨fun s t h => by unfold foldBelow; gcongr, 1 + k, fun t => ?_⟩
  have e := congrFun (fold_add_clamp (a := a) (k := k)) t
  have m := clamp_window_bounds (a := a) (k := k) t
  simp only [Pi.add_apply, id] at e
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t, mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem lipschitz_fold (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (foldBelow a k) := by
  rw [show foldBelow a k = fun t => max (min t a) (t + -k) from rfl]
  simpa using (LipschitzWith.id.min_const a).max
    (IsometryEquiv.addRight (-(k : ℝ))).isometry.lipschitzWith

def mid (a : ℝ) (k : ℝ≥0) (y : Filtration2 L) : Filtration2 L := comp (clampWindow a k) (admissible_clamp2 a k) y

def combined_hypotheses (a : ℝ) (k : ℝ≥0) (y : Filtration2 L) : Filtration2 L := comp (foldBelow a k) (admissible_fold a k) y

theorem outer_add_mid (a : ℝ) (k : ℝ≥0) (y : Filtration2 L) : combined_hypotheses a k y ⊞₂ mid a k y = y := by
  rw [box_eq_sum, combined_hypotheses, mid,
    FiltrationCalculus.sum_comp_comp _ _ _ _ (fold_add_clamp ▸ admissible_id)]
  simp only [fold_add_clamp, Filtration2.comp_id2]

theorem step_mid (c : ℝ) :
    (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  unfold mid
  split_ifs with h₀ h₁
  · exact FiltrationCalculus.step_comp_eq_top _ _ fun b => h₀.trans (clamp_window_bounds b).1
  · refine FiltrationCalculus.step_comp_of_iff _ _ fun b => ?_
    simp only [clampWindow, max_def, min_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · exact FiltrationCalculus.step_comp_eq_bot _ _ fun b => (clamp_window_bounds b).2.trans_lt (not_le.1 h₁)

theorem step_outer (c : ℝ) : (combined_hypotheses a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  unfold combined_hypotheses
  have := k.coe_nonneg
  split_ifs <;> refine FiltrationCalculus.step_comp_of_iff _ _ fun b => ?_ <;>
    simp only [foldBelow, max_def, min_def] <;> split_ifs <;> constructor <;> intro <;> linarith

theorem step_smul_indicator (T : L) (c : ℝ) :
    (k • indicator2 T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [smul_eq_actOn, transformed_filtration_eq, ite_eq_left rfl, step_const, NNReal.coe_zero]
    split_ifs <;> rfl
  · have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    rw [smul_step_of_ne_zero hk, step_indicator]
    simp only [div_le_iff₀ hk', zero_mul, one_mul]

theorem mid_bounded : (mid a k y).SupportedIn k where
  low c hc := by rw [step_mid, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by
    rw [step_mid, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right (not_le.2 hc)]

theorem outer_bounded {r : ℝ} (h : y.SupportedIn r) : (combined_hypotheses a k y).SupportedIn (r + k) where
  low c hc := by rw [step_outer]; split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by rw [step_outer]; split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem translate_bounded {r c s : ℝ} (h : y.SupportedIn r) (hc : |c| ≤ s) :
    (y.translate2 c).SupportedIn (r + s) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  exact ⟨fun b hb => by rw [step_translate]; exact h.low _ (by linarith),
    fun b hb => by rw [step_translate]; exact h.high _ (by linarith)⟩

theorem dist_outer_le (u v : Filtration2 L) : dist (combined_hypotheses a k u) (combined_hypotheses a k v) ≤ dist u v := by
  simpa [combined_hypotheses] using (Filtration2.lipschitz_comp (admissible_fold a k) (lipschitz_fold a k)).dist_le_mul u v

theorem dist_mid_indicator_sq_le {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • indicator2 (y.step j)) ^ 2 ≤
      k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  let ψ : ℝ → ℝ := fun t => if j ≤ t then k else 0
  have hψ : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ k := fun t => by simp only [ψ]; split_ifs <;> simp [hk]
  have hPsiData : MonotoneWithLinearGrowth ψ := by
    refine ⟨fun s t h => by simp only [ψ]; split_ifs <;> linarith, k, fun t => ?_⟩
    rw [abs_of_nonneg (hψ t).1]
    nlinarith [hψ t, mul_nonneg hk (abs_nonneg t)]
  have e : k • indicator2 (y.step j) = comp ψ hPsiData y := by
    ext c
    rw [step_smul_indicator]
    split_ifs with hc hc'
    · exact (FiltrationCalculus.step_comp_eq_top _ _ fun b => hc.trans (hψ b).1).symm
    · refine (FiltrationCalculus.step_comp_of_iff _ _ fun b => ?_).symm
      simp only [ψ]
      split_ifs <;> constructor <;> intro <;> linarith
    · exact (FiltrationCalculus.step_comp_eq_bot _ _ fun b => (hψ b).2.trans_lt (not_le.1 hc')).symm
  rw [e, mid, Filtration2.dist_comp_sq, ← PrimeCoordinates.BinaryValuation.law_real_Ico_eq_step_sub y (by linarith)]
  calc ∫ t, (clampWindow a k t - ψ t) ^ 2 ∂y.extendedGroupLaw
      ≤ ∫ t, (Set.Ico a (a + k)).indicator (fun _ => (k : ℝ) ^ 2) t ∂y.extendedGroupLaw := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
          ((integrable_const _).indicator measurableSet_Ico) (ae_of_all _ fun t => ?_)
        simp only [clampWindow, ψ, Set.indicator_apply, Set.mem_Ico, max_def, min_def]
        by_cases hI : a ≤ t ∧ t < a + k
        · rw [ite_eq_left hI]; split_ifs <;> nlinarith
        · rw [ite_eq_right hI]; rcases not_and_or.1 hI with hI | hI <;> split_ifs <;> nlinarith
    _ = _ := by rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]

def StepsFrom (y u : Filtration2 L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem steps_from_mid : StepsFrom y (mid a k y) := fun c => by
  rw [step_mid]
  split_ifs <;> simp

theorem steps_from_outer : StepsFrom y (combined_hypotheses a k y) := fun c => by
  rw [step_outer]
  split_ifs <;> exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem StepsFrom.translate2 (h : StepsFrom y u) (c : ℝ) : StepsFrom y (u.translate2 c) := fun d => by
  rw [step_translate]
  exact h _

theorem StepsFrom.comparable_of_steps_from (h : StepsFrom y u) (h' : StepsFrom y v) : StepsComparable u v := fun s t => by
  rcases h s with hs | hs | ⟨b, hb⟩
  · exact Or.inr (hs ▸ le_top)
  · exact Or.inl (hs ▸ bot_le)
  rcases h' t with ht | ht | ⟨b', hb'⟩
  · exact Or.inl (ht ▸ le_top)
  · exact Or.inr (ht ▸ bot_le)
  rw [← hb, ← hb']
  exact (le_total b' b).imp (fun hh => y.anti hh) (fun hh => y.anti hh)

theorem dist_truncate_le_two_mul2 {r : ℝ≥0} (h : v.SupportedIn r) (u : Filtration2 L) : dist u (u.truncate2 r) ≤ 2 * dist u v :=
  dist_truncate_le_two_mul h

end AuxiliaryTheory.GrowthScaleModels.UnitIntervalModel
