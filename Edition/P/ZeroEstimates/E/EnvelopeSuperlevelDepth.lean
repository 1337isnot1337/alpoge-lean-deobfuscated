/- Reading edition
P.M14348 · How long does the support envelope stay above a level?

E(v, μ) = `supportEnvelope m v μ` is the integral from P.M39226. For real c, `depth m c μ` (source
line 12) is the length of the set of all v > 0 with max(c, 0) < E(v, μ). The set itself is
`depthSet` (14). The maximum comes from comparing in [0, ∞], where a negative c is read as 0.

Let m > 0 throughout.

Size. For μ > 0 the set lies in 0 < v < m min(μ, 1)/8, because the envelope is 0 from there on
(24–32). So `depth m c μ` ≤ m min(μ, 1)/8 (45–51). For μ ≤ 0 the set is empty (16–22). In both cases
the length is finite (40–43). The proofs below need this, since `depth` is a real number and an
infinite length would be turned into 0.

Order. For c ≥ 0 the depth is nondecreasing in μ (53–61), and for every real μ it is nonincreasing
in c (63–68). Both follow from inclusions between the sets.

Reading the envelope from the depth. For v > 0, with E nonincreasing in v:
· if v < `depth m c μ`, then max(c, 0) < E(v, μ) (70–84). Otherwise the set would lie in (0, v) and
  its length would be at most v.
· if max(c, 0) < E(v, μ), then v ≤ `depth m c μ` (86–95), because the set contains (0, v].

P.M22506 integrates the depth over c. P.M37907 uses the two implications with v a multiple of μ, to
compare the depth with a number of integer levels.
-/

module
public import P.ZeroEstimates.S.SupportEnvelopeLogarithmicBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open MeasureTheory Set
open scoped ENNReal

def depth (m c μ : ℝ) : ℝ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportEnvelope m v μ}).toReal

def depthSet (m c μ : ℝ) : Set ℝ := {v : ℝ | 0 < v ∧ ENNReal.ofReal c < supportEnvelope m v μ}

theorem supportEnvelope_zero_of_mu_nonpos (m v : ℝ) {μ : ℝ} (hμ : μ ≤ 0) : supportEnvelope m v μ = 0 := by
  have h : μ / 2 ≤ 0 := by linarith
  simp [supportEnvelope, Set.Ioo_eq_empty_of_le h]

theorem depthSet_empty_of_mu_nonpos {m μ : ℝ} (c : ℝ) (hμ : μ ≤ 0) : depthSet m c μ = ∅ := by
  ext v
  simp [depthSet, supportEnvelope_zero_of_mu_nonpos m v hμ]

theorem depthSet_subset_Ioo {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    depthSet m c μ ⊆ Ioo 0 (m * min μ 1 / 8) := by
  rintro v ⟨hLower, hlt⟩
  refine ⟨hLower, ?_⟩
  by_contra hSumLe23
  push_neg at hSumLe23
  have hMulMinLeEightV : m * min μ 1 ≤ 8 * v := by linarith
  rw [supportEnvelope_zero_of_cutoff_le hm hμ hMulMinLeEightV] at hlt
  simp at hlt

theorem volume_depthSet_le {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    volume (depthSet m c μ) ≤ ENNReal.ofReal (m * min μ 1 / 8) := by
  calc volume (depthSet m c μ) ≤ volume (Ioo 0 (m * min μ 1 / 8)) :=
        measure_mono (depthSet_subset_Ioo hm hμ)
    _ = ENNReal.ofReal (m * min μ 1 / 8) := by rw [Real.volume_Ioo, sub_zero]

theorem volume_depthSet_ne_top {m : ℝ} (hm : 0 < m) (c μ : ℝ) : volume (depthSet m c μ) ≠ ⊤ := by
  rcases le_or_gt μ 0 with h | h
  · simp [depthSet_empty_of_mu_nonpos c h]
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_depthSet_le hm h)

theorem depth_le_mul_min_div {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 := by
  have hM : 0 ≤ m * min μ 1 / 8 :=
    div_nonneg (mul_nonneg hm.le (le_min hμ.le zero_le_one)) (by norm_num)
  calc depth m c μ = (volume (depthSet m c μ)).toReal := rfl
    _ ≤ (ENNReal.ofReal (m * min μ 1 / 8)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_depthSet_le hm hμ)
    _ = m * min μ 1 / 8 := ENNReal.toReal_ofReal hM

theorem depth_monotone_mu {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := by
  intro μ μ' h
  show (volume (depthSet m c μ)).toReal ≤ (volume (depthSet m c μ')).toReal
  rcases le_or_gt μ 0 with h0 | h0
  · rw [depthSet_empty_of_mu_nonpos c h0]
    simp
  · refine ENNReal.toReal_mono (volume_depthSet_ne_top hm c μ') (measure_mono ?_)
    rintro v ⟨hWitness, hlt⟩
    exact ⟨hWitness, lt_of_lt_of_le hlt (supportEnvelope_mono_mu m v h)⟩

theorem depth_antitone_level {m : ℝ} (hm : 0 < m) (μ : ℝ) : Antitone fun c : ℝ => depth m c μ := by
  intro c c' h
  show (volume (depthSet m c' μ)).toReal ≤ (volume (depthSet m c μ)).toReal
  refine ENNReal.toReal_mono (volume_depthSet_ne_top hm c μ) (measure_mono ?_)
  rintro v ⟨hWitness, hlt⟩
  exact ⟨hWitness, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hlt⟩

theorem lt_supportEnvelope_of_lt_depth {m c μ v : ℝ} (hm : 0 < m) (hWitness : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < supportEnvelope m v μ := by
  by_contra hle
  push_neg at hle
  have hsub : depthSet m c μ ⊆ Ioo 0 v := by
    rintro w ⟨hw, hlt⟩
    refine ⟨hw, ?_⟩
    by_contra hwv
    push_neg at hwv
    exact lt_irrefl _ (lt_of_lt_of_le hlt ((supportEnvelope_antitone_v hm hwv μ).trans hle))
  have hle' : depth m c μ ≤ v := by
    calc depth m c μ = (volume (depthSet m c μ)).toReal := rfl
      _ ≤ (volume (Ioo (0 : ℝ) v)).toReal := ENNReal.toReal_mono (by simp) (measure_mono hsub)
      _ = v := by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hWitness.le]
  linarith

theorem le_depth_of_lt_supportEnvelope {m c μ v : ℝ} (hm : 0 < m) (hWitness : 0 < v)
    (h : ENNReal.ofReal c < supportEnvelope m v μ) : v ≤ depth m c μ := by
  have hsub : Ioc 0 v ⊆ depthSet m c μ := by
    rintro w ⟨hw, hwv⟩
    exact ⟨hw, lt_of_lt_of_le h (supportEnvelope_antitone_v hm hwv μ)⟩
  calc v = (volume (Ioc (0 : ℝ) v)).toReal := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hWitness.le]
    _ ≤ (volume (depthSet m c μ)).toReal :=
        ENNReal.toReal_mono (volume_depthSet_ne_top hm c μ) (measure_mono hsub)
    _ = depth m c μ := rfl

end ZeroEstimates.RectangleRepresentation
