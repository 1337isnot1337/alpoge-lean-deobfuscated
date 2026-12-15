import RationalAbc.RuleRescaling
import RationalAbc.Growth

/-!
# The finite list of sizes for explicit raw selection

Start at J ≥ explicitGrowth n m. A positive root t of J is large enough
to fit the source's list of sizes between t² and 2J. The cardinality
bound is independent of J. This is the numerical part of the passage
from an input for arbitrary finite sets of sizes to a raw rule estimate.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M23956 · lines 12–18
structure ScaleBounds (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  log_le : Real.log J ≤ t
  J_large : 20 ≤ J
  b_large : 20 ≤ b
  parameters : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  power_le : t ^ C ≤ J
  short_power_le : t ^ (10 * (b + 30)) ≤ J

-- Project 11 · P.M14276 · lines 137–142
def firstSize (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2

open Classical in
def requiredSizes (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image
    fun i : ℕ => firstSize J t Q + i * (J / (Q : ℝ) ^ 13))

-- Project 11 · P.M77876 · lines 14–43
theorem explicit_scale_bounds {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((orderCutoff 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJ : t ^ (growthParameter n * 530) ≤ J)
    (hlog : Real.log J ≤ t) : ScaleBounds n (growthParameter n) (growthParameter n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ orderCutoff 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ orderCutoff 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have horder : 2000 ≤ orderCutoff 2000 n := le_max_right _ _
  have hcube : (orderCutoff 2000 n : ℝ) + 1 ≤ ((orderCutoff 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((orderCutoff 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have hpowers : ∀ k ≤ growthParameter n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJ
  have htJ : t ≤ J := by simpa using hpowers 1 (by unfold growthParameter; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  -- Take logarithms of t^C ≤ J, using log t ≥ 1.
  have hC : t ^ (growthParameter n * 530) ≤ J := hJ
  have hexponent : ((growthParameter n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((growthParameter n * 530 : ℕ) : ℝ) ≤ (growthParameter n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (growthParameter n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := hlog
  exact ⟨hlog, by linarith, by unfold growthParameter; omega, ⟨hexponent, by linarith, by nlinarith⟩, hC,
    hpowers _ (by unfold growthParameter; omega)⟩

theorem log_le_scale {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((orderCutoff 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJ : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ orderCutoff 2000 n := Nat.cast_nonneg _
  have hcube : (1 : ℝ) ≤ ((orderCutoff 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have hlog_nonneg : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans hJ)
  have hpowers : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

-- Project 11 · P.M58663 · lines 40–98
private theorem quadratic_le {b : ℕ} {J t : ℝ} (ht : 8 ≤ t)
    (hJ : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J :=
  calc 8 * t ^ 2 ≤ t * t ^ 2 := by gcongr
    _ = t ^ 3 := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ J := hJ

private theorem size_count_budget {Q t : ℝ} (hQ : 100 ≤ Q) (ht : Q ^ 200 ≤ t) :
    400 * Q ^ 14 ≤ t ^ 3 :=
  calc 400 * Q ^ 14 ≤ Q ^ 2 * Q ^ 14 := by gcongr; nlinarith
    _ = Q ^ 16 := by ring
    _ ≤ (Q ^ 200) ^ 3 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ t ^ 3 := by gcongr

theorem requiredSizes_bounds {n b C Q : ℕ} {c₀ J t : ℝ} (hscale : ScaleBounds n b C c₀ J t) (hQ : 100 ≤ Q)
    (hn : n ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    (∀ z ∈ requiredSizes J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (n : ℝ) * (requiredSizes J t Q).card ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have ht_lower : (Q : ℝ) ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans ht
  have hJ : 8 * t ^ 2 ≤ J := quadratic_le (by linarith) hscale.short_power_le
  have hJ_nonneg : 0 ≤ J := by linarith [hscale.J_large]
  have h12 : 100 ≤ (Q : ℝ) ^ 12 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h13 : 100 ≤ (Q : ℝ) ^ 13 := hQ'.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hmargin : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left hJ_nonneg (by norm_num) h12
  have hstep : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left hJ_nonneg (by norm_num) h13
  -- The largest step index is Q^13 + 1.
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [requiredSizes, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by
              gcongr; exact_mod_cast (by omega : i ≤ Q ^ 13 + 1)
          _ = J + J / (Q : ℝ) ^ 13 := by rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
      have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      unfold firstSize
      constructor <;> nlinarith
  -- Count the image before insertion, allowing repeated values.
  · have hc : (requiredSizes J t Q).card ≤ Q ^ 13 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q ^ 13 + 2))
        (f := fun i : ℕ => firstSize J t Q + i * (J / (Q : ℝ) ^ 13))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((requiredSizes J t Q).card : ℝ) ≤ 4 * (Q : ℝ) ^ 13 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100 * (n : ℝ) * (requiredSizes J t Q).card ≤ 100 * Q * (4 * (Q : ℝ) ^ 13) := by
          gcongr
      _ = 400 * (Q : ℝ) ^ 14 := by ring
      _ ≤ t ^ 3 := size_count_budget hQ' ht

theorem ruleSize_bounds {T : RuleSystem} {s : LocalParameters} {m : ℕ} (hyp :
    RuleSize T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have hnm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have hm : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have hn : 0 < T.n := let ⟨l⟩ :=
      hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have hm_cube : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨hnm, hn, by omega, by omega⟩

-- Project 11 · P.M35315 · lines 16–33 · using the proved intermediate scale
theorem sizes_for_selection {T : RuleSystem} {s : LocalParameters} {m : ℕ} {J : ℝ}
    (hyp : RuleSize T s m) (hJ : explicitGrowth T.n m ≤ J) :
    ∃ t : ℝ, ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t ∧
      10 ^ 6 * ((orderCutoff 2000 T.n : ℝ) + 1) ^ 3 ≤ t ∧
      t ^ (growthParameter T.n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ T.n ≤ √t ∧
      (∀ z ∈ requiredSizes J t (100 * m ^ 3), t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (T.n : ℝ) * (requiredSizes J t (100 * m ^ 3)).card ≤ t ^ 3 := by
  obtain ⟨-, n0, hQ, hnQ⟩ := ruleSize_bounds hyp
  have hcube : 10 ^ 6 * (orderCutoff 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ hnQ
    have h₁ : orderCutoff 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold orderCutoff; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (orderCutoff 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, ht_lower, hK, hlog⟩ := intermediateScaleBound T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [explicitGrowth, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) hJ)
  have hT : 10 ^ 6 * ((orderCutoff 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ ht_lower
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 hcube)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := requiredSizes_bounds (explicit_scale_bounds hT hK (log_le_scale n0 hT hK hlog)) hQ hnQ ht_lower
  exact ⟨t, ht_lower, hT, hK, hlog, s₁, s₂⟩

-- Fix the arithmetic setting used at P.M35315 lines 13–15. Certified
-- represents existence of a witness with the numerical conditions,
-- scale bounds and prescribed size set in P.M12451 lines 15–16.
variable (Certified : ℕ → ℝ → ℝ → Finset ℝ → Prop)

-- Project 11 · P.M12451 · lines 13–16 · abstract witness
def SizeConstruction : Prop :=
  ∀ (n : ℕ) (J t : ℝ) (S : Finset ℝ), 0 < n →
    10 ^ 6 * ((orderCutoff 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (growthParameter n * 530) ≤ J →
    5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ S, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * S.card ≤ t ^ 3 →
    Certified n J t S

-- Project 11 · P.M14276 · lines 160–168 · abstract witness
-- Project 11 · P.M24522 · lines 327–331 · abstract witness
def SelectionFromSizes (D : LocalLengthModel) : Prop :=
  ∀ (T : RuleSystem) (threshold : T.V → ℝ) (s : LocalParameters) (m Q₀ : ℕ) (J t : ℝ),
    Certified T.n J t (requiredSizes J t (100 * m ^ 3)) →
    100 ≤ 100 * m ^ 3 → 0 < T.n → T.n ≤ 100 * m ^ 3 → ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t →
    RuleSize T s m → (∀ r ∈ T.rules, 0 ≤ threshold r.z ∧ threshold r.z ≤ T.k) →
    0 ≤ J → (100 * m ^ 3) ^ 12 ≤ Q₀ → RawSelection D T threshold s m Q₀ J

-- Project 11 · P.M35315 · lines 34–41 · abstract witness
theorem explicit_raw_rule_estimate {D : LocalLengthModel} (build : SizeConstruction Certified)
    (select : SelectionFromSizes Certified D) : RawRuleEstimate D explicitGrowth := by
  intro T threshold s m J hyp hl hJ
  obtain ⟨-, hn, hQ, hnQ⟩ := ruleSize_bounds hyp
  obtain ⟨t, ht, hT, hK, hlog, hrange, hcard⟩ := sizes_for_selection hyp hJ
  have hcert := build _ _ _ _ hn hT hK hlog hrange hcard
  refine select T threshold s m _ J t hcert hQ hn hnQ ht hyp hl ((Nat.cast_nonneg _).trans hJ) ?_
  unfold explicitGrowth
  exact ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))).trans
    (Nat.le_self_pow (by unfold growthParameter; omega) _)

end RationalAbcReading.Preliminary
