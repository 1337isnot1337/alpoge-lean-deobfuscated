import RationalAbc.RuleSizes

/-!
# Paying for errors in the rank estimates

A relative rank subtracts two measurements. Each incurs an error, so
both contribute. The signed coefficient on the left costs its absolute
value times that error, while each nonnegative factor coefficient occurs
twice on the right. Together with the cost estimate divided by N these
losses fit inside the final allowance of 1 / m.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

-- Project 11 · P.M21395 · lines 5–15
private theorem comparison_sum {α : Type} (pl : List α) (c a b a' b' : α → ℝ)
    (t δ : ℝ) (hc : ∀ f ∈ pl, 0 ≤ c f)
    (hab : ∀ f ∈ pl, |a f - t * a' f| ≤ δ ∧ |b f - t * b' f| ≤ δ) :
    (pl.map fun f => c f * (a f + b f)).sum ≤
      t * (pl.map fun f => c f * (a' f + b' f)).sum + 2 * δ * (pl.map c).sum := by
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine List.sum_le_sum fun f hf => ?_
  obtain ⟨ha, hb⟩ := hab f hf
  have h : a f + b f ≤ t * (a' f + b' f) + 2 * δ := by
    linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]
  linarith [mul_le_mul_of_nonneg_left h (hc f hf)]

-- Project 11 · P.M21395 · lines 17–24, with the four ranks as real numbers.
theorem relative_error {a b a' b' α β : ℝ} (ha : |a - a'| ≤ α) (hab : |b - b'| ≤ β) :
    |(a - b) - (a' - b')| ≤ α + β := by
  rw [abs_le] at ha hab ⊢
  constructor <;> linarith [ha.1, ha.2, hab.1, hab.2]

-- Project 11 · P.M21395 · lines 26–66
theorem transfer_inequality {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ)
    (_hδ : 0 ≤ δ) (hc : ∀ f ∈ pl, 0 ≤ c f) (hR : |R - R'| ≤ δ)
    (hab : ∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ)
    (h : ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e) :
    ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
      (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ) := by
  have hs := comparison_sum pl c a b a' b' 1 δ hc (by simpa using hab)
  have hD : ((pl.map c).sum - γ) * (R' - R) ≤ |(pl.map c).sum - γ| * δ := by
    rw [abs_sub_comm] at hR
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  linarith

theorem transfer_scaled {α : Type} (pl : List α) (c a b a' b' : α → ℝ)
    (γ R D l₀ η e : ℝ) (hl₀ : 0 < l₀) (_hη : 0 ≤ η) (hc : ∀ f ∈ pl, 0 ≤ c f)
    (hR : |R - l₀ * D| ≤ η * l₀)
    (hab : ∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀)
    (h : ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e) :
    ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
      ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀) := by
  have hs := comparison_sum pl c a b a' b' l₀ (η * l₀) hc hab
  have hD : ((pl.map c).sum - γ) * (l₀ * D - R) ≤ |(pl.map c).sum - γ| * (η * l₀) := by
    rw [abs_sub_comm] at hR
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  refine le_of_mul_le_mul_left ?_ hl₀
  rw [mul_add, mul_add, mul_div_cancel₀ e hl₀.ne']
  linarith

theorem sum_bounds {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ)
    (hk : pl.length ≤ k) (hb : 0 ≤ b) (hc : ∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) :
    0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b := by
  have h := List.sum_le_length_nsmul (pl.map c) b (by simpa using fun f hf => (hc f hf).2)
  rw [List.length_map, nsmul_eq_mul] at h
  exact ⟨List.sum_nonneg (by simpa using fun f hf => (hc f hf).1),
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb)⟩

theorem scale_positive {q : ℕ} {J : ℝ} (hq : q.Prime) (hJ : 0 ≤ J)
    (hq_upper : (q : ℝ) ≤ 2 * J ^ 10) : 0 < J := by
  refine hJ.lt_of_ne' fun h0 => ?_
  subst h0
  norm_num at hq_upper
  exact Nat.not_prime_zero (hq_upper ▸ hq)

-- Project 11 · P.M17207 · lines 5–24
theorem total_error_le (k m : ℕ) (C γ N : ℝ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hmN : 1 ≤ m * N) (hC_nonneg : 0 ≤ C) (hC : C ≤ k * k) (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ k) :
    14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / N +
      (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤
      1 / (m : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hm : 0 < (m : ℝ) := by linarith
  have hN : 0 < N := pos_of_mul_pos_right (one_pos.trans_le hmN) hm.le
  have hX : |C - γ| + 2 * C ≤ 4 * (m : ℝ) ^ 2 := by
    have := abs_sub_le_iff.2 (⟨by linarith, by linarith⟩ : C - γ ≤ C + γ ∧ γ - C ≤ C + γ)
    nlinarith
  have e : 14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / N +
      (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) =
      (49 / (m * N) + 7 * ((|C - γ| + 2 * C) / m ^ 2)) / (120 * m) := by
    push_cast; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) hm, one_mul]
  have h1 : 49 / (m * N) ≤ 49 := div_le_self (by norm_num) hmN
  have h2 : (|C - γ| + 2 * C) / m ^ 2 ≤ 4 := (div_le_iff₀ (by positivity)).2 hX
  nlinarith

-- Project 11 · P.M72925 · lines 5–15
theorem normalized_height (T : RuleSystem) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hT : T.WellFormed) (hJ : 0 < J)
    (hV : AdmissibleData T Q J q y e) (r : Rule T.ι T.V) (hr : r ∈ T.rules)
    (f : Factor T.ι T.V) (hf : f ∈ r.pl) :
    0 ≤ integerLogHeight (y r.z f.ϖ) / J ∧ integerLogHeight (y r.z f.ϖ) / J ≤ 1 := by
  have hlog : 0 ≤ integerLogHeight (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have hfactor := ((hV.factors r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk : (0 : ℝ) ≤ 1 / T.k := by positivity
  refine ⟨div_nonneg hlog hJ.le, (div_le_one hJ).2 ?_⟩
  nlinarith

end Selection

end RationalAbcReading.Preliminary
