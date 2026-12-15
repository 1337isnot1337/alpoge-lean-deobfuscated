import Mathlib.Tactic.LinearCombination
import RationalAbc.PreliminarySelection

/-!
# Rounding the auxiliary weights

Let R be the size of the auxiliary system. Round the shifted weights and
targets upwards in steps of 1/R and keep only factors whose exponent is
positive and whose normalized height is at least 1/R. At most k factors
are dropped, each costing less than k/R if its exponent is positive.
The lower bound pays for this loss and the downward shift by 4θ.
Truncating at zero can only help. The upper bound uses the height cap.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary

variable [Parameters]

-- Project 11 · P.M65210 · lines 90–110
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

-- The choice remembers the original exponent on every retained factor.
-- The variable weights and stage targets have been shifted upwards.
def Approximates (x : Choices ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + lossRate k / k ≤ variableWeight x l ∧ (variableWeight x l : ℝ) ≤ τ l +
      lossRate k / k + 3 / Parameters.sz k) ∧
  (∀ i : Fin s, γ i + 2 * lossRate k ≤ stageTarget x i)

-- The selected factors must clear the new threshold with a margin
-- and obey a separate upper bound on their total contribution.
open Classical in
def FactorBounds (x : Choices ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, stageThreshold k s (i + 1) (stageTarget x i) + stageScale k s (i + 1) *
      lossRate k ≤
      ∑ f ∈ Finset.univ.filter
          (fun f => x.2.2.2 i f = true), dq i f * factorExponent k s (i + 1)
          (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * factorExponent k s (i + 1) (x.2.2.1 i f) ≤ stageScale k s (i + 1) *
          (k : ℝ) ^ 2 / 3)
end

-- Project 11 · P.M65210 · lines 117–124
def Discretization : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (height : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧
      τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ height j f ∧ height j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * height j f) →
    ∃ x : Choices ι φ s k, Approximates x g τ γ ∧ FactorBounds x (fun i f => height i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Parameters.sz k : ℝ) ≤ height i f)

-- Project 11 · P.M07410 · lines 10–325
private theorem cubic_le_size (k : ℕ) : 100 * k ^ 3 ≤ Parameters.sz k :=
    by have := Parameters.size_lower k; omega

section -- Keep the archive’s implicit parameter instance on these four arithmetic lemmas.
set_option linter.unusedSectionVars false
-- Successive scales differ by a factor of 12 k⁴ after the initial zero.
private theorem stage_scale_bounds (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < stageScale k s j ∧ 0 ≤ stageScale k s (j - 1) ∧ stageScale k s (j
        - 1) ≤ stageScale k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ slack k s ∧ slack k s ≤ stageScale k s j * (1 / (12 *
          (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * stageCost k) := by
    unfold stageCost; apply one_div_pos.mpr; nlinarith
  have hr : lossRate k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) :=
      by unfold lossRate; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : stageScale k s j = 1 / (4 * stageCost k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - j) := by
    unfold stageScale; rw [ite_eq_right (by omega), hr]
  have hc1 : stageScale k s 1 = 1 / (4 * stageCost k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - 1) := by
    unfold stageScale; rw [ite_eq_right (by omega), hr]
  have hcpos : 0 < stageScale k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hfirst : 0 < stageScale k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev : 0 ≤ stageScale k s (j - 1) ∧ stageScale k s (j - 1) ≤
      stageScale k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : stageScale k s (j - 1) = 1 / (4 * stageCost k) * (1 / (12 * (k :
        ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold stageScale; rw [ite_eq_right (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : stageScale k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold stageScale; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have hslack : slack k s = stageScale k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 :=
      by
    unfold slack; rw [← hr]; ring
  have hfirst_le : stageScale k s 1 ≤ stageScale k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [hslack]; exact div_nonneg (mul_nonneg hfirst.le hr0.le) (by norm_num)
  · rw [hslack]
    have := mul_le_mul_of_nonneg_right hfirst_le hr0.le
    linarith

-- Here c is the current scale, c1 the preceding scale and w = c/(12 K⁴).
-- The rounded target is at most the original target ga plus 2e + 1/R.
private theorem absorb_rounding_losses (K R w c e c1 θ mu ga target S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R)
    (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hprev_nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (htheta_nonneg : 0 ≤ θ) (hslack : θ ≤ w / 20) (hmu : mu ≤ (1 + 2 * K) * θ) (hga_nonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (htarget : target ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * θ) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ S) :
    c * target + mu + θ + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have hcube : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hR_pos : 0 < R := by linarith
  have hinv_nonneg : 0 ≤ 1 / R := one_div_nonneg.mpr hR_pos.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hinv_nonneg
    have hcancel : R * (1 / R) = 1 := mul_one_div_cancel hR_pos.ne'
    linarith
  have hKw : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hcube_w : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hF_linear := mul_le_mul_of_nonneg_left hF hKw
  have hF_cubic := mul_le_mul_of_nonneg_left hF hcube_w
  have hcancel_K : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have hprev_div : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hprev_nonneg hu1
  have htheta_div : θ * (1 / K) ≤ θ := mul_le_of_le_one_right htheta_nonneg hu1
  have hprev_error : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hprev_nonneg (mul_nonneg (by positivity) hinv_nonneg)
  have htheta_error : 0 ≤ θ * (K ^ 2 * (1 / R)) := mul_nonneg htheta_nonneg (mul_nonneg (by positivity) hinv_nonneg)
  have hprev_ga : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hga_nonneg hw
  have htheta_ga : θ * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul hslack hga hga_nonneg (by linarith)
  have hKtheta : K * θ ≤ K * (w / 20) := mul_le_mul_of_nonneg_left hslack hK0.le
  have htheta_le : θ ≤ K * θ := le_mul_of_one_le_left htheta_nonneg hK
  have hcost : 12 * K ^ 4 * w * target ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left htarget (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have hsquare_le : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right hsquare_le hw
  have hlinear_le : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans hsquare_le) hw
  have hw_le : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw hcube
  linarith

-- Bound each contribution from above, then use the number of factors.
private theorem factor_sum_upper {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have hterm : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hG_nonneg : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hG_nonneg
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hprod := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => hterm f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

-- The excluded terms together cost at most K²/R in the original sum.
private theorem factor_sum_lower {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hR_pos : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hratio : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hR_pos.le)
  have hsum_d : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have hterm : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hratio
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum hterm
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hratio)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hratio
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have hretained : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have htruncate : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0
      ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexpand : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left hretained ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hsum_d (by linarith)
  linarith

end

-- Round the coordinates, select the factors, then check both inequalities.
theorem discretize : Discretization := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ height hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hcube : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (Parameters.sz k : ℝ) := by exact_mod_cast cubic_le_size k
  have hR_pos : (0 : ℝ) < Parameters.sz k := by linarith
  have hcard : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : lossRate k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ lossRate k := by rw [heC]; positivity
  have hloss_le : lossRate k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hratio_le : lossRate k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hloss_le
  have hratio_nonneg : 0 ≤ lossRate k / k := div_nonneg he0 hK0.le
  have htotal : ∀ j, j < s → ∑ f, (g j f : ℝ) * height j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * height j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hgamma_le : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := htotal j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  -- The rounded variable weight still fits in Fin R.
  have hround : ∀ l, ⌈(τ l + lossRate k / k) * (Parameters.sz k : ℝ)⌉₊ < Parameters.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + lossRate k / k) * (Parameters.sz k : ℝ) := mul_nonneg
        (by linarith [(hτ l).1]) hR_pos.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + lossRate k / k) * (Parameters.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (Parameters.sz k :
        ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR_pos.le
    have h3 : (⌈(τ l + lossRate k / k) * (Parameters.sz k : ℝ)⌉₊ : ℝ) < Parameters.sz k :=
        by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * lossRate k) * (Parameters.sz k : ℝ)⌉₊ ≤ k * k * Parameters.sz
      k := by
    intro i
    have hgamma := hgamma_le i i.isLt
    have hgamma_nonneg := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * lossRate k) * (Parameters.sz k : ℝ) := mul_nonneg
        (by linarith) hR_pos.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * lossRate k) * (Parameters.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) *
        (Parameters.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
    have h4 : (Parameters.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (Parameters.sz k : ℝ) := le_mul_of_one_le_left hR_pos.le hK2
    have h3 : (⌈(γ i + 2 * lossRate k) * (Parameters.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * Parameters.sz k :
        ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  -- Give the actual finite choice before checking its three properties.
  refine ⟨(fun l => ⟨⌈(τ l + lossRate k / k) * (Parameters.sz k : ℝ)⌉₊, hround l⟩,
      fun i => ⟨⌈(γ i + 2 * lossRate k) * (Parameters.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (Parameters.sz k : ℝ) ≤ height i f)), ?_, ?_, ?_⟩

  · unfold Approximates
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + lossRate k / k) * (Parameters.sz k : ℝ) := mul_nonneg
          (by linarith [(hτ l).1]) hR_pos.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + lossRate k / k) * (Parameters.sz k : ℝ))
      have h3 : (τ l + lossRate k / k + 3 / (Parameters.sz k : ℝ)) * (Parameters.sz k : ℝ) = (τ l +
          lossRate k / k) *
          (Parameters.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hR_pos.ne']
      unfold variableWeight
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR_pos]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR_pos, h3]
        apply max_le <;> linarith
    · intro i
      unfold stageTarget
      dsimp only
      rw [le_div_iff₀ hR_pos]
      exact Nat.le_ceil _
  · unfold FactorBounds
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      -- Combine the lower estimate for the retained sum with the rounding budget.
      unfold stageThreshold factorExponent rawExponent stageTarget
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hprev_nonneg, hprev_le, htheta_nonneg, htheta_le⟩ := stage_scale_bounds k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ stageScale k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : stageScale k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ stageScale k
          s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hmu : stageSlack k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * slack k s := by
        unfold stageSlack
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) htheta_nonneg
      have htarget : (⌈(γ ↑i + 2 * lossRate k) * (Parameters.sz k : ℝ)⌉₊ : ℝ) / (Parameters.sz k : ℝ) ≤
          γ ↑i + 2 * lossRate k + 1 / (Parameters.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * lossRate k + 1 / (Parameters.sz k : ℝ)) * (Parameters.sz k : ℝ) =
            (γ ↑i + 2 * lossRate k) * (Parameters.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hR_pos.ne'
        rw [div_le_iff₀ hR_pos, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR_pos.le)).le
      refine absorb_rounding_losses (k : ℝ) (Parameters.sz k : ℝ) (stageScale k s (↑i + 1) * (1 / (12 * (k : ℝ)
          ^ 4))) _ _
        (stageScale k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-stageScale k s (↑i + 1)) * h12) heC hprev_nonneg hprev_le htheta_nonneg htheta_le hmu hi.2.1
        (hgamma_le i i.isLt) htarget ?_
      refine factor_sum_lower _ (k : ℝ) (Parameters.sz k : ℝ) _ (slack k s) (γ ↑i)
          (fun f => g ↑i f)
        (fun f => height ↑i f) hK0.le hR_pos (by linarith) htheta_nonneg hcard (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold factorExponent rawExponent
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hprev_nonneg, -, htheta_nonneg, -⟩ := stage_scale_bounds k s (↑i + 1) hk (by omega) (by omega)
      have hb : stageScale k s (↑i + 1) - 2 * stageScale k s (↑i + 1 - 1) - 4 *
          slack k s ≤ stageScale k s (↑i + 1) :=
          by linarith
      exact factor_sum_upper _ (k : ℝ) (stageScale k s (↑i + 1)) _ (slack k s)
          (fun f => g ↑i f)
        (fun f => height ↑i f) hK0.le hcpos.le hb htheta_nonneg hcard
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end RationalAbcReading.Preliminary
