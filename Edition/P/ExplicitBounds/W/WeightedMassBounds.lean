/- Reading edition
Bounds weightedLevelMass and weightedMass by total weights, then uses TowerApproximation2
to prove hasSmallRepresentatives for canonicalParameters under CanonicalScaleConditions.
-/

import P.ExplicitBounds.C.CanonicalScaleNumericalBounds
import P.ExplicitBounds.E.ExplicitBoundStatementBundles

open scoped NNReal
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

private theorem mass_nonneg {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    0 ≤ GrowthScaleModels.weightedLevelMass n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) hκ

private theorem mass_le_dim_mul_sum {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    GrowthScaleModels.weightedLevelMass n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  rw [GrowthScaleModels.weightedLevelMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

namespace ScaleParameters
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ScaleParameters d n)

private theorem weightedMass_bounds {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0)
    {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.weightedMass z a ∧ K.weightedMass z a ≤ B * (n * K.level.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.level.kappaNonneg
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (mass_nonneg hκ _) (hz α).1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hs : 0 ≤ ∑ j, (a (α, j) : ℝ) := Finset.sum_nonneg fun j _ => (a (α, j)).2
  calc GrowthScaleModels.weightedLevelMass n K.level.κ (fun j => a (α, j)) * z α
      ≤ (n * K.level.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        mul_le_mul (mass_le_dim_mul_sum hκ _) (hz α).2 (hz α).1 (by positivity)
    _ = B * (n * K.level.κ) * ∑ j, (a (α, j) : ℝ) := by ring

end ScaleParameters

namespace CanonicalScaleConditions
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {S : PrimeFrameData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem canonicalParameters_hasSmallRepresentatives (h : CanonicalScaleConditions S b C J t Q) :
    (canonicalParameters S b J t Q).hasSmallRepresentatives := by
  intro σ _ _ Z z a hz hcard hsum
  have hU := h.numerical_bounds
  obtain ⟨hInitialBound, -, hlt, htPowLeJTenth, -⟩ := h.base_scale_and_exp_bounds
  obtain ⟨-, hTransfer4⟩ := TowerApproximation2.scale_approximation_statements
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hApproxMono, _⟩ := TowerApproximation2.general_approximation_statements
  have hQPowPos : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hU.q_pow_pos
  have hOneLePow : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hU.one_le_q_pow_real
  have hQPowGrowth : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hU.hundred_mul_q_pow_le_real
  have hDivQPowDecay : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hU.hundred_mul_div_q_pow_le hx hij
  have hQPowMulDivEq : ∀ (x : ℝ) {a i j : ℕ}, j = i + a →
      (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hU.q_pow_mul_div_q_pow x e
  have hQPowLeT : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hU.q_pow_mono hi).trans h.t_lower_bound
  have hOneLeT : 1 ≤ t := (hOneLePow 0).trans (hQPowLeT 0 (by norm_num))
  have hTPos : 0 < t := by linarith
  have hJ1 : 1 ≤ J := hU.one_le_J
  have hJPos : 0 < J := by linarith
  set L : ℝ := (S.lam : ℝ)
  have hLNonneg : 0 ≤ L := S.lam.2
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hSLeQPow : s ≤ (Q : ℝ) ^ 28 := hsum
  have hCardMulNLeTPowSeven : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := calc
    (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
        mul_le_mul (by exact_mod_cast hcard) hU.n_le_q_real (Nat.cast_nonneg n) (hQPowPos 15).le
    _ = (Q : ℝ) ^ 16 := by ring
    _ ≤ t ^ 7 := (hQPowLeT 16 (by norm_num)).trans (le_self_pow₀ hOneLeT (by norm_num))
  have hst : s ≤ t ^ 3 :=
    hSLeQPow.trans ((hQPowLeT 28 (by norm_num)).trans (le_self_pow₀ hOneLeT (by norm_num)))
  obtain ⟨y, truncatedSupportFiber, hIntAux, -, hD, hComparison⟩ :=
    hTransfer4 S b C J t Z z 0 a h.num h.largeScaleConditions hz (Real.rpow_nonneg hJPos.le _) hCardMulNLeTPowSeven hst
  have hErrorSumBound : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * s / t :=
      div_le_div_of_nonneg_left (by positivity) hTPos (le_self_pow₀ hOneLeT (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ (1 + s) / t :=
      div_le_div_of_nonneg_left (by positivity) hTPos (le_self_pow₀ hOneLeT (by norm_num))
    have h3 : (4 * s + (1 + s)) / t ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ hTPos (hQPowPos 60)]
      calc (4 * s + (1 + s)) * (Q : ℝ) ^ 60 ≤ 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 := by
            gcongr; linarith [hOneLePow 28]
        _ = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ (Q : ℝ) ^ 89 := by linarith [hQPowGrowth (by norm_num : 88 < 89), hQPowPos 88]
        _ ≤ 1 * t := by rw [one_mul]; exact hQPowLeT 89 (by norm_num)
    rw [add_div] at h3
    linarith
  have hInvSqrtJBound : 100 * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : 100 ≤ J ^ (1 / 6 : ℝ) := calc
      (100 : ℝ) ≤ t := by linarith
      _ ≤ t ^ (b + 30) := le_self_pow₀ hOneLeT (by omega)
      _ ≤ J ^ (1 / 10 : ℝ) := htPowLeJTenth
      _ ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hJPos]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hJPos.le _)
  set K := canonicalParameters S b J t Q
  have hZBounds : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.sizesNonneg _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := K.weightedMass_bounds z a hZBounds
  set X : ℝ := L ^ 2 * J with hX
  have hXNonneg : 0 ≤ X := by positivity
  have hKLeQPowMulX : K.weightedMass z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hU.n_mul_kappa_le
    calc K.weightedMass z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) hSLeQPow hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by ring
      _ ≤ (Q : ℝ) ^ 29 * X := by nlinarith [hQPowPos 29]
  have hDYComparison : d.D y ≤ K.weightedMass z a + X / (Q : ℝ) ^ 60 := by
    have hQPowLeSqrtT : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.t_lower_bound)
    have e1 : 3 / √t * K.weightedMass z a ≤ 3 * (X / (Q : ℝ) ^ 71) := calc
      3 / √t * K.weightedMass z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (hQPowPos 100) hQPowLeSqrtT) hKLeQPowMulX hg0
            (by positivity)
      _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
      _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [hQPowMulDivEq X (by norm_num : 100 = 71 + 29)]
    have e2 : X / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left hXNonneg (hQPowPos 71)
        ((hQPowLeT 71 (by norm_num)).trans (le_self_pow₀ hOneLeT (by norm_num)))
    have hScaledErrorDecay : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 :=
      hDivQPowDecay hXNonneg (by norm_num)
    have hErrorNonneg : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg hXNonneg (hQPowPos 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * K.weightedMass z a + X / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have hLLeJTenth : L ≤ J ^ (1 / 10 : ℝ) :=
      (le_mul_of_one_le_right hLNonneg (one_le_pow₀ hOneLeT)).trans hlt
    have hTwiceQPowLeTPow : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := calc
      2 * (Q : ℝ) ^ 29 ≤ (Q : ℝ) ^ 30 := by
          linarith [hQPowGrowth (by norm_num : 29 < 30), hQPowPos 29]
      _ ≤ t ^ 29 := (hQPowLeT 30 (by norm_num)).trans (le_self_pow₀ hOneLeT (by norm_num))
    have hErrorLeQPowMulX : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X :=
      (div_le_self hXNonneg (hOneLePow 60)).trans (le_mul_of_one_le_left hXNonneg (hOneLePow 29))
    calc d.D y ≤ 2 * (Q : ℝ) ^ 29 * L * L * J := by rw [hX] at hKLeQPowMulX hErrorLeQPowMulX hDYComparison; nlinarith
      _ ≤ t ^ 29 * L * L * J := by gcongr
      _ = (L * t ^ 29) * L * J := by ring
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J := by gcongr
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add hJPos, ← Real.rpow_add_one hJPos.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  refine ⟨y, ⟨hIntAux, hD1⟩, ⟨⟨truncatedSupportFiber, hIntAux.mono ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ hOneLeT (by omega)).trans htPowLeJTenth)
  · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul, ← Real.rpow_two]
    exact hD1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  · refine hApproxMono S Z _ y _ _ _ _ _ _ hComparison ?_ ?_ ?_
    · rw [← Finset.sum_div, ← mul_div_assoc]
      calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) :=
            mul_le_mul_of_nonneg_left hErrorSumBound hLNonneg
        _ = L / (Q : ℝ) ^ 60 := mul_one_div L _
    · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast hInvSqrtJBound
    · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · change d.D y ≤ K.weightedMass z a + L / (Q : ℝ) ^ 60 * L * J
    calc d.D y ≤ K.weightedMass z a + X / (Q : ℝ) ^ 60 := hDYComparison
      _ = K.weightedMass z a + L / (Q : ℝ) ^ 60 * L * J := by rw [hX]; ring

end CanonicalScaleConditions

end ArithBounds.PrimeFrameApproximation
