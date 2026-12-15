/- Reading edition
Proves subadditivity, Lipschitz, piecewise-constant, and interval-splitting bounds for
total variation and applies them to bound the variation of the step-approximation error on
[0, T].
-/

module

public import P.Zeta.T.TargetAndStepApproximationBasics
public import P.Zeta.T.TelescopingRiemannSumBounds

@[expose] public section

namespace ZetaTheory.TargetApprox.StepApproxVariation

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

namespace Helpers15

theorem eVariationOn_sub_le (g h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun u => g u - h u) s ≤ eVariationOn g s + eVariationOn h s := by
  refine iSup_le fun p => ?_
  calc _ ≤ ∑ i ∈ Finset.range p.1, (edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) +
        edist (h (p.2.1 (i + 1))) (h (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (dist_sub_sub_le _ _ _ _)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

theorem eVariationOn_Icc_of_lipschitz {h : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h x - h y| ≤ K * |x - y|) :
    eVariationOn h (Set.Icc a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  have hL : LipschitzOnWith (Real.toNNReal K) h (Set.Icc a b) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy => by
      simpa only [Real.dist_eq] using hl x hx y hy
  have h1 := hL.comp_eVariationOn_le (g := id) (s := Set.Icc a b) (Set.mapsTo_id _)
  have h2 : eVariationOn id (Set.Icc a b) = ENNReal.ofReal (b - a) := by
    simpa only [Set.univ_inter] using eVariationOn_id (s := Set.univ) (Set.mem_univ a) (Set.mem_univ b)
  rw [h2, Function.comp_id] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK]
  rfl

theorem eVariationOn_Icc_const_Ico {g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hg : ∀ x, a ≤ x → x < b → g x = k) :
    eVariationOn g (Set.Icc a b) ≤ ENNReal.ofReal |g b - k| := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  have ga : g a = k := hg a le_rfl hab'
  have key : ∀ x ∈ Set.Icc a b, x < b → g x = k := fun x hx hxb => hg x hx.1 hxb
  rcases le_total k (g b) with h | h
  · have hm : MonotoneOn g (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · rw [key x hx hxb]
          exact h
      · rw [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    rw [h1, ga]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · have hm : MonotoneOn (fun x => -g x) (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact le_rfl
        · simp only [key x hx hxb]
          exact neg_le_neg h
      · simp only [key x hx (lt_of_le_of_lt hxy hyb), key y hy hyb, le_refl]
    have h1 := hm.eVariationOn_eq (s := Set.Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Set.inter_self] at h1
    have h2 := eVariationOn_sub_le (fun _ => (0 : ℝ)) (fun x => -g x) (Set.Icc a b)
    simp only [zero_sub, neg_neg] at h2
    rw [eVariationOn.constant_on (f := fun _ : ℝ => (0 : ℝ)) (s := Set.Icc a b)
      (Set.subsingleton_of_forall_eq 0 (by rintro _ ⟨x, -, rfl⟩; rfl)),
      zero_add, h1, ga] at h2
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_sub_comm]
    exact le_of_eq_of_le (by ring) (le_abs_self _)

theorem eVariationOn_Icc_mul_le_sum (g : ℝ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) :
    eVariationOn g (Set.Icc 0 ((n : ℝ) * Δ)) ≤
      ∑ r ∈ Finset.range n, eVariationOn g (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := 0) (b := (n : ℝ) * Δ)
      (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at h
    push_cast
    rw [← h]
    exact add_le_add ih le_rfl

end Helpers15

open Helpers15 in
theorem eVariationOn_stepApprox_sub_target_le {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (hDeltaPos7 : 0 < Δ) (hDeltaLe13 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    eVariationOn (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (20 * (1 + |γ|) * (1 + logScaleBound u0 T)) := by
  have hU0Pos : 0 < u0 := by linarith
  have hTwoAddAbsNonneg : 0 ≤ 2 + |γ| := by positivity
  have hRDeltaNonneg : (0 : ℝ) ≤ R * Δ := by positivity
  have hTNonneg : 0 ≤ T := le_trans hRDeltaNonneg hRT
  have hIntegralTermNonneg : 0 ≤ logScaleBound u0 T := by
    unfold logScaleBound
    refine mul_nonneg hU0Pos.le (Real.log_nonneg ?_)
    have : 0 ≤ T / u0 := div_nonneg hTNonneg hU0Pos.le
    linarith
  have hb1 : ∀ a : ℝ, 0 ≤ a → u0 / (u0 + a) ≤ 1 := fun a ha =>
    (div_le_one (by linarith)).2 (by linarith)
  have hRatioNonneg : ∀ a : ℝ, 0 ≤ a → 0 ≤ u0 / (u0 + a) := fun a ha => div_nonneg hU0Pos.le (by linarith)
  have hZeroBeyondRDelta : ∀ z : ℝ, (R : ℝ) * Δ ≤ z → targetBinAvg γ ψ u0 T Δ R τ z = 0 := by
    intro z hz
    refine TargetBounds.stepApprox_eq_zero_outside γ ψ u0 T Δ R τ fun r hr h => ?_
    have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    nlinarith [h.2]
  have hlip : ∀ a c : ℝ, 0 ≤ a → c ≤ T → ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc a c,
      |target γ ψ u0 T τ x - target γ ψ u0 T τ y| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |x - y| :=
    fun a c ha hc x hx y hy =>
      TargetBounds.abs_target_sub_le hψ hu0 ha hx.1 (hx.2.trans hc) hy.1 (hy.2.trans hc) τ
  have hDiffVariation : eVariationOn (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc ((R : ℝ) * Δ) T) ≤ ENNReal.ofReal ((2 + |γ|) * 2) := by
    refine (eVariationOn_Icc_of_lipschitz hTwoAddAbsNonneg fun x hx y hy => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith) hTwoAddAbsNonneg))
    rw [hZeroBeyondRDelta x hx.1, hZeroBeyondRDelta y hy.1, show (0 : ℝ) - target γ ψ u0 T τ x - (0 - target γ ψ u0 T τ y) =
      -(target γ ψ u0 T τ x - target γ ψ u0 T τ y) by ring, abs_neg]
    refine (hlip _ _ hRDeltaNonneg le_rfl x hx y hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hTwoAddAbsNonneg (hb1 _ hRDeltaNonneg)) (abs_nonneg _)
  have hVarBound : ∀ r : ℕ, ((r : ℝ) + 1) * Δ ≤ T →
      eVariationOn (target γ ψ u0 T τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal ((2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have h := eVariationOn_Icc_of_lipschitz
      (mul_nonneg hTwoAddAbsNonneg (hRatioNonneg ((r : ℝ) * Δ) (by positivity)))
      (hlip ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) (by positivity) hr)
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  have hcell : ∀ r : ℕ, r + 1 < R →
      eVariationOn (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
    intro r hr
    have hRAddTwoLe : (r : ℝ) + 1 + 1 ≤ R := by exact_mod_cast hr
    have hr1 : ((r : ℝ) + 1 + 1) * Δ ≤ T := le_trans (by nlinarith) hRT
    have hr0 : ((r : ℝ) + 1) * Δ ≤ T := le_trans (by nlinarith) hr1
    have hab : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
    have hRatioStepLe : u0 / (u0 + ((r : ℝ) + 1) * Δ) ≤ u0 / (u0 + r * Δ) :=
      div_le_div_of_nonneg_left hU0Pos.le (by positivity) (by nlinarith)
    have hS1 : eVariationOn (targetBinAvg γ ψ u0 T Δ R τ) (Set.Icc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal (2 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (eVariationOn_Icc_const_Ico hab fun x hx1 hx2 =>
        TargetBounds.stepApprox_eq_bin_avg γ ψ u0 T hDeltaPos7 (by omega : r < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hEndpointEstimate := TargetBounds.stepApprox_eq_bin_avg γ ψ u0 T hDeltaPos7 hr τ (u := ((r : ℝ) + 1) * Δ)
        (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h1 := TargetBounds.abs_bin_avg_sub_target_le (γ := γ) hψ hu0 hDeltaPos7 (r := r + 1) (by push_cast; exact hr1) τ
        (u := ((r : ℝ) + 1) * Δ) (by push_cast; exact le_rfl) (by push_cast; nlinarith)
      have h2 := TargetBounds.abs_bin_avg_sub_target_le (γ := γ) hψ hu0 hDeltaPos7 (r := r) hr0 τ (u := ((r : ℝ) + 1) * Δ)
        hab le_rfl
      push_cast at hEndpointEstimate h1
      rw [hEndpointEstimate]
      have h3 := abs_sub_le
        ((∫ v in ((r : ℝ) + 1) * Δ..((r : ℝ) + 1 + 1) * Δ, target γ ψ u0 T τ v) / Δ)
        (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))
        ((∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ)
      rw [abs_sub_comm (target γ ψ u0 T τ (((r : ℝ) + 1) * Δ))] at h3
      have h4 := mul_le_mul_of_nonneg_left hRatioStepLe (mul_nonneg hTwoAddAbsNonneg hDeltaPos7.le)
      nlinarith
    refine (eVariationOn_sub_le _ _ _).trans ?_
    refine (add_le_add hS1 (hVarBound r hr0)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by have := hRatioNonneg (r * Δ) (by positivity); positivity)
      (by have := hRatioNonneg (r * Δ) (by positivity); positivity)]
    congr 1
    ring
  have hlast : ∀ n : ℕ, R = n + 1 →
      eVariationOn (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤ ENNReal.ofReal (2 + (2 + |γ|)) := by
    intro n hn
    have hRCast : (R : ℝ) = n + 1 := by rw [hn]; push_cast; ring
    have hSuccDeltaLeT : ((n : ℝ) + 1) * Δ ≤ T := by rw [← hRCast]; exact hRT
    have hab : (n : ℝ) * Δ ≤ ((n : ℝ) + 1) * Δ := by nlinarith
    have hS1 : eVariationOn (targetBinAvg γ ψ u0 T Δ R τ) (Set.Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) ≤
        ENNReal.ofReal 2 := by
      refine (eVariationOn_Icc_const_Ico hab fun x hx1 hx2 =>
        TargetBounds.stepApprox_eq_bin_avg γ ψ u0 T hDeltaPos7 (by omega : n < R) τ hx1 hx2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [hZeroBeyondRDelta _ (by rw [hRCast]), zero_sub, abs_neg]
      obtain ⟨hc0, hIntervalBound⟩ := TargetBounds.bin_avg_target_bounds (γ := γ) hψ hU0Pos T hDeltaPos7 n τ
      rw [abs_of_nonneg hc0]
      exact hIntervalBound
    refine (eVariationOn_sub_le _ _ _).trans ?_
    refine (add_le_add hS1 ((hVarBound n hSuccDeltaLeT).trans (ENNReal.ofReal_le_ofReal ?_))).trans
      (le_of_eq (ENNReal.ofReal_add (by norm_num) hTwoAddAbsNonneg).symm)
    have := hb1 (n * Δ) (by positivity)
    have := hRatioNonneg (n * Δ) (by positivity)
    have : Δ * (u0 / (u0 + n * Δ)) ≤ 1 := by nlinarith
    nlinarith
  have hRatioSumLe : ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ≤ Δ + logScaleBound u0 T :=
    sum_mul_reciprocal_decay_le hU0Pos hDeltaPos7 hTNonneg (by nlinarith)
  have hDiffVariation3 : eVariationOn (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
      (Set.Icc 0 ((R : ℝ) * Δ)) ≤
        ENNReal.ofReal (3 * (2 + |γ|) * (Δ + logScaleBound u0 T) + (2 + (2 + |γ|))) := by
    rcases Nat.eq_zero_or_eq_succ_pred R with hR | hR
    · rw [hR, Nat.cast_zero, zero_mul, Set.Icc_self,
        eVariationOn.subsingleton _ Set.subsingleton_singleton]
      exact bot_le
    set n := R.pred with hnEq2
    have hRCast : (R : ℝ) = n + 1 := by rw [hR]; push_cast; ring
    have hsplit := eVariationOn.Icc_add_Icc
      (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
      (b := (n : ℝ) * Δ) (c := ((n : ℝ) + 1) * Δ) (by positivity) (by nlinarith) (Set.mem_univ _)
    simp only [Set.univ_inter] at hsplit
    rw [hRCast, ← hsplit]
    have hDiffVariation2 : eVariationOn (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u)
        (Set.Icc 0 ((n : ℝ) * Δ)) ≤
          ENNReal.ofReal (∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ)))) := by
      refine (eVariationOn_Icc_mul_le_sum _ hDeltaPos7.le n).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ => by
        have := hRatioNonneg (r * Δ) (by positivity); positivity]
      exact Finset.sum_le_sum fun r hr => hcell r (by rw [Finset.mem_range] at hr; omega)
    have hsum' : ∑ r ∈ Finset.range n, 3 * (2 + |γ|) * (Δ * (u0 / (u0 + r * Δ))) ≤
        3 * (2 + |γ|) * (Δ + logScaleBound u0 T) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hRatioSumLe) (by positivity)
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) ?_
      intro r _ _
      have := hRatioNonneg (r * Δ) (by positivity)
      positivity
    refine (add_le_add (hDiffVariation2.trans (ENNReal.ofReal_le_ofReal hsum')) (hlast n hR)).trans
      (le_of_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have hsplit := eVariationOn.Icc_add_Icc
    (fun u => targetBinAvg γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u) (s := Set.univ) (a := 0)
    (b := (R : ℝ) * Δ) (c := T) hRDeltaNonneg hRT (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  refine (add_le_add hDiffVariation3 hDiffVariation).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg0 := abs_nonneg γ
  nlinarith [mul_nonneg hg0 hIntegralTermNonneg]

end ZetaTheory.TargetApprox.StepApproxVariation
