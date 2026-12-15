/- Reading edition
Combines path approximations of zero first moment into rational approximations of finite
box sums, with explicit distance and adjusted degree bounds.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.AuxiliaryBounds.C.ConeHeightCenteringLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2)

theorem exists_rat_approx_finset_box_sum {σ : Type} (s : Finset σ) {N : ℕ} (hs : s.card ≤ N) (p : σ → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).mean2 = 0) {R δ S E : ℝ} (B e : σ → ℝ) (hp : ∀ i ∈ s, w.PathApproximation (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) (hE : E = ∑ i ∈ s, e i + 4 * N * δ) :
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (∑ i ∈ s, B i + N * 2000 * S * Real.log (2 * S / δ)) ∧
      dist v (coneSum s p) ≤ E ∧ ∀ ν : ArithmeticModel.LocalPointData w.A,
        w.d.adjustedD ν v ≤ ∑ i ∈ s, (B i - weightedSum8 ν (p i)) + N * 2000 * S * Real.log (2 * S / δ) + E * supportWeight ν := by
  classical
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hRemainingErrorNonneg : 0 ≤ E - ∑ i ∈ s, e i := by rw [hE]; simp only [add_sub_cancel_left]; positivity
  rcases s.eq_empty_or_nonempty with rfl | hNonzero
  · have hK : 0 ≤ (N : ℝ) * 2000 * S * Real.log (2 * S / δ) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · simp [h0]
      · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have hRAddTwoLeS : R + 2 ≤ S := by rw [hS]; nlinarith
        have hl : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
        positivity
    simp only [Finset.sum_empty] at hRemainingErrorNonneg ⊢
    refine ⟨0, (IsRat.topPath w.additionLawsExistIff).mono (by linarith) (by linarith), ?_, fun ν => ?_⟩
    · simp [coneSum]
      linarith
    · rw [adjustedD_zero]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ E) (supportWeight_nonneg ν)
      linarith
  · have hN1 : 1 ≤ N := le_trans (Finset.card_pos.mpr hNonzero) hs
    have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hRAddTwoLeS : R + 2 ≤ S := by rw [hS]; nlinarith
    have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
    have key : ∀ i ∈ s, ∃ q : w.A.M.F, w.A.isFiniteBasic q ∧ GridBounded q δ (R + 2) ∧ w.d.D q ≤ B i ∧
        dist q (p i) ≤ e i + 2 * δ ∧ |q.mean2| ≤ 2 * δ := fun i hi => exists_grid_approx_of_path_approx w (hp i hi) hδ hδ1
    choose! q hq using key
    have hListSumSpec := adjustedD_list_box_sum_bound w hδ hδ1 hR hS (s.toList.map q) (by simpa using hs) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_toList] at hi
      exact ⟨(hq i hi).1, (hq i hi).2.1⟩)
    have hsum : ∀ f : w.A.M.F → ℝ, ((s.toList.map q).map f).sum = ∑ i ∈ s, f (q i) := fun f => by
      rw [List.map_map]
      exact Finset.sum_map_toList s _
    have hlen : (s.toList.map q).length = s.card := by simp
    have hne' : s.toList.map q ≠ [] := by simpa using hNonzero.ne_empty
    have hy : (s.toList.map q).foldr (· ⊞₂ ·) 0 = coneSum s q := rfl
    rw [hy, hlen] at hListSumSpec
    obtain ⟨hfin, hSumAux, hSumBound⟩ := hListSumSpec
    have hAbsFirstMomentLe : |(coneSum s q).mean2| ≤ 2 * N * δ := by
      rw [firstMoment_finsetBoxSum]
      calc |∑ i ∈ s, (q i).mean2| ≤ ∑ i ∈ s, |(q i).mean2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s, 2 * δ := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.2
        _ = s.card * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * N * δ := by nlinarith
    have hBoxSumDistLe : dist (coneSum s q) (coneSum s p) ≤ ∑ i ∈ s, e i + 2 * s.card * δ := by
      calc dist (coneSum s q) (coneSum s p) ≤ ∑ i ∈ s, dist (q i) (p i) := dist_finset_box_sum_le_sum_dist s q p
        _ ≤ ∑ i ∈ s, (e i + 2 * δ) := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.1
        _ = ∑ i ∈ s, e i + 2 * s.card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    have hAdjustedDLe : ∀ ν : ArithmeticModel.LocalPointData w.A, ∀ i ∈ s,
        w.d.adjustedD ν (q i) ≤ B i - weightedSum8 ν (p i) + (e i + 2 * δ) * supportWeight ν := by
      intro ν i hi
      have h1 := (abs_le.mp (weightedSupportSum_lipschitz ν (q i) (p i))).1
      have h2 := mul_le_mul_of_nonneg_right (hq i hi).2.2.2.1 (supportWeight_nonneg ν)
      have h3 := (hq i hi).2.2.1
      rw [adjustedD_eq_height_sub_support_sum]
      linarith
    refine ⟨(coneSum s q).center2, ⟨?_, firstMoment_centered_eq_zero _, ?_, ?_⟩, ?_, fun ν => ?_⟩
    · rw [Filtration2.center2]
      exact hfin.translate2 _
    · have hm := hSumAux hne'
      have hr : IsBoundedBy (coneSum s q) S := IsBoundedBy.mono ⟨hm.2.1, hm.2.2⟩ (by nlinarith)
      have h := hr.translate2 (-(coneSum s q).mean2)
      rw [abs_neg] at h
      rw [Filtration2.center2]
      exact IsBoundedBy.mono h (by nlinarith)
    · rw [height_centered]
      have h := hSumBound (ArithmeticModel.LocalPointData.triv w.A)
      rw [hsum] at h
      simp only [DegreeTheory.adjustedD_triv] at h
      have h2 : ∑ i ∈ s, w.d.D (q i) ≤ ∑ i ∈ s, B i := Finset.sum_le_sum fun i hi => (hq i hi).2.2.1
      have h4 : (s.card : ℝ) * (2000 * S * Real.log (2 * S / δ)) ≤ N * (2000 * S * Real.log (2 * S / δ)) :=
        mul_le_mul_of_nonneg_right hcard hK
      linarith
    · calc dist (coneSum s q).center2 (coneSum s p) ≤ dist (coneSum s q).center2 (coneSum s q) + dist (coneSum s q) (coneSum s p) :=
            dist_triangle _ _ _
        _ ≤ E := by
          rw [dist_centered_self, hE]
          nlinarith
    · rw [adjustedD_centered]
      have h := hSumBound ν
      rw [hsum] at h
      have h2 : ∑ i ∈ s, w.d.adjustedD ν (q i) ≤
          ∑ i ∈ s, (B i - weightedSum8 ν (p i) + (e i + 2 * δ) * supportWeight ν) :=
        Finset.sum_le_sum fun i hi => hAdjustedDLe ν i hi
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h2
      have htSpec := supportWeight_nonneg ν
      have h3 : (∑ i ∈ s, (e i + 2 * δ)) * supportWeight ν ≤ E * supportWeight ν := by
        refine mul_le_mul_of_nonneg_right ?_ htSpec
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hE]
        nlinarith
      have h4 : (s.card : ℝ) * (2000 * S * Real.log (2 * S / δ)) ≤ N * (2000 * S * Real.log (2 * S / δ)) :=
        mul_le_mul_of_nonneg_right hcard hK
      linarith

theorem exists_rat_approx_box_add {w₁ p : w.A.M.F} {R₁ B₁ R B e δ S E : ℝ} (h₁ : IsRat w.d w₁ R₁ B₁) (hp0 : p.mean2 = 0)
    (hp : w.PathApproximation p R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 ≤ R₁) (hR : 1 ≤ R) (hS : S = R₁ + R + 4)
    (hE : E = e + 8 * δ) :
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (B₁ + B + 2000 * S * Real.log (2 * S / δ)) ∧ dist v (w₁ ⊞₂ p) ≤ E ∧
      ∀ ν : ArithmeticModel.LocalPointData w.A,
        w.d.adjustedD ν v ≤ w.d.adjustedD ν w₁ + B - weightedSum8 ν p + 2000 * S * Real.log (2 * S / δ) + E * supportWeight ν := by
  have hw₁ : w.PathApproximation w₁ R₁ (w.d.D w₁) 0 := ⟨w₁, ⟨h₁.fin, h₁.mean, h₁.range, le_rfl⟩, by simp⟩
  obtain ⟨a, ha, ham, haBound, haBounded, haSpec⟩ := exists_grid_approx_of_path_approx w hw₁ hδ hδ1
  obtain ⟨b, hb, hbm, hbBound, hbBounded, hbSpec⟩ := exists_grid_approx_of_path_approx w hp hδ hδ1
  have hFirstRAddTwoLeS : R₁ + 2 ≤ S := by linarith
  have hRAddTwoLeS2 : R + 2 ≤ S := by linarith
  have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have hAdjustedDSumLe : ∀ ν : ArithmeticModel.LocalPointData w.A, w.d.adjustedD ν (a ⊞₂ b) ≤
      w.d.adjustedD ν a + w.d.adjustedD ν b + 2000 * S * Real.log (2 * S / δ) := fun ν =>
    w.d.adjustedD_boxplus_le ν w.additionLawsExistIff.box hδ (by linarith) ha hb (GridBounded.mono' ham hFirstRAddTwoLeS) (GridBounded.mono' hbm hRAddTwoLeS2)
  have hAbsFirstMomentLe : |(a ⊞₂ b).mean2| ≤ 4 * δ := by
    rw [Filtration2.degree_box]
    calc |a.mean2 + b.mean2| ≤ |a.mean2| + |b.mean2| := abs_add_le _ _
      _ ≤ 4 * δ := by linarith
  have hDLeFirstB : w.d.D w₁ ≤ B₁ := h₁.ht
  refine ⟨(a ⊞₂ b).center2, ⟨?_, firstMoment_centered_eq_zero _, ?_, ?_⟩, ?_, fun ν => ?_⟩
  · rw [Filtration2.center2]
    exact (ha.box hb).translate2 _
  · have hm := GridBounded.box hδ ham hbm
    have hr : IsBoundedBy (a ⊞₂ b) S := IsBoundedBy.mono ⟨hm.2.1, hm.2.2⟩ (by linarith)
    have h := hr.translate2 (-(a ⊞₂ b).mean2)
    rw [abs_neg] at h
    rw [Filtration2.center2]
    exact IsBoundedBy.mono h (by linarith)
  · rw [height_centered]
    have h := hAdjustedDSumLe (ArithmeticModel.LocalPointData.triv w.A)
    simp only [DegreeTheory.adjustedD_triv] at h
    linarith
  · calc dist (a ⊞₂ b).center2 (w₁ ⊞₂ p) ≤ dist (a ⊞₂ b).center2 (a ⊞₂ b) + dist (a ⊞₂ b) (w₁ ⊞₂ p) :=
          dist_triangle _ _ _
      _ ≤ 4 * δ + (dist a w₁ + dist b p) := by
          rw [dist_centered_self]
          exact add_le_add hAbsFirstMomentLe (dist_box_eq_of_compatible a b w₁ p)
      _ ≤ E := by rw [hE]; linarith
  · rw [adjustedD_centered]
    have h := hAdjustedDSumLe ν
    have htSpec := supportWeight_nonneg ν
    have haLower := (abs_le.mp (weightedSupportSum_lipschitz ν a w₁)).1
    have hb1 := (abs_le.mp (weightedSupportSum_lipschitz ν b p)).1
    have haMulLe := mul_le_mul_of_nonneg_right haBounded htSpec
    have hb2 := mul_le_mul_of_nonneg_right hbBounded htSpec
    have hErrorMulLe : (0 + 2 * δ + (e + 2 * δ)) * supportWeight ν ≤ E * supportWeight ν :=
      mul_le_mul_of_nonneg_right (by rw [hE]; linarith) htSpec
    simp only [adjustedD_eq_height_sub_support_sum] at h ⊢
    linarith

end ZeroEstimates
