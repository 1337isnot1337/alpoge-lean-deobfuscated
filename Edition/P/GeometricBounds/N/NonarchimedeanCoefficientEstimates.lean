/- Reading edition
Collects ultrametric estimates for Laurent coefficients at a finite place, including sum
bounds, product bounds, a Gauss lemma for unit coefficients, and Euler derivative product
formulas.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton

noncomputable section

open NumberField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Approximation3.NonarchBoundedSeriesRing.CoeffEstimates

variable {E : Type} [Field E] [NumberField E] (w : FinitePlace E)

lemma sum_le_of_forall_le2 {ι : Type*} (s : Finset ι) (t : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, w (t i) ≤ r) : w (∑ i ∈ s, t i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le w _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma sum_lt_of_forall_lt2 {ι : Type*} (s : Finset ι) (t : ι → E) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, w (t i) < r) : w (∑ i ∈ s, t i) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le w _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma exists_valuation_eq_zpow : ∃ q : ℝ, 1 < q ∧ ∀ x : E, x ≠ 0 → ∃ k : ℤ, w x = q ^ k := by
  refine ⟨(Ideal.absNorm w.maximalIdeal.asIdeal : ℝ), ?_, fun x hx => ?_⟩
  · exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  · have hWitness : w.maximalIdeal.valuation E x ≠ 0 := by simpa using hx
    refine ⟨(WithZero.unzero hWitness).toAdd, ?_⟩
    rw [← FinitePlace.norm_embedding_eq w x, FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ hWitness]
    push_cast
    rfl

lemma exists_ne_zero_lt_one : ∃ x : E, x ≠ 0 ∧ w x < 1 := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  refine ⟨algebraMap (𝓞 E) E y, by simpa using hy0, ?_⟩
  rw [← FinitePlace.norm_embedding_eq w]
  exact (FinitePlace.norm_lt_one_iff_mem E w.maximalIdeal y).mpr hy

lemma intCast_le_one (n : ℤ) : w (n : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq w, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one E _ n

lemma exists_max_coeff {f : E⸨X⸩} (hf : ∃ c, ∀ n, w (f.coeff n) ≤ c) (h0 : f ≠ 0) :
    ∃ m, f.coeff m ≠ 0 ∧ ∀ n, w (f.coeff n) ≤ w (f.coeff m) := by
  classical
  obtain ⟨q, hq, hqw⟩ := exists_valuation_eq_zpow w
  obtain ⟨c, hc⟩ := hf
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt c hq
  let S : ℤ → Prop := fun k => ∃ n, f.coeff n ≠ 0 ∧ w (f.coeff n) = q ^ k
  have hS : ∃ k, S k := by
    obtain ⟨n, hn⟩ : ∃ n, f.coeff n ≠ 0 := by
      by_contra! h
      exact h0 (HahnSeries.ext (funext h))
    obtain ⟨k, hk⟩ := hqw _ hn
    exact ⟨k, n, hn, hk⟩
  have hbdd : ∃ b : ℤ, ∀ k, S k → k ≤ b := by
    refine ⟨N, fun k ⟨n, _, hk⟩ => ?_⟩
    have h1 : q ^ k < q ^ (N : ℤ) := by
      rw [zpow_natCast]
      exact (hk ▸ hc n).trans_lt hN
    exact ((zpow_lt_zpow_iff_right₀ hq).mp h1).le
  obtain ⟨k₀, ⟨m, hm0, hm⟩, hmax⟩ := Int.exists_greatest_of_bdd hbdd hS
  refine ⟨m, hm0, fun n => ?_⟩
  by_cases hn : f.coeff n = 0
  · rw [hn, map_zero]
    exact apply_nonneg w _
  · obtain ⟨k, hk⟩ := hqw _ hn
    rw [hk, hm]
    exact zpow_le_zpow_right₀ hq.le (hmax k ⟨n, hn, hk⟩)

lemma derivative_coeff_le (f : E⸨X⸩) (n : ℤ) :
    w ((LaurentSeries.derivative E f).coeff n) ≤ w (f.coeff (n + 1)) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul, map_mul,
    Nat.cast_one]
  exact mul_le_of_le_one_left (apply_nonneg w _) (intCast_le_one w _)

lemma coeff_mul_le_mul {f g : E⸨X⸩} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ n, w (f.coeff n) ≤ a) (hg : ∀ n, w (g.coeff n) ≤ b) (n : ℤ) :
    w ((f * g).coeff n) ≤ a * b := by
  rw [HahnSeries.coeff_mul]
  refine sum_le_of_forall_le2 w _ _ (mul_nonneg ha hb) fun i _ => ?_
  rw [map_mul]
  exact mul_le_mul (hf _) (hg _) (apply_nonneg w _) ha

lemma coeff_mul_lt_one {f g : E⸨X⸩} (hf : ∀ n, w (f.coeff n) < 1)
    (hg : ∀ n, w (g.coeff n) ≤ 1) (n : ℤ) : w ((f * g).coeff n) < 1 := by
  rw [HahnSeries.coeff_mul]
  refine sum_lt_of_forall_lt2 w _ _ one_pos fun i _ => ?_
  rw [map_mul]
  calc w (f.coeff i.1) * w (g.coeff i.2) ≤ w (f.coeff i.1) * 1 :=
        mul_le_mul_of_nonneg_left (hg _) (apply_nonneg w _)
    _ < 1 := by rw [mul_one]; exact hf _

lemma exists_reduction_split {f : E⸨X⸩} (hf : ∀ n, w (f.coeff n) ≤ 1)
    (hf' : ∃ n, w (f.coeff n) = 1) : ∃ t u : E⸨X⸩, f = t + u ∧ (∀ n, w (t.coeff n) < 1) ∧
      (∀ n, w (u.coeff n) ≤ 1) ∧ w (u.coeff u.order) = 1 := by
  obtain ⟨j, hj, hJMin⟩ : ∃ j, w (f.coeff j) = 1 ∧ ∀ n, w (f.coeff n) = 1 → j ≤ n := by
    refine Int.exists_least_of_bdd ⟨f.order, fun n hn => ?_⟩ hf'
    refine HahnSeries.order_le_of_coeff_ne_zero fun h0 => ?_
    rw [h0, map_zero] at hn
    exact zero_ne_one hn
  have hCoeffLt : ∀ n < j, w (f.coeff n) < 1 := fun n hn =>
    lt_of_le_of_ne (hf n) fun h => absurd (hJMin n h) (not_le.mpr hn)
  refine ⟨HahnSeries.truncLT j f, f - HahnSeries.truncLT j f, by abel, fun n => ?_, fun n => ?_, ?_⟩
  · rw [HahnSeries.coeff_truncLT]
    split_ifs with h
    · exact hCoeffLt n h
    · rw [map_zero]; exact one_pos
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_truncLT]
    split_ifs
    · rw [sub_self, map_zero]; exact zero_le_one
    · rw [sub_zero]; exact hf n
  · have hcj : (f - HahnSeries.truncLT j f).coeff j = f.coeff j := by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_truncLT_of_le le_rfl, sub_zero]
    have hTruncNe : (f - HahnSeries.truncLT j f).coeff j ≠ 0 := by
      rw [hcj]; intro h0; rw [h0, map_zero] at hj; exact zero_ne_one hj
    have hOrderEq : (f - HahnSeries.truncLT j f).order = j := by
      refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hTruncNe) (not_lt.mp fun hlt => ?_)
      have h0 : f - HahnSeries.truncLT j f ≠ 0 := fun h => hTruncNe (by rw [h, HahnSeries.coeff_zero])
      apply (HahnSeries.coeff_order_eq_zero.not.mpr h0)
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_truncLT_of_lt hlt, sub_self]
    rw [hOrderEq, hcj, hj]

lemma gauss_lemma_unit_coeff {f g : E⸨X⸩} (hf : ∀ n, w (f.coeff n) ≤ 1)
    (hg : ∀ n, w (g.coeff n) ≤ 1) (hf' : ∃ n, w (f.coeff n) = 1) (hg' : ∃ n, w (g.coeff n) = 1) :
    ∃ n, w ((f * g).coeff n) = 1 := by
  obtain ⟨s, u, rfl, hs, hu, hu1⟩ := exists_reduction_split w hf hf'
  obtain ⟨t, v, rfl, ht, hWitness, hv1⟩ := exists_reduction_split w hg hg'
  refine ⟨u.order + v.order, ?_⟩
  have hsplit : (s + u) * (t + v) = u * v + (s * (t + v) + t * u) := by ring
  have hCoeffLtOne : w ((s * (t + v) + t * u).coeff (u.order + v.order)) < 1 := by
    rw [HahnSeries.coeff_add]
    exact (FinitePlace.add_le w _ _).trans_lt
      (max_lt (coeff_mul_lt_one w hs hg _) (coeff_mul_lt_one w ht hu _))
  have hLeadCoeffOne : w ((u * v).coeff (u.order + v.order)) = 1 := by
    rw [HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
      HahnSeries.leadingCoeff_eq, map_mul, hu1, hv1, mul_one]
  rw [hsplit, HahnSeries.coeff_add]
  set x := (u * v).coeff (u.order + v.order)
  set y := (s * (t + v) + t * u).coeff (u.order + v.order)
  refine le_antisymm ((FinitePlace.add_le w _ _).trans (max_le hLeadCoeffOne.le hCoeffLtOne.le)) ?_
  by_contra hlt
  push Not at hlt
  have : w x ≤ max (w (x + y)) (w y) := by
    calc w x = w ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (w (x + y)) (w (-y)) := FinitePlace.add_le w _ _
      _ = max (w (x + y)) (w y) := by rw [map_neg_eq_map]
  rw [hLeadCoeffOne] at this
  exact absurd this (not_le.mpr (max_lt hlt hCoeffLtOne))

lemma eulerDerivative_coeff {R : Type*} [Field R] (f : R⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f).coeff n =
      (n : R) * f.coeff n := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := LaurentSeries.derivative R f)
    (a := n - 1) (b := 1)
  rw [sub_add_cancel] at h
  rw [h, one_mul, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

lemma eulerDerivative_mul {R : Type*} [Field R] (f g : R⸨X⸩) :
    HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R (f * g) =
      HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f * g +
        f * (HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R g) := by
  have hsupp : ∀ h : R⸨X⸩,
      (HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R h).support ⊆ h.support := by
    intro h n hn
    rw [HahnSeries.mem_support, eulerDerivative_coeff] at hn
    exact right_ne_zero_of_mul hn
  ext n
  rw [HahnSeries.coeff_add, eulerDerivative_coeff, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' f.isPWO_support (hsupp f),
    HahnSeries.coeff_mul_right' g.isPWO_support (hsupp g), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun indexPair hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [eulerDerivative_coeff, eulerDerivative_coeff, ← hij.2.2]
  push_cast
  ring

lemma derivative_mul4 {R : Type*} [Field R] (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) =
      LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  apply mul_left_cancel₀ (HahnSeries.single_ne_zero (a := (1 : ℤ)) (one_ne_zero' R))
  rw [eulerDerivative_mul]
  ring

end ArithmeticCore.MilnorWood2.Approximation3.NonarchBoundedSeriesRing.CoeffEstimates
