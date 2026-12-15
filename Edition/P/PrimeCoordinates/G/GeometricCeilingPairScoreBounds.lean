/- Reading edition
Proves bracketing, p-scaling invariance and measurability of the geometric ceiling, and
Lipschitz, homogeneity and continuity bounds for the pair score |(p+1)t/2 − ceiling|, plus
integrability of rounding error integrals.
-/

module

public import P.PrimeCoordinates.B.BoundedProfileRealizations
public import P.Auxiliary.G.GeometricScaleExponentSelection

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Closure2
open GaloisWeightFamily
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}
theorem one_lt_prime_cast2 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem geometricCeil_zero (μ : ℝ) : geometricCeil p 0 μ = 0 := by simp [geometricCeil]
omit [Fact p.Prime] in
theorem geometricCeil_of_pos (ht : 0 < t) (μ : ℝ) :
    geometricCeil p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := by simp [geometricCeil, ht.ne']
theorem geometricCeil_bounds_strict2 (ht : 0 < t) (hμ : 0 < μ) : t ≤ geometricCeil p t μ ∧ geometricCeil p t μ < p * t := by
  rw [geometricCeil_of_pos ht]; exact AdmissibleWindow.mem_hom_iff_intertwines one_lt_prime_cast2 ht hμ
theorem eq_mul_zpow_of_mem_Ico (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n)
    (h₂ : μ * (p : ℝ) ^ n < p * t) : geometricCeil p t μ = μ * (p : ℝ) ^ n := by
  rw [geometricCeil_of_pos ht, AdmissibleWindow.unique2 one_lt_prime_cast2 hμ (AdmissibleWindow.mem_hom_iff_intertwines one_lt_prime_cast2 ht hμ) ⟨h₁, h₂⟩]
theorem geometricCeil_eq_scale (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : geometricCeil p t μ = μ := by
  simpa using eq_mul_zpow_of_mem_Ico (n := 0) ht (ht.trans_le h₁) (by simpa) (by simpa)
theorem geometricCeil_mul_prime_scale (hμ : 0 < μ) (ht : 0 ≤ t) : geometricCeil p t (p * μ) = geometricCeil p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [geometricCeil]
  have hp : (0 : ℝ) < p := one_pos.trans one_lt_prime_cast2
  have h := geometricCeil_bounds_strict2 ht (mul_pos hp hμ) (p := p)
  rw [geometricCeil_of_pos ht, mul_assoc, mul_left_comm, ← zpow_one_add₀ hp.ne'] at h ⊢
  exact (eq_mul_zpow_of_mem_Ico ht hμ h.1 h.2).symm
theorem geometricCeil_eventually_eq (ht : 0 < t) (hμ : 0 < μ) (h : geometricCeil p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, geometricCeil p s μ = geometricCeil p t μ := by
  have hp : (0 : ℝ) < p := one_pos.trans one_lt_prime_cast2
  obtain ⟨h₁, h₂⟩ := geometricCeil_bounds_strict2 ht hμ (p := p)
  filter_upwards [Ioo_mem_nhds ((div_lt_iff₀ hp).2 (by linarith)) (h₁.lt_of_ne' h)] with s hs
  have h₀ := (div_pos (ht.trans_le h₁) hp).trans hs.1
  have := (div_lt_iff₀ hp).1 hs.1
  rw [geometricCeil_of_pos ht] at hs this ⊢
  exact eq_mul_zpow_of_mem_Ico h₀ hμ hs.2.le (by linarith)
omit [Fact p.Prime] in
theorem measurable_geometricCeil {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun μ => geometricCeil p (f μ) μ :=
  Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul
    ((measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      ((hf.div measurable_id).log.div_const _).ceil))
def pairScore (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - geometricCeil p t μ|
omit [Fact p.Prime] in
theorem pair_score_nonneg : 0 ≤ pairScore p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem pair_score_sq : pairScore p t μ ^ 2 = ((p + 1) * t / 2 - geometricCeil p t μ) ^ 2 := sq_abs _
theorem pair_score_le_half_width (ht : 0 ≤ t) (hμ : 0 < μ) : pairScore p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [pairScore, geometricCeil]
  obtain ⟨h₁, h₂⟩ := geometricCeil_bounds_strict2 ht hμ (p := p)
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem pair_score_le_midpoint (ht : 0 ≤ t) (hμ : 0 < μ) : pairScore p t μ ≤ (p + 1) / 2 * t :=
  (pair_score_le_half_width ht hμ).trans (by linarith)
theorem pair_score_le_geometric_error (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) :
    pairScore p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [pairScore, geometricCeil]; positivity
  have hp := one_lt_prime_cast2 (p := p)
  obtain ⟨h₁, h₂⟩ := geometricCeil_bounds_strict2 ht hμ (p := p)
  have hx : 0 ≤ μ * (p : ℝ) ^ n := by positivity
  rcases lt_trichotomy n ⌈Real.logb p (t / μ)⌉ with h | rfl | h
  · have h₃ := AdmissibleWindow.mul_scaled_zpow_le_of_lt hp hμ h
    rw [← geometricCeil_of_pos ht] at h₃
    have := lt_of_mul_lt_mul_left (h₃.trans_lt h₂) (by linarith)
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)
  · rw [pairScore, geometricCeil_of_pos ht]
  · have h₃ := AdmissibleWindow.mul_scaled_zpow_le_of_lt hp hμ h
    rw [← geometricCeil_of_pos ht] at h₃
    have := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ p)
    have := le_mul_of_one_le_left (ht.le.trans h₁) hp.le
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
theorem pair_score_le_add_dist (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    pairScore p t μ ≤ pairScore p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [abs_of_nonneg ht, pairScore, geometricCeil] using pair_score_le_midpoint ht hμ
  have h := abs_sub_abs_le_abs_sub ((p + 1) * t / 2 - geometricCeil p s μ) ((p + 1) * s / 2 - geometricCeil p s μ)
  rw [show (p + 1) * t / 2 - geometricCeil p s μ - ((p + 1) * s / 2 - geometricCeil p s μ)
    = (p + 1) / 2 * (t - s) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (p + 1) / 2)] at h
  have := pair_score_le_geometric_error ht hμ ⌈Real.logb p (s / μ)⌉ (p := p)
  rw [← geometricCeil_of_pos hs] at this
  unfold pairScore at *
  linarith
theorem abs_sub_pair_score_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |pairScore p t μ - pairScore p s μ| ≤ (p + 1) / 2 * |t - s| :=
  abs_sub_le_iff.2 ⟨by linarith [pair_score_le_add_dist hs ht hμ (p := p)],
    by rw [abs_sub_comm t s]; linarith [pair_score_le_add_dist ht hs hμ (p := p)]⟩
theorem abs_sub_pair_score_sq_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |pairScore p t μ ^ 2 - pairScore p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h := add_le_add (pair_score_le_midpoint ht hμ (p := p)) (pair_score_le_midpoint hs hμ (p := p))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg pair_score_nonneg pair_score_nonneg)]
  calc _ ≤ ((p + 1) / 2 * t + (p + 1) / 2 * s) * ((p + 1) / 2 * |t - s|) :=
        mul_le_mul h (abs_sub_pair_score_le hs ht hμ) (abs_nonneg _)
          ((add_nonneg pair_score_nonneg pair_score_nonneg).trans h)
    _ = _ := by ring
omit [Fact p.Prime] in
theorem pair_score_scale (hμ : 0 < μ) : pairScore p t μ = μ * pairScore p (t / μ) 1 := by
  have : (p + 1) * t / 2 - geometricCeil p t μ = μ * ((p + 1) * (t / μ) / 2 - geometricCeil p (t / μ) 1) := by
    simp only [geometricCeil, div_one, div_eq_zero_iff, hμ.ne', or_false]
    split_ifs with h0
    · simp [h0]
    · field_simp
  rw [pairScore, pairScore, this, abs_mul, abs_of_pos hμ]
theorem continuousOn_pair_score (ht : 0 ≤ t) : ContinuousOn (pairScore p t) (Ioi 0) := by
  have hL : LipschitzOnWith (Real.toNNReal ((p + 1) / 2)) (pairScore p · 1) (Ici 0) :=
    .of_dist_le_mul fun u hu v hV => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact abs_sub_pair_score_le hV hu one_pos
  exact (continuousOn_id.mul (hL.continuousOn.comp (continuousOn_const.div continuousOn_id
    fun _ hx => hx.ne') fun _ hx => div_nonneg ht hx.le)).congr fun μ hμ => pair_score_scale hμ
section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem rounding_integral_eq_score_integral (γ : GaloisWeightFamily (p := p)) : γ.roundingErrorIntegral m = ∫ μ, 2 * pairScore p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [GaloisWeightFamily.roundingErrorIntegral, pair_score_sq]
include h
omit [Fact p.Prime] in
theorem integrable_of_bounded_on_Ico {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) : Integrable f m :=
  .of_bound hf.aestronglyMeasurable C (by filter_upwards [mem_ae_iff.2 h] with μ hμ using hC μ hμ)
theorem integrable_twice_pair_score_sq (γ : GaloisWeightFamily (p := p)) :
    Integrable (fun μ => 2 * pairScore p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨B, hB⟩ := γ.2.2
  have hγ := γ.2.1.coe_nnreal_real
  refine integrable_of_bounded_on_Ico h (((continuous_abs.measurable.comp (((hγ.const_mul _).div_const _).sub
    (measurable_geometricCeil hγ))).pow_const 2).const_mul 2) (2 * ((p + 1) / 2 * B) ^ 2) fun μ hμ => ?_
  have := (pair_score_le_midpoint (p := p) (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hB ⟨μ, hμ, rfl⟩)) (by positivity))
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exacts [pair_score_nonneg, this]
end Integral
end AuxiliaryTheory.PrimeCoordinates.Closure2
