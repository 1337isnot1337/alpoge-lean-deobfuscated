/- Reading edition
Proves that filtrations with finitely many steps are supported in a bounded box and give
integrable step functionals, with a Riemann-sum integral formula and bounds for distances
via absolute differences under the joint measure.
-/

module

public import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

theorem integral_eq_sum_ceil_grid {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hf : ∀ a, f a = f (δ * ⌈a / δ⌉))
    (low : ∀ a ≤ -(r * δ), f a = 0) (high : ∀ a > r * δ, f a = 0) :
    ∫ a, f a = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (i * δ) := by
  set s := Finset.Ioc (-(r : ℤ)) r
  have cell : ∀ (a : ℝ) (i : ℤ), a ∈ Ioc (((i : ℝ) - 1) * δ) (i * δ) ↔ ⌈a / δ⌉ = i := by
    intro a i
    rw [Int.ceil_eq_iff, mem_Ioc, lt_div_iff₀ hδ, div_le_iff₀ hδ]
  have key : ∀ a, f a =
      ∑ i ∈ s, (Ioc (((i : ℝ) - 1) * δ) (i * δ)).indicator (fun _ => f (i * δ)) a := by
    intro a
    simp only [indicator_apply, cell, Finset.sum_ite_eq]
    split_ifs with h
    · rw [hf a, mul_comm]
    · rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at h
      rcases h with h | h
      · apply low
        have h' := Int.ceil_le.1 h
        push_cast at h'
        rw [div_le_iff₀ hδ] at h'
        linarith
      · apply high
        have h' := Int.lt_ceil.1 h
        push_cast at h'
        rw [lt_div_iff₀ hδ] at h'
        linarith
  rw [integral_congr_ae (ae_of_all _ key), integral_finsetSum _ fun i _ => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hw : (i : ℝ) * δ - ((i : ℝ) - 1) * δ = δ := by ring
    rw [integral_indicator_const _ measurableSet_Ioc, measureReal_def, Real.volume_Ioc, hw,
      ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
  · exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc

namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

private theorem exists_step_eq_top_of_finite_range {x : Filtration2 L} (hx : (range x.step).Finite) :
    ∃ a, x.step a = ⊤ := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_max_image _ val hx (range_nonempty _)
  refine ⟨a, top_unique ?_⟩
  rw [← x.top]
  refine iSup_le fun b => ?_
  rcases le_total a b with h | h
  · exact x.anti h
  · exact (ValuedLattice.eq_of_le_of_val_le (x.anti h) (ha _ ⟨b, rfl⟩)).ge

private theorem exists_step_eq_bot_of_finite_range {x : Filtration2 L} (hx : (range x.step).Finite) :
    ∃ a, x.step a = ⊥ := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_min_image _ val hx (range_nonempty _)
  refine ⟨a, bot_unique ?_⟩
  rw [← x.bot]
  refine le_iInf fun b => ?_
  rcases le_total a b with h | h
  · exact (ValuedLattice.eq_of_le_of_val_le (x.anti h) (ha _ ⟨b, rfl⟩)).ge
  · exact x.anti h

theorem exists_bound_of_finite_range {x : Filtration2 L} (hx : (range x.step).Finite) : ∃ R : ℝ≥0, SupportedIn x R := by
  obtain ⟨a₀, h₀⟩ := exists_step_eq_top_of_finite_range hx
  obtain ⟨a₁, h₁⟩ := exists_step_eq_bot_of_finite_range hx
  refine ⟨⟨max |a₀| |a₁|, le_max_of_le_left (abs_nonneg _)⟩, fun a ha => ?_, fun a ha => ?_⟩
  · change a ≤ -max |a₀| |a₁| at ha
    exact top_unique (h₀ ▸ x.anti (by linarith [neg_abs_le a₀, le_max_left |a₀| |a₁|]))
  · change max |a₀| |a₁| < a at ha
    exact bot_unique (h₁ ▸ x.anti (by linarith [le_abs_self a₁, le_max_right |a₀| |a₁|]))

private theorem measurable_comp_step_of_finite_range2 {x : Filtration2 L} (hx : (range x.step).Finite) (χ : L → ℝ) :
    Measurable fun a => χ (x.step a) := by
  have : Finite (range x.step) := hx.to_subtype
  let _ : MeasurableSpace (range x.step) := ⊤
  have h : Measurable (rangeFactorization x.step) := by
    refine measurable_to_countable' fun S => Set.OrdConnected.measurableSet ⟨?_⟩
    intro a ha b hb c hc
    simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, rangeFactorization_coe] at ha hb ⊢
    exact le_antisymm (ha ▸ x.anti hc.1) (hb ▸ x.anti hc.2)
  exact (measurable_from_top (f := fun S : range x.step => χ S.1)).comp h

theorem integrable_step_of_finite_range {x : Filtration2 L} (hx : (range x.step).Finite) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) : Integrable fun a => χ (x.step a) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_range hx
  obtain ⟨M, hM⟩ := (hx.image fun S => |χ S|).bddAbove
  have hz : (Icc (-(R : ℝ)) R).indicator (fun a => χ (x.step a)) = fun a => χ (x.step a) := by
    refine indicator_eq_self.2 fun a ha => ?_
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact ha (show χ (x.step a) = 0 by rw [hR.low a h.le, h₁])
    · exact ha (show χ (x.step a) = 0 by rw [hR.high a h, h₀])
  rw [← hz]
  refine (Measure.integrableOn_of_bounded (M := M) (by simp : volume (Icc (-(R : ℝ)) R) ≠ ∞)
    (measurable_comp_step_of_finite_range2 hx χ).aestronglyMeasurable (ae_of_all _ fun a => ?_)).integrable_indicator
    measurableSet_Icc
  rw [Real.norm_eq_abs]
  exact hM ⟨_, ⟨a, rfl⟩, rfl⟩

theorem degree_box (x y : Filtration2 L) : (x ⊞₂ y).mean2 = x.mean2 + y.mean2 := by
  rw [mean2, distribution_box, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst x y) (integrable_snd x y), ← degree_eq_integral_fst, ← degree_eq_integral_snd]

theorem jointMeasure_Ici_prod_Iio_same (x y : Filtration2 L) (a : ℝ) :
    (jointMeasure x y).real (Ici a ×ˢ Iio a) = rel (x.step a) (y.step a) := by
  have e : Ici a ×ˢ Iio a = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici a) := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [e, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici),
    jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici]
  rfl

theorem integral_pos_sub_eq_integral_rel (x y : Filtration2 L) :
    ∫ p, max (p.1 - p.2) 0 ∂jointMeasure x y = ∫ a, rel (x.step a) (y.step a) := by
  have h := pairing_eq_of_comparable x y 0 le_rfl
  simp only [sub_zero] at h
  rw [← h, shiftOverlap]
  simp only [sub_zero]

theorem integral_abs_sub_of_degree_eq {x y : Filtration2 L} (h : x.mean2 = y.mean2) :
    ∫ p, |p.1 - p.2| ∂jointMeasure x y = 2 * ∫ a, rel (x.step a) (y.step a) := by
  have hd : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointMeasure x y) :=
    (integrable_fst x y).sub (integrable_snd x y)
  have e : ∀ p : ℝ × ℝ, |p.1 - p.2| = 2 * max (p.1 - p.2) 0 - (p.1 - p.2) := by
    intro p
    rcases le_total 0 (p.1 - p.2) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp_rw [e]
  rw [integral_sub (hd.pos_part.const_mul 2) hd, integral_const_mul, integral_pos_sub_eq_integral_rel,
    integral_sub (integrable_fst x y) (integrable_snd x y), ← degree_eq_integral_fst, ← degree_eq_integral_snd, h,
    sub_self, sub_zero]

theorem dist_sq_and_norm_sq_sub_le {x y : Filtration2 L} {R : ℝ} (hx : SupportedIn x R) (hy : SupportedIn y R) :
    dist x y ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointMeasure x y ∧
      norm2 y ^ 2 - norm2 x ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointMeasure x y := by
  have h₁ : ∀ᵐ p ∂jointMeasure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable
      (by rw [map_fst_jointMeasure]; exact ae_mem_Icc_of_step_bounds (hx.low _ le_rfl) hx.high)
  have h₂ : ∀ᵐ p ∂jointMeasure x y, p.2 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_snd.aemeasurable
      (by rw [map_snd_jointMeasure]; exact ae_mem_Icc_of_step_bounds (hy.low _ le_rfl) hy.high)
  have hd : Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) (jointMeasure x y) :=
    ((integrable_fst x y).sub (integrable_snd x y)).abs
  have key : ∀ {f : ℝ × ℝ → ℝ}, Integrable f (jointMeasure x y) →
      (∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R → p.2 ∈ Icc (-R) R → f p ≤ 2 * R * |p.1 - p.2|) →
      ∫ p, f p ∂jointMeasure x y ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointMeasure x y := by
    intro f hf hle
    rw [← integral_const_mul]
    exact integral_mono_ae hf (hd.const_mul _)
      (by filter_upwards [h₁, h₂] with p a b using hle p a b)
  refine ⟨?_, ?_⟩
  · rw [dist_sq_eq_integral_shiftOverlap]
    refine key ((memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)).integrable_sq fun p a b => ?_
    have : |p.1 - p.2| ≤ 2 * R := abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    nlinarith [abs_nonneg (p.1 - p.2), sq_abs (p.1 - p.2)]
  · have ex : norm2 x ^ 2 = ∫ p, p.1 ^ 2 ∂jointMeasure x y := by
      rw [norm_sq_eq_integral_sq, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
    have hNormYSqIntegral : norm2 y ^ 2 = ∫ p, p.2 ^ 2 ∂jointMeasure x y := by
      rw [norm_sq_eq_integral_sq, ← map_snd_jointMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]
    rw [ex, hNormYSqIntegral, ← integral_sub (memLp_snd_jointMeasure x y).integrable_sq (memLp_fst_jointMeasure x y).integrable_sq]
    refine key ((memLp_snd_jointMeasure x y).integrable_sq.sub (memLp_fst_jointMeasure x y).integrable_sq) fun p a b => ?_
    have hs : |p.1 + p.2| ≤ 2 * R := abs_le.2 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
    calc p.2 ^ 2 - p.1 ^ 2 = -((p.1 - p.2) * (p.1 + p.2)) := by ring
      _ ≤ |(p.1 - p.2) * (p.1 + p.2)| := neg_le_abs _
      _ = |p.1 - p.2| * |p.1 + p.2| := abs_mul _ _
      _ ≤ |p.1 - p.2| * (2 * R) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = 2 * R * |p.1 - p.2| := by ring

end Filtration2
end AuxiliaryTheory
