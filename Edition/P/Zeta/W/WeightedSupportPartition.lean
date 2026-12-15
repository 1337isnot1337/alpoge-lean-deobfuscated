/- Reading edition
Proves measurability of exponent coordinates, the extended degree and the weighted support
sets, and locates these sets inside the upper half window or below two fifths of the
window.
-/

module

public import P.Zeta.E.ExtendedDegreeSawtoothIntegral
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ZetaTheory.Filter.TransportedFamily

def digitPartition (ε level2 : ℝ) (e : Fin 3 → ℤ) : Set ℝ :=
  {μ | μ ∈ Set.Ioc (ε * level2) level2 ∧ ev (μ / level2) = e ∧ 0 < extendedDegree (μ / level2)}

private theorem measurable_ev_coord (v : Fin 3) : Measurable (fun x : ℝ => ((ev x v : ℤ) : ℝ)) := by
  have h : (fun x : ℝ => ((ev x v : ℤ) : ℝ)) =
      fun x => 1 + ∑ v' ∈ Finset.univ.erase v, ((⌊A v' / x⌋ : ℤ) : ℝ) := by
    funext x
    simp [ev]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum _ fun v' _ =>
    measurable_from_top.comp ((measurable_const.div measurable_id).floor))

private theorem measurable_extendedDegree : Measurable extendedDegree := by
  have h : extendedDegree = fun x => max 0 (x - ∑ v, |complementWeight v - ((ev x v : ℤ) : ℝ) * x|) / 2 := by
    funext x
    rfl
  rw [h]
  exact (measurable_const.max (measurable_id.sub (Finset.measurable_sum _ fun v _ =>
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_ev_coord v).mul measurable_id))))).div_const 2

private theorem pos_of_extendedDegree_pos {x : ℝ} (h : 0 < extendedDegree x) : 0 < x := by
  by_contra hx
  rw [not_lt] at hx
  have hs : 0 ≤ ∑ v, |complementWeight v - ((ev x v : ℤ) : ℝ) * x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : extendedDegree x = 0 := by
    unfold extendedDegree
    rw [max_eq_left (by linarith)]
    simp
  linarith

private theorem measurableSet_weightedSupport (ε level2 : ℝ) (e : Fin 3 → ℤ) : MeasurableSet (digitPartition ε level2 e) := by
  have hSetEq9 : {μ : ℝ | ev (μ / level2) = e} =
      ⋂ v, (fun μ : ℝ => ((ev (μ / level2) v : ℤ) : ℝ)) ⁻¹' {((e v : ℤ) : ℝ)} := by
    ext μ
    simp [funext_iff]
  have hB : MeasurableSet {μ : ℝ | ev (μ / level2) = e} := by
    rw [hSetEq9]
    exact MeasurableSet.iInter fun v =>
      ((measurable_ev_coord v).comp (measurable_id.div_const level2)) (measurableSet_singleton _)
  have hC : MeasurableSet {μ : ℝ | 0 < extendedDegree (μ / level2)} :=
    measurableSet_lt measurable_const (measurable_extendedDegree.comp (measurable_id.div_const level2))
  exact measurableSet_Ioc.inter (hB.inter hC)

theorem exists_realization3 {ε level2 : ℝ} (hε : 0 < ε) (hModPos3 : 0 < level2) :
    ∃ E : Finset (Fin 3 → ℤ), (∀ e, MeasurableSet (digitPartition ε level2 e)) ∧
      ∑ e ∈ E, ∫ μ in digitPartition ε level2 e, extendedDegree (μ / level2) / μ = ∫ x in Set.Ioc ε 1, extendedDegree x / x := by
  classical
  set g : ℝ → ℝ := fun μ => extendedDegree (μ / level2) / μ with hg
  have hgm : Measurable g := (measurable_extendedDegree.comp (measurable_id.div_const level2)).div measurable_id
  have hint : IntegrableOn g (Set.Ioc (ε * level2) level2) := by
    refine Measure.integrableOn_of_bounded (M := 1 / (2 * level2)) measure_Ioc_lt_top.ne
      hgm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_
    have hμ0 : 0 < μ := lt_trans (mul_pos hε hModPos3) hμ.1
    have hD0 : 0 ≤ extendedDegree (μ / level2) := extendedDegree_nonneg _
    have hD1 : extendedDegree (μ / level2) ≤ μ / level2 / 2 := extendedDegree_le_half (div_pos hμ0 hModPos3).le
    simp only [hg]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD0 hμ0.le), div_le_iff₀ hμ0]
    calc extendedDegree (μ / level2) ≤ μ / level2 / 2 := hD1
      _ = 1 / (2 * level2) * μ := by field_simp
  let E : Finset (Fin 3 → ℤ) := (ev_image_finite_card hε).1.toFinset
  refine ⟨E, measurableSet_weightedSupport ε level2, ?_⟩
  have hdisj : Set.Pairwise (E : Set (Fin 3 → ℤ)) (Function.onFun Disjoint (digitPartition ε level2)) := by
    intro e _ e' _ hNe
    refine Set.disjoint_left.2 fun μ h h' => hNe ?_
    exact h.2.1.symm.trans h'.2.1
  have hsub : (⋃ e ∈ E, digitPartition ε level2 e) ⊆ Set.Ioc (ε * level2) level2 := by
    intro μ hμ
    simp only [Set.mem_iUnion] at hμ
    obtain ⟨e, _, h⟩ := hμ
    exact h.1
  have hGZero : ∀ μ ∈ Set.Ioc (ε * level2) level2 \ ⋃ e ∈ E, digitPartition ε level2 e, g μ = 0 := by
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans (mul_pos hε hModPos3) hμ.1.1
    have hx : μ / level2 ∈ Set.Ioc ε 1 :=
      ⟨(lt_div_iff₀ hModPos3).2 hμ.1.1, (div_le_one hModPos3).2 hμ.1.2⟩
    have hD : extendedDegree (μ / level2) = 0 := by
      by_contra hNe
      have hpos : 0 < extendedDegree (μ / level2) := lt_of_le_of_ne (extendedDegree_nonneg _) (Ne.symm hNe)
      apply hμ.2
      simp only [Set.mem_iUnion]
      refine ⟨ev (μ / level2), ?_, hμ.1, rfl, hpos⟩
      simp only [E, Set.Finite.mem_toFinset]
      exact ⟨μ / level2, hx, rfl⟩
    simp [hg, hD]
  have hsum : ∑ e ∈ E, ∫ μ in digitPartition ε level2 e, g μ = ∫ μ in Set.Ioc (ε * level2) level2, g μ := by
    rw [← integral_biUnion_finset E (fun e _ => measurableSet_weightedSupport ε level2 e) hdisj
      (fun e _ => hint.mono_set fun μ h => h.1),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub hGZero]
  rw [hsum]
  rcases le_or_gt ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1,
      ← intervalIntegral.integral_of_le (by nlinarith : ε * level2 ≤ level2)]
    have hFunEq : (fun x => extendedDegree x / x) = fun x => level2 * g (level2 * x) := by
      funext x
      simp only [hg]
      rw [mul_div_cancel_left₀ _ hModPos3.ne', ← mul_div_assoc, mul_div_mul_left _ _ hModPos3.ne']
    have hc := intervalIntegral.integral_comp_mul_left (a := ε) (b := 1) g hModPos3.ne'
    rw [hFunEq, intervalIntegral.integral_const_mul, hc, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hModPos3.ne', one_mul, mul_one, mul_comm level2 ε]
  · have hA : Set.Ioc ε 1 = ∅ := Set.Ioc_eq_empty (not_lt.2 h1.le)
    have hB : Set.Ioc (ε * level2) level2 = ∅ := Set.Ioc_eq_empty (not_lt.2 (by nlinarith))
    rw [hA, hB]
    simp

theorem weightedSupport_one_subset {ε level2 : ℝ} (hModPos3 : 0 < level2) : digitPartition ε level2 (fun _ => 1) ⊆ Set.Ioc (level2 / 2) level2 := by
  intro μ hμ
  obtain ⟨hI, he, hD⟩ := hμ
  have hx : 0 < μ / level2 := pos_of_extendedDegree_pos hD
  have h2 : ev (μ / level2) 2 = 1 := by rw [he]
  have hs : ∑ v' ∈ Finset.univ.erase (2 : Fin 3), ⌊A v' / (μ / level2)⌋ = 0 := by
    unfold ev at h2
    linarith
  have hnn : ∀ v' ∈ Finset.univ.erase (2 : Fin 3), 0 ≤ ⌊A v' / (μ / level2)⌋ := by
    intro v' _
    refine Int.floor_nonneg.2 (div_nonneg ?_ hx.le)
    fin_cases v' <;> simp [A] <;> norm_num
  have h0 : ⌊A 0 / (μ / level2)⌋ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs 0 (by decide)
  have hlt : A 0 / (μ / level2) < 1 := by
    have := Int.floor_eq_zero_iff.1 h0
    exact this.2
  have hA0 : A 0 = 2 / 5 := by simp [A]
  rw [hA0, div_lt_one hx] at hlt
  have hInterval := (extendedDegree_pos_range hlt hD).1
  refine ⟨?_, hI.2⟩
  rw [lt_div_iff₀ hModPos3] at hInterval
  linarith

theorem weightedSupport_ne_one_subset {ε level2 : ℝ} (hModPos3 : 0 < level2) {e : Fin 3 → ℤ} (he : e ≠ fun _ => 1) :
    digitPartition ε level2 e ⊆ Set.Ioc (ε * level2) (2 / 5 * level2) := by
  intro μ hμ
  obtain ⟨hI, hSetEq9, _⟩ := hμ
  refine ⟨hI.1, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hx : 2 / 5 < μ / level2 := by rw [lt_div_iff₀ hModPos3]; linarith
  apply he
  rw [← hSetEq9]
  funext v
  exact ev_eq_one_of_large hx v

end ZetaTheory.Filter.TransportedFamily
