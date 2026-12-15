/- Reading edition
Defines the pairing as the mixed second moment of the joint measure, computes it on
indicator filtrations, and proves supermodularity and superadditivity for sums of finitely
stepped filtrations.
-/

module

public import P.Filtrations.J.JointMeasureReparametrization
public import P.Filtrations.I.IntegratedDegreeSuperadditivity
public import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {L : Type*} [CompleteValuedLattice L]

def pairing5 (x y : Filtration2 L) : ℝ := ∫ p, p.1 * p.2 ∂jointMeasure x y

private theorem integrable_fst (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable one_le_two

private theorem integrable_mul3 (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable_mul (memLp_snd_jointMeasure x y)

theorem pairing_indicator_iSup_upper (z x : Filtration2 L) {U : Set ℝ} (hU : IsUpperSet U) :
    pairing5 z (indicator2 (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂jointMeasure z x := by
  have h := jointMeasure_comp id (U.indicator 1) admissible_id (frobenius_data_indicator_of_is_upper_set hU) z x
  rw [comp_id2] at h
  rw [bool_indicator_eq_comp_upper x hU, pairing5, h, integral_map]
  · rfl
  · exact (measurable_fst.prodMk
      ((frobenius_data_indicator_of_is_upper_set hU).mono.measurable.comp measurable_snd)).aemeasurable
  · fun_prop

theorem pairing_indicator_step (z x : Filtration2 L) (a : ℝ) :
    pairing5 z (indicator2 (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointMeasure z x := by
  rw [← iSup_step_Ici, pairing_indicator_iSup_upper z x (isUpperSet_Ici a)]
  simp [indicator_apply]

theorem pairing_indicator_top (z x : Filtration2 L) : pairing5 z (indicator2 ⊤) = ∫ p, p.1 ∂jointMeasure z x := by
  simpa [x.top] using pairing_indicator_iSup_upper z x isUpperSet_univ

theorem pairing_eq_integrated_degree (z x : Filtration2 L) : pairing5 z x = integratedDegree (fun S => pairing5 z (indicator2 S)) x := by
  simp only [integratedDegree, pairing_indicator_step]
  rw [pairing_indicator_top z x, integral_split_centered_at_zero (integrable_centered_inner_step measurable_snd measurable_fst
      (integrable_fst z x) (integrable_mul3 z x)),
    integral_centered_inner_step measurable_snd measurable_fst (integrable_fst z x) (integrable_mul3 z x)]
  rfl

theorem pairing_indicator_integral_formula (z : Filtration2 L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      pairing5 z (indicator2 S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have hGMeas : Measurable g := measurable_one.indicator hs
  have gi : Integrable g (jointMeasure z (indicator2 S)) := (integrable_const 1).indicator hs
  have hIntegrable5 : Integrable (fun p => g p * p.1) (jointMeasure z (indicator2 S)) :=
    ((integrable_fst z (indicator2 S)).indicator hs).congr
      (ae_of_all _ fun p => by simp [g, indicator_apply])
  have hS : (indicator2 S).step 1 = S := step_indicator_of_pos_le_one S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂jointMeasure z (indicator2 S)) -
      if a ≤ 0 then ∫ p, g p ∂jointMeasure z (indicator2 S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p => g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, jointMeasure_Ici_prod_Ici, jointMeasure_univ_prod_Ici, hS]
  refine ⟨(integrable_centered_inner_step measurable_fst hGMeas gi hIntegrable5).congr (ae_of_all _ key), ?_⟩
  have h := pairing_indicator_step z (indicator2 S) 1
  rw [hS] at h
  rw [h, ← integral_congr_ae (ae_of_all _ key), integral_centered_inner_step measurable_fst hGMeas gi hIntegrable5]
  simp [g, indicator_apply, mul_comm]

theorem pairing_indicator_bot (z : Filtration2 L) : pairing5 z (indicator2 ⊥) = 0 := by
  simp [(pairing_indicator_integral_formula z ⊥).2, CompleteValuedLattice.val_bot]

theorem pairing_indicator_supermodular (z : Filtration2 L) (S T : L) :
    pairing5 z (indicator2 S) + pairing5 z (indicator2 T) ≤ pairing5 z (indicator2 (S ⊔ T)) + pairing5 z (indicator2 (S ⊓ T)) := by
  obtain ⟨hIntS, h1⟩ := pairing_indicator_integral_formula z S
  obtain ⟨hIntT, h2⟩ := pairing_indicator_integral_formula z T
  obtain ⟨hIntSup, h3⟩ := pairing_indicator_integral_formula z (S ⊔ T)
  obtain ⟨hIntInf, h4⟩ := pairing_indicator_integral_formula z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add hIntS hIntT, ← integral_add hIntSup hIntInf]
  refine integral_mono (hIntS.add hIntT) (hIntSup.add hIntInf) fun a => ?_
  have hStepEq := ValuedLattice.val_inf_add_le_val_inf_sup (z.step a) S T
  have hValSupInf := ValuedLattice.val_sup_add_val_inf2 S T
  dsimp only
  split_ifs <;> linarith

theorem pairing_add_le_pairing_sum (z : Filtration2 L) {x y : Filtration2 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    pairing5 z x + pairing5 z y ≤ pairing5 z (sum2 x y) := by
  rw [pairing_eq_integrated_degree z x, pairing_eq_integrated_degree z y, pairing_eq_integrated_degree z (sum2 x y)]
  exact integratedDegree_add_le_sum _ ⊤ (pairing_indicator_bot z) (fun a _ b _ => pairing_indicator_supermodular z a b) hx hy
    (fun _ => Sublattice.mem_top _) (fun _ => Sublattice.mem_top _)

end AuxiliaryTheory.Filtration2.Pairing2
