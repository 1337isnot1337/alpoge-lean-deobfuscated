/- Reading edition
Shows sup sizes depend only on values at the set, log sizes have finite steps, and
normalizing by an inverse element shifts the log size, combining these into the area mean
value inequalities.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

namespace AreaMeanProof

open Filter ValuedFunctionFields IntermediateField
open scoped NNReal Pointwise Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem val_eq_measure (i : K →+* Ω) (b : NormalizedPlace L t) (a : K) :
    (⟨Ω, i, valuationToAbsoluteValue b.1⟩ : ValuedPoint K).v ((⟨Ω, i, valuationToAbsoluteValue b.1⟩ : ValuedPoint K).φ a) = (b.1 (i a) : ℝ) := rfl

theorem sup_congr_of_agree (i : K →+* Ω) (S : Finset K) (b b' : NormalizedPlace L t)
    (h : ∀ a ∈ S, b.1 (i a) = b'.1 (i a)) :
    ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S = ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b'.1⟩ S := by
  show (⨆ a : S, (⟨Ω, i, valuationToAbsoluteValue b.1⟩ : ValuedPoint K).v ((⟨Ω, i, valuationToAbsoluteValue b.1⟩ : ValuedPoint K).φ a)) =
    ⨆ a : S, (⟨Ω, i, valuationToAbsoluteValue b'.1⟩ : ValuedPoint K).v ((⟨Ω, i, valuationToAbsoluteValue b'.1⟩ : ValuedPoint K).φ a)
  congr 1
  funext a
  rw [val_eq_measure, val_eq_measure, h a a.2]

theorem cofinite_unit_values_of_finset (hM : MeanValueAxioms L t) (i : K →+* Ω) (S : Finset K) :
    AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ a ∈ S, a ≠ 0 → b.1 (i a) = 1 := by
  refine Finset.induction_on S ?_ ?_
  · exact ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩
  · intro c S _ ih
    by_cases hc0 : c = 0
    · obtain ⟨w, hw, hw'⟩ := ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · exact absurd (h.trans hc0) ha0
      · exact hw' b hb a h ha0
    · have hc : AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => b.1 (i c) = 1 :=
        ⟨i c, (map_ne_zero i).mpr hc0, fun b hb => hb⟩
      obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        exact (hw' b hb).1
      · exact (hw' b hb).2 a h ha0

theorem has_finite_degree_steps_log_sup (hM : MeanValueAxioms L t) (hU : supSizeStatement) (i : K →+* Ω) (S : Finset K)
    (hS : ∃ s ∈ S, s ≠ 0) : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) := by
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (S.image i)
  refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
  · show Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) = Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b'.1⟩ S)
    rw [sup_congr_of_agree i S b b' fun a ha => h _ (hN _ (Finset.mem_image_of_mem _ ha))]
  · obtain ⟨w, hw, hw'⟩ := cofinite_unit_values_of_finset hM i S
    refine ⟨w, hw, fun b hb => ?_⟩
    have h1 := hw' b hb
    obtain ⟨s, hs, hs0⟩ := hS
    have hUSpec := (hU K S S).1 ⟨Ω, i, valuationToAbsoluteValue b.1⟩
    obtain ⟨a, ha, he⟩ := hUSpec.2.2.2.2 ⟨s, hs⟩
    have hle := hUSpec.2.2.1 s hs
    rw [val_eq_measure, h1 s hs hs0, he, val_eq_measure] at hle
    have hsup : ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S = 1 := by
      rw [he, val_eq_measure]
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, map_zero] at hle
        norm_num at hle
      · rw [h1 a ha ha0]
        simp
    show Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) = 0
    rw [hsup, Real.log_one]

theorem valuation_map_pos_of_ne_zero (i : K →+* Ω) (b : NormalizedPlace L t) {a : K} (ha : a ≠ 0) : 0 < (b.1 (i a) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero i).mpr ha)))

theorem log_size_inv_mul_eq (hU : supSizeStatement) (i : K →+* Ω) (b : NormalizedPlace L t) (S : Finset K) {s : K} (hs : s ∈ S)
    (hs0 : s ≠ 0) :
    Real.log (CurveModuli.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S)) =
      Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) - size2 (b.1 (i s⁻¹)) := by
  have h1 : (1 : K) ∈ (({s⁻¹} : Finset K) * S) :=
    Finset.mem_mul.mpr ⟨s⁻¹, Finset.mem_singleton_self _, s, hs, inv_mul_cancel₀ hs0⟩
  have hProdNonempty : (({s⁻¹} : Finset K) * S).Nonempty := ⟨1, h1⟩
  have hg1 : (1 : ℝ≥0) ≤ (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    have := Finset.le_sup (f := fun a => b.1 (i a)) h1
    simpa using this
  have hsize : CurveModuli.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S) =
      (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    unfold CurveModuli.size
    exact sup_eq_right.mpr hg1
  have hU' := (hU K (({s⁻¹} : Finset K) * S) (({s⁻¹} : Finset K) * S)).1 ⟨Ω, i, valuationToAbsoluteValue b.1⟩
  have hcoe : ((((({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a)) : ℝ≥0) : ℝ) =
      ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ (({s⁻¹} : Finset K) * S) := by
    apply le_antisymm
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ hProdNonempty fun a => b.1 (i a)
      rw [he]
      exact hU'.2.2.1 a ha
    · obtain ⟨a, ha, he⟩ := hU'.2.2.2.2 hProdNonempty
      rw [he, val_eq_measure]
      exact_mod_cast Finset.le_sup (f := fun a => b.1 (i a)) ha
  have hmul := (of_eventually_gen i (hU K ({s⁻¹} : Finset K) S).2 (valuationToAbsoluteValue b.1)).1
  have hInvSpec := ((hU K ({s⁻¹} : Finset K) S).1 ⟨Ω, i, valuationToAbsoluteValue b.1⟩).2.2.2.1 s⁻¹
  rw [val_eq_measure] at hInvSpec
  have hpos : 0 < ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S := by
    have := ((hU K S S).1 ⟨Ω, i, valuationToAbsoluteValue b.1⟩).2.2.1 s hs
    rw [val_eq_measure] at this
    exact lt_of_lt_of_le (valuation_map_pos_of_ne_zero i b hs0) this
  rw [hsize, hcoe, hmul, hInvSpec, Real.log_mul (valuation_map_pos_of_ne_zero i b (inv_ne_zero hs0)).ne' hpos.ne']
  unfold size2
  ring

theorem area_mean_value_inequalities2 (hA : NormMeanDegreeAxioms) (hU : supSizeStatement) : FiniteStepsAndLogSupMoment := by
  intro K L Ω _ _ _ _ t ht i
  have hM := hA.mean L Ω t ht
  refine ⟨fun A f hf => ?_, fun S s hs hs0 => ⟨has_finite_degree_steps_log_sup hM hU i S ⟨s, hs, hs0⟩, ?_⟩⟩
  · obtain ⟨S, T, -, -, hS, hT, hFEq⟩ := hf
    have he : (fun b : NormalizedPlace L t => f ⟨Ω, i, valuationToAbsoluteValue b.1⟩) = fun b =>
        Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) - Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ T) :=
      funext fun b => of_eventually_gen i hFEq (valuationToAbsoluteValue b.1)
    rw [he]
    exact hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (has_finite_degree_steps_log_sup hM hU i S hS)
      (has_finite_degree_steps_log_sup hM hU i T hT)
  · have hs' : i s⁻¹ ≠ 0 := (map_ne_zero i).mpr (inv_ne_zero hs0)
    obtain ⟨hψ, hProdSpec⟩ := hM.product _ hs'
    have hφ : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t =>
        Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) - size2 (b.1 (i s⁻¹)) :=
      hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (has_finite_degree_steps_log_sup hM hU i S ⟨s, hs, hs0⟩) hψ
    have hsum : (fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S)) =
        (fun b : NormalizedPlace L t => Real.log (ValuedPoint.max3 ⟨Ω, i, valuationToAbsoluteValue b.1⟩ S) - size2 (b.1 (i s⁻¹))) +
          fun b => size2 (b.1 (i s⁻¹)) := by
      funext b
      simp
    rw [hsum, hM.linear2.add _ _ hφ hψ, hProdSpec, add_zero]
    unfold CurveModuli.ht
    congr 1
    funext b
    exact (log_size_inv_mul_eq hU i b S hs hs0).symm

end AreaMeanProof

theorem area_mean_reduction_holds : areaMeanReduction := fun hA hU => AreaMeanProof.area_mean_value_inequalities2 hA hU

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
