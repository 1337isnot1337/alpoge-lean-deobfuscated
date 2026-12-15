/- Reading edition
Finds pairs of constants whose linking elements are Gauss points for unit subobject
valuations, then uses finitely many such pairs to build admissible models capturing
valuations of a finite set.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace admissible_model_for_finset

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem exists_gauss_pair_of_unit_subobject (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (hwExtends : ∀ c, w (algebraMap Ω F c) = b c)
    (hBasis28 : HasOrthogonalBasis b w (Submodule.span Ω ({1, x} : Set F))) :
    ∃ a a' : Ω, a ≠ a' ∧ IsGaussValuation2 b w (normalizedCoordinate2 x a a') := by
  obtain ⟨r, e, hSpanRange, hon⟩ := hBasis28
  have h1 : (1 : F) ∈ Submodule.span Ω (Set.range e) := hSpanRange ▸ Submodule.subset_span (by simp)
  have hx' : x ∈ Submodule.span Ω (Set.range e) := hSpanRange ▸ Submodule.subset_span (by simp)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 h1
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx'
  have hsup : Finset.univ.sup (fun i => b (α i)) = 1 := by
    rw [← hon α, hα, map_one]
  have hUnivNonempty : (Finset.univ : Finset (Fin r)).Nonempty := by
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sup_empty] at hsup
      exact absurd hsup (by simp)
    · exact h
  obtain ⟨i0, -, hSupEq⟩ := Finset.exists_mem_eq_sup _ hUnivNonempty fun i => b (α i)
  have hα0 : b (α i0) = 1 := hSupEq ▸ hsup
  have hAlphaNeZero : α i0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hα0
    exact zero_ne_one hα0
  set a := γ i0 / α i0 with ha
  have hsub : ∀ e' : Ω, x - algebraMap Ω F e' = ∑ i, (γ i - e' * α i) • e i := by
    intro e'
    have : ∑ i, (γ i - e' * α i) • e i = ∑ i, γ i • e i - e' • ∑ i, α i • e i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, mul_smul]
    rw [this, hα, hγ, Algebra.smul_def, mul_one]
  have hValBound : ∀ e' : Ω, b (a - e') ≤ w (x - algebraMap Ω F e') := by
    intro e'
    rw [hsub, hon]
    have : γ i0 - e' * α i0 = α i0 * (a - e') := by
      rw [ha]
      field_simp
    calc b (a - e') = b (γ i0 - e' * α i0) := by rw [this, map_mul, hα0, one_mul]
      _ ≤ _ := Finset.le_sup (f := fun i => b (γ i - e' * α i)) (Finset.mem_univ i0)
  have hmax : ∀ e' : Ω,
      w (x - algebraMap Ω F e') = max (b (a - e')) (w (x - algebraMap Ω F a)) := by
    intro e'
    apply le_antisymm
    · have : x - algebraMap Ω F e' = (x - algebraMap Ω F a) + algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_add w _ _).trans ?_
      rw [hwExtends, max_comm]
    · refine max_le (hValBound e') ?_
      have : x - algebraMap Ω F a = (x - algebraMap Ω F e') - algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_sub w _ _).trans (max_le le_rfl ?_)
      rw [hwExtends]
      exact hValBound e'
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hUnivNonempty fun i => b (γ i - a * α i)
  set d := γ j - a * α j with hDegreeLe
  have hd : w (x - algebraMap Ω F a) = b d := by
    rw [hsub, hon, hj]
  have hDNeZero : d ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff, sub_eq_zero] at hd
    exact hx a hd
  have hbdNeZero : b d ≠ 0 := (Valuation.ne_zero_iff b).2 hDNeZero
  refine ⟨a, a + d, ?_, fun c => ⟨hwExtends c, ?_⟩⟩
  · intro h
    apply hDNeZero
    linear_combination -h
  · have hF : algebraMap Ω F d ≠ 0 := (map_ne_zero _).2 hDNeZero
    have : normalizedCoordinate2 x a (a + d) - algebraMap Ω F c =
        (x - algebraMap Ω F (a + d * c)) / algebraMap Ω F d := by
      simp only [normalizedCoordinate2, add_sub_cancel_left, map_add, map_mul]
      field_simp
      ring
    rw [this, map_div₀, hmax, hd, hwExtends]
    rw [show a - (a + d * c) = -(d * c) by ring, Valuation.map_neg, map_mul]
    rw [show max (b d * b c) (b d) = b d * max (b c) 1 by
      rw [mul_max_of_nonneg _ _ zero_le, mul_one]]
    rw [mul_div_cancel_left₀ _ hbdNeZero, max_comm]

variable {b : Valuation Ω ℝ≥0}

theorem exists_finite_pair_witnesses (k : GaloisBasis) [IsCurveFunctionField Ω F] (hWitness : IsResidueSetting L b) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (u : F) :
    ∃ B : Finset Ω, ∀ w, IsGaussValuation2 b w u → ∃ π ∈ B.offDiag, IsGaussValuation2 b w (normalizedCoordinate2 x π.1 π.2) := by
  by_cases hu : ∀ c : Ω, u ≠ algebraMap Ω F c
  · have hT := GluingAndGenusBound.transcendental_of_ne_const2 hu
    have hfd := (k.saturated_of_lift_base.poleDegree Ω F u hu).1
    obtain ⟨n, v, -, hl⟩ := k.gaussPointsFinite L Ω F b hWitness u hT hfd
    have hdisc : ∀ i, ∃ a a' : Ω, a ≠ a' ∧ IsGaussValuation2 b (v i) (normalizedCoordinate2 x a a') := fun i => by
      have hg : IsGaussValuation2 b (v i) u := (hl (v i)).2 ⟨i, rfl⟩
      exact exists_gauss_pair_of_unit_subobject b (v i) x hx (fun c => (hg c).1)
        (k.reduction15 L Ω F b hWitness (v i) u hg _ (Module.Finite.span_of_finite Ω (Set.toFinite _)))
    choose a a' haLe hg using hdisc
    refine ⟨Finset.univ.biUnion fun i => {a i, a' i}, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ := (hl w).1 hw
    exact ⟨(a i, a' i), Finset.mem_offDiag.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩, haLe i⟩, hg i⟩
  · push Not at hu
    obtain ⟨c, rfl⟩ := hu
    exact ⟨∅, fun w hw => (((k.baseCase2 L Ω F b hWitness w _).2 hw).2.2.1 c rfl).elim⟩

end admissible_model_for_finset

theorem admissible_model_for_finset : AdmissibleModelReduction := by
  intro k hLift L Ω F _ _ _ _ _ _ t ht X b Φ
  have hWitness : IsResidueSetting L b.1 := k.valuation_property_of_scaled_point ht b
  have hx : ∀ c : Ω, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  choose badSet4 hBf using fun u => admissible_model_for_finset.exists_finite_pair_witnesses k hWitness X.x hx u
  set B : Finset Ω := Φ.biUnion badSet4 ∪ X.K.support.image (fun y => y.val X.x) ∪ {0, 1} with hBDef
  have hB : B.offDiag.Nonempty :=
    ⟨(0, 1), Finset.mem_offDiag.2 ⟨by simp [B], by simp [B], zero_ne_one⟩⟩
  have hValMemB : ∀ y : Place5 Ω F, y.OrderAtLeast3 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 hy, rfl⟩))
  obtain ⟨S, M, hM, hTree, -⟩ := k.tree L Ω F b.1 hWitness X B hB hValMemB
  have hg : ∀ u ∈ Φ, ∀ w, IsGaussValuation2 b.1 w u → ∃ i, M.v i = w := fun u hu w hw => by
    obtain ⟨π, hπ, hPiSpec⟩ := hBf u w hw
    refine (hTree w).2 ⟨π, ?_, hPiSpec⟩
    have hsub : badSet4 u ⊆ B := fun a ha => by
      simp only [B, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨u, hu, ha⟩))
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hπ
    exact Finset.mem_offDiag.2 ⟨hsub h1, hsub h2, h3⟩
  exact ⟨S, M, hM, fun u hu β => hLift L Ω F t ht X b S M hM.pre u (hg u hu) β, hg⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
