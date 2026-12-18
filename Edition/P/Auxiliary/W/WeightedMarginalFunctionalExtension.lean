/- Reading edition
Defines lift via normalized contractRight suprema to extend a NormMultFunctional
under AdmissibleBounds with bounds 𝒲, and proves ignoreExtra_marginal_restricts.
-/

module

public import Q.AdditionalResults.M.MarginalSumsAndGeodesicInequalities

@[expose] public section

open Finset TensorRestrictions Place2

namespace AuxiliaryTheory.TensorValuationExtension

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]

structure AdmissibleBounds (φ : FiniteTensor K V → ℝ) (𝒲 : Set (FiniteTensor K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (ofFunction (contractRight f w.1.f)) ≤ w.2

noncomputable def lift (φ : FiniteTensor K V → ℝ) (𝒲 : Set (FiniteTensor K (V ⊕ J) × ℝ)) (U : FiniteTensor K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (ofFunction (contractRight f (tensor2 U.f w.1.f))) / w.2}

variable {φ : FiniteTensor K V → ℝ} {𝒲 : Set (FiniteTensor K (V ⊕ J) × ℝ)}

theorem AdmissibleBounds.small (hw : AdmissibleBounds φ 𝒲) (h : NormMultFunctional φ) (U : FiniteTensor K (V ⊕ J)) (hU : U ≼ 1) {w} (hm : w ∈ 𝒲) (f) :
    φ (ofFunction (contractRight f (tensor2 U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := exists_related_marginal ((hU.mul (TensorRestricts.refl2 w.1.f)).trans (TensorRestricts.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.mono_ofFunction hf).trans (hw.le w hm f')

theorem AdmissibleBounds.marginal_le_lift_mul (hw : AdmissibleBounds φ 𝒲) (h : NormMultFunctional φ) (U : FiniteTensor K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (ofFunction (contractRight f (tensor2 U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.sum_le_card_mul (fun y => contractRight f (tensor2 (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (ofFunction fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [contractRight, tensor2]
    rw [sum_comm]
    simp
  · convert point_mass_restricts_of_ne_zero U.f y (1 : FiniteTensor K (V ⊕ J)).f (fun _ => ()) one_ne_zero

theorem AdmissibleBounds.lift_le_of_contraction_bound (hw : AdmissibleBounds φ 𝒲) (U : FiniteTensor K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (ofFunction (contractRight f (tensor2 U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f

theorem AdmissibleBounds.lift_subaddFunctional (hw : AdmissibleBounds φ 𝒲) (h : NormMultFunctional φ) : SubaddFunctional (lift φ 𝒲) where
  mono S T H := hw.lift_le_of_contraction_bound _ fun w hm f => by
    obtain ⟨f', hf⟩ := exists_related_marginal (H.mul (TensorRestricts.refl2 w.1.f)) f
    exact (h.mono_ofFunction hf).trans (hw.marginal_le_lift_mul h T hm f')
  add X _ F G := hw.lift_le_of_contraction_bound _ fun w hm f => by
    have : contractRight f (tensor2 (F + G) w.1.f) = contractRight f (tensor2 F w.1.f) + contractRight f (tensor2 G w.1.f) :=
      funext fun x => by simp [contractRight, tensor2, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (ofFunction t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.marginal_le_lift_mul h (ofFunction F) hm f, hw.marginal_le_lift_mul h (ofFunction G) hm f]
  zero X _ := by
    refine le_antisymm (hw.lift_le_of_contraction_bound _ fun w hm f => ?_) ?_
    · have : contractRight f (tensor2 (0 : (V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [contractRight, tensor2]
      exact le_trans (le_of_eq (congrArg (fun t => φ (ofFunction t)) this)) (by simp [h.zero])
    · simpa using (h.nonneg2 _).trans (hw.marginal_le_lift_mul h _ hw.one 0)

theorem AdmissibleBounds.lift_one (hw : AdmissibleBounds φ 𝒲) (h : NormMultFunctional φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.lift_le_of_contraction_bound _ fun w hm f => by simpa using hw.small h 1 (TensorRestricts.refl2 _) hm f) ?_
  have := hw.marginal_le_lift_mul h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.one_le_of_ne_zero _ (fun _ => ((), ())) ?_).trans this
  show (∑ t : J → Unit × Unit, (∏ j, 1 : K) * (1 * 1)) ≠ 0
  simp

theorem AdmissibleBounds.lift_weighted_mul_le (hw : AdmissibleBounds φ 𝒲) (h : NormMultFunctional φ) {w} (hm : w ∈ 𝒲) (U : FiniteTensor K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) := by
  refine hw.lift_le_of_contraction_bound _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := exists_related_marginal (S := tensor2 (tensor2 w.1.f U.f) w'.1.f)
    (T := tensor2 (tensor2 (1 : FiniteTensor K (V ⊕ J)).f U.f) (tensor2 w.1.f w'.1.f))
    (TensorRestricts.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _ * _ * _ = 1 * _ * (_ * _)
      ring) f
  refine (h.mono_ofFunction hf).trans ((hw.marginal_le_lift_mul h (1 * U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring

theorem AdmissibleBounds.lift_ignoreExtra_mul_le (hw : AdmissibleBounds φ 𝒲) (h : NormMultFunctional φ) (T : FiniteTensor K V) (U : FiniteTensor K (V ⊕ J)) :
    lift φ 𝒲 (ofFunction (ignoreExtra J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) := by
  refine hw.lift_le_of_contraction_bound _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exists_related_marginal (T := tensor2 (ignoreExtra J T.f) (tensor2 (1 * U).f w.1.f)) (S := tensor2 (tensor2 (ignoreExtra J T.f) U.f) w.1.f)
    (TensorRestricts.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _ * _ * _ = _ * (1 * _ * _)
      rw [one_mul, mul_assoc]) f
  refine (h.mono_ofFunction hf).trans ?_
  rw [marginal_prod_ignoreExtra, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.marginal_le_lift_mul h _ hm _) (h.nonneg2 _)

theorem AdmissibleBounds.le_lift_ignoreExtra_mul (hw : AdmissibleBounds φ 𝒲) (h : NormMultFunctional φ) (T : FiniteTensor K V) (U : FiniteTensor K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (ofFunction (ignoreExtra J T.f) * U) := by
  classical
  rcases (h.nonneg2 T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.lift_subaddFunctional h).nonneg2 _
  have hT : T.f ≠ 0 := fun e => by
    have : φ T = 0 := (congrArg (fun t => φ (ofFunction t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.lift_le_of_contraction_bound _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exists_related_marginal (S := tensor2 (ignoreExtra J T.f) (tensor2 (1 * U).f w.1.f)) (T := tensor2 (tensor2 (ignoreExtra J T.f) U.f) w.1.f)
    (TensorRestricts.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _ * (1 * _ * _) = _ * _ * _
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.mono_ofFunction hf).trans (hw.marginal_le_lift_mul h (ofFunction (ignoreExtra J T.f) * U) hm f')
  rw [marginal_prod_ignoreExtra, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simpa using this

theorem AdmissibleBounds.exists_extension (hw : AdmissibleBounds φ 𝒲) (h : NormMultFunctional φ) : ∃ φ' : FiniteTensor K (V ⊕ J) → ℝ, NormMultFunctional φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : FiniteTensor K V, φ' (ofFunction (ignoreExtra J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.lift_subaddFunctional h).exists_normMultFunctional (hw.lift_one h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T : FiniteTensor K V, r = (φ T, 1, 1, ofFunction (ignoreExtra J T.f)) ∨
      r = (1, ofFunction (ignoreExtra J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.lift_weighted_mul_le h hm U, hw.le_lift_ignoreExtra_mul h T U, hw.lift_ignoreExtra_mul_le h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)

theorem ignoreExtra_marginal_restricts {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) : TensorRestricts (ignoreExtra J (contractRight f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0) * (∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, hValuesNe⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right hValuesNe), zero_mul]

end AuxiliaryTheory.TensorValuationExtension
