/- Reading edition
Shows the infinite and finite place maps of an extension are injective with disjoint
images, establishes the rational scalar tower and algebraicity over the algebraic closure,
and proves plain facts.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4
open scoped Classical

namespace plain_facts_hold

variable {E : Type} [Field E] [NumberField E] [Algebra E Qbar]

theorem inf_injective (T : Ext E) : Function.Injective T.inf := by
  intro v w h
  apply InfinitePlace.ext
  intro a
  rw [← T.inf_eq v a, ← T.inf_eq w a, h]

theorem fin_injective (T : Ext E) : Function.Injective T.fin := by
  intro v w h
  apply Subtype.ext
  apply AbsoluteValue.ext
  intro a
  have h1 := T.finPow v a
  have h2 := T.finPow w a
  rw [h] at h1
  exact h1.symm.trans h2

theorem inf_ne_fin (T : Ext E) (v : InfinitePlace E) (w : FinitePlace E) : T.inf v ≠ T.fin w := by
  intro h
  have h1 := T.inf_eq v ((2 : ℕ) : E)
  have h2 := T.finPow w ((2 : ℕ) : E)
  rw [h, h2, InfinitePlace.map_natCast] at h1
  have hna : IsNonarchimedean (fun x : E => w x) := fun a b => FinitePlace.add_le w a b
  have h3 : w ((2 : ℕ) : E) ≤ 1 :=
    hna.apply_natCast_le_one (n := 2) (by simp) (map_one w)
  rw [h1] at h3
  norm_num at h3

theorem expTower : IsScalarTower ℚ E Qbar :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

theorem is_algebraic_over_number_field : Algebra.IsAlgebraic E Qbar := by
  have := expTower (E := E)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) E

end plain_facts_hold

open plain_facts_hold in
theorem plain_facts_hold : PlainFactsStatement := by
  intro E _ _ _
  have := expTower (E := E)
  have := is_algebraic_over_number_field (E := E)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T φ ψ
    refine ⟨fun u => if h : ∃ v, T.inf v = u then φ h.choose
      else if h' : ∃ v, T.fin v = u then ψ h'.choose else 0, ?_, ?_⟩
    · intro v
      have h : ∃ w, T.inf w = T.inf v := ⟨v, rfl⟩
      simp only [dif_pos h]
      rw [inf_injective T h.choose_spec]
    · intro v
      have hn : ¬ ∃ w, T.inf w = T.fin v := fun ⟨w, hw⟩ => inf_ne_fin T w v hw
      have h : ∃ w, T.fin w = T.fin v := ⟨v, rfl⟩
      simp only [dif_neg hn, dif_pos h]
      rw [fin_injective T h.choose_spec]
  · intro Z
    have : IsAlgClosure E Qbar := ⟨inferInstance, inferInstance⟩
    let L := IntermediateField.adjoin E (Z : Set Qbar)
    have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral)
    have : NumberField L := NumberField.of_module_finite E L
    refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rintro a ⟨c, rfl⟩
      exact ⟨algebraMap E L c, (IsScalarTower.algebraMap_apply E L Qbar c).symm⟩
    · intro a ha
      exact ⟨⟨a, IntermediateField.subset_adjoin E _ ha⟩, rfl⟩
  · intro a ha
    have : IsAlgClosure E Qbar := ⟨inferInstance, inferInstance⟩
    have hfix := InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField E Qbar)
    rw [IntermediateField.fixingSubgroup_bot] at hfix
    have hmem : a ∈ IntermediateField.fixedField (⊤ : Subgroup (Qbar ≃ₐ[E] Qbar)) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun γ _ => ha γ
    rw [hfix, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc⟩
  · unfold logAbsDiscriminant2
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero E
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  · intro n hn
    have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpos : ∀ v : FinitePlace E, 0 < v n := fun v => FinitePlace.pos_iff.mpr hn'
    have hMulSupport := FinitePlace.hasFiniteMulSupport hn'
    constructor
    · apply Set.Finite.subset hMulSupport
      intro v hSupport
      simp only [Function.mem_support, Function.mem_mulSupport] at hSupport ⊢
      intro h1
      apply hSupport
      rw [h1, Real.log_one]
    · rw [← Real.log_finprod hpos, FinitePlace.prod_eq_inv_abs_norm hn']
      have hnorm : Algebra.norm ℚ (n : E) = (n : ℚ) ^ finrank ℚ E := by
        rw [show (n : E) = algebraMap ℚ E n by simp, Algebra.norm_algebraMap]
      rw [hnorm]
      push_cast
      rw [Real.log_inv, abs_of_nonneg (by positivity), Real.log_pow]

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
