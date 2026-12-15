/- Reading edition
Localizes the ring of integers at a finite place, shows its elements have absolute value
at most one and that it is a discrete valuation ring, then proves a flatness fact.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4
open scoped Classical

namespace localized_flat_fact

variable {F : Type} [Field F] [NumberField F]

abbrev CoordPolynomial (l : FinitePlace F) : Subalgebra (𝓞 F) F :=
  Localization.subalgebra.ofField F l.maximalIdeal.asIdeal.primeCompl
    l.maximalIdeal.asIdeal.primeCompl_le_nonZeroDivisors

theorem finite_place_localization_le_one (l : FinitePlace F) (a : CoordPolynomial l) : l (a : F) ≤ 1 := by
  obtain ⟨b, s, hs, h⟩ := a.2
  rw [h, map_mul, map_inv₀, ← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    (FinitePlace.norm_eq_one_iff_notMem F _ s).2 hs, inv_one, mul_one]
  exact FinitePlace.norm_le_one F _ b

instance instIsDiscreteValuationRing2 (l : FinitePlace F) : IsDiscreteValuationRing (CoordPolynomial l) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F)
    l.maximalIdeal.ne_bot (CoordPolynomial l)

end localized_flat_fact

theorem localized_flat_fact : FlatFact := by
  intro F _ _ _ v l hA ι _ x hx
  obtain ⟨hna, t, ht, hTSpec⟩ := hA
  have hO : ∀ a : localized_flat_fact.CoordPolynomial l, v (up (a : F)) ≤ 1 := fun a => by
    rw [hTSpec]; exact Real.rpow_le_one (by positivity) (localized_flat_fact.finite_place_localization_le_one l a) ht.le
  have : Module.IsTorsionFree (localized_flat_fact.CoordPolynomial l) Qbar := .trans_faithfulSMul (localized_flat_fact.CoordPolynomial l) F Qbar
  let M : Submodule (localized_flat_fact.CoordPolynomial l) Qbar := Submodule.span (localized_flat_fact.CoordPolynomial l) (Set.range x)
  have : Module.Finite (localized_flat_fact.CoordPolynomial l) M := Module.Finite.span_of_finite _ (Set.finite_range x)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := localized_flat_fact.CoordPolynomial l) (M := M)
  have hSmulEq : ∀ (a : localized_flat_fact.CoordPolynomial l) (y : Qbar), a • y = up (a : F) * y := fun a y => by
    rw [Algebra.smul_def]; rfl
  have hM : ∀ y ∈ M, v y ≤ 1 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => simp
    | add a b _ _ ha hb => exact (hna a b).trans (max_le ha hb)
    | smul a y _ hy =>
      rw [hSmulEq, map_mul]
      exact (mul_le_mul (hO a) hy (by positivity) zero_le_one).trans_eq (one_mul 1)
  refine ⟨n, fun j => (b j : Qbar),
    fun j i => (b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ j : F), ?_, ?_, ?_⟩
  · have h1 : LinearIndependent (localized_flat_fact.CoordPolynomial l) (fun j => (b j : Qbar)) :=
      b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact (LinearIndependent.iff_fractionRing (localized_flat_fact.CoordPolynomial l) F).1 h1
  · exact fun j => ⟨hM _ (b j).2, fun i => localized_flat_fact.finite_place_localization_le_one l _⟩
  · intro i
    have h := congrArg (fun y : M => (y : Qbar))
      (b.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hSmulEq, mul_comm]

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
