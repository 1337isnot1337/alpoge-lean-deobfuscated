/- Reading edition
Shows units have valuation zero and trivial limit families eventually give valuation zero,
then assembles a specialization map of places satisfying all the required compatibility
properties.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.SpecializationConstruction2

open ValuedFunctionFields Filter

theorem valuation_eq_zero_of_unit {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : FunctionFieldInputs)
    (Q : Place5 k F) {a : F} (ha : a ≠ 0) (h1 : a ∈ Q.R) (h2 : a⁻¹ ∈ Q.R) : Q.order3 a = 0 := by
  rw [hC.hMemIff k F, Q.upperTail_iff_of_ne_zero ha] at h1
  rw [hC.hMemIff k F, Q.upperTail_iff_of_ne_zero (inv_ne_zero ha), Q.valuation_order_inv hC.existence3 ha] at h2
  omega

theorem eventually_valuation_zero_of_trivial {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [∀ i, IsCurveFunctionField k (F i)]
    {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hC : FunctionFieldInputs) (hL : EventuallyGeneratingHom U φ Φ) {Q : ∀ i, Place5 k (F i)}
    (hF : IsEventuallyRegular U Φ Q) (f : F₀) : ∀ᶠ i in U, (Q i).order3 (Φ i f) = 0 := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.eventually_map_zero2] with i hi
    rw [hf, hi, Place5.valuation_order_zero]
  · filter_upwards [hF f, hF f⁻¹, hL.hom.inv2 f, hL.hom.eventually_ne_zero2 hf] with i h1 h2 h3 h4
    rw [h3] at h2
    exact valuation_eq_zero_of_unit hC (Q i) h4 h1 h2

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.SpecializationConstruction2

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open ValuedFunctionFields Filter

theorem kernel_local_data_step : PlaceSpecializationReduction := by
  intro hC hExists hUnique I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL
  have hExistsInst := hExists I U k₀ F₀ k F φ Φ hL
  have hUniqueInst := hUnique I U k₀ F₀ k F φ Φ hL
  choose Q hT hP huniq using hUniqueInst
  have hEventualVal : ∀ P f, ∀ᶠ i in U, (Q P i).order3 (Φ i f) = P.order3 f := fun P f => by
    filter_upwards [(hExistsInst (Q P)).2 P (hT P) f, hP P] with i h h'
    rw [h.2.1, h', mul_one]
  have hDichotomy : ∀ Q' : ∀ i, Place5 k (F i), IsEventuallyRegular U Φ Q' ∨ ∃ P, ∀ᶠ i in U, Q' i = Q P i := fun Q' => by
    rcases (hExistsInst Q').1 with hF | ⟨P, hQ⟩
    · exact Or.inl hF
    · exact Or.inr ⟨P, huniq P Q' hQ⟩
  have : ∀ i, Nonempty (Place5 k (F i)) := fun i => by
    have := hC.liftExt k (F i)
    infer_instance
  refine ⟨fun i P => Q P i, ⟨hEventualVal, ?_, ?_, ?_, hDichotomy, ?_⟩⟩
  · intro P n f
    filter_upwards [hEventualVal P f, hL.hom.eventually_eq_zero_iff f] with i ho hz
    simp only [Place5.OrderAtLeast3, ho, hz]
  · intro P f
    filter_upwards [(hExistsInst (Q P)).2 P (hT P) f] with i h
    exact h.2.2
  · intro P P' hPEq
    by_contra hc
    have he : ∀ᶠ i in U, Q P i = Q P' i := by
      filter_upwards [Ultrafilter.eventually_not.mpr hc] with i hi
      exact not_not.mp hi
    apply hPEq
    apply Place5.ext_of_valuation_subring_eq
    ext f
    rw [hT P f, hT P' f]
    constructor
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [← h2]
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [h2]
  · intro f
    refine eventually_forall_of_forall_choice U (fun i (Q' : Place5 k (F i)) => Q'.order3 (Φ i f) ≠ 0 → ∃ P, P.order3 f ≠ 0 ∧ Q' = Q P i) ?_
    intro Q'
    rcases hDichotomy Q' with hF | ⟨P, hQ⟩
    · filter_upwards [SpecializationConstruction2.eventually_valuation_zero_of_trivial hC hL hF f] with i hi h
      exact absurd hi h
    · by_cases hf : P.order3 f = 0
      · filter_upwards [hEventualVal P f, hQ] with i h1 h2 h3
        rw [h2, h1] at h3
        exact absurd hf h3
      · filter_upwards [hQ] with i hi _
        exact ⟨P, hf, hi⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
