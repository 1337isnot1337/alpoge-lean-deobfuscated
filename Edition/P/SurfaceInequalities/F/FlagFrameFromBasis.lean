/- Reading edition
Relates coordinates of vectors in initial basis spans to lower-triangular conditions and
uses this to construct ordered frames for finite-dimensional spaces with flag data.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.F.FlagFiltrationReductionChain

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace flag_frame_existence

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {ρ : ℕ}

theorem repr_span_lower_eq_zero (e : Basis (Fin ρ) K W) {i j : Fin ρ} {z : W}
    (hz : z ∈ Submodule.span K (e '' {k | k < i})) (hj : i ≤ j) : e.repr z j = 0 := by
  rw [e.mem_span_image] at hz
  by_contra h
  exact absurd (hz (Finsupp.mem_support_iff.mpr h)) (not_lt.mpr hj)

theorem exists_span_add_mem_iff (e : Basis (Fin ρ) K W) (S : Set W) (i : Fin ρ) (a : K) :
    (∃ z ∈ Submodule.span K (e '' {k | k < i}), a • e i + z ∈ S) ↔
      ∃ w ∈ S, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = a := by
  constructor
  · rintro ⟨z, hz, hw⟩
    refine ⟨_, hw, fun j hj => ?_, ?_⟩
    · simp [repr_span_lower_eq_zero e hz hj.le, hj.ne]
    · simp [repr_span_lower_eq_zero e hz le_rfl]
  · rintro ⟨w, hw, hwProp2, hi⟩
    refine ⟨w - a • e i, ?_, by simpa using hw⟩
    rw [e.mem_span_image]
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
    simp only [Set.mem_ofPred_eq]
    by_contra hji
    rcases (not_lt.mp hji).lt_or_eq with h | h
    · exact hj (by simp [hwProp2 j h, h.ne])
    · subst h
      exact hj (by simp [hi])

end flag_frame_existence

theorem flag_frame_existence : FlagCharacterizationStatement := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ ρ G e o M hOrderIffLt
  have := hx.closed
  have hA : ∀ i : Fin ρ, {j | varPrecedes o j i} = {j | j < i} := fun i => Set.ext fun j => hOrderIffLt j i
  have key : ∀ (V : ValuationSubring K) i a,
      (∃ z ∈ Submodule.span K (e '' {j | varPrecedes o j i}), a • e i + z ∈ boundedSpan V 1 (G : Set W)) ↔
        IsLeadingCoordinate G e V i a := by
    intro V i a
    rw [hA i]
    refine (flag_frame_existence.exists_span_add_mem_iff e (boundedSpan V 1 (G : Set W)) i a).trans ?_
    simp only [IsLeadingCoordinate, mem_localLattice_iff_closure_one, SetLike.mem_coe]
  have hNotMemEarlierSpan : ∀ i, e i ∉ Submodule.span K (e '' {j | varPrecedes o j i}) := by
    intro i h
    rw [hA i, e.mem_span_image, e.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero] at h
    exact lt_irrefl i (h (Finset.mem_singleton_self i))
  have hChainIff : IsLeadingDivisorBasis L Ω o G e M ↔
      ∀ V, Over L Ω V → ∀ i a, IsLeadingCoordinate G e V i a ↔ V.valuation a ≤ divisorValue (M i) V := by
    constructor
    · intro h V hV i a
      rw [← key]
      exact (h i).2 V hV a
    · intro h i
      exact ⟨hNotMemEarlierSpan i, fun V hV a => (key V i a).trans (h V hV i a)⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [hChainIff]
    constructor
    · rintro ⟨hab, hle⟩ V hV i a
      obtain ⟨u, hu⟩ := exists_generalPosition (M i) V
      have hu0 := ne_zero_of_realizes hu
      have hUSpec := generalPosition_iff_valuation_eq.mp hu
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr hu0
      constructor
      · intro ha
        have h1 := (V.valuation_le_one_iff _).mpr (hle V hV i u a hu ha)
        calc V.valuation a = V.valuation (a / u) * V.valuation u := by
              rw [← map_mul, div_mul_cancel₀ a hu0]
          _ ≤ 1 * V.valuation u := mul_le_mul_left h1 _
          _ = divisorValue (M i) V := by rw [one_mul, hUSpec]
      · intro ha
        rw [← hUSpec] at ha
        have h1 : V.valuation (a / u) ≤ 1 := by
          rw [map_div₀, div_eq_mul_inv]
          calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left ha _
            _ = 1 := mul_inv_cancel₀ hvu
        obtain ⟨w, hw, hwProp2, hi⟩ := hab V hV i u hu
        refine ⟨(a / u) • w, mem_localLattice_iff_closure_one.mpr (smul_mem_boundedSpan _ (by simpa using h1) (mem_localLattice_iff_closure_one.mp hw)),
          fun j hj => by simp [hwProp2 j hj], ?_⟩
        simp [hi, div_mul_cancel₀ a hu0]
    · intro h
      refine ⟨fun V hV i u hu => (h V hV i u).mpr (generalPosition_iff_valuation_eq.mp hu).le,
        fun V hV i u u' hu hu' => ?_⟩
      have h1 := (h V hV i u').mp hu'
      rw [← generalPosition_iff_valuation_eq.mp hu] at h1
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr (ne_zero_of_realizes hu)
      rw [← V.valuation_le_one_iff, map_div₀, div_eq_mul_inv]
      calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left h1 _
        _ = 1 := mul_inv_cancel₀ hvu
  · have hBasisMemSpan : ∀ i, e i ∈ Submodule.span K (G : Set W) := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        obtain ⟨u, hu0, hu⟩ := exists_ne_zero_valuation_eq_budget (M i) (⊤ : ValuationSubring K)
        obtain ⟨z, hz, hw⟩ := ((h i).2 ⊤ over_top u).mpr hu.le
        have hZMemSpan : z ∈ Submodule.span K (G : Set W) := by
          refine Submodule.span_le.mpr ?_ hz
          rintro _ ⟨j, hj, rfl⟩
          exact ih j ((hOrderIffLt j i).mp hj)
        have h2 : u • e i ∈ Submodule.span K (G : Set W) := by
          simpa using Submodule.sub_mem _ (mem_span_of hw) hZMemSpan
        exact (Submodule.smul_mem_iff _ hu0).mp h2
    rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hBasisMemSpan i

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
