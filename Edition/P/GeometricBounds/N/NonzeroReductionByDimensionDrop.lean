/- Reading edition
Uses a recursion lowering the number of spanning elements to find a nonzero bounded
element of the span with a cofinite reduction property, yielding a nonzero reduction from
dimension drop.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace nonzero_reduction_from_dimension_drop

theorem alg_of_size_mono2 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem graded_family_mono14 {n : ℕ} (X : DifferentialField n) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.StructuralData g e) : X.StructuralData g' e :=
  ⟨h.1.trans hg, fun i => alg_of_size_mono2 hg (h.2 i)⟩

theorem has_point_expansion_mono7 {n : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} {g g' : ℕ}
    (hg : g ≤ g') (h : HasBoundedFieldGenerators g z) : HasBoundedFieldGenerators g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => alg_of_size_mono2 hg (hw l), hgen⟩

theorem size_mono35 {n : ℕ} (P : SectionProblem n) {g g' : ℕ} (hg : g ≤ g') (h : P.Size2 g) :
    P.Size2 g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨has_point_expansion_mono7 hg h1, graded_family_mono14 P.B hg h2, h3.trans hg, fun C hC => ?_⟩
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results⟩ := h4 C hC
  exact ⟨has_point_expansion_mono7 hg c1, graded_family_mono14 C.Y hg c2, alg_of_size_mono2 hg finiteness_branch_of_auxiliary_results⟩

theorem exists_ne_zero_of_ne_zero_mem_span {K : Type} [Field K] [CharZero K] {N : ℕ} {e : Fin N → K} {f : K}
    (hf : f ∈ rationalSpan e) (h0 : f ≠ 0) : ∃ l, e l ≠ 0 := by
  by_contra hNonzero
  push Not at hNonzero
  apply h0
  have : rationalSpan e = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨l, rfl⟩
    exact hNonzero l
  rw [this] at hf
  exact (Submodule.mem_bot ℚ).mp hf

theorem rec {G : ℕ → ℕ} (hG : Good G) (hS : BasisShrinking G) (s n L : ℕ) (P : SectionProblem n)
    (hP : P.Size2 s) (hs : L ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → P.B.K), k + N ≤ s → P.B.StructuralData (G^[k] s) e →
      ∀ f ∈ rationalSpan e, f ≠ 0 → (∀ i, P.IsGlobalSection 1 (P.y i * f)) →
        ∃ b ∈ rationalSpan e, b ≠ 0 ∧ AlgOfSize2 (G^[s] s) P.B.τ b ∧ P.SatisfiesLogAndRegularBounds L b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := exists_ne_zero_of_ne_zero_mem_span hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 hSolution
    by_cases hA : ∃ l, ¬ P.SatisfiesLogAndRegularBounds L (e l)
    · have hst : s ≤ G^[k] s := hG.le_growth_iterate k s
      obtain ⟨e', heBound2, hsub, hSpan⟩ :=
        hS (G^[k] s) n L N P e (size_mono35 P hst hP) he (hs.trans hst) hA
      have he'' : P.B.StructuralData (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, hNonneg6, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (hSpan f hf hSolution) h0 hSolution
      refine ⟨b, ?_, hNonneg6, hbs, hba⟩
      have hle : rationalSpan e' ≤ rationalSpan e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := exists_ne_zero_of_ne_zero_mem_span hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        alg_of_size_mono2 (hG.iterate_growth_le_tower (by omega) le_rfl) (he.2 l), hA l⟩

end nonzero_reduction_from_dimension_drop

theorem nonzero_reduction_from_dimension_drop : NonzeroReductionFromDimensionDrop := by
  intro G G' hIndexJ hS s n L N P e hP he hL f hf h0 hSolution
  obtain ⟨b, hb, hNonneg6, hbs, hba⟩ :=
    nonzero_reduction_from_dimension_drop.rec hIndexJ.1 hS s n L P hP hL N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 hSolution
  refine ⟨b, hb, hNonneg6, nonzero_reduction_from_dimension_drop.alg_of_size_mono2 ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := hIndexJ.1.le_growth_iterate 99 s
  exact (hIndexJ.1.iterate_growth_le_tower h1 le_rfl).trans (hIndexJ.2 s)

end ArithmeticCore.MilnorWood2.Cone
