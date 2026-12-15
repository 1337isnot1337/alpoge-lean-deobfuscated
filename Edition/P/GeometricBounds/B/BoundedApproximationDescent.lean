/- Reading edition
Proves bounded approximation descent by a recursive argument producing, from a nonzero
element of a rational span satisfying form conditions, a nonzero bounded span element with
the required cofinite reduction property.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace bounded_witness_of_span_reduction

theorem alg_of_size_mono2 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem graded_family_mono16 {d : ℕ} (X : DifferentialFieldPresentation d) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.StructuralData g e) : X.StructuralData g' e :=
  ⟨h.1.trans hg, fun i => alg_of_size_mono2 hg (h.2 i)⟩

theorem exists_ne_zero_of_ne_zero_mem_span2 {K : Type} [Field K] [CharZero K] {N : ℕ} {e : Fin N → K} {f : K}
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

theorem rec {G : ℕ → ℕ} (hG : Good G) (hS : BoundedSpanReduction G) (s d L m j : ℕ) (X : DifferentialFieldPresentation d)
    (hy : X.StructuralData s X.y) (hL : 0 < L) (hs : L + m + j ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → X.K), k + N ≤ s → X.StructuralData (G^[k] s) e →
      ∀ f ∈ rationalSpan e, f ≠ 0 →
      (∀ a, X.IsForm2 m (X.y a ^ j * f)) →
        ∃ b ∈ rationalSpan e, b ≠ 0 ∧ AlgOfSize2 (G^[s] s) X.τ b ∧ X.SatisfiesLogAndRegularBounds L m j b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := exists_ne_zero_of_ne_zero_mem_span2 hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 hEvalEq6
    by_cases hA : ∃ l, ¬ X.SatisfiesLogAndRegularBounds L m j (e l)
    · have hst : s ≤ G^[k] s := hG.le_growth_iterate k s
      obtain ⟨e', heBound2, hsub, hSpan⟩ :=
        hS (G^[k] s) d L m j N X e (graded_family_mono16 X hst hy) he hL (hs.trans hst) hA
      have he'' : X.StructuralData (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, hNonneg6, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (hSpan f hf hEvalEq6) h0 hEvalEq6
      refine ⟨b, ?_, hNonneg6, hbs, hba⟩
      have hle : rationalSpan e' ≤ rationalSpan e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := exists_ne_zero_of_ne_zero_mem_span2 hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        alg_of_size_mono2 (hG.iterate_growth_le_tower (by omega) le_rfl) (he.2 l), hA l⟩

end bounded_witness_of_span_reduction

theorem bounded_witness_of_span_reduction : DeriveBoundedApproxDescent := by
  intro G G' hIndexJ hS s d L m j N X e hy he hL hs f hf h0 hEvalEq6
  obtain ⟨b, hb, hNonneg6, hbs, hba⟩ :=
    bounded_witness_of_span_reduction.rec hIndexJ.1 hS s d L m j X hy hL hs N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 hEvalEq6
  refine ⟨b, hb, hNonneg6, bounded_witness_of_span_reduction.alg_of_size_mono2 ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := hIndexJ.1.le_growth_iterate 99 s
  exact (hIndexJ.1.iterate_growth_le_tower h1 le_rfl).trans (hIndexJ.2 s)

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
