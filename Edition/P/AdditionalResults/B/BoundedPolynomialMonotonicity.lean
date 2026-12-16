/- Reading edition
Proves monotonicity in the complexity bound for bounded polynomial predicates and shows
small integers, constants, variables and monomials are bounded, giving bounded rational
expressions for coordinates.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialAndFieldStatements
import P.AdditionalResults.B.BoundedAlgebraicNumberEstimates
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField BoundContext ArithmeticBackground BoundConditions EffectiveAlgebra.Vojta
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace ImportedFramework

variable {σ κ K K' K'' : Type} [Field K] [Algebra Qbar K] [Field K'] [Algebra Qbar K'] [Field K''] [Algebra Qbar K''] {g g' : ℕ}
theorem productCoeff.mono {P : MvPolynomial σ Qbar} (h : productCoeff g P) (e : g ≤ g') : productCoeff g' P := ⟨h.1.trans e, fun m => (h.2 m).mono e⟩
theorem KernelConsequences.of_dist_le2 {I : Ideal (MvPolynomial σ Qbar)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, productCoeff g P) : KernelConsequences g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem KernelConsequences.mono {I : Ideal (MvPolynomial σ Qbar)} (h : KernelConsequences g I) (e : g ≤ g') : KernelConsequences g' I := .of_dist_le2 h fun _ p => p.2.mono e
theorem KernelConsequences.le {I J : Ideal (MvPolynomial σ Qbar)} (h : KernelConsequences g I) (e : ∀ P ∈ I, productCoeff g P → P ∈ J) : I ≤ J :=
  (le_of_eq h).trans (Ideal.span_le.2 fun P p => e P p.1 p.2)
theorem degreeGenerated.of_dist_le2 {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, totalDegree P ≤ g) : degreeGenerated g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem degreeGenerated.mono {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} (h : degreeGenerated g I) (e : g ≤ g') : degreeGenerated g' I := .of_dist_le2 h fun _ p => p.2.trans e
theorem KernelConsequences.degreeGenerated_of_boundedGenerated {I : Ideal (MvPolynomial σ Qbar)} (h : KernelConsequences g I) : degreeGenerated g I := .of_dist_le2 h fun _ p => p.2.1
theorem BoundedDegreeAlgebraic.mono {y : κ → K} {a : K} (h : BoundedDegreeAlgebraic y g a) (e : g ≤ g') : BoundedDegreeAlgebraic y g' a := h.imp fun _ p => ⟨p.1, p.2.1.trans e, p.2.2⟩
theorem BoundedDefectTuple.mono [Fintype σ] {a : σ → K} (h : BoundedDefectTuple g a) (e : g ≤ g') : BoundedDefectTuple g' a := ⟨h.1.trans e, h.2.mono e⟩
theorem boundedRationalExpr.mono {w : σ → K} {a : K} (h : boundedRationalExpr g w a) (e : g ≤ g') : boundedRationalExpr g' w a := let ⟨p, q, a, b, c⟩ := h; ⟨p, q, a.mono e, b.mono e, c⟩
theorem Condition.lower_left_trace_eq_zero {z : σ → K} {z' : σ → K'} (h : Condition g' z z') (e : g ≤ g') : Condition g z z' := fun P p => h P (p.mono e)
theorem Condition.symm {z : σ → K} {z' : σ → K'} (h : Condition g z z') : Condition g z' z := fun P p => (h P p).symm
theorem Condition.trans {z : σ → K} {z' : σ → K'} {zThird : σ → K''} (h : Condition g z z') (h' : Condition g z' zThird) : Condition g z zThird := fun P p => (h P p).trans (h' P p)
theorem Condition.map (f : K →ₐ[Qbar] K') (z : σ → K) : Condition g z (f ∘ z) := fun P _ => by
  rw [show aeval (f ∘ z) P = f (aeval z P) from (comp_aeval_apply z f P).symm]
  exact (map_eq_zero_iff f f.injective).symm
theorem sectionDefect.mono {S : Set (σ → K)} (h : sectionDefect g S) (e : g ≤ g') : sectionDefect g' S := fun z z' p => h z z' (p.lower_left_trace_eq_zero e)
theorem FrameworkConditions.lower_left_trace_eq_zero {p} {z : σ → K} (h : FrameworkConditions g' p z) (e : g ≤ g') : FrameworkConditions g p z := ⟨h.1, fun P q => h.2 P (q.mono e)⟩
theorem FrameworkConditions.scaleChain {p} {z : σ → K} {z' : σ → K'} (h : FrameworkConditions g p z) (h' : FrameworkConditions g p z') : Condition g z z' :=
  fun P q => ⟨fun e => h'.1 (h.2 P q e), fun e => h.1 (h'.2 P q e)⟩
theorem FrameworkConditions.self (z : σ → K) : FrameworkConditions g (defectIdeal Qbar z) z := ⟨le_rfl, fun _ _ e => e⟩
theorem KernelConsequences.sectionDefect_of_kernelConsequences {I : Ideal (MvPolynomial σ Qbar)} (h : KernelConsequences g I) : sectionDefect g {z : σ → K | I ≤ defectIdeal Qbar z} :=
  fun _ _ s e => h.le fun P p q => (s P q).1 (e p)
theorem ValuationOrderEquivalent.lower_left_trace_eq_zero {O : ValuationSubring K} {O' : ValuationSubring K'} {z : σ → K} {z'} (h : ValuationOrderEquivalent g' O z O' z') (e : g ≤ g') : ValuationOrderEquivalent g O z O' z' :=
  fun P Q p q => h P Q (p.mono e) (q.mono e)
theorem boundedNum_int {q : ℤ} (h : q.natAbs < g) : IsExceptionalNumber g (q : Qbar) := ((BoundConditions.discriminant_estimates_le_bound _).2.2.2.2.1 q le_rfl).mono h
theorem boundedNum_zero (h : 1 ≤ g) : IsExceptionalNumber g (0 : Qbar) := by simpa using boundedNum_int (q := 0) h
theorem boundedNum_one (h : 2 ≤ g) : IsExceptionalNumber g (1 : Qbar) := by simpa using boundedNum_int (q := 1) h
theorem productCoeff_monomial {c : Qbar} {m : σ →₀ ℕ} (h : 1 ≤ g) (a : IsExceptionalNumber g c) (b : m.degree ≤ g) : productCoeff g (monomial m c) :=
  ⟨(totalDegree_monomial_le _ _).trans b, fun n => by rw [coeff_monomial]; split_ifs; exacts [a, boundedNum_zero h]⟩
theorem boundedPoly_C {c : Qbar} (h : 1 ≤ g) (a : IsExceptionalNumber g c) : productCoeff g (C c : MvPolynomial σ Qbar) := productCoeff_monomial h a (by simp)
theorem boundedPoly_zero (h : 1 ≤ g) : productCoeff g (0 : MvPolynomial σ Qbar) := by simpa using boundedPoly_C (σ := σ) h (boundedNum_zero h)
theorem productCoeff_one (h : 2 ≤ g) : productCoeff g (1 : MvPolynomial σ Qbar) := boundedPoly_C (by omega) (boundedNum_one h)
theorem poly_bound_X (h : 2 ≤ g) (i : σ) : productCoeff g (X i : MvPolynomial σ Qbar) := productCoeff_monomial (by omega) (boundedNum_one h) (by simp; omega)
theorem productCoeff.reindex2 {P : MvPolynomial σ Qbar} (h : productCoeff g P) (o : 1 ≤ g) {f : σ → κ} (i : f.Injective) : productCoeff g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases e : ∃ u : σ →₀ ℕ, u.mapDomain f = m
    · obtain ⟨u, rfl⟩ := e; rw [coeff_rename_mapDomain _ i]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u p => (e ⟨u, p⟩).elim]; exact boundedNum_zero o⟩
theorem boundedRational_aeval {w : σ → K} {P} (h : productCoeff g P) (o : 2 ≤ g) : boundedRationalExpr g w (aeval w P) := ⟨P, 1, h, productCoeff_one o, by simp, by simp⟩
theorem boundedRational_coord (w : σ → K) (o : 2 ≤ g) (i) : boundedRationalExpr g w (w i) := by simpa using boundedRational_aeval (w := w) (poly_bound_X o i) o
end ImportedFramework
