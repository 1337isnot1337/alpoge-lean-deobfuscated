/- Reading edition
Proves pushforward of divisors to nodal curve components is additive, sends singletons to
singletons, preserves total degree, vanishes on nodes, and computes reduced Riemann–Roch
dimensions with integral lifts.
-/

import P.Arithmetic.V.VectorFieldLiftArithmetic

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)

theorem push_apply (E : Divisor2 Ω F) (β : S.ComponentPlace) :
    M.push E β.1 β.2 = E.sum fun x k => if M.sp x = β then k else 0 := by
  refine Divisor2.assemble_apply _ (((E.support.image M.sp).finite_toSet.preimage
    (sigma_mk_injective (β := fun i => Place5 L (S.K i)) (i := β.1)).injOn).subset fun P hP => ?_) _
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by by_contra h'; exact h (if_neg h')⟩)

theorem push_add (E E' : Divisor2 Ω F) : M.push (E + E') = M.push E + M.push E' := by
  funext i
  ext P
  rw [Pi.add_apply, Finsupp.add_apply, push_apply M _ ⟨i, P⟩, push_apply M _ ⟨i, P⟩, push_apply M _ ⟨i, P⟩]
  exact Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp

theorem push_zero : M.push 0 = 0 := by simpa using push_add M 0 0

theorem component_single_apply (γ β : S.ComponentPlace) (j : ℤ) :
    (Pi.single γ.1 (Finsupp.single γ.2 j) : ∀ i, Divisor2 L (S.K i)) β.1 β.2 = if γ = β then j else 0 := by
  obtain ⟨i, P⟩ := γ
  obtain ⟨i', P'⟩ := β
  by_cases h : i = i'
  · subst h
    simp [Finsupp.single_apply]
  · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg fun e => h (congrArg Sigma.fst e)]
    rfl

theorem push_single (x : Place5 Ω F) (j : ℤ) :
    M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j) := by
  funext i
  ext P
  rw [push_apply M _ ⟨i, P⟩, component_single_apply _ ⟨i, P⟩, Finsupp.sum_single_index (by simp)]

theorem push_degree_eq (E : Divisor2 Ω F) (i : S.ι) :
    (M.push E i).indexWeight = E.sum fun x k => if (M.sp x).1 = i then k else 0 := by
  induction E using Finsupp.induction_linear with
  | zero => simp [push_zero, Divisor2.indexWeight]
  | add E E' h h' =>
    rw [push_add, Pi.add_apply, Divisor2.degree_add3, h, h']
    exact (Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp).symm
  | single x j =>
    rw [push_single, Finsupp.sum_single_index (by simp)]
    split_ifs with h
    · subst h
      simp [Divisor2.indexWeight]
    · simp [Pi.single_eq_of_ne (Ne.symm h), Divisor2.indexWeight]

theorem sum_push_degree (E : Divisor2 Ω F) : ∑ i, (M.push E i).indexWeight = E.indexWeight := by
  simp only [push_degree_eq, Finsupp.sum]
  rw [Finset.sum_comm]
  simp [Divisor2.indexWeight, Finsupp.sum]

theorem push_eq_zero_on_nodes {E : Divisor2 Ω F} (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.nodeSupport2) {β : S.ComponentPlace} (hβ : β ∈ S.nodeSupport2) :
    M.push E β.1 β.2 = 0 := by
  rw [push_apply]
  exact Finset.sum_eq_zero fun x hx => if_neg fun h : M.sp x = β => hE x (Finsupp.mem_support_iff.1 hx) (h ▸ hβ)

theorem sum_single_sum_ite {α : Type} (D : Finset α) (m : ℤ) (p : α → Prop) [DecidablePred p] :
    ((∑ x ∈ D, Finsupp.single x m).sum fun x k => if p x then k else 0) = ∑ x ∈ D, if p x then m else 0 := by
  rw [Finsupp.sum_of_support_subset _ (s := D) _ _ (by simp)]
  · exact Finset.sum_congr rfl fun x hx => by rw [sum_single_apply2, if_pos hx]
  · intro x hx
    by_contra h
    exact Finsupp.mem_support_iff.1 hx (by rw [sum_single_apply2, if_neg h])

theorem push_sum_single_injOn {D : Finset (Place5 Ω F)} (hD : Set.InjOn M.sp D) (m : ℤ) (β : S.ComponentPlace) :
    M.push (∑ x ∈ D, Finsupp.single x m) β.1 β.2 = if β ∈ D.image M.sp then m else 0 := by
  rw [push_apply, sum_single_sum_ite D m fun x => M.sp x = β, ← Finset.sum_image (f := fun γ => if γ = β then m else 0) hD]
  simp

variable [Algebra L Ω] [IsCurveFunctionField Ω F] {t : Ω} {X : Frame Ω F} {b : NormalizedPlace L t} {M}

theorem finrank_formula_and_bounded_lifts (cl : FunctionFieldInputs) (transportEntropy2 : ModelProperties) (main_statement : Approximation3) (rr : SplitSectionDimension) (ht : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F)
    (hM : IsAdaptedModel X b.1 M) (n : ℤ) (E : Divisor2 Ω F) (T : Set S.ι) (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.nodeSupport2)
    (h1 : ∀ i ∈ T, S.d i = 0 ∧ genus2 L (S.K i) = 0 ∧ 0 ≤ (M.push E i).indexWeight)
    (h2 : ∀ β ∈ S.nodeSupport2, β.1 ∈ T → (S.other4 β).1 ∉ T) (h3 : ∀ i ∉ T, 0 < (n - 1) * S.d i + (M.push E i).indexWeight)
    (h4 : 0 < (n - 1) * (2 * genus2 Ω F - 2) + E.indexWeight) :
    (finrank L (S.gluedDifferentials n (M.push E)) : ℤ) = (2 * n - 1) * (genus2 Ω F - 1) + E.indexWeight ∧
      ∀ y ∈ S.gluedDifferentials n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.differentialNorm X n i q ≤ 1) ∧ M.reduceQuotientByDerivPow X n q = y := by
  have e1 := (rr L S n _ T (fun β hβ => push_eq_zero_on_nodes M hE hβ) h1 h2 h3).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_push_degree,
    transportEntropy2.degree L Ω F t ht X b S M hM.pre] at e1
  have e2 : (n • X.K + E).indexWeight = n * (2 * genus2 Ω F - 2) + E.indexWeight := by
    rw [Divisor2.degree_add3, Divisor2.degree_zsmul, cl.degreeAdd]
  have hCl := cl.weightData Ω F (n • X.K + E) (by linarith)
  refine ⟨by linarith, ((main_statement L Ω F t ht hg X b S M hM).2.2.2.2 n E hE).2 ?_⟩
  zify
  rw [Frame.R]
  linarith

end ArithmeticCore.ValuedFunctionFields.Conjugation
