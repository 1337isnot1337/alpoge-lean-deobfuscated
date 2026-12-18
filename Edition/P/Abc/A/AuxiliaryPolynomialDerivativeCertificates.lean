/- Reading edition
Eliminate the auxiliary polynomial P. For wt(I) ≤ 4m + 3 the derivative D_I P lies in
the certificate space because the loss in the vanishing threshold is (e + m + 1) wt(I).
-/

import P.Abc.A.AuxiliaryPolynomialExports

open MvPolynomial
noncomputable section
namespace ArithBounds.Abc.TwoStageMethod
open ArithmeticCore
open AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem weaken_vanishing_threshold {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : CoordPolynomial K (constantDepth 2 (m + 1))} (h : P ∈ localVanishingSpace p K m v e g) (hg : g' ≤ g) :
        P ∈ localVanishingSpace p K m v e g' := by
  refine mem_local_jet_space_iff.2 fun I => ?_
  have hI := mem_local_jet_space_iff.1 h I
  rw [supportLowerBound, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

private theorem derivative_mem_certificateSpace {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : CoordPolynomial K (constantDepth 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ exactWeight p _ K 1 N)
    (hSlotWeightBounds : ∀ j : Fin 2, P ∈ weightAtMost p _ K (indicatorWeight2 {j}) (N - d - i))
    (hVanishingForExponentsPrimeToP : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ localVanishingSpace p K m v e ((e - 1) * d))
    {I : WittMultiIndex (constantDepth 2 (m + 1))} (hI : indexWeight p 1 I ≤ 4 * m + 3) :
        D p K I P ∈ certificateSpace p K r m d N := by
  have h1 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [certificateSpace, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he hELeR => ?_⟩
  · have hD := deriv_mem_weightedDegLe I (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hPN a ha).le)
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hD a ha).trans (by linarith)
  · have hj : 0 ≤ indexWeight p (indicatorWeight2 {j}) I := indexWeight_nonneg
      (fun l => by unfold indicatorWeight2; split_ifs <;> norm_num) I
    have hD := deriv_mem_weightedDegLe I (hSlotWeightBounds j)
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hD a ha).trans (by linarith)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine weaken_vanishing_threshold (diff_mem_local_jet_space (hVanishingForExponentsPrimeToP v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

theorem certificate_of_elimination : CertificateOfAuxiliaryAndElimination := by
  intro aux elim r m d i N T hT hm hi hN hHarmonicBalance p _ hr hκ
  obtain ⟨P, hP0, hPN, hSlotWeightBounds, hVanishingForExponentsPrimeToP⟩ := aux p (PrimeFieldClosure p) m d i N T hT hm hi hHarmonicBalance
  obtain ⟨h, δ, hEliminantNonzero, hh, hδ, hI⟩ := elim p (PrimeFieldClosure p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, hEliminantNonzero, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (mem_span_derivative_products hPN (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (derivative_mem_certificateSpace hr hi hPN hSlotWeightBounds hVanishingForExponentsPrimeToP ?_) hA
  push_cast at hIc
  linarith

end ArithBounds.Abc.TwoStageMethod
