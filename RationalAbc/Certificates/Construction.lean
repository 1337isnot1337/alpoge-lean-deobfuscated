import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import RationalAbc.Certificates.Lift
import RationalAbc.Certificates.Ideal
import RationalAbc.LargeCase

/-!
# The homogeneous certificate used by rational abc

A harmonic inequality supplies an auxiliary polynomial P over the
algebraic closure of the prime field. The elimination hypothesis in
P.M18430 supplies a nonzero homogeneous form h of degree δ and puts
its lift in the derivative ideal of P.

The certificate asks for more. Its lift must be a sum of products
with a derivative in the certificate space and a multiplier of weight
at most δ. Projecting the ideal expression to weight δ bounds the
multipliers. The derivative estimates verify the remaining factor.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Certificates

-- Project 11 · P.M18430 · lines 34–39
-- The elimination input is stated separately over each field of characteristic p.
def EliminationOver (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : WittCoordinatePolynomial K (constantDepth r (m + 1))) (γ : ℝ),
    1 ≤ N → certificateDegreeBound r m N < p → Q ≠ 0 → Q ∈ exactWeight p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ certificateDegreeBound r m N ∧
      liftForm p _ K h ∈ derivativeIdeal p (2 * (r * m) + 1 + r) Q

-- This is the original elimination hypothesis. Its proof is still needed.
def Elimination : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], EliminationOver p K

section Space

-- Project 11 · P.M41697 · lines 35–38
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

-- The intersection imposes a total bound, two slot bounds and all three vanishing tests.
def certificateSpace (D N : ℕ) : Submodule K (WittCoordinatePolynomial K (constantDepth 2 (m + 1))) :=
  weightAtMost p _ K 1 N ⊓ (⨅ i : Fin 2, weightAtMost p _ K (indicatorWeight {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
      vanishingConditions p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))

end Space

section Closure
variable (p : ℕ) [Fact p.Prime]

-- Project 11 · P.M13756 · lines 20–20
abbrev PrimeFieldClosure : Type := AlgebraicClosure (ZMod p)

end Closure

-- Project 11 · P.M41697 · lines 48–50
def homogeneousCertificate (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      liftForm p _ (PrimeFieldClosure p) h ∈
        certificateSpace p (PrimeFieldClosure p) r m D N *
          weightAtMost p _ (PrimeFieldClosure p) 1 δ

-- Project 11 · P.M41697 · lines 52–53 · adapted
-- Specialize the standalone predicate to the concrete certificate above.
abbrev ConstructionFromBalance : Prop := CertificateFromBalance homogeneousCertificate

-- Project 11 · P.M41697 · lines 110–110
def CertificateConstruction : Prop := AuxiliaryPolynomialExists → Elimination → ConstructionFromBalance

-- Project 11 · P.M58921 · lines 10–18
-- Lowering the threshold weakens every support inequality after substitution.
private theorem weaken_vanishing_threshold {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))}
    (h : P ∈ vanishingConditions p K m v e g) (hg : g' ≤ g) :
        P ∈ vanishingConditions p K m v e g' := by
  refine mem_vanishingConditions_iff.2 fun I => ?_
  have hI := mem_vanishingConditions_iff.1 h I
  rw [supportLowerBound, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

-- Project 11 · P.M58921 · lines 20–39
-- The certificate space in P.M41697, lines 36–38, imposes three conditions.
-- A derivative of weight at most 4m + 3 satisfies all three.
private theorem derivative_mem_certificateSpace {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))}
    (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ exactWeight p _ K 1 N)
    (hCoordinateBounds : ∀ j : Fin 2, P ∈ weightAtMost p _ K (indicatorWeight {j}) (N - d - i))
    (hVanishing : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ vanishingConditions p K m v e ((e - 1) * d))
    {I : WittMultiIndex (constantDepth 2 (m + 1))} (hI : indexWeight p 1 I ≤ 4 * m + 3) :
        wittDerivative p K I P ∈ certificateSpace p K r m d N := by
  have h1 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [certificateSpace, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he heUpper => ?_⟩
  -- Total weight cannot increase when taking a derivative.
  · have hD := derivative_weightAtMost I (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hPN a ha).le)
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hD a ha).trans (by linarith)
  -- For each coordinate the auxiliary bound N − d − i is stronger than N − d.
  · have hj : 0 ≤ indexWeight p (indicatorWeight {j}) I := indexWeight_nonneg
      (fun l => by unfold indicatorWeight; split_ifs <;> norm_num) I
    have hD := derivative_weightAtMost I (hCoordinateBounds j)
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hD a ha).trans (by linarith)
  -- Since 1 ≤ e ≤ r < p, the vanishing estimate applies. Differentiation costs
  -- at most (e + m + 1)(4m + 3) in the vanishing threshold.
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine weaken_vanishing_threshold (derivative_vanishingConditions (hVanishing v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

-- Project 11 · P.M58921 · lines 41–50
theorem certificate_of_elimination : CertificateConstruction := by
  intro constructAuxiliary eliminate r m d i N T hT hm hi hN hBalance p _ hr hκ
  obtain ⟨P, hP0, hPN, hCoordinateBounds, hVanishing⟩ :=
    constructAuxiliary p (PrimeFieldClosure p) m d i N T hT hm hi hBalance
  -- Eliminate with two coordinates. The derivative budget is 2(2m) + 1 + 2.
  obtain ⟨h, δ, hNonzero, hh, hδ, hI⟩ :=
    eliminate p (PrimeFieldClosure p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, hNonzero, hh, hδ, ?_⟩
  -- It suffices to test each product in the span. The multiplier already
  -- has the required weight, so only the derivative factor needs checking.
  refine Submodule.span_le.2 ?_
    (mem_span_derivative_products hPN (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (derivative_mem_certificateSpace hr hi hPN hCoordinateBounds hVanishing ?_) hA
  push_cast at hIc
  linarith

end RationalAbcReading.Certificates
