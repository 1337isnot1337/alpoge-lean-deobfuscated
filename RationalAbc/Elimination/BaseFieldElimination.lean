import RationalAbc.Elimination.ClosedFieldElimination
import RationalAbc.Elimination.DerivativeBaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Descending a homogeneous certificate to the base field

Project 11, P.M63074 and P.M00775. Original mathematics by Alpöge–Anonymous–Claude.
Choose a linear functional on the algebraic closure that detects one
nonzero coefficient of the form. Applying it coefficientwise preserves
homogeneity and commutes with lifting. Multiplication need only commute
when one factor comes from the base field, as the derivative generators do.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · line 94
def BaseFieldReduction : Prop := AlgebraicallyClosedElimination → Certificates.Elimination

section applyFunctional
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

-- Project 11 · P.M63074 · lines 11–12
private def applyFunctional (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

-- Project 11 · P.M63074 · lines 14–20
private theorem coeff_applyFunctional (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (applyFunctional ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [applyFunctional, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

-- Project 11 · P.M63074 · lines 22–25
private theorem applyFunctional_add (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    applyFunctional ℓ (F + G) = applyFunctional ℓ F + applyFunctional ℓ G := by
  ext b
  simp [coeff_applyFunctional]

-- Project 11 · P.M63074 · lines 27–34
private theorem applyFunctional_monomial (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    applyFunctional ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [coeff_applyFunctional, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

-- Project 11 · P.M63074 · lines 36–42
private theorem applyFunctional_map_mul (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    applyFunctional ℓ (map (algebraMap K L) F * G) = F * applyFunctional ℓ G := by
  classical
  ext b
  rw [coeff_applyFunctional, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_applyFunctional, ← Algebra.smul_def, map_smul, smul_eq_mul]

end applyFunctional

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]

-- Project 11 · P.M63074 · lines 49–50
omit [Fact p.Prime] in
private theorem liftForm_constant (R : Type) [Field R] (c : R) : liftForm p dep R (C c) = C c := by
  rw [liftForm, aeval_C, algebraMap_eq]

-- Project 11 · P.M63074 · lines 53–58
omit [Fact p.Prime] in
private theorem map_variable_coeff_zero (l : ι) :
    map (algebraMap K L) ((wittVariables p dep K l).coeff 0) = (wittVariables p dep L l).coeff 0 := by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

-- Project 11 · P.M63074 · lines 61–68
omit [Fact p.Prime] in
private theorem map_liftForm (g : MvPolynomial ι K) :
    map (algebraMap K L) (liftForm p dep K g) = liftForm p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [liftForm, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [liftForm, aeval_X, map_pow, map_variable_coeff_zero]

-- Project 11 · P.M63074 · lines 71–81
omit [Fact p.Prime] in
private theorem applyFunctional_liftForm (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    applyFunctional ℓ (liftForm p dep L h) = liftForm p dep K (applyFunctional ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) = C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [applyFunctional_monomial, e L c, e K (ℓ c), map_mul, map_mul, liftForm_constant, liftForm_constant]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [MvPolynomial.map_monomial, (algebraMap K L).map_one]
    rw [h1, ← map_liftForm, mul_comm, applyFunctional_map_mul, ← monomial_zero', applyFunctional_monomial, monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, applyFunctional_add, hf, hg, applyFunctional_add, map_add]

-- Project 11 · P.M63074 · lines 83–97
private theorem applyFunctional_mem_derivativeIdeal (ℓ : L →ₗ[K] K) {c : ℝ} {Q : WittCoordinatePolynomial K dep} {x : WittCoordinatePolynomial L dep}
    (hx : x ∈ derivativeIdeal p c (map (algebraMap K L) Q)) : applyFunctional ℓ x ∈ derivativeIdeal p c Q := by
  suffices h : ∀ G : WittCoordinatePolynomial L dep, applyFunctional ℓ (G * x) ∈ derivativeIdeal p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [derivative_map_ringHom, mul_comm, applyFunctional_map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show applyFunctional ℓ (0 : WittCoordinatePolynomial L dep) = 0 by ext b; simp [coeff_applyFunctional]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, applyFunctional_add]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

-- Project 11 · P.M63074 · lines 99–120
theorem descend_elimination_to_base_field : BaseFieldReduction := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ hγN
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ exactWeight p _ L 1 γ := by
    rw [exactWeight, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' hγN
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨applyFunctional ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_applyFunctional, e]
    rfl
  · rw [coeff_applyFunctional, e, map_zero]
  · rw [← applyFunctional_liftForm]
    exact applyFunctional_mem_derivativeIdeal ℓ hmem

end RationalAbcReading.Elimination
