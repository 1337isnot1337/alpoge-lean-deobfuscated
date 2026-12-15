/- Reading edition
Shows the bounded generated basis property is monotone in the size bound and uses it to
establish the trailing coefficient criterion.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Arithmetic.E.EffectiveValuationAndModelConditions
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Arithmetic.T.TrailingCoefficientValuationCriterion

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.Complete2 ArithmeticCore.ProofSteps ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace TrailingCoeffCriterion

theorem generatedBasis_mono {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : HasBoundedFieldGenerators2 a g z) : HasBoundedFieldGenerators2 a g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn, s, hs, w, fun l => alg_of_size_mono2 h (hw l), hgen⟩

end TrailingCoeffCriterion

open ArithmeticCore.ProofSteps.TrailingCoeffCriterion in
theorem small_derivative_criterion : TrailingCoeffCriterion := by
  intro hSAux hRefinement a G G' hEnergy hDescent hSA g K _ _ O n z D c hSpan hD hz hc hcs hcSpec hStarEq
  have hG : ShiftChainCondition a G := hEnergy.1
  obtain ⟨H, hHSpec, hErrorBound, hHNonneg3⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have hQNeZero : Q ≠ 0 := by
    rw [hQ]
    exact fun h => hHSpec ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLast, -⟩ := polynomial_bound_properties2 (Fin n) (Fin n) g g 0 0
  have hTrailingBounded : Bounded2 g Q.trailingCoeff := hQ ▸ (hLast H hErrorBound).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp hQNeZero
  have hTrailingRel := trailing_coeff_valuation_lt hz hc hcSpec (hQ ▸ (aeval_option_eq_eval2 z c H).symm.trans hHNonneg3)
  obtain ⟨p, i, hpb, -, hpVal, hpu⟩ := hSAux K O n g z Q.trailingCoeff hz hc0 hTrailingBounded hTrailingRel
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := polynomial_bound_properties2 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have hBinaryEq : jacobianDet4 D z' = aeval z (pderiv i p) := by rw [hz', (hRefinement K n D z).1 hD i, derivation_aeval_eq_aeval_pderiv hD]
  have hBinaryValOne : O.valuation (jacobianDet4 D z') = 1 := hBinaryEq ▸ hpu
  have hBinaryNeZero : jacobianDet4 D z' ≠ 0 := fun h => by rw [h, map_zero] at hBinaryValOne; exact zero_ne_one hBinaryValOne
  obtain ⟨hDerivInput, D', hD', hchain⟩ := (hRefinement K n D z').2 hBinaryNeZero
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have hg1LeG : g₁ ≤ G g := by
    have h4 : 4 * (g * g + g + g + 1) ≤ G g :=
      hG.arithmetic_bounds_le_next_iterate (i := 0) (show g ≤ a + g by omega) (show g ≤ a + g by omega)
    omega
  have hg1LeGPrime : g₁ ≤ G' g := hg1LeG.trans (show G^[1] g ≤ G' g from hEnergy.le (by norm_num) le_rfl)
  have hGGGLe : G (G (G g₁)) ≤ G' g :=
    (hG.mono (hG.mono (hG.mono hg1LeG))).trans (show G^[4] g ≤ G' g from hEnergy.le (by norm_num) le_rfl)
  have hpz : AlgOfSize2 g₁ z (aeval z p) := alg_of_size_mono2 (by omega) (alg_of_size_aeval_of_bounded4 z hpb)
  have hDerivSize : AlgOfSize2 g₁ z (aeval z (pderiv i p)) := alg_of_size_mono2 (by omega) (alg_of_size_aeval_of_bounded4 z (hpd hpb i))
  have hzSize : ∀ l, AlgOfSize2 g₁ z (z l) := fun l => alg_of_size_mono2 (by omega) (alg_of_size_two_coord2 z l)
  have hzPrimeSize : ∀ l, AlgOfSize2 g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using hzSize l
  have hzPrimeMem : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using aeval_mem_of_contains_coords3 hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨hDescentFst, hDescentSnd⟩ := hDescent g₁ K n z z' (TrailingCoeffCriterion.generatedBasis_mono (by omega) hSpan) hDerivInput hzPrimeSize
  have hDerivMem : ∀ x ∈ O, AlgOfSize2 (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : AlgOfSize2 (G (G (G g₁))) z x := (hDescentSnd (G (G g₁)) (hG.le_growth_iterate 2 g₁) x).2 hxs
    have hUpdateMem4 : ∀ l, Function.update z' j x l ∈ O ∧ AlgOfSize2 (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, alg_of_size_mono2 hGGGLe hxz⟩
      · simpa [Function.update_apply, hl] using ⟨hzPrimeMem l, alg_of_size_mono2 hg1LeGPrime (hzPrimeSize l)⟩
    have hmem : jacobianDet4 D (Function.update z' j x) ∈ O := derivative_det_mem D fun l k => hStarEq _ (hUpdateMem4 l).1 (hUpdateMem4 l).2 k
    have hinv : (jacobianDet4 D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hBinaryValOne, inv_one])
    have h3 : D' j x = jacobianDet4 D (Function.update z' j x) * (jacobianDet4 D z')⁻¹ := by
      rw [← (hRefinement K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ hBinaryNeZero]
    rw [h3]
    exact mul_mem hmem hinv
  have hzPrimeValLt : O.valuation (z' i) < 1 := by simpa [hz'] using hpVal
  obtain ⟨O', hOPrimeProp, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i hDescentFst hD' ⟨hz.1, hzPrimeMem⟩ hzPrimeValLt hDerivMem
  have hto : ∀ x, AlgOfSize2 g₁ z x → AlgOfSize2 (G g₁) z' x := fun x hx => (hDescentSnd g₁ le_rfl x).1 hx
  refine ⟨O', hOPrimeProp, fun j x hx => ?_, fun x hx => hdom x (hto x (alg_of_size_mono2 (by omega) hx))⟩
  have hzMemOPrime : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (hzSize l))).1 (hz.2 l)
  have hUpdateMem4 : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using hzMemOPrime l
  have hmem : jacobianDet4 D' (Function.update z j x) ∈ O' := derivative_det_mem D' fun l k => hstab k _ (hUpdateMem4 l)
  have hBinaryMemOPrime : jacobianDet4 D z' ∈ O' := by rw [hBinaryEq]; exact (hdom _ (hto _ hDerivSize)).1 (aeval_mem_of_contains_coords3 hz _)
  rw [← (hRefinement K n D z).1 hD j x, hchain]
  exact mul_mem hmem hBinaryMemOPrime

end ArithmeticCore.EffectiveTranscendence
