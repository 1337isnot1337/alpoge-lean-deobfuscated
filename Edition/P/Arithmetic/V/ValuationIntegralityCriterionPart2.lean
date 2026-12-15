/- Reading edition
Characterizes integrality over a coordinate polynomial ring via membership in all
dominating valuation subrings, proves an inverse-power cancellation identity, and
establishes a valuation integrality criterion.
-/

module
public import P.Arithmetic.B.BoundedPolynomialDivisibilityPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace ValuationIntegralityCriterion

variable {K : Type} [Field K]

theorem isIntegral_of_forall_valuationSubring [CharZero K] {n : ℕ} {z : Fin n → K} {x : K}
    (hx : ∀ V : ValuationSubring K, (∀ j, z j ∈ V) → x ∈ V) : IsIntegral (ring z) x := by
  let s : Set K := Set.range z ∪ Set.range (algebraMap ℚ K)
  have hle : Subring.closure s ≤ (ring z).toSubring := Subring.closure_le.mpr <|
    Set.union_subset Algebra.subset_adjoin (by rintro _ ⟨c, rfl⟩; exact (ring z).algebraMap_mem c)
  have hmem : x ∈ (⨅ V : {V : ValuationSubring K // s ⊆ V.toSubring}, V.1.toSubring) :=
    Subring.mem_iInf.mpr fun V => hx V.1 fun j => V.2 (Or.inl ⟨j, rfl⟩)
  rw [iInf_valuationSubring_superset] at hmem
  exact IsIntegral.map_of_comp_eq (ψ := RingHom.id K)
    ((Subring.closure s).subtype.codRestrict (ring z) fun y => hle y.2) (by ext; rfl) hmem

theorem pow_mul_inv_pow_add {a : K} (ha : a ≠ 0) (l r : ℕ) : a ^ l * a⁻¹ ^ (l + r) = a⁻¹ ^ r := by
  rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]

end ValuationIntegralityCriterion

theorem valuation_integrality_criterion : ValuationIntegralityCriterion := by
  intro K _ _ O n h z i a hz hO ha haAux
  classical
  obtain ⟨p, hpa, hpb, hpX⟩ := IntegralClosure4.exists_bounded_relation_not_divisible i hz ha
  set c : ℕ → K := fun l => aeval z (p.coeff l) with hc
  set D := p.natDegree
  have hZMem : ∀ j, z j ∈ O := hO.1.2
  set k := Nat.findGreatest (fun l => ¬ X i ∣ p.coeff l) D
  have hkLeD : k ≤ D := Nat.findGreatest_le D
  have hXNotDvdCoeff : ¬ X i ∣ p.coeff k := by
    obtain ⟨l, hl⟩ := hpX
    have hlLeD : l ≤ D := by
      by_contra hlt
      push_neg at hlt
      exact hl (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]; exact dvd_zero _)
    exact Nat.findGreatest_spec (P := fun l => ¬ X i ∣ p.coeff l) hlLeD hl
  have hXDvdHigherCoeffs : ∀ l, k < l → X i ∣ p.coeff l := fun l hl => by
    by_cases hlLeD : l ≤ D
    · exact not_not.mp (Nat.findGreatest_is_greatest hl hlLeD)
    · push_neg at hlLeD
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlLeD]
      exact dvd_zero _
  have hsum : ∑ l ∈ Finset.range (D + 1), c l * a ^ l = 0 := by
    have h1 := hpa
    rw [Polynomial.eval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le)] at h1
    simpa [Polynomial.coeff_map, hc] using h1
  set b := ∑ l ∈ Finset.Ico k (D + 1), c l * a ^ (l - k) with hb
  have hsplit : a ^ k * b = -∑ l ∈ Finset.range k, c l * a ^ l := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hkLeD)] at hsum
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hsum, hb, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_Ico] at hl
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hl.1]
  have hValBEqOne : O.valuation b = 1 := by
    have hValCkEqOne : O.valuation (c k) = 1 := hO.2.2 _ (hpb k) hXNotDvdCoeff
    have hValDiffLtOne : O.valuation (b - c k) < 1 := by
      have hDiffEqTail : b - c k = ∑ l ∈ Finset.Ico (k + 1) (D + 1), c l * a ^ (l - k) := by
        rw [hb, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < D + 1), Nat.sub_self, pow_zero, mul_one,
          add_sub_cancel_left]
      rw [hDiffEqTail]
      refine Valuation.map_sum_lt _ one_ne_zero fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      obtain ⟨d, hd⟩ := hXDvdHigherCoeffs l (by omega)
      have ht : aeval z d * a ^ (l - k) ∈ O :=
        mul_mem (IntegralClosure4.aeval_mem_subring2 (S := O.toSubring) hZMem d) (pow_mem haAux _)
      have he : c l * a ^ (l - k) = z i * (aeval z d * a ^ (l - k)) := by
        simp only [hc, hd, map_mul, aeval_X]
        ring
      rw [he, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ht)) hO.2.1
    calc O.valuation b = O.valuation (c k + (b - c k)) := by congr 1; ring
      _ = 1 := by rw [O.valuation.map_add_eq_of_lt_left (x := c k) (y := b - c k) (by rw [hValCkEqOne]; exact hValDiffLtOne), hValCkEqOne]
  have hkPos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hPowMulZero : a ^ k * b = 0 := by rw [hsplit, h0, Finset.range_zero, Finset.sum_empty, neg_zero]
      rw [h0, pow_zero, one_mul] at hPowMulZero
      rw [hPowMulZero, map_zero] at hValBEqOne
      exact zero_ne_one hValBEqOne
    · exact h0
  have hV : ∀ V : ValuationSubring K, (∀ j, z j ∈ V) → ∀ j ≤ 1, b * a ^ j ∈ V := by
    intro V hzV j hj
    have hCMem : ∀ l, c l ∈ V := fun l => IntegralClosure4.aeval_mem_subring2 (S := V.toSubring) hzV (p.coeff l)
    by_cases hNotMem82 : a ∈ V
    · exact mul_mem (sum_mem fun l _ => mul_mem (hCMem l) (pow_mem hNotMem82 _)) (pow_mem hNotMem82 _)
    have ha0 : a ≠ 0 := by rintro rfl; exact hNotMem82 (zero_mem V)
    have hInvMem28 : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left hNotMem82
    have h1 : a ^ k * a⁻¹ ^ k = 1 := by simpa using ValuationIntegralityCriterion.pow_mul_inv_pow_add ha0 k 0
    have h2 := ValuationIntegralityCriterion.pow_mul_inv_pow_add ha0 j (k - j)
    rw [Nat.add_sub_cancel' (by omega : j ≤ k)] at h2
    have h3 : b * a ^ j = (a ^ k * b) * (a ^ j * a⁻¹ ^ k) := by
      linear_combination (-(b * a ^ j)) * h1
    rw [h3, hsplit, h2, neg_mul, Finset.sum_mul]
    refine neg_mem (sum_mem fun l hl => ?_)
    rw [Finset.mem_range] at hl
    have h4 := ValuationIntegralityCriterion.pow_mul_inv_pow_add ha0 l (k - j - l)
    rw [Nat.add_sub_cancel' (by omega : l ≤ k - j)] at h4
    rw [mul_assoc, h4]
    exact mul_mem (hCMem l) (pow_mem hInvMem28 _)
  refine ⟨b, ValuationIntegralityCriterion.isIntegral_of_forall_valuationSubring fun V hzV => by simpa using hV V hzV 0 (by omega),
    ValuationIntegralityCriterion.isIntegral_of_forall_valuationSubring fun V hzV => by simpa using hV V hzV 1 le_rfl, hValBEqOne⟩

end ArithmeticCore.ProofSteps
