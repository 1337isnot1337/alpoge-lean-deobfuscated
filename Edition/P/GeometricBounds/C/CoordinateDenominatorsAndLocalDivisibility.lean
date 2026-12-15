/- Reading edition
Studies local coordinate divisibility in a domain where every element admits a nonzero
polynomial denominator in the first coordinate.
-/

import Mathlib

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.SmoothPointCriterion.CoordinateDenominators

open MvPolynomial

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private lemma local_coordinate_divisibility_step (y z : A) (χ : A →ₐ[L] L)
    (hE : ∃ s ∈ (aeval (R := L) ![y, z]).range, χ s ≠ 0 ∧
      ∃ u ∈ (aeval (R := L) ![y, z]).range, s * (z - algebraMap L A (χ z)) = (y - algebraMap L A (χ y)) * u)
    (w : A) (hw : w ∈ (aeval (R := L) ![y, z]).range) :
    ∃ s ∈ (aeval (R := L) ![y, z]).range, χ s ≠ 0 ∧
      ∃ u ∈ (aeval (R := L) ![y, z]).range, s * (w - algebraMap L A (χ w)) = (y - algebraMap L A (χ y)) * u := by
  obtain ⟨P, rfl⟩ := hw
  set B := (aeval (R := L) ![y, z]).range with hBDef
  have hWitness : ∀ i : Fin 2, ![y, z] i ∈ B ∧ ∃ s ∈ B, χ s ≠ 0 ∧ ∃ u ∈ B,
      s * (![y, z] i - algebraMap L A (χ (![y, z] i))) = (y - algebraMap L A (χ y)) * u := by
    intro i
    refine ⟨⟨X i, by simp⟩, ?_⟩
    fin_cases i
    · exact ⟨1, B.one_mem, by simp, 1, B.one_mem, by simp⟩
    · simpa using hE
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨1, B.one_mem, by simp, 0, B.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨s1, hs1, hSupport7, u1, hu1, h1⟩ := hp
    obtain ⟨s2, hSqrtLe4, hSecondBound11, hLeMul3, hu2, h2⟩ := hq
    refine ⟨s1 * s2, B.mul_mem hs1 hSqrtLe4, by simp [hSupport7, hSecondBound11], s2 * u1 + s1 * hLeMul3,
      B.add_mem (B.mul_mem hSqrtLe4 hu1) (B.mul_mem hs1 hu2), ?_⟩
    simp only [map_add]
    linear_combination s2 * h1 + s1 * h2
  | mul_X p i hp =>
    obtain ⟨s1, hs1, hSupport7, u1, hu1, h1⟩ := hp
    obtain ⟨hBMem, s0, hs0, hsPos, u0, hu0, h0⟩ := hWitness i
    refine ⟨s1 * s0, B.mul_mem hs1 hs0, by simp [hSupport7, hsPos],
      s0 * u1 * ![y, z] i + algebraMap L A (χ (aeval ![y, z] p)) * s1 * u0,
      B.add_mem (B.mul_mem (B.mul_mem hs0 hu1) hBMem) (B.mul_mem (B.mul_mem (B.algebraMap_mem _) hs1) hu0), ?_⟩
    have hX : (aeval (R := L) ![y, z]).toRingHom (X i) = ![y, z] i := aeval_X (R := L) ![y, z] i
    simp only [map_mul, hX]
    linear_combination s0 * ![y, z] i * h1 + algebraMap L A (χ (aeval ![y, z] p)) * s1 * h0

private lemma clear_polynomial_denominators2 [IsDomain A] (y z : A) (hy : ∀ t : L, y ≠ algebraMap L A t)
    (hyTrans : ∀ x : A, ∃ c : Polynomial L, c ≠ 0 ∧ Polynomial.aeval y c * x ∈ (aeval (R := L) ![y, z]).range)
    (χ : A →ₐ[L] L) (hE : ∃ s ∈ (aeval (R := L) ![y, z]).range, χ s ≠ 0 ∧
      ∃ u ∈ (aeval (R := L) ![y, z]).range, s * (z - algebraMap L A (χ z)) = (y - algebraMap L A (χ y)) * u)
    (x : A) : ∃ σ ∈ (aeval (R := L) ![y, z]).range, χ σ ≠ 0 ∧ σ * x ∈ (aeval (R := L) ![y, z]).range := by
  set B := (aeval (R := L) ![y, z]).range with hBDef
  have hπ : y - algebraMap L A (χ y) ≠ 0 := sub_ne_zero.mpr (hy _)
  have key : ∀ k : ℕ, ∀ s ∈ B, χ s ≠ 0 → (y - algebraMap L A (χ y)) ^ k * s * x ∈ B →
      ∃ σ ∈ B, χ σ ≠ 0 ∧ σ * x ∈ B := by
    intro k
    induction k with
    | zero => intro s hs hs' h; exact ⟨s, hs, hs', by simpa using h⟩
    | succ k ih =>
      intro s hs hs' h
      obtain ⟨s1, hs1, hSupport7, u, hu, h1⟩ := local_coordinate_divisibility_step y z χ hE _ h
      have hχ : χ ((y - algebraMap L A (χ y)) ^ (k + 1) * s * x) = 0 := by simp
      rw [hχ, map_zero, sub_zero] at h1
      have h2 : s1 * ((y - algebraMap L A (χ y)) ^ k * s * x) = u := by
        apply mul_left_cancel₀ hπ
        rw [← h1]; ring
      refine ih (s1 * s) (B.mul_mem hs1 hs) (by simp [hSupport7, hs']) ?_
      rw [show (y - algebraMap L A (χ y)) ^ k * (s1 * s) * x = s1 * ((y - algebraMap L A (χ y)) ^ k * s * x) by ring,
        h2]
      exact hu
  obtain ⟨c, hc, hcx⟩ := hyTrans x
  obtain ⟨q, hq, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd c hc (χ y)
  refine key (c.rootMultiplicity (χ y)) (Polynomial.aeval y q) ?_ ?_ ?_
  · refine ⟨Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) q, ?_⟩
    show aeval ![y, z] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) q) = _
    rw [← Polynomial.aeval_algHom_apply]
    simp
  · rw [← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]
    intro h0
    exact hdvd (Polynomial.dvd_iff_isRoot.mpr h0)
  · rw [hq] at hcx
    simpa [map_mul, map_pow, map_sub, mul_assoc] using hcx

theorem coordinate_denominator_criterion [IsDomain A] (y z : A) (hy : ∀ t : L, y ≠ algebraMap L A t)
    (hyTrans : ∀ x : A, ∃ c : Polynomial L, c ≠ 0 ∧ Polynomial.aeval y c * x ∈ (aeval (R := L) ![y, z]).range)
    (χ : A →ₐ[L] L) (hE : ∃ s ∈ (aeval (R := L) ![y, z]).range, χ s ≠ 0 ∧
      ∃ u ∈ (aeval (R := L) ![y, z]).range, s * (z - algebraMap L A (χ z)) = (y - algebraMap L A (χ y)) * u) :
    (∀ χ' : A →ₐ[L] L, χ' y = χ y → χ' z = χ z → χ' = χ) ∧
      RingHom.ker χ ≤ Ideal.span {y - algebraMap L A (χ y)} ⊔ RingHom.ker χ ^ 2 := by
  set B := (aeval (R := L) ![y, z]).range with hBDef
  have hB : ∀ χ' : A →ₐ[L] L, χ' y = χ y → χ' z = χ z → ∀ w ∈ B, χ' w = χ w := by
    rintro χ' h1 h2 w ⟨P, rfl⟩
    have : χ'.comp (aeval ![y, z]) = χ.comp (aeval ![y, z]) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [h1, h2]
    exact DFunLike.congr_fun this P
  refine ⟨fun χ' h1 h2 => AlgHom.ext fun x => ?_, ?_⟩
  · obtain ⟨σ, hσ, hσ', hSigmaEq2⟩ := clear_polynomial_denominators2 y z hy hyTrans χ hE x
    have e1 := hB χ' h1 h2 σ hσ
    have e2 := hB χ' h1 h2 _ hSigmaEq2
    rw [map_mul, map_mul, e1] at e2
    exact mul_left_cancel₀ hσ' e2
  · intro x hx
    have hx0 : χ x = 0 := hx
    obtain ⟨σ, hσ, hσ', hSigmaEq2⟩ := clear_polynomial_denominators2 y z hy hyTrans χ hE x
    obtain ⟨s1, hs1, hSupport7, u, hu, h1⟩ := local_coordinate_divisibility_step y z χ hE _ hSigmaEq2
    have hχ : χ (σ * x) = 0 := by simp [hx0]
    rw [hχ, map_zero, sub_zero] at h1
    have hc : χ (s1 * σ) ≠ 0 := by simp [hSupport7, hσ']
    have hmem : s1 * σ - algebraMap L A (χ (s1 * σ)) ∈ RingHom.ker χ := by
      show χ (s1 * σ - algebraMap L A (χ (s1 * σ))) = 0
      simp
    have key : algebraMap L A (χ (s1 * σ)) * x =
        (y - algebraMap L A (χ y)) * u - (s1 * σ - algebraMap L A (χ (s1 * σ))) * x := by
      linear_combination h1
    have hxe : x = algebraMap L A (χ (s1 * σ))⁻¹ * (algebraMap L A (χ (s1 * σ)) * x) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [hxe]
    refine Ideal.mul_mem_left _ _ ?_
    rw [key]
    refine Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_right ?_)
    rw [pow_two]
    exact Ideal.mul_mem_mul hmem hx

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.SmoothPointCriterion.CoordinateDenominators
