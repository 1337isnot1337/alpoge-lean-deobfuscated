/- Reading edition
Combines a coordinate weight hypothesis with a weight zero quotient hypothesis to derive a
dichotomy about Jacobian bases or power ratios, after establishing characteristic zero for
the larger field.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.D.DerivationsOnValuationRings

set_option autoImplicit false
namespace UniformBounds2.TowerTransitivityReduction
open IntermediateField DerivationHeights.Frame2.J

theorem log2 (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) : UniformBounds2.JacobianOrPowerRatioBasis := by
  intro k L _ _ _ _ fg σ _ _ z D hz O i π D' hDPrimeSpec hπ hD
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hO, -, -, up, -⟩ := dvr_of_transcendence_center k L fg σ O z i hDPrimeSpec
  have keep : ∀ a, ∀ x ∈ O, D' a x ∈ O := by
    intro a x hx
    refine shiftDerivation k L fg σ O _ i ((D' a).restrictScalars ℤ) (up π hπ) (by rwa [Function.update_self]) ?_ x trivial hx
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩) _
    · show D' a (algebraMap k L f) ∈ O
      rw [Derivation.map_algebraMap]
      exact zero_mem O
    · show D' a (Function.update z i π b) ∈ O
      rw [hD.dual]
      split_ifs
      · exact one_mem O
      · exact zero_mem O
  obtain ⟨hPiNeZero, hPiAux, un⟩ := hπ
  obtain ⟨e, ε, hAvgFirst, hEvalPoly⟩ := exists_unit_mul_uniformizer_pow_succ O hO.1 hPiAux un (hz.tb.1.ne_zero i) hDPrimeSpec.2.1
  obtain ⟨ε0, hEps0Aux, hEps0Spec⟩ := mem_and_inv_mem_of_valuation_eq_one3 O hAvgFirst
  have hDPi : ∀ a, D' a π = if a = i then 1 else 0 := fun a => by
    have h := hD.dual a i
    rwa [Function.update_self] at h
  have s1 : O.valuation (π * (D' i ε * ε⁻¹)) < 1 := small O hPiAux (mul_mem (keep i ε hEps0Aux) hEps0Spec)
  have derivD : D' i (z i) = (((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹)) * ε * π ^ e := by
    rw [hEvalPoly, derivation_mul_pow_succ, hDPi, if_pos rfl]
    field_simp
  refine ⟨⟨e + 1, e.succ_pos, ?_⟩, fun S _ _ φ w Δ lo hc hw hΔ j f => ?_⟩
  · have e1 : map_log_jacobian_det D' z = D' i (z i) := det_eq_entry_of_identity_off_column _ i fun a b c => by
      have h := hD.dual a b
      rwa [Function.update_of_ne c] at h
    have e2 : map_log_jacobian_det D' z * π / z i - ((e + 1 : ℕ) : L) = π * (D' i ε * ε⁻¹) := by
      rw [e1, derivD, hEvalPoly]
      field_simp
      ring
    rw [e2]
    exact s1
  · have := hD.tb.isAlgebraic_field
    have ch : ∀ x, D j.1 x = D' j.1 x + D j.1 π * D' i x := by
      intro x
      have h1 : ∀ b, D j.1 (Function.update z i π b) = (if j.1 = b then 1 else 0) + if b = i then D j.1 π else 0 := by
        intro b
        by_cases c : b = i
        · rw [c, Function.update_self, if_neg j.2, if_pos rfl, zero_add]
        · rw [Function.update_of_ne c, hz.dual, if_neg c, add_zero]
      have h2 : D j.1 x = ∑ b, D j.1 (Function.update z i π b) * D' b x :=
        chain_of_normal (du := hD.dual) (j := AlgHom.id k L) (D j.1) x
      rw [h2]
      simp [h1, add_mul, Finset.sum_add_distrib]
    have v1 : O.valuation ((e + 1 : ℕ) : L) = 1 := by
      rw [← map_natCast (algebraMap k L)]
      exact valuation_algebraMap_eq_one3 O hO.2 (Nat.cast_ne_zero.2 e.succ_ne_zero)
    obtain ⟨unitWitness, -, hUnitSpec⟩ := mem_and_inv_mem_of_valuation_eq_one3 O ((O.valuation.map_add_eq_of_lt_left (s1.trans_eq v1.symm)).trans v1)
    have h3 := ch (z i)
    rw [hz.dual, if_neg j.2, derivD] at h3
    generalize ((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹) = η at h3 unitWitness hUnitSpec
    rw [hEvalPoly, derivation_mul_pow_succ, hDPi, if_neg j.2] at h3
    have h4 : D j.1 π = π * (-D' j.1 ε * ε⁻¹ * η⁻¹) := by
      have h5 : (π * D' j.1 ε + D j.1 π * η * ε) * π ^ e = 0 := by linear_combination -h3
      have hEvalZero := (mul_eq_zero.1 h5).resolve_right (pow_ne_zero e hPiNeZero)
      field_simp
      linear_combination hEvalZero
    have s2 : O.valuation (D j.1 π) < 1 := by
      rw [h4]
      exact small O hPiAux (mul_mem (mul_mem (neg_mem (keep _ ε hEps0Aux)) hEps0Spec) hUnitSpec)
    have hDerivPreserve : ∀ x ∈ O, D j.1 x ∈ O := fun x hx => by
      rw [ch]
      exact add_mem (keep _ x hx) (mul_mem ((O.valuation_le_one_iff _).1 s2.le) (keep _ x hx))
    refine ⟨hDerivPreserve f f.2, residue_derivation_comm O (D j.1) (Δ j) φ lo hDerivPreserve hPiAux un s2 (fun j => z j.1) w hΔ.tb hc hw (fun b => ?_) f⟩
    rw [hz.dual, hΔ.dual]
    by_cases c : j = b
    · exact Or.inr ⟨if_pos (congrArg Subtype.val c), if_pos c⟩
    · exact Or.inl ⟨if_neg fun h => c (Subtype.ext h), if_neg c⟩

end UniformBounds2.TowerTransitivityReduction
