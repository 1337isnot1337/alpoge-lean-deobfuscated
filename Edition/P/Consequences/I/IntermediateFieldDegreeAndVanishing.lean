/- Reading edition
Bounds prime vanishing orders using intermediate field degrees and places two embedded
copies of an element in a field of at most squared degree.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
import P.Consequences.P.PrimeVanishingOrderDegreeBound

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem prime_order_le_finrank_mul_order {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l.Prime) {x : L} (hx : x ∈ E) (h : 0 < projectiveVanishingOrder w x) :
    projectiveVanishingOrder w (l : L) ≤ finrank ℚ E * projectiveVanishingOrder w x := by
  let u : HeightOneSpectrum (𝓞 E) :=
    ⟨w.asIdeal.under (𝓞 E), Ideal.IsPrime.under _ _, Ideal.IsIntegral.under_ne_bot (𝓞 E) w.ne_bot⟩
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have hValRamif (y : E) : projectiveVanishingOrder w (algebraMap E L y) =
      (u.asIdeal.ramificationIdx' w.asIdeal : ℤ) * projectiveVanishingOrder u y := by
    simp only [projectiveVanishingOrder, ← HeightOneSpectrum.valuation_liesOver L u w y, WithZero.log_pow,
      nsmul_eq_mul, mul_neg]
  set e : ℕ := u.asIdeal.ramificationIdx' w.asIdeal
  have hx' : projectiveVanishingOrder w x = e * projectiveVanishingOrder u ⟨x, hx⟩ := hValRamif ⟨x, hx⟩
  have hl' : projectiveVanishingOrder w (l : L) = e * projectiveVanishingOrder u (l : E) := by rw [← hValRamif, map_natCast]
  have hpos : 0 < projectiveVanishingOrder u ⟨x, hx⟩ := by
    rw [hx'] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hle : projectiveVanishingOrder u (l : E) ≤ finrank ℚ E := by
    by_cases hlu : (l : 𝓞 E) ∈ u.asIdeal
    · exact (prime_vanishing_order_bounds u hl hlu).2
    · have h0 : projectiveVanishingOrder u (l : E) = 0 := by
        rw [projectiveVanishingOrder, ← map_natCast (algebraMap (𝓞 E) E) l, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff.2 hlu, WithZero.log_one, neg_zero]
      rw [h0]
      positivity
  rw [hl', hx']
  have he : (0 : ℤ) ≤ e := by positivity
  calc (e : ℤ) * projectiveVanishingOrder u (l : E) ≤ e * finrank ℚ E := mul_le_mul_of_nonneg_left hle he
    _ ≤ e * (finrank ℚ E * projectiveVanishingOrder u ⟨x, hx⟩) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hpos) he
    _ = finrank ℚ E * (e * projectiveVanishingOrder u ⟨x, hx⟩) := by ring

theorem exists_common_field_finrank_le_sq {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a b : F →+* L) (x : F) :
    ∃ E : IntermediateField ℚ L, a x ∈ E ∧ b x ∈ E ∧ finrank ℚ E ≤ finrank ℚ F ^ 2 := by
  let a' := a.toRatAlgHom
  let b' := b.toRatAlgHom
  refine ⟨a'.fieldRange ⊔ b'.fieldRange, (le_sup_left : a'.fieldRange ≤ _) ⟨x, rfl⟩,
    (le_sup_right : b'.fieldRange ≤ _) ⟨x, rfl⟩, ?_⟩
  refine (IntermediateField.finrank_sup_le _ _).trans (le_of_eq ?_)
  rw [← a'.equivFieldRange.toLinearEquiv.finrank_eq, ← b'.equivFieldRange.toLinearEquiv.finrank_eq,
    sq]

end ArithmeticResults.DegreeTheory
