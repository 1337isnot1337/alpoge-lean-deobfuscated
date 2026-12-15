/- Reading edition
Relates the relative ramification index to valuations under a number field embedding when
the specified prime ideal is the contraction of the chosen prime.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisData

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField

theorem relative_ramification_order_map {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a : F →+* L) (w : HeightOneSpectrum (𝓞 L)) (P : HeightOneSpectrum (𝓞 F))
    (hMemIff37 : ∀ x : 𝓞 F, x ∈ P.asIdeal ↔ w.valuation L (a x) < 1) (x : F) :
    (relativeRamificationIndex (F := ℚ) w : ℤ) * projectiveVanishingOrder P x =
      (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * projectiveVanishingOrder w (a x) := by
  let := a.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hlo : w.asIdeal.LiesOver P.asIdeal := by
    refine ⟨Ideal.ext fun y => ?_⟩
    rw [hMemIff37 y, Ideal.under_def, Ideal.mem_comap,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    rfl
  have hValLiesOver := HeightOneSpectrum.valuation_liesOver L P w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot] at hValLiesOver
  have hRamifMul : w.asIdeal.ramificationIdx (𝓞 ℚ) =
      P.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower _ _
  have hax : algebraMap F L x = a x := rfl
  unfold projectiveVanishingOrder relativeRamificationIndex
  rw [← hax, ← hValLiesOver, WithZero.log_pow, hRamifMul]
  push_cast
  simp only [nsmul_eq_mul]
  ring

end ArithmeticResults.DegreeTheory
