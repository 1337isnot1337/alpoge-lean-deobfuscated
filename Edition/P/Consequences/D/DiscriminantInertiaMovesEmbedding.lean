/- Reading edition
Shows that above a prime dividing a number field’s discriminant, an inertia automorphism
of a containing Galois field moves some embedding of the original field.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.I.InertiaAndRamificationIndex
public import P.Consequences.D.DiscriminantPrimeRamification
public import P.Consequences.E.EmbeddingRealizingPrescribedPrime
public import P.Consequences.R.RelativeRamificationUnderEmbedding
public import P.Consequences.P.PositiveAbsoluteRamificationIndex

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField

theorem exists_inertia_moving_embedding : ramifiedInertiaWitness := by
  intro F L _ _ _ _ _ l w hFSpec hl hdisc hw
  obtain ⟨P, hPSpec, hRam⟩ := exists_ramified_prime_of_dvd_discr hl hdisc
  obtain ⟨a, haSpec⟩ := exists_embedding_realizing_prime hl w hw hFSpec P hPSpec
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' F
  have hPiOrder : projectiveVanishingOrder P (π : F) = 1 := by
    simp [projectiveVanishingOrder, hπ]
  have key := relative_ramification_order_map a w P haSpec (π : F)
  rw [hPiOrder, mul_one] at key
  have hwSpec := relative_ramification_index_pos w
  have hNotDvd : ¬ (relativeRamificationIndex (F := ℚ) w : ℤ) ∣ projectiveVanishingOrder w (a π) := by
    rintro ⟨m, hm⟩
    have hpos : (0 : ℤ) < relativeRamificationIndex (F := ℚ) w := by exact_mod_cast hwSpec
    have h1 : (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m = 1 := by
      rw [hm] at key
      have : (relativeRamificationIndex (F := ℚ) w : ℤ) * 1 =
          (relativeRamificationIndex (F := ℚ) w : ℤ) * ((P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m) := by
        linear_combination key
      exact (mul_left_cancel₀ hpos.ne' this).symm
    have h2 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    omega
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
  have hwv : ArithmeticResults.LiesAbovePrime2 w v := rfl
  obtain ⟨σ, hσ, hNotFix⟩ := ArithmeticResults.inertia_of_ramification_nondivisibility hwv (a π) hNotDvd
  exact ⟨σ, a, hσ, fun h => hNotFix (RingHom.congr_fun h π)⟩

end ArithmeticResults.DegreeTheory
