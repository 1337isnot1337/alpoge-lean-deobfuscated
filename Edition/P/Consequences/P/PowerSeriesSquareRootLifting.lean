/- Reading edition
Uses simple root lifting to construct a square root of a power series with nonzero square
constant term and applies it to the quadratic extension problem.
-/

module

public import P.Consequences.H.HyperellipticSquareProductReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial IntermediateField

private lemma exists_power_series_square_root (exists_twisted_conj : PowerSeriesHensel) {k : Type} [Field k]
    [CharZero k] (s : PowerSeries k) (q : k) (hs : PowerSeries.constantCoeff s = q ^ 2)
    (hq : q ≠ 0) : ∃ ρ : PowerSeries k, ρ ^ 2 = s := by
  obtain ⟨ρ, -, hρ⟩ := exists_twisted_conj k (X ^ 2 - C s) q (by simp [hs]) (by simp [hq])
  exact ⟨ρ, sub_eq_zero.mp (by simpa using hρ)⟩

theorem quadratic_lift_of_simple_root_lift : SquareRootExtensionFromHensel := by
  intro exists_twisted_conj k K E _ _ _ _ _ _ _ _ φ f r s q hr hrf hφ hs hq
  obtain ⟨ρ, hρ⟩ := exists_power_series_square_root exists_twisted_conj s q hs hq
  let _ : Algebra K (LaurentSeries k) := φ.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := K) (A := LaurentSeries k)
    fun c => (φ.commutes c).symm
  have hmonic : (X ^ 2 - C f).Monic := monic_X_pow_sub_C f two_ne_zero
  have hint : IsIntegral K r := ⟨_, hmonic, by simp [hrf]⟩
  have hdvd : minpoly K r ∣ X ^ 2 - C f := minpoly.dvd K r (by simp [hrf])
  have hRoot5 : ∃ y : LaurentSeries k, aeval y (minpoly K r) = 0 := by
    by_cases hmem : r ∈ (algebraMap K E).range
    · obtain ⟨c, rfl⟩ := hmem
      exact ⟨φ c, by simp [minpoly.eq_X_sub_C, sub_eq_zero]; rfl⟩
    · refine ⟨ρ, ?_⟩
      rw [← eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic hdvd
        (by rw [natDegree_X_pow_sub_C]; exact (minpoly.two_le_natDegree_iff hint).mpr hmem)]
      have hfφ : algebraMap K (LaurentSeries k) f = φ f := rfl
      simp [hfφ, hφ, ← hρ]
  obtain ⟨y, hy⟩ := hRoot5
  let pb := PowerBasis.ofAdjoinSimpleEqTop hint hr
  let ψ := pb.lift y (by simpa [pb] using hy)
  exact ⟨ψ.restrictScalars k, ψ.commutes⟩

end ArithmeticResults.HyperellipticHeights
