/- Reading edition
Given the scalar torsion bound hypothesis, a curve with integral j-invariant and scalar
Galois action on p-torsion forces p ≤ 144·[K:ℚ] + 1.
-/

module
public import P.Consequences.W.WeierstrassPointConstructionAndMapPart2

@[expose] public section

namespace ArithmeticResults

open Module NumberField IsDedekindDomain

theorem prime_le_of_scalar_torsion_action (hS : ScalarTorsionPrimeBound) {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime) (hj : IsIntegral ℤ (jInv2 W))
    (h : HasScalarTorsionGaloisAction W p) : p ≤ 144 * finrank ℚ K + 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := by
      rw [← (Ideal.liesOver_iff _ _).mp hQP]
      exact Ideal.subset_span rfl
    simpa using hmem
  have hQNeBot : Q ≠ ⊥ := by
    rintro rfl
    exact hp.ne_zero (by exact_mod_cast (Ideal.mem_bot.mp hpQ))
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ.isPrime, hQNeBot⟩
  have hJValLeOne : v.valuation K (jInv2 W) ≤ 1 := by
    have hIntegralJCoe : ((⟨jInv2 W, hj⟩ : 𝓞 K) : K) = jInv2 W := rfl
    rw [← hIntegralJCoe]
    exact v.valuation_le_one (K := K) (⟨jInv2 W, hj⟩ : 𝓞 K)
  exact hS K W p v hΔ hp hpQ hJValLeOne h

end ArithmeticResults
