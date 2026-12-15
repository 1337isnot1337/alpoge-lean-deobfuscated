/- Reading edition
Identifies valuation inertia with ideal inertia and proves that extending a number field
element multiplies its vanishing order by the inertia group cardinality in a Galois
extension.
-/

module
public import P.Consequences.L.LocalReductionAndInertiaDefinitionsPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField L] in
theorem exists_height_one_prime_over (v : HeightOneSpectrum (𝓞 F)) :
    ∃ P : HeightOneSpectrum (𝓞 L), P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal := by
  obtain ⟨Q, hQ, hQLies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, hQLies.over.symm⟩

omit [NumberField F] in
private theorem valuation_inertia_sub_lt_one (P : HeightOneSpectrum (𝓞 L))
    {σ : L ≃ₐ[F] L} (hσ : σ ∈ P.asIdeal.inertia (L ≃ₐ[F] L)) {y : L}
    (hy : P.valuation L y ≤ 1) : P.valuation L (σ y - y) < 1 := by
  have hint : ∀ x : 𝓞 L, P.valuation L (σ (x : L) - x) < 1 := by
    intro x
    have h := (P.valuation_lt_one_iff_mem (K := L) (σ • x - x)).2 (Ideal.mem_inertia.1 hσ x)
    exact h
  obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer y hy
  have hd : P.valuation L ((d : 𝓞 L) : L) = 1 :=
    (P.valuation_eq_one_iff_notMem (K := L)).2 d.prop
  have hValSigma : P.valuation L (σ ((d : 𝓞 L) : L)) = 1 := by
    have h : σ ((d : 𝓞 L) : L) = ((d : 𝓞 L) : L) + (σ ((d : 𝓞 L) : L) - (d : 𝓞 L)) := by ring
    rw [h, Valuation.map_add_eq_of_lt_left _ (by rw [hd]; exact hint _), hd]
  have hSigmaMulDen : σ y * σ ((d : 𝓞 L) : L) = σ ((n : 𝓞 L) : L) := by
    rw [← map_mul]
    exact congrArg σ hnd
  have key : (σ y - y) * σ ((d : 𝓞 L) : L) =
      (σ ((n : 𝓞 L) : L) - (n : 𝓞 L)) - y * (σ ((d : 𝓞 L) : L) - (d : 𝓞 L)) := by
    linear_combination hSigmaMulDen - hnd
  have hlt : P.valuation L ((σ y - y) * σ ((d : 𝓞 L) : L)) < 1 := by
    rw [key]
    refine Valuation.map_sub_lt _ (hint n) ?_
    rw [map_mul]
    calc P.valuation L y * P.valuation L (σ ((d : 𝓞 L) : L) - (d : 𝓞 L))
        ≤ 1 * P.valuation L (σ ((d : 𝓞 L) : L) - (d : 𝓞 L)) := by gcongr
      _ < 1 := by rw [one_mul]; exact hint d
  rwa [map_mul, hValSigma, mul_one] at hlt

omit [NumberField F] in
private theorem inertia_subgroup_eq_ideal_inertia (P : HeightOneSpectrum (𝓞 L)) :
    inertiaSubgroup2 F P = P.asIdeal.inertia (L ≃ₐ[F] L) := by
  ext σ
  refine ⟨fun hσ => Ideal.mem_inertia.2 fun x => ?_, fun hσ y hy =>
    ⟨valuation_inertia_sub_lt_one P hσ hy,
      valuation_inertia_sub_lt_one P (inv_mem hσ) hy⟩⟩
  rw [← P.valuation_lt_one_iff_mem (K := L)]
  exact (hσ (x : L) (P.valuation_le_one (K := L) x)).1

theorem vanishing_order_map_eq_card_inertia_mul [IsGalois F L] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L))
    (hComap5 : P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) (r : F) :
    projectiveVanishingOrder P (algebraMap F L r) = Nat.card (inertiaSubgroup2 F P) * projectiveVanishingOrder v r := by
  have : P.asIdeal.LiesOver v.asIdeal := ⟨hComap5.symm⟩
  have hValMap :
      projectiveVanishingOrder P (algebraMap F L r) = (v.asIdeal.ramificationIdx' P.asIdeal : ℤ) * projectiveVanishingOrder v r := by
    simp only [projectiveVanishingOrder, ← HeightOneSpectrum.valuation_liesOver L v P r, WithZero.log_pow,
      nsmul_eq_mul, mul_neg]
  rw [hValMap, inertia_subgroup_eq_ideal_inertia, Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal P.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal (L ≃ₐ[F] L),
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot]

end ArithmeticResults
