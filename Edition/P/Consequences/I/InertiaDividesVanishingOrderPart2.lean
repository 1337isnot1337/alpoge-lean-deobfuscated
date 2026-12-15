/- Reading edition
For a subgroup of the inertia group fixing an element y, its order divides the projective
vanishing order of y at the prime.
-/

module
public import P.Consequences.L.LocalReductionAndInertiaDefinitionsPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem card_subgroup_dvd_vanishing_order (P : HeightOneSpectrum (𝓞 L))
    (H : Subgroup (L ≃ₐ[F] L)) (hH : H ≤ inertiaSubgroup2 F P) {y : L} (hy : ∀ σ ∈ H, σ y = y) :
    (Nat.card H : ℤ) ∣ projectiveVanishingOrder P y := by
  set K : IntermediateField F L := IntermediateField.fixedField H
  have hyMemK : y ∈ K := (IntermediateField.mem_fixedField_iff H y).mpr hy
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)), Ideal.comap_isPrime _ _,
      Ideal.IsIntegral.under_ne_bot (𝓞 K) P.ne_bot⟩
  have hLiesOver : P.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hValLiesOver := HeightOneSpectrum.valuation_liesOver L v P (⟨y, hyMemK⟩ : K)
  have hOrderRam : projectiveVanishingOrder P y =
      (v.asIdeal.ramificationIdx' P.asIdeal : ℤ) * projectiveVanishingOrder v (⟨y, hyMemK⟩ : K) := by
    change -WithZero.log (P.valuation L (algebraMap K L ⟨y, hyMemK⟩)) = _
    rw [← hValLiesOver, WithZero.log_pow, projectiveVanishingOrder, nsmul_eq_mul, mul_neg]
  have hcard : Nat.card (L ≃ₐ[K] L) = Nat.card H :=
    (Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv).symm
  have : IsGalois K L := IsGalois.of_card_aut_eq_finrank K L
    (hcard.trans (IntermediateField.finrank_fixedField_eq_card H).symm)
  have he : v.asIdeal.ramificationIdx' P.asIdeal = Nat.card H := by
    have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal (L ≃ₐ[K] L),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) v.asIdeal P.asIdeal]
    have htop : P.asIdeal.inertia (L ≃ₐ[K] L) = ⊤ := by
      refine eq_top_iff.mpr fun σ _ x => ?_
      have hσ : σ.restrictScalars F ∈ H := by
        rw [← IntermediateField.fixingSubgroup_fixedField H]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun z hz => σ.commutes ⟨z, hz⟩
      have h := ((hH hσ) (x : L) (P.valuation_le_one x)).1
      have h2 : algebraMap (𝓞 L) L (σ • x - x) = σ (x : L) - (x : L) := by
        rw [map_sub]
        rfl
      have h3 : P.valuation L (algebraMap (𝓞 L) L (σ • x - x)) < 1 := by
        rw [h2]
        exact h
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) P _).mp h3
    rw [htop, Subgroup.card_top, hcard]
  rw [hOrderRam, he]
  exact dvd_mul_right _ _

end ArithmeticResults
