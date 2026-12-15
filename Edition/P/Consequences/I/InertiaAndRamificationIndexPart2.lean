/- Reading edition
Relates membership in the ideal inertia group to a valuation criterion and applies it in a
finite Galois extension with a ramification index hypothesis.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem is_inertia_at_of_mem_inertia {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[F] L)) : IsInertiaAt2 w σ := by
  intro y hy
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer y hy
  have hmem : ∀ a : 𝓞 L, σ • a - a ∈ w.asIdeal := fun a => hσ a
  have hd' : d ∉ w.asIdeal := hd
  have hSigmaDNotMem : σ • d ∉ w.asIdeal := fun h => hd' (by simpa using sub_mem h (hmem d))
  have hSigmaAlg : ∀ a : 𝓞 L, σ (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L (σ • a) := fun a => rfl
  have hN : (σ y - y) * algebraMap (𝓞 L) L (σ • d * d) =
      algebraMap (𝓞 L) L (σ • n * d - n * σ • d) := by
    rw [map_mul, map_sub, map_mul, map_mul, ← hSigmaAlg, ← hSigmaAlg, ← hnd, map_mul σ]
    ring
  have hDiffMem : σ • n * d - n * σ • d ∈ w.asIdeal := by
    have : σ • n * d - n * σ • d = (σ • n - n) * d - n * (σ • d - d) := by ring
    rw [this]
    exact sub_mem (Ideal.mul_mem_right _ _ (hmem n)) (Ideal.mul_mem_left _ _ (hmem d))
  have hD : w.intValuation (σ • d * d) = 1 :=
    (w.intValuation_eq_one_iff_mem_primeCompl _).2
      (w.asIdeal.primeCompl.mul_mem hSigmaDNotMem hd')
  have hValEq := congrArg (w.valuation L) hN
  rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    hD, mul_one] at hValEq
  rw [hValEq]
  exact (w.intValuation_lt_one_iff_mem _).2 hDiffMem

theorem inertia_of_ramification_nondivisibility [FiniteDimensional F L] [IsGalois F L] {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (x : L)
    (hx : ¬ (relativeRamificationIndex (F := F) w : ℤ) ∣ projectiveVanishingOrder w x) :
    ∃ σ : L ≃ₐ[F] L, IsInertiaAt2 w σ ∧ σ x ≠ x := by
  by_contra! H
  apply hx
  let I := w.asIdeal.inertia (L ≃ₐ[F] L)
  let E : IntermediateField F L := FixedPoints.intermediateField I
  have hxE : x ∈ E := fun g => H g (is_inertia_at_of_mem_inertia g.2)
  obtain ⟨x', rfl⟩ : ∃ x' : E, algebraMap E L x' = x := ⟨⟨x, hxE⟩, rfl⟩
  let P := w.asIdeal
  let q : HeightOneSpectrum (𝓞 E) :=
    ⟨P.under (𝓞 E), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 E) w.ne_bot⟩
  have : w.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  have hLiesOver := HeightOneSpectrum.valuation_liesOver L q w x'
  rw [Ideal.ramificationIdx'_eq_ramificationIdx q.asIdeal w.asIdeal q.ne_bot] at hLiesOver
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have hF : Nat.card I = P.ramificationIdx (𝓞 F) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal P,
      Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P (L ≃ₐ[F] L)]
  have : NumberField E := inferInstance
  have : IsGaloisGroup I E L := IsGaloisGroup.subgroup (L ≃ₐ[F] L) F L I
  have : IsGaloisGroup I (𝓞 E) (𝓞 L) := IsGaloisGroup.of_isFractionRing I (𝓞 E) (𝓞 L) E L
  have hE : Nat.card (P.inertia I) = P.ramificationIdx (𝓞 E) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn q.asIdeal P,
      Ideal.ramificationIdxIn_eq_ramificationIdx q.asIdeal P I]
  have htop : P.inertia I = ⊤ := by
    ext σ
    simp only [Subgroup.mem_top, iff_true]
    exact fun a => σ.2 a
  have he : P.ramificationIdx (𝓞 E) = relativeRamificationIndex (F := F) w := by
    rw [← hE, htop, Subgroup.card_top, hF]
    rfl
  unfold projectiveVanishingOrder
  rw [← hLiesOver, WithZero.log_pow, he]
  exact dvd_neg.2 (dvd_mul_right _ _)

end ArithmeticResults
