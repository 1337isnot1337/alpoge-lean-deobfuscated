/- Reading edition
Shows that primes of an extension lying above a finite set of base primes form a finite
set, and bounds a ramification-weighted sum over them using a finite cover by good
families.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart2
public import P.Consequences.R.RamificationSumOverPrimesAbovePart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem primes_above_finite_set_finite (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    {w : HeightOneSpectrum (𝓞 L) | ∃ v ∈ S, LiesAbovePrime2 w v}.Finite := by
  have hsub : {w : HeightOneSpectrum (𝓞 L) | ∃ v ∈ S, LiesAbovePrime2 w v} ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum (𝓞 L) |
        w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L))} := by
    rintro w ⟨v, hWitness, hw⟩
    refine Set.mem_biUnion hWitness ?_
    show w.asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    exact hw.ge
  exact (hS.biUnion fun v _ => Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot v.ne_bot)).subset hsub

theorem ramification_weighted_sum_bound_of_cover [FiniteDimensional F L] (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (m : ℕ) (γ c : ℝ) (hγ : 0 ≤ γ) (good : Fin m → HeightOneSpectrum (𝓞 L) → Prop)
    (hcover : ∀ w v, v ∈ S → LiesAbovePrime2 w v → ∃ k, good k w)
    (hSumBound46 : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, LiesAbovePrime2 w v
      then γ * relativeRamificationIndex (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ c) :
    γ * ((∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) ≤ m * c := by
  set G : Set (HeightOneSpectrum (𝓞 L)) := {w | ∃ v ∈ S, LiesAbovePrime2 w v} with hGEq2
  have hG : G.Finite := primes_above_finite_set_finite (F := F) S hS
  set T := hG.toFinset with hTDef
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  set g : Fin m → HeightOneSpectrum (𝓞 L) → ℝ := fun k w =>
    (if good k w ∧ ∃ v ∈ S, LiesAbovePrime2 w v then γ * relativeRamificationIndex (F := F) w else 0) *
      log (Ideal.absNorm w.asIdeal) with hg
  have hFinsumEq : ∀ k, ∑ᶠ w, g k w = ∑ w ∈ T, g k w := by
    intro k
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [hTDef, Set.Finite.coe_toFinset]
    by_contra hwG
    apply hw
    have hn : ¬ (good k w ∧ ∃ v ∈ S, LiesAbovePrime2 w v) := fun h => hwG h.2
    simp only [g]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), zero_mul]
  have hleft : ∑ᶠ (w : HeightOneSpectrum (𝓞 L)) (_ : ∃ v ∈ S, LiesAbovePrime2 w v),
      (relativeRamificationIndex (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
      ∑ w ∈ T, (relativeRamificationIndex (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal) :=
    finsum_mem_eq_finite_toFinset_sum _ hG
  have hTermBound : ∀ w ∈ T, γ * ((relativeRamificationIndex (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal)) ≤
      ∑ k, g k w := by
    intro w hw
    obtain ⟨v, hWitness, hwv⟩ : w ∈ G := hG.mem_toFinset.mp hw
    obtain ⟨k, hk⟩ := hcover w v hWitness hwv
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ g j w := by
      intro j _
      simp only [g]
      split_ifs
      · exact mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg _)) (log_natCast_nonneg _)
      · simp
    calc γ * ((relativeRamificationIndex (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal)) = g k w := by
          simp only [g]
          rw [ite_eq_left_of_eq_true _ _ (eq_true (And.intro hk ⟨v, hWitness, hwv⟩))]
          ring
      _ ≤ ∑ j, g j w := Finset.single_le_sum hnn (Finset.mem_univ k)
  rw [← finsum_ramification_over_finite_set (L := L) S hS, hleft, ← mul_div_assoc, Finset.mul_sum]
  calc (∑ w ∈ T, γ * ((relativeRamificationIndex (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal))) /
        (finrank ℚ L : ℝ)
      ≤ (∑ w ∈ T, ∑ k, g k w) / (finrank ℚ L : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hTermBound) hFinrankNonneg
    _ = ∑ k, (∑ᶠ w, g k w) / (finrank ℚ L : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
        simp only [hFinsumEq]
    _ ≤ ∑ _k : Fin m, c := Finset.sum_le_sum fun k _ => hSumBound46 k
    _ = m * c := by simp

end ArithmeticResults
