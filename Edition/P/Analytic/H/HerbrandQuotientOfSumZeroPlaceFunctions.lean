/- Reading edition
For a cyclic extension, computes the Herbrand quotient of sum-zero integer functions on
infinite places, under the Galois permutation, as 2 to the number of ramified real places
divided by the degree.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.H.HerbrandQuotientShortExactSequence
import P.Analytic.H.HerbrandQuotientOfTrivialIntegers
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.P.PermutationModuleHerbrandQuotient

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

private theorem coe_restrict_end_pow_apply {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((restrictAddEnd φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih (restrictAddEnd φ H h x)

private theorem galoisPlacePerm_pow_apply (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (k : ℕ) (w : InfinitePlace M) :
    ((galoisPlacePerm K M σ) ^ k) w = (σ⁻¹ ^ k) • w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem herbrandQuotient_sumZero_infinitePlaces (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    hasFiniteTateCohomology (restrictAddEnd (permComposeEnd (galoisPlacePerm K M σ)) (sumZeroFunctions (InfinitePlace M))
        (permComposeEnd_preserves_sumZero _)) (Module.finrank K M) ∧
      herbrandQuotient (restrictAddEnd (permComposeEnd (galoisPlacePerm K M σ)) (sumZeroFunctions (InfinitePlace M))
        (permComposeEnd_preserves_sumZero _)) (Module.finrank K M) =
        (2 ^ (complexifiedRealPlaces K M).card : ℚ) / Module.finrank K M := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have hcard : Nat.card Gal(M/K) = Module.finrank K M := IsGalois.card_aut_eq_finrank K M
  have hFinrankPowEqOne : galoisPlacePerm K M σ ^ Module.finrank K M = 1 := by
    ext w
    rw [galoisPlacePerm_pow_apply, ← hcard, pow_card_eq_one', one_smul]
    rfl
  have hc : ∀ w : InfinitePlace M, (galoisPlacePerm K M σ w).comap (algebraMap K M) =
      w.comap (algebraMap K M) := fun w =>
    ((mem_orbit_iff (k := K)).mp (MulAction.mem_orbit w σ⁻¹)).symm
  have hsurj : Function.Surjective fun w : InfinitePlace M => w.comap (algebraMap K M) :=
    comap_surjective
  have hComapFiber : ∀ x y : InfinitePlace M, x.comap (algebraMap K M) = y.comap (algebraMap K M) →
      ∃ i : ℕ, (galoisPlacePerm K M σ ^ i) x = y := by
    intro x y hxy
    obtain ⟨g, hg⟩ := exists_smul_eq_of_comap_eq (k := K) hxy
    have hg' : g ∈ Submonoid.powers σ⁻¹ := by
      rw [mem_powers_iff_mem_zpowers, Subgroup.zpowers_inv]
      exact hσ g
    obtain ⟨i, hi⟩ := hg'
    subst hi
    exact ⟨i, by rw [galoisPlacePerm_pow_apply]; exact hg⟩
  obtain ⟨orbitData, hFinite, hOrbitProperty⟩ := herbrandQuotient_permutation_module (galoisPlacePerm K M σ) (Module.finrank K M) hn hFinrankPowEqOne
    (fun w => w.comap (algebraMap K M)) hc hsurj hComapFiber
  have hFinrankEq3 : herbrandQuotient (permComposeEnd (galoisPlacePerm K M σ)) (Module.finrank K M) =
      ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
        Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} := hOrbitProperty
  have hmem : ∀ b : InfinitePlace M → ℤ, b ∈ sumZeroFunctions (InfinitePlace M) ↔ ∑ x, b x = 0 :=
    fun b => Iff.rfl
  let eq_sum_homogeneous_parts : (InfinitePlace M → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun f => ∑ x, f x) fun a b => by simp [Finset.sum_add_distrib]
  have hMapEqSum : ∀ b, eq_sum_homogeneous_parts b = ∑ x, b x := fun b => rfl
  have hex := herbrandQuotient_mul_of_short_exact
    (restrictAddEnd (permComposeEnd (galoisPlacePerm K M σ)) (sumZeroFunctions (InfinitePlace M))
      (permComposeEnd_preserves_sumZero _)) (permComposeEnd (galoisPlacePerm K M σ)) (1 : AddMonoid.End ℤ)
    (Module.finrank K M) (sumZeroFunctions (InfinitePlace M)).subtype eq_sum_homogeneous_parts Subtype.val_injective
    (by
      intro k
      obtain ⟨w₀⟩ : Nonempty (InfinitePlace M) := inferInstance
      exact ⟨Pi.single w₀ k, by simp [hMapEqSum]⟩)
    (by
      intro b
      rw [hMapEqSum]
      constructor
      · intro hb
        exact ⟨⟨b, (hmem b).mpr hb⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact (hmem a).mp a.2)
    (fun a => rfl)
    (fun b => by
      show ∑ x, b (galoisPlacePerm K M σ x) = ∑ x, b x
      exact Equiv.sum_comp _ b)
    (by
      refine AddMonoidHom.ext fun a => Subtype.ext ?_
      have h := coe_restrict_end_pow_apply (permComposeEnd (galoisPlacePerm K M σ)) (sumZeroFunctions (InfinitePlace M))
        (permComposeEnd_preserves_sumZero _) (Module.finrank K M) a
      rw [orbitData] at h
      exact h)
    orbitData (one_pow _)
  obtain ⟨quotientWitness, hq⟩ := hex.2.2 hFinite (herbrandQuotient_trivial_int _ hn).1
  refine ⟨quotientWitness, ?_⟩
  rw [(herbrandQuotient_trivial_int _ hn).2, hFinrankEq3] at hq
  have key : ∀ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      if (v.IsReal ∧ ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v ∧ w.IsComplex)
      then 2 else 1 := by
    intro v
    obtain ⟨w, hw⟩ := hsurj v
    subst hw
    have hComapFiberCard : Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} =
        Nat.card (MulAction.orbit Gal(M/K) w) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w' => by rw [mem_orbit_iff (k := K), eq_comm])
    have hStabOrbitCardEqFinrank : Nat.card (MulAction.stabilizer Gal(M/K) w) *
        Nat.card (MulAction.orbit Gal(M/K) w) = Module.finrank K M := by
      rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, Subgroup.card_mul_index, hcard]
    have hst := card_stabilizer (k := K) (w := w)
    have hiff : (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
        w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) ↔
        IsRamified K w := by
      rw [isRamified_iff]
      constructor
      · rintro ⟨hr, w', hw', hc'⟩
        obtain ⟨g, rfl⟩ := exists_smul_eq_of_comap_eq (k := K) hw'.symm
        exact ⟨isComplex_smul_iff.mp hc', hr⟩
      · rintro ⟨hc', hr⟩
        exact ⟨hr, w, rfl, hc'⟩
    show ((Module.finrank K M : ℕ) : ℚ) / Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} = _
    rw [hComapFiberCard]
    by_cases hu : IsUnramified K w
    · have h1 : ¬ (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
          w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) :=
        fun h => (hiff.mp h) hu
      simp only [h1, reduceIte]
      simp only [hst, hu, reduceIte, one_mul] at hStabOrbitCardEqFinrank
      rw [hStabOrbitCardEqFinrank, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    · simp only [hiff.mpr hu, and_self, reduceIte]
      simp only [hst, hu, reduceIte] at hStabOrbitCardEqFinrank
      have h0 : (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        intro h0
        rw [h0] at hStabOrbitCardEqFinrank
        omega
      have h2 : ((Module.finrank K M : ℕ) : ℚ) = 2 * (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) := by
        exact_mod_cast hStabOrbitCardEqFinrank.symm
      rw [h2, mul_div_assoc, div_self h0, mul_one]
  have hPlaceProduct : ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      2 ^ (complexifiedRealPlaces K M).card := by
    rw [Finset.prod_congr rfl fun v _ => key v, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 1
    rw [← Finset.card_map (Function.Embedding.subtype fun v : InfinitePlace K => v.IsReal)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hr, hw⟩
      refine ⟨⟨v, hr⟩, ?_, rfl⟩
      simp only [complexifiedRealPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
    · rintro ⟨v', hv', rfl⟩
      simp only [complexifiedRealPlaces, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact ⟨v'.2, hv'⟩
  rw [hPlaceProduct] at hq
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), hq]

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
