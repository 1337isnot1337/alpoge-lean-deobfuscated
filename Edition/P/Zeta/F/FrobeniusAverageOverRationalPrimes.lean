/- Reading edition
Relates the averaged Frobenius value over a prime of an intermediate field to data indexed
by a rational prime and positive power, in a Galois extension over a number field.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.R.RelativeRationalGaloisTransfer
public import P.Zeta.F.FrobeniusPairCounting
public import P.Zeta.R.ResidueFieldPowerMatching

@[expose] public section

namespace ZetaTheory.LocalFactors

open NumberField IsDedekindDomain GaloisTowerTools

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem averageFrobeniusValue_over_rational_prime {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : 1 ≤ n) :
    averageFrobeniusValue (K := ℚ) (inducedFunction2 (fixingSubgroup3 K M) (pullbackClassFunction φ)) p n / n =
      ∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n),
        averageFrobeniusValue φ vj.1 vj.2 / vj.2 := by
  classical
  set X := frobeniusPrimePairs (K := ℚ) (L := M) p n with hLiftEq
  have hXFinite : X.Finite := finite_frobenius_pairs2 p n
  set H := fixingSubgroup3 K M
  let g : Gal(M/ℚ) → ℂ := fun σ => if h : σ ∈ H then pullbackClassFunction φ ⟨σ, h⟩ else 0
  set S := {vj : HeightOneSpectrum (𝓞 K) × ℕ |
    vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
      Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n} with hS4
  have hSFinite : S.Finite := by
    refine ((finite_primes_above5 K p).prod (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ n))).subset ?_
    rintro ⟨v, j⟩ ⟨hWitness, -, hN⟩
    refine ⟨hWitness, ?_⟩
    change j ≤ Ideal.absNorm p.asIdeal ^ n
    rw [← hN]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (two_le_place_absNorm v) j)
  have hA : ∑ᶠ x ∈ X, inducedFunction2 H (pullbackClassFunction φ) x.2 =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * ∑ᶠ x ∈ X, g x.2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hXFinite, finsum_mem_eq_finite_toFinset_sum _ hXFinite]
    have key : ∀ τ : Gal(M/ℚ), ∑ x ∈ hXFinite.toFinset, g (τ⁻¹ * x.2 * τ) =
        ∑ x ∈ hXFinite.toFinset, g x.2 := by
      intro τ
      refine Finset.sum_nbij'
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ), τ⁻¹ * x.2 * τ))
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ⁻¹), τ * x.2 * τ⁻¹))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        simpa using conj_mem2 hx τ⁻¹
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        exact conj_mem2 hx τ
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        rfl
    calc ∑ x ∈ hXFinite.toFinset, inducedFunction2 H (pullbackClassFunction φ) x.2
        = ∑ x ∈ hXFinite.toFinset, (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), g (τ⁻¹ * x.2 * τ) := rfl
      _ = (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), ∑ x ∈ hXFinite.toFinset, g (τ⁻¹ * x.2 * τ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Nat.card H : ℂ)⁻¹ * ∑ galoisElem : Gal(M/ℚ), ∑ x ∈ hXFinite.toFinset, g x.2 := by
        simp_rw [key]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hC : ∀ vj ∈ S, ((frobeniusPrimePairs (L := M) vj.1 vj.2).ncard : ℂ)⁻¹ * (vj.2 : ℂ)⁻¹ =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ := by
    rintro ⟨v, j⟩ ⟨hWitness, hj, hN⟩
    dsimp only at hWitness hj hN ⊢
    haveI := v.isPrime
    obtain ⟨Q, -, hQ, hQApprox2⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) v.asIdeal ⊥
      (Ideal.comap_bot_le_of_injective _ (RingOfIntegers.algebraMap.injective (K := K) (L := M)))
    have hComapEqV : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := hQApprox2
    have hQp : Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal := by
      rw [← algebraMap_ringOfIntegers_comp (K := K) (M := M), ← Ideal.comap_comap, hComapEqV, hWitness]
    have h1 := residue_card_pow_finrank_eq (K := K) (L := M) v j Q hQ hComapEqV
    have h2 := residue_card_pow_finrank_eq (K := ℚ) (L := M) p n Q hQ hQp
    rw [card_quot_eq_absNorm] at h1 h2
    rw [← hLiftEq] at h2
    set a := Ideal.absNorm p.asIdeal
    set b := Ideal.absNorm v.asIdeal
    set c := Nat.card (𝓞 M ⧸ Q)
    set A := (frobeniusPrimePairs (L := M) v j).ncard
    set x := X.ncard
    set relativeDegree := Module.finrank K M
    set d := Module.finrank ℚ M
    have ha : 2 ≤ a := two_le_place_absNorm p
    have hd : 0 < d := Module.finrank_pos
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h2
      have : 2 ^ d ≤ a ^ d := Nat.pow_le_pow_left ha d
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
    have key : n * x * relativeDegree = d * A * j := by
      apply Nat.pow_right_injective ha
      dsimp only
      calc a ^ (n * x * relativeDegree) = (a ^ n) ^ (x * relativeDegree) := by rw [← pow_mul, mul_assoc]
        _ = (b ^ relativeDegree) ^ (j * x) := by rw [← hN, ← pow_mul,    ← pow_mul]; ring_nf
        _ = (c ^ x) ^ (A * j) := by rw [h1, ← pow_mul, ←          pow_mul]; ring_nf
        _ = a ^ (d * A * j) := by rw [← h2, ← pow_mul, mul_assoc]
    have hRelativeDegreePos : 0 < relativeDegree := Module.finrank_pos
    have hANeZero : A ≠ 0 := by
      intro h0; rw [h0] at key; simp at key; omega
    have hj0 : j ≠ 0 := by omega
    rw [card_fixingSubgroup_eq_finrank2, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    have hComplexCastEq : (n : ℂ) * x * relativeDegree = d * A * j := by exact_mod_cast key
    have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have h3 : (relativeDegree : ℂ) ≠ 0 := by exact_mod_cast hRelativeDegreePos.ne'
    have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast hANeZero
    have h5 : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
    rw [← mul_inv, eq_comm, mul_inv_eq_iff_eq_mul₀ h1, mul_inv_eq_iff_eq_mul₀ h2, inv_mul_eq_iff_eq_mul₀ h3]
    rw [eq_comm, ← sub_eq_zero]
    have hAMulJNeZero : (A : ℂ) * j ≠ 0 := mul_ne_zero h4 h5
    field_simp
    linear_combination hComplexCastEq
  have hD : ∑ᶠ x ∈ X, g x.2 = ∑ᶠ vj ∈ S, ∑ᶠ y ∈ frobeniusPrimePairs (L := M) vj.1 vj.2, φ y.2 := by
    have hFibresFinite : ∀ vj : HeightOneSpectrum (𝓞 K) × ℕ,
        (frobeniusPrimePairs (L := M) vj.1 vj.2).Finite := fun vj => finite_frobenius_pairs2 _ _
    rw [finsum_mem_eq_finite_toFinset_sum _ hXFinite, finsum_mem_eq_finite_toFinset_sum _ hSFinite]
    rw [Finset.sum_congr rfl fun vj _ => finsum_mem_eq_finite_toFinset_sum _ (hFibresFinite vj)]
    rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun x => x.2 ∈ H)
      (fun x _ hx => by by_contra h; exact hx (dif_neg h))]
    symm
    refine Finset.sum_bij (fun z _ => (z.2.1, toRationalGal z.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz
      obtain ⟨⟨hWitness, -, hN⟩, hQ, hComapEqV, hf⟩ := hz
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨hQ, ?_, fun y => ?_⟩, toRationalGal_mem_fixing h⟩
      · change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal
        rw [← algebraMap_ringOfIntegers_comp (K := K) (M := M), ← Ideal.comap_comap, hComapEqV, hWitness]
      · rw [toRationalGal_smul, card_quot_eq_absNorm, ← hN, ← card_quot_eq_absNorm]
        exact hf y
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz ⟨⟨v', j'⟩, ⟨Q', h'⟩⟩ hz' he
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz hz'
      obtain ⟨⟨-, -, hN⟩, -, hComapEqV, -⟩ := hz
      obtain ⟨⟨-, -, hN'⟩, -, hQApprox2, -⟩ := hz'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hh : h = h' := AlgEquiv.ext fun y => congrArg (fun σ : Gal(M/ℚ) => σ y) he
      have hVEq : v = v' := HeightOneSpectrum.ext (hComapEqV.symm.trans hQApprox2)
      subst hh hVEq
      have hJEq : j = j' := Nat.pow_right_injective (two_le_place_absNorm v) (hN.trans hN'.symm)
      subst hJEq
      rfl
    · rintro ⟨Q, σ⟩ hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨⟨hQ, hQp, hf⟩, hσ⟩ := hx
      have hComapNeBot : Q.comap (algebraMap (𝓞 K) (𝓞 M)) ≠ ⊥ := by
        intro hbot
        apply p.ne_bot
        change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal at hQp
        rw [← hQp, ← algebraMap_ringOfIntegers_comp (K := K) (M := M), ← Ideal.comap_comap, hbot]
        exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective ℚ K)
      let v : HeightOneSpectrum (𝓞 K) := ⟨Q.comap (algebraMap (𝓞 K) (𝓞 M)), Ideal.IsPrime.comap _, hComapNeBot⟩
      have hvp : v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
        change (Q.comap _).comap _ = _
        rw [Ideal.comap_comap, algebraMap_ringOfIntegers_comp (K := K) (M := M)]
        exact hQp
      have hfix : ∀ z : 𝓞 K, z ^ (Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n) - z ∈ v.asIdeal := by
        intro z
        change algebraMap (𝓞 K) (𝓞 M) _ ∈ Q
        have h1 := hf (algebraMap (𝓞 K) (𝓞 M) z)
        have h2 : σ • algebraMap (𝓞 K) (𝓞 M) z = algebraMap (𝓞 K) (𝓞 M) z :=
          RingOfIntegers.ext (hσ (z : K))
        rw [h2] at h1
        rw [map_sub, map_pow, ← neg_sub]
        exact Q.neg_mem_iff.mpr h1
      obtain ⟨j, hj⟩ := exists_residue_power_of_frobenius_fix v p hvp n hfix
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rw [pow_zero, card_quot_eq_absNorm] at hj
          have h2 : 2 ≤ Ideal.absNorm p.asIdeal ^ n :=
            (two_le_place_absNorm p).trans (Nat.le_self_pow (by omega) _)
          omega
        · exact h0
      refine ⟨⟨(v, j), (Q, toRelativeGal ⟨σ, hσ⟩)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        refine ⟨⟨hvp, hj1, ?_⟩, hQ, rfl, fun y => ?_⟩
        · rw [← card_quot_eq_absNorm, ← card_quot_eq_absNorm]
          exact hj
        · rw [toRelativeGal_smul, hj]
          exact hf y
      · exact Prod.ext rfl (toRationalGal_toRelativeGal ⟨σ, hσ⟩)
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ -
      change φ h = (if h' : toRationalGal h ∈ H then pullbackClassFunction φ ⟨toRationalGal h, h'⟩ else 0)
      rw [dif_pos (toRationalGal_mem_fixing h)]
      exact (congrArg φ (toRelativeGal_toRationalGal h)).symm
  change averageFrobeniusValue (K := ℚ) (inducedFunction2 H (pullbackClassFunction φ)) p n / n = ∑ᶠ vj ∈ S, averageFrobeniusValue φ vj.1 vj.2 / vj.2
  have hR : ∑ᶠ vj ∈ S, averageFrobeniusValue φ vj.1 vj.2 / vj.2 = ∑ᶠ vj ∈ S,
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ∑ᶠ y ∈ frobeniusPrimePairs (L := M) vj.1 vj.2, φ y.2 := by
    refine finsum_mem_congr rfl fun vj hVjMem => ?_
    rw [← hC vj hVjMem, averageFrobeniusValue]
    ring
  rw [hR, ← mul_finsum_mem, ← hD, averageFrobeniusValue, hA]
  ring

end ZetaTheory.LocalFactors
