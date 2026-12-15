/- Reading edition
Computes residue-field cardinalities, inertia divisibility criteria, and trivial-element
Frobenius pair counts to match each local term of the regular character Artin log series
with the upstairs prime-power sum.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.R.RelativeRationalGaloisTransfer
public import P.Zeta.F.FrobeniusPairCounting

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation.RegularFrobeniusLocalTerm

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem finite_quotient_heightOne (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) := by
  refine (Ideal.absNorm_ne_zero_iff v.asIdeal).1 ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

theorem two_le_card_quotient_heightOne (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  haveI := finite_quotient_heightOne v
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card

theorem absNorm_eq_card_quotient (I : Ideal (𝓞 F)) : Ideal.absNorm I = Nat.card (𝓞 F ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

section Galois

variable [IsGalois F E]

theorem card_quotient_eq_pow_inertiaDeg (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] :
    Nat.card (𝓞 E ⧸ Q) = Nat.card (𝓞 F ⧸ v.asIdeal) ^ v.asIdeal.inertiaDegIn (𝓞 E) := by
  have hnorm := Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := Q)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply] at hnorm
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(E/F), hnorm]

theorem pow_sub_mem_iff_inertiaDeg_dvd (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [hQ : Q.LiesOver v.asIdeal] (j : ℕ) :
    (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      v.asIdeal.inertiaDegIn (𝓞 E) ∣ j := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← hQ.over]; exact v.isMaximal)
  letI := Ideal.Quotient.field v.asIdeal
  letI := Ideal.Quotient.field Q
  haveI := finite_quotient_heightOne v
  have hLocal := two_le_card_quotient_heightOne v
  have hcard := card_quotient_eq_pow_inertiaDeg v Q
  haveI : Finite (𝓞 E ⧸ Q) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 E ⧸ Q) := Fintype.ofFinite _
  letI : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQ.over)
  haveI : Module.Finite (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  have hCardEq : Fintype.card (𝓞 F ⧸ v.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal) :=
    Nat.card_eq_fintype_card.symm
  have hrank : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) = v.asIdeal.inertiaDegIn (𝓞 E) := by
    have h := Module.card_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := 𝓞 E ⧸ Q)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard] at h
    exact (Nat.pow_right_injective hLocal h).symm
  have hiff : (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) ^ j = 1 := by
    rw [DFunLike.ext_iff]
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hCardEq,
      AlgEquiv.one_apply]
    constructor
    · intro h z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy := h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hy
      exact hy.symm
    · intro h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      exact (h _).symm
  rw [hiff, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hrank]

theorem ncard_frobeniusPairs_one_eq (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    {x ∈ frobeniusPrimePairs (L := E) v j | x.2 = 1}.ncard =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then (v.asIdeal.primesOver (𝓞 E)).ncard else 0 := by
  have hFilterEq : {x ∈ frobeniusPrimePairs (L := E) v j | x.2 = 1} =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        (fun Q => (Q, (1 : Gal(E/F)))) '' v.asIdeal.primesOver (𝓞 E) else ∅ := by
    ext ⟨Q, x⟩
    split_ifs with hf
    · constructor
      · rintro ⟨⟨hQ, hComapEqV, -⟩, hx⟩
        exact ⟨Q, ⟨hQ, ⟨hComapEqV.symm⟩⟩, by rw [show x = 1 from hx]⟩
      · rintro ⟨Q', ⟨hQ', hQOver⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨⟨hQ', hQOver.over.symm, fun y => ?_⟩, rfl⟩
        rw [one_smul]
        exact (pow_sub_mem_iff_inertiaDeg_dvd v Q' j).2 hf y
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨⟨hQ, hComapEqV, h⟩, hx⟩
      haveI := hQ
      haveI : Q.LiesOver v.asIdeal := ⟨hComapEqV.symm⟩
      refine hf ((pow_sub_mem_iff_inertiaDeg_dvd v Q j).1 fun y => ?_)
      have hy := h y
      rwa [show x = 1 from hx, one_smul] at hy
  rw [hFilterEq]
  split_ifs
  · exact Set.ncard_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  · exact Set.ncard_empty _

theorem ncard_frobeniusPrimePairs_eq (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (frobeniusPrimePairs (L := E) v j).ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard * v.asIdeal.ramificationIdxIn (𝓞 E) := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨⟨Q, hQ, hComapEqV⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  haveI := hQ
  haveI := hComapEqV
  have h1 := ZetaTheory.LocalFactors.GaloisTowerTools.residue_card_pow_finrank_eq v j Q hQ hComapEqV.over.symm
  have hPrimeDegreeFormula :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at hPrimeDegreeFormula
  rw [card_quotient_eq_pow_inertiaDeg v Q, ← pow_mul, ← hPrimeDegreeFormula] at h1
  have h2 := Nat.pow_right_injective (two_le_card_quotient_heightOne v) h1
  have hf : 0 < v.asIdeal.inertiaDegIn (𝓞 E) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hd : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
    rw [← hPrimeDegreeFormula, h0, mul_zero, mul_zero] at hd
    exact hd rfl
  exact Nat.eq_of_mul_eq_mul_left hf (by rw [← h2]; ring)

theorem ncard_heightOne_over_eq_primesOver (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}.ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard := by
  have hImageEq : HeightOneSpectrum.asIdeal ''
      {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal} =
      v.asIdeal.primesOver (𝓞 E) := by
    ext Q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨hw.symm⟩⟩
    · rintro ⟨hQ, hComapEqV⟩
      have hQNeBot : Q ≠ ⊥ := by
        intro h
        have hOver := hComapEqV.over
        rw [h] at hOver
        exact v.ne_bot (hOver.trans
          (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))))
      exact ⟨⟨Q, hQ, hQNeBot⟩, hComapEqV.over.symm, rfl⟩
  rw [← hImageEq, Set.ncard_image_of_injective _ fun a b h => HeightOneSpectrum.ext h]

theorem finsum_inv_exp_over_prime_eq (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    ∑ᶠ (primePow : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : primePow.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ primePow.2 ∧
          Ideal.absNorm primePow.1.asIdeal ^ primePow.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / primePow.2 =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        ((v.asIdeal.primesOver (𝓞 E)).ncard : ℂ) / ((j / v.asIdeal.inertiaDegIn (𝓞 E) : ℕ) : ℂ)
      else 0 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  set f := v.asIdeal.inertiaDegIn (𝓞 E) with hfDef
  set A := {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}
    with hADef2
  have hf : 0 < f := by
    obtain ⟨⟨Q, hQ, hComapEqV⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
    haveI := hQ
    haveI := hComapEqV
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := card_quotient_eq_pow_inertiaDeg v Q
    rw [← hfDef, h0, pow_zero] at h
    haveI : Q.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← hComapEqV.over]; exact v.isMaximal)
    letI := Ideal.Quotient.field Q
    haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [h]; exact one_ne_zero)
    exact absurd h (Finite.one_lt_card (α := 𝓞 E ⧸ Q)).ne'
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by rw [absNorm_eq_card_quotient]; exact two_le_card_quotient_heightOne v
  have hNormPowIff : ∀ w ∈ A, ∀ k : ℕ,
      Ideal.absNorm w.asIdeal ^ k = Ideal.absNorm v.asIdeal ^ j ↔ f * k = j := by
    intro w hw k
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨hw.symm⟩
    have hw' : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
      rw [absNorm_eq_card_quotient, absNorm_eq_card_quotient, card_quotient_eq_pow_inertiaDeg v w.asIdeal]
    rw [hw', ← pow_mul]
    exact (Nat.pow_right_injective h2).eq_iff
  have hAFinite : A.Finite := ZetaTheory.LocalFactors.GaloisTowerTools.finite_primes_above5 (K := F) E v
  have hS : {primePow : HeightOneSpectrum (𝓞 E) × ℕ |
      primePow.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ primePow.2 ∧
        Ideal.absNorm primePow.1.asIdeal ^ primePow.2 = Ideal.absNorm v.asIdeal ^ j} =
      if f ∣ j then (fun w => (w, j / f)) '' A else ∅ := by
    ext ⟨w, k⟩
    split_ifs with hfEq
    · constructor
      · rintro ⟨hw, -, hN⟩
        have hk := (hNormPowIff w hw k).1 hN
        refine ⟨w, hw, ?_⟩
        rw [← hk, Nat.mul_div_cancel_left k hf]
      · rintro ⟨w', hw', he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hw', Nat.div_pos (Nat.le_of_dvd (by omega) hfEq) hf,
          (hNormPowIff w' hw' _).2 (Nat.mul_div_cancel' hfEq)⟩
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨hw, -, hN⟩
      exact hfEq ⟨k, ((hNormPowIff w hw k).1 hN).symm⟩
  change ∑ᶠ primePow ∈ {primePow : HeightOneSpectrum (𝓞 E) × ℕ |
      primePow.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ primePow.2 ∧
        Ideal.absNorm primePow.1.asIdeal ^ primePow.2 = Ideal.absNorm v.asIdeal ^ j}, (1 : ℂ) / primePow.2 = _
  rw [hS]
  split_ifs with hfEq
  · rw [finsum_mem_image fun a _ b _ h => (Prod.mk.inj h).1,
      finsum_mem_eq_finite_toFinset_sum _ hAFinite]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A hAFinite, hADef2, ncard_heightOne_over_eq_primesOver,
      mul_one_div]
  · exact finsum_mem_empty

end Galois

open scoped Classical in
theorem averageFrob_regular_div_eq_sum [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    averageFrobeniusValue (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v j / j =
      ∑ᶠ (primePow : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : primePow.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ primePow.2 ∧
          Ideal.absNorm primePow.1.asIdeal ^ primePow.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / primePow.2 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  have hPrimeDegreeFormula := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at hPrimeDegreeFormula
  have hFinrankNe : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
  have hLocalCount := ZetaTheory.LocalFactors.GaloisTowerTools.finite_frobenius_pairs2 (L := E) v j
  have hnum : ∑ᶠ x ∈ frobeniusPrimePairs (L := E) v j,
      (if x.2 = 1 then (Module.finrank F E : ℂ) else 0) =
      (({x ∈ frobeniusPrimePairs (L := E) v j | x.2 = 1}.ncard : ℕ) : ℂ) * Module.finrank F E := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hLocalCount, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  unfold averageFrobeniusValue
  rw [hnum, ncard_frobeniusPairs_one_eq, ncard_frobeniusPrimePairs_eq, finsum_inv_exp_over_prime_eq v j hj, ← hPrimeDegreeFormula]
  split_ifs with hfEq
  · obtain ⟨t, rfl⟩ := hfEq
    have hg0 : (v.asIdeal.primesOver (𝓞 E)).ncard ≠ 0 := fun h => hFinrankNe (by rw [← hPrimeDegreeFormula, h, zero_mul])
    have he0 : v.asIdeal.ramificationIdxIn (𝓞 E) ≠ 0 := fun h =>
      hFinrankNe (by rw [← hPrimeDegreeFormula, h, zero_mul, mul_zero])
    have hInertiaNe : v.asIdeal.inertiaDegIn (𝓞 E) ≠ 0 := fun h =>
      hFinrankNe (by rw [← hPrimeDegreeFormula, h, mul_zero, mul_zero])
    have hTNeZero : t ≠ 0 := by
      rintro rfl
      simp at hj
    rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hInertiaNe)]
    push_cast
    field_simp
  · simp

end ZetaTheory.AuxiliaryInterpolation.RegularFrobeniusLocalTerm
