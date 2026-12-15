/- Reading edition
Proves that logarithmic differentials in a finitely generated function field over a number
field have integral coordinates after uniform scaling. Uses Gauss-type valuation rings and
comparison of valuations of powers.
-/

module

public import P.AbelianHeights.H.HeightAndThetaIdealStatements
public import P.AbelianHeights.K.KaehlerDifferentialDenominators

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain KaehlerDifferential

private theorem alternating_map_scaled_coeffs {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (S : Subring R) (β : R) (g : ℕ)
    (f : M [⋀^Fin g]→ₗ[R] N) (e : Fin g → M) (c : Fin g → Fin g → R)
    (hc : ∀ i j, c i j ∈ S) :
    ∃ a ∈ S, f (fun i => ∑ j, (β * c i j) • e j) = (β ^ g * a) • f e := by
  classical
  have key : ∀ r : Fin g → Fin g, ∃ a ∈ S,
      f (fun i => (β * c i (r i)) • e (r i)) = (β ^ g * a) • f e := by
    intro r
    have hSmulUniv := f.toMultilinearMap.map_smul_univ (fun i => β * c i (r i)) (fun i => e (r i))
    simp only [AlternatingMap.coe_multilinearMap] at hSmulUniv
    rw [hSmulUniv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases hr : Function.Injective r
    · let σ : Equiv.Perm (Fin g) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
      have he : (fun i => e (r i)) = e ∘ ⇑σ := rfl
      refine ⟨(∏ i, c i (r i)) * ((Equiv.Perm.sign σ : ℤ) : R),
        S.mul_mem (S.prod_mem fun i _ => hc _ _) (intCast_mem S _), ?_⟩
      rw [he, f.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul]
      congr 1
      ring
    · refine ⟨0, S.zero_mem, ?_⟩
      have hNonzero : ¬ Function.Injective (fun i => e (r i)) := fun h => hr fun i j hij => h (by
        simp only [hij])
      rw [f.map_eq_zero_of_not_injective _ hNonzero]
      simp
  choose a ha hfa2 using key
  refine ⟨∑ r, a r, S.sum_mem fun r _ => ha r, ?_⟩
  have hsum := f.toMultilinearMap.map_sum (fun i j => (β * c i j) • e j)
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  rw [hsum]
  simp_rw [hfa2, Finset.mul_sum, Finset.sum_smul]


private theorem exists_primitive_normalization {L' : Type} [Field L'] [NumberField L']
    (w' : HeightOneSpectrum (𝓞 L')) {g : ℕ} (r : MvPolynomial (Fin g) L') (hr : r ≠ 0) :
    ∃ c : L', c ≠ 0 ∧ (∀ m, w'.valuation L' (r.coeff m) ≤ w'.valuation L' c) ∧
      ∃ r' : MvPolynomial (Fin g) (w'.valuation L').valuationSubring,
        MvPolynomial.map (w'.valuation L').valuationSubring.subtype r' =
          MvPolynomial.C c⁻¹ * r ∧
        MvPolynomial.map (IsLocalRing.residue (w'.valuation L').valuationSubring) r' ≠ 0 := by
  classical
  set V := (w'.valuation L').valuationSubring
  obtain ⟨m0, hm0, hmax⟩ := r.support.exists_max_image (fun m => w'.valuation L' (r.coeff m))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hr))
  set c := r.coeff m0 with hcEq
  have hc : c ≠ 0 := MvPolynomial.mem_support_iff.1 hm0
  have hvc : 0 < w'.valuation L' c := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hc
  have hle : ∀ m, w'.valuation L' (r.coeff m) ≤ w'.valuation L' c := by
    intro m
    by_cases hm : m ∈ r.support
    · exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]; exact zero_le
  refine ⟨c, hc, hle, ?_⟩
  have hmem : MvPolynomial.C c⁻¹ * r ∈ Set.range (MvPolynomial.map V.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, hm⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨c⁻¹ * r.coeff m, (Valuation.mem_valuationSubring_iff _ _).2 ?_⟩, ?_⟩
    · rw [map_mul, map_inv₀]
      exact (inv_mul_le_one₀ hvc).2 (hle m)
    · show c⁻¹ * r.coeff m = a
      rw [hm, MvPolynomial.coeff_C_mul]
  obtain ⟨r', hr'⟩ := hmem
  refine ⟨r', hr', fun h0 => ?_⟩
  have h1 : r'.coeff m0 = 1 := by
    apply Subtype.ext
    have := congrArg (fun q => q.coeff m0) hr'
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← hcEq, inv_mul_cancel₀ hc] at this
    simpa using this
  have := congrArg (fun q => q.coeff m0) h0
  rw [MvPolynomial.coeff_map, h1, map_one] at this
  simp at this

private theorem exists_gauss_valuationSubring (L' K' : Type) [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] {g : ℕ} (x : Fin g → K') (hx : IsTranscendenceBasis L' x)
    (w' : HeightOneSpectrum (𝓞 L')) :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ P : MvPolynomial (Fin g) L',
        MvPolynomial.aeval x P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1) ∧
      ∀ f ∈ IntermediateField.adjoin L' (Set.range x), f ≠ 0 → ∃ c : L', c ≠ 0 ∧
        f / algebraMap L' K' c ∈ O ∧ algebraMap L' K' c / f ∈ O := by
  classical
  set V := (w'.valuation L').valuationSubring with hV
  let φ : MvPolynomial (Fin g) V →+* K' :=
    (MvPolynomial.aeval x).toRingHom.comp (MvPolynomial.map V.subtype)
  have hφ : ∀ p, φ p = MvPolynomial.aeval x (MvPolynomial.map V.subtype p) := fun p => rfl
  have hai : Function.Injective (MvPolynomial.aeval x : MvPolynomial (Fin g) L' →ₐ[L'] K') := hx.1
  have hPhiInj : Function.Injective φ :=
    hai.comp (MvPolynomial.map_injective _ Subtype.val_injective)
  let A : Subring K' := φ.range
  let e : MvPolynomial (Fin g) V ≃+* A := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => hPhiInj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let Q : Ideal (MvPolynomial (Fin g) V) := RingHom.ker (MvPolynomial.map (IsLocalRing.residue V))
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  let P : Ideal A := Q.comap (e.symm : A →+* MvPolynomial (Fin g) V)
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hPrimeIff : ∀ p, (⟨φ p, φ.mem_range_self p⟩ : A) ∈ P ↔ p ∈ Q := by
    intro p
    have : (⟨φ p, φ.mem_range_self p⟩ : A) = e p := rfl
    rw [this]
    simp [P]
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.ofPrime A P).exists_le_valuationSubring
  have hAB : ∀ a : A, (a : K') ∈ B := fun a => hle (LocalSubring.le_ofPrime A P a.2)
  have hInvMem : ∀ a : A, a ∉ P → (a : K')⁻¹ ∈ B := by
    intro a ha
    have hu : IsUnit (algebraMap A (LocalSubring.ofPrime A P).toSubring a) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ P a).2 ha
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu
    have hz' : (a : K') * (z : K') = 1 := congrArg Subtype.val hz
    rw [← eq_inv_of_mul_eq_one_right hz']
    exact hle z.2
  have hInvNotMem2 : ∀ a : A, a ∈ P → (a : K') ≠ 0 → (a : K')⁻¹ ∉ B := by
    intro a ha ha0 hinv
    have hu : IsUnit (Subring.inclusion hle
        (algebraMap A (LocalSubring.ofPrime A P).toSubring a)) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
    have hu' := isUnit_of_map_unit (Subring.inclusion hle) _ hu
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ P a).1 hu') ha
  have hConstEq : ∀ v : V, φ (MvPolynomial.C v) = algebraMap L' K' v := by
    intro v
    rw [hφ, MvPolynomial.map_C, MvPolynomial.aeval_C]
    rfl
  have hL : ∀ c : L', algebraMap L' K' c ∈ B ↔ w'.valuation L' c ≤ 1 := by
    intro c
    constructor
    · intro hc
      by_contra hgt
      rw [not_le] at hgt
      have hc0 : c ≠ 0 := by
        rintro rfl; simp at hgt
      have hd : w'.valuation L' c⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      let d : V := ⟨c⁻¹, hd⟩
      have hCMem : MvPolynomial.C d ∈ Q := by
        show MvPolynomial.map (IsLocalRing.residue V) (MvPolynomial.C d) = 0
        rw [MvPolynomial.map_C, (IsLocalRing.residue_eq_zero_iff _).2, map_zero]
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hdu
        obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hdu
        have hy' : c⁻¹ * (y : L') = 1 := congrArg Subtype.val hy
        have hyc : (y : L') = c := by
          rw [← inv_inv c]; exact eq_inv_of_mul_eq_one_right hy'
        have := (Valuation.mem_valuationSubring_iff _ _).1 y.2
        rw [hyc] at this
        exact absurd this (not_le.2 hgt)
      have ha := (hPrimeIff _).2 hCMem
      have hConstVal : ((⟨φ (MvPolynomial.C d), φ.mem_range_self _⟩ : A) : K') = algebraMap L' K' c⁻¹ :=
        hConstEq d
      refine hInvNotMem2 _ ha ?_ ?_
      · rw [hConstVal]; exact (map_ne_zero _).2 (inv_ne_zero hc0)
      · rw [hConstVal, map_inv₀, inv_inv]; exact hc
    · intro hc
      have h3 : algebraMap L' K' c =
          ((⟨φ (MvPolynomial.C ⟨c, hc⟩), φ.mem_range_self _⟩ : A) : K') := (hConstEq ⟨c, hc⟩).symm
      rw [h3]
      exact hAB _
  have hsplit : ∀ r : MvPolynomial (Fin g) L', r ≠ 0 → ∃ c : L', c ≠ 0 ∧
      (∀ m, w'.valuation L' (r.coeff m) ≤ w'.valuation L' c) ∧ ∃ r' : MvPolynomial (Fin g) V,
        r' ∉ Q ∧ φ r' ≠ 0 ∧ MvPolynomial.aeval x r = algebraMap L' K' c * φ r' := by
    intro r hr
    obtain ⟨c, hc, hCBound16, r', hrPrime, hrDecomp⟩ := exists_primitive_normalization w' r hr
    have hRNe10 : r' ≠ 0 := by rintro rfl; simp at hrDecomp
    refine ⟨c, hc, hCBound16, r', hrDecomp, fun h => hRNe10 (hPhiInj (h.trans (map_zero φ).symm)), ?_⟩
    rw [hφ, hrPrime, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc,
      map_one, one_mul]
  refine ⟨B, hL, fun p => ⟨fun hp d => ?_, fun hp => ?_⟩, fun f hf hSummable14 => ?_⟩
  · by_cases hp0 : p = 0
    · simp [hp0]
    obtain ⟨c, hc, hCBound16, r', hrPrimeAux, hRNe10, hpr⟩ := hsplit p hp0
    refine (hCBound16 d).trans ((hL c).1 ?_)
    have hinv := hInvMem ⟨φ r', φ.mem_range_self _⟩ (by rwa [hPrimeIff])
    have : algebraMap L' K' c = MvPolynomial.aeval x p * (φ r')⁻¹ := by
      rw [hpr, mul_assoc, mul_inv_cancel₀ hRNe10, mul_one]
    rw [this]
    exact mul_mem hp hinv
  · have hmem : p ∈ Set.range (MvPolynomial.map V.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro a ha
      obtain ⟨m, -, hm⟩ := MvPolynomial.mem_coeffs_iff.1 ha
      exact ⟨⟨p.coeff m, (Valuation.mem_valuationSubring_iff _ _).2 (hp m)⟩, hm.symm⟩
    obtain ⟨q, rfl⟩ := hmem
    exact hAB ⟨φ q, φ.mem_range_self q⟩
  · obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff L' x f).1 hf
    have hr0 : r ≠ 0 := by rintro rfl; simp at hSummable14
    have hs0 : s ≠ 0 := by rintro rfl; simp at hSummable14
    obtain ⟨cr, hUpper, -, r', hrPrimeAux, hRNe10, hCrSplit⟩ := hsplit r hr0
    obtain ⟨cs, hcs, -, s', hsPrimeAux, hsPrimeSign, hss⟩ := hsplit s hs0
    have hABr := hAB ⟨φ r', φ.mem_range_self _⟩
    have hsMem := hAB ⟨φ s', φ.mem_range_self _⟩
    have hrPrimeImage := hInvMem ⟨φ r', φ.mem_range_self _⟩ (by rwa [hPrimeIff])
    have hsInv := hInvMem ⟨φ s', φ.mem_range_self _⟩ (by rwa [hPrimeIff])
    have hCrNe : algebraMap L' K' cr ≠ 0 := (map_ne_zero _).2 hUpper
    have hcs' : algebraMap L' K' cs ≠ 0 := (map_ne_zero _).2 hcs
    refine ⟨cr / cs, div_ne_zero hUpper hcs, ?_, ?_⟩
    · have : MvPolynomial.aeval x r / MvPolynomial.aeval x s / algebraMap L' K' (cr / cs) =
          φ r' * (φ s')⁻¹ := by
        rw [hCrSplit, hss, map_div₀]; field_simp
      rw [this]; exact mul_mem hABr hsInv
    · have : algebraMap L' K' (cr / cs) / (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
          φ s' * (φ r')⁻¹ := by
        rw [hCrSplit, hss, map_div₀]; field_simp
      rw [this]; exact mul_mem hsMem hrPrimeImage

private theorem exists_pow_mul_valuation_le_one {L' : Type} [Field L'] [NumberField L']
    (w' : HeightOneSpectrum (𝓞 L')) (t : L') (hTNe5 : t ≠ 0) (ht : w'.valuation L' t < 1)
    (c : L') : ∃ k : ℕ, w'.valuation L' (t ^ k * c) ≤ 1 := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  have hvt : w'.valuation L' t ≠ 0 := (Valuation.ne_zero_iff _).2 hTNe5
  have hvc : w'.valuation L' c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 hvt
  obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.1 hvc
  refine ⟨(Multiplicative.toAdd b).toNat, ?_⟩
  have haLtOne : a < 1 := by
    rw [← ha] at ht
    exact_mod_cast ht
  rw [map_mul, map_pow, ← ha, ← hb, ← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_one,
    WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_mul, toAdd_pow, toAdd_one, nsmul_eq_mul]
  have hA : Multiplicative.toAdd a < 0 := by
    rw [← toAdd_one]
    exact Multiplicative.toAdd_lt.2 haLtOne
  have hB := Int.self_le_toNat (Multiplicative.toAdd b)
  nlinarith

private theorem exists_pow_mul_mem_of_algebraic {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') [Algebra.IsAlgebraic F K'] (s : K')
    (hF : ∀ f ∈ F, ∃ k : ℕ, s ^ k * f ∈ O) (hs : s ∈ O) (a : K') :
    ∃ k : ℕ, s ^ k * a ∈ O := by
  classical
  set p := minpoly F a with hpDef
  have hpMonic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
  choose kf hkf using fun i => hF _ (p.coeff i).2
  set k := ∑ i ∈ Finset.range (p.natDegree + 1), kf i with hkDef2
  have hmono : ∀ i ≤ p.natDegree, ∀ m, k ≤ m → s ^ m * ((p.coeff i : F) : K') ∈ O := by
    intro i hi m hm
    have hle : kf i ≤ m := le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (kf j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) hm
    have : s ^ m * ((p.coeff i : F) : K') = s ^ (m - kf i) * (s ^ kf i * ((p.coeff i : F) : K')) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [this]
    exact mul_mem (pow_mem hs _) (hkf i)
  set p' := (p.map (algebraMap F K')).scaleRoots (s ^ k) with hScale19
  have hDegMap : (p.map (algebraMap F K')).natDegree = p.natDegree := hpMonic.natDegree_map _
  have hpScaleMonic : p'.Monic := (Polynomial.monic_scaleRoots_iff _).2 (hpMonic.map _)
  have hCoeffMem15 : ∀ i, p'.coeff i ∈ O := by
    intro i
    rw [hScale19, Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hDegMap]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · have hm : k ≤ k * (p.natDegree - i) :=
        Nat.le_mul_of_pos_right k (Nat.sub_pos_of_lt hi)
      rw [← pow_mul, mul_comm]
      exact hmono i hi.le _ hm
    · subst hi
      rw [Nat.sub_self, pow_zero, mul_one, ← Polynomial.leadingCoeff, hpMonic.leadingCoeff]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      simp
  have hlift : p' ∈ Polynomial.lifts (algebraMap O K') :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hCoeffMem15 i⟩, rfl⟩
  obtain ⟨q, hqLift, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hpScaleMonic
  have hint : IsIntegral O (s ^ k * a) := by
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, hqLift, hScale19, Polynomial.scaleRoots_eval_mul,
      Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨k, hy ▸ y.2⟩

private theorem exists_equal_valuation_of_sum_zero {K : Type*} [Field K]
    (O : ValuationSubring K) {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K)
    (hsum : ∑ i, a i = 0) (hNonzero : ∃ i, a i ≠ 0) :
    ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ O.valuation (a i) = O.valuation (a j) := by
  obtain ⟨maxIdx, hi1⟩ := hNonzero
  obtain ⟨i0, -, hMax⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (a i))
    ⟨maxIdx, Finset.mem_univ _⟩
  have hpos : O.valuation (a i0) ≠ 0 := by
    intro h
    have h1 := hMax maxIdx (Finset.mem_univ _)
    rw [h, le_zero_iff, Valuation.zero_iff] at h1
    exact hi1 h1
  have ha0 : a i0 ≠ 0 := fun h => hpos (by simp [h])
  by_contra hcon
  push Not at hcon
  have hlt : ∀ j ∈ Finset.univ.erase i0, O.valuation (a j) < O.valuation (a i0) := fun j hj =>
    lt_of_le_of_ne (hMax j (Finset.mem_univ _))
      (fun h => hcon i0 j (Finset.ne_of_mem_erase hj).symm ha0 h.symm)
  have hSumErase : ∑ j ∈ Finset.univ.erase i0, a j = -a i0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum
    linear_combination hsum
  have h := Valuation.map_sum_lt O.valuation hpos hlt
  rw [hSumErase, Valuation.map_neg] at h
  exact lt_irrefl _ h

private theorem power_ratio_mem_of_valuation_eq {K : Type*} [Field K]
    (O : ValuationSubring K) {u p q : K} (hu : u ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) {n i j : ℕ}
    (hij : i < j) (hjn : j ≤ n) (hWitness : O.valuation (p * u ^ i) = O.valuation (q * u ^ j)) :
    u ^ n.factorial / (p / q) ^ (n.factorial / (j - i)) ∈ O ∧
      (p / q) ^ (n.factorial / (j - i)) / u ^ n.factorial ∈ O := by
  have hk : 0 < j - i := Nat.sub_pos_of_lt hij
  have hDvdFact : j - i ∣ n.factorial := Nat.dvd_factorial hk (by omega)
  have hui : O.valuation (u ^ i) ≠ 0 := by simp [hu]
  have hqValNe : O.valuation q ≠ 0 := by simp [hq]
  have hValPow : O.valuation (u ^ (j - i)) = O.valuation (p / q) := by
    have hj : u ^ j = u ^ i * u ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [map_mul, map_mul, hj, map_mul] at hWitness
    rw [map_div₀, eq_div_iff hqValNe]
    refine mul_right_cancel₀ hui ?_
    rw [hWitness]
    simp only [mul_comm, mul_left_comm]
  have hN : u ^ n.factorial = (u ^ (j - i)) ^ (n.factorial / (j - i)) := by
    rw [← pow_mul, Nat.mul_div_cancel' hDvdFact]
  have hValFact : O.valuation (u ^ n.factorial) = O.valuation ((p / q) ^ (n.factorial / (j - i))) := by
    rw [hN, map_pow, hValPow, ← map_pow]
  have hSummable14 : O.valuation ((p / q) ^ (n.factorial / (j - i))) ≠ 0 := by simp [hp, hq]
  constructor
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, hValFact, div_self hSummable14]
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, hValFact, div_self hSummable14]

private theorem exists_comparable_field_elem {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') [FiniteDimensional F K'] (u : K')
    (hu : u ≠ 0) : ∃ f ∈ F, f ≠ 0 ∧ u ^ (Module.finrank F K').factorial / f ∈ O ∧
      f / u ^ (Module.finrank F K').factorial ∈ O := by
  classical
  set n := Module.finrank F K'
  have hNotIndep : ¬ LinearIndependent F (fun i : Fin (n + 1) => u ^ (i : ℕ)) := by
    intro h
    have := h.fintype_card_le_finrank
    simp [n] at this
  obtain ⟨c, hc, maxIdx, hi1⟩ := Fintype.not_linearIndependent_iff.1 hNotIndep
  set a : Fin (n + 1) → K' := fun i => (c i : K') * u ^ (i : ℕ) with ha
  have hsum : ∑ i, a i = 0 := by
    simpa [a, Algebra.smul_def] using hc
  have hc0 : ∀ i, a i ≠ 0 → (c i : K') ≠ 0 := fun i h h0 => h (by simp [a, h0])
  have hNonzero : ∃ i, a i ≠ 0 :=
    ⟨maxIdx, mul_ne_zero (by exact_mod_cast hi1) (pow_ne_zero _ hu)⟩
  obtain ⟨i, j, hij, hai, hWitness⟩ := exists_equal_valuation_of_sum_zero O a hsum hNonzero
  have haj : a j ≠ 0 := by
    intro h
    rw [h, map_zero, Valuation.zero_iff] at hWitness
    exact hai hWitness
  have hci := hc0 i hai
  have hcj := hc0 j haj
  have hlt : (i : ℕ) < j ∨ (j : ℕ) < i := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hlt with h | h
  · refine ⟨((c i : K') / c j) ^ (n.factorial / ((j : ℕ) - i)),
      pow_mem (F.div_mem (c i).2 (c j).2) _, pow_ne_zero _ (div_ne_zero hci hcj), ?_⟩
    exact power_ratio_mem_of_valuation_eq O hu hci hcj h (Nat.lt_succ_iff.1 j.2) hWitness
  · refine ⟨((c j : K') / c i) ^ (n.factorial / ((i : ℕ) - j)),
      pow_mem (F.div_mem (c j).2 (c i).2) _, pow_ne_zero _ (div_ne_zero hcj hci), ?_⟩
    exact power_ratio_mem_of_valuation_eq O hu hcj hci h (Nat.lt_succ_iff.1 i.2) hWitness.symm


private theorem exists_valuation_dlog_coords (L' K' : Type) [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] (g : ℕ) (x : Fin g → K') (hx : IsTranscendenceBasis L' x)
    (hfg : (⊤ : IntermediateField L' K').FG) (w' : HeightOneSpectrum (𝓞 L')) (t : L')
    (hTNe5 : t ≠ 0) (ht : w'.valuation L' t < 1) :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ β : K', β ≠ 0 ∧ ∀ u : K'ˣ, ∃ c : Fin g → K', (∀ j, c j ∈ O) ∧
        (u : K')⁻¹ • D L' K' (u : K') = ∑ j, (β * c j) • D L' K' (x j) := by
  classical
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have hfin := finite_dimensional_adjoin_transcendence_basis L' K' x hx hfg
  set F := IntermediateField.adjoin L' (Set.range x) with hFDef
  have : Algebra.IsAlgebraic F K' := Algebra.IsAlgebraic.of_finite F K'
  obtain ⟨O, h1, hOProp, hunit⟩ := exists_gauss_valuationSubring L' K' x hx w'
  have hClearDenominators2 : ∀ f ∈ F, ∃ k : ℕ, algebraMap L' K' t ^ k * f ∈ O := by
    intro f hf
    by_cases h0 : f = 0
    · exact ⟨0, by simp [h0]⟩
    obtain ⟨c, hc0, hc1, -⟩ := hunit f hf h0
    obtain ⟨k, hk⟩ := exists_pow_mul_valuation_le_one w' t hTNe5 ht c
    refine ⟨k, ?_⟩
    have hCNe2 : algebraMap L' K' c ≠ 0 := (map_ne_zero _).2 hc0
    have : algebraMap L' K' t ^ k * f =
        algebraMap L' K' (t ^ k * c) * (f / algebraMap L' K' c) := by
      rw [map_mul, map_pow]
      field_simp
    rw [this]
    exact mul_mem ((h1 _).2 hk) hc1
  have htMem : algebraMap L' K' t ∈ O := (h1 t).2 ht.le
  refine ⟨O, h1, fun a => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_pow_mul_mem_of_algebraic O F _ hClearDenominators2 htMem a
    exact ⟨k, by rwa [map_pow]⟩
  obtain ⟨β, hβ, hD⟩ := kaehler_differential_bounded_denominator L' K' g x hx hfg w' O hOProp hunit
  set N := (Module.finrank F K').factorial with hNSpec
  have hN : (N : K') ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  refine ⟨β / N, div_ne_zero hβ hN, fun u => ?_⟩
  obtain ⟨f, hfMem, hSummable14, hu1, hu2⟩ := exists_comparable_field_elem O F (u : K') u.ne_zero
  obtain ⟨c, hc0, hc1, hcSpec⟩ := hunit f hfMem hSummable14
  have hCNe2 : algebraMap L' K' c ≠ 0 := (map_ne_zero _).2 hc0
  have hu0 : (u : K') ≠ 0 := u.ne_zero
  have huPowNe : (u : K') ^ N ≠ 0 := pow_ne_zero _ hu0
  set w := (u : K') ^ N / algebraMap L' K' c with hwDef
  have hw0 : w ≠ 0 := div_ne_zero huPowNe hCNe2
  have hw : w ∈ O := by
    have : w = (u : K') ^ N / f * (f / algebraMap L' K' c) := by
      rw [hwDef]; field_simp
    rw [this]; exact mul_mem hu1 hc1
  have hwInvMem : w⁻¹ ∈ O := by
    have : w⁻¹ = f / (u : K') ^ N * (algebraMap L' K' c / f) := by
      rw [hwDef]; field_simp
    rw [this]; exact mul_mem hu2 hcSpec
  obtain ⟨powAct, hcj, hDecomp⟩ := hD w hw
  refine ⟨fun j => w⁻¹ * powAct j, fun j => mul_mem hwInvMem (hcj j), ?_⟩
  have hDerivPow2 : D L' K' ((u : K') ^ N) = ((N : K') * (u : K') ^ (N - 1)) • D L' K' (u : K') := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K', smul_smul]
  have huPowEq : (u : K') ^ N = algebraMap L' K' c * w := by
    rw [hwDef]; field_simp
  have hDerivPow : D L' K' ((u : K') ^ N) = algebraMap L' K' c • D L' K' w := by
    rw [huPowEq, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  have hsplit : (u : K') ^ N = (u : K') ^ (N - 1) * u := by
    rw [← pow_succ]; congr 1; omega
  have huInvEq : (u : K')⁻¹ = ((N : K')⁻¹ * ((u : K') ^ N)⁻¹) * ((N : K') * (u : K') ^ (N - 1)) := by
    have h' : (u : K') ^ (N - 1) ≠ 0 := pow_ne_zero _ hu0
    rw [hsplit]; field_simp
  calc (u : K')⁻¹ • D L' K' (u : K')
      = ((N : K')⁻¹ * ((u : K') ^ N)⁻¹) • D L' K' ((u : K') ^ N) := by
        rw [hDerivPow2, smul_smul, ← huInvEq]
    _ = ((N : K')⁻¹ * w⁻¹) • D L' K' w := by
        rw [hDerivPow, smul_smul, huPowEq]
        congr 1
        field_simp
    _ = ∑ j, (β / N * (w⁻¹ * powAct j)) • D L' K' (x j) := by
        rw [hDecomp, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        congr 1
        field_simp
theorem log_lattice_normal_form : logLatticeNormalForm := by
  intro L' K' _ _ _ _ g x hx hfg w' t hTNe5 ht
  obtain ⟨O, h1, h2, β, hβ, hdl⟩ := exists_valuation_dlog_coords L' K' g x hx hfg w' t hTNe5 ht
  refine ⟨O, h1, h2, β ^ g, pow_ne_zero _ hβ, ?_⟩
  rintro c ω ⟨n, a, u, ha, rfl⟩
  choose cc hcc hdu using fun (m : Fin n) (i : Fin g) => hdl (u m i)
  have hLogForm : ∀ m, ∃ d ∈ O.toSubring,
      exteriorPower.ιMulti K' g (fun i => ((u m i : K')⁻¹) • D L' K' (u m i)) =
        (β ^ g * d) • exteriorPower.ιMulti K' g (fun j => D L' K' (x j)) := by
    intro m
    obtain ⟨d, hd, h⟩ := alternating_map_scaled_coeffs O.toSubring β g (exteriorPower.ιMulti K' g)
      (fun j => D L' K' (x j)) (cc m) (fun i j => hcc m i j)
    refine ⟨d, hd, ?_⟩
    rw [← h]
    congr 1
    funext i
    exact hdu m i
  choose d hd hVariance using hLogForm
  refine ⟨∑ m, a m * d m, O.toSubring.sum_mem fun m _ => O.toSubring.mul_mem (ha m) (hd m), ?_⟩
  simp_rw [hVariance, smul_smul, ← Finset.sum_smul, smul_smul]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end ArithmeticCore.AbelianHeights2
