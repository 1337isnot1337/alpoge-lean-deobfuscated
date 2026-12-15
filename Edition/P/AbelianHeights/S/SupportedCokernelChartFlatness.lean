/- Reading edition
Shows that the degree d supported Laurent cokernel of a graded complex is flat, by
identifying supported cokernel vectors with vectors over localized chart rings of the
quotient by 𝔞.
-/

module
public import P.AbelianHeights.S.SupportedCokernelStatements
public import P.AbelianHeights.L.LaurentSupportAndDegreeProjections
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial GradedFreeComplex LaurentSupport

variable {ι B : Type*} [CommRing B]

section Ring

variable [DecidableEq ι] [Fintype ι]

private def indicatorExponent (J : Finset ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private def finsetMonomial (J : Finset ι) : MvPolynomial ι B := monomial (indicatorExponent J) 1

private theorem indicatorMonomial_pow (J : Finset ι) (N : ℕ) :
    (finsetMonomial J : MvPolynomial ι B) ^ N = monomial (N • indicatorExponent J) 1 := by
  rw [finsetMonomial, monomial_pow, one_pow]

private theorem toLaurent_indicatorMonomial_pow (J : Finset ι) (N : ℕ) :
    toLaurent2 ι B (finsetMonomial J ^ N) = AddMonoidAlgebra.single (blockShift J N) 1 := by
  rw [indicatorMonomial_pow, toLaurent_monomial]
  congr 1
  funext i
  by_cases hi : i ∈ J <;> simp [expToInt, indicatorExponent, blockShift, hi]

private theorem X_dvd_indicatorMonomial {J : Finset ι} {i : ι} (hi : i ∈ J) :
    X i ∣ (finsetMonomial J : MvPolynomial ι B) :=
  X_dvd_monomial.2 (Or.inr (by simp [indicatorExponent, hi]))

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) (J : Finset ι)

private abbrev LocalizedAtX := Localization.Away (Ideal.Quotient.mk 𝔞 (X c))

private abbrev LocalizedQuotientRing := Localization.Away
  (algebraMap (MvPolynomial ι B ⧸ 𝔞) (LocalizedAtX 𝔞 c) (Ideal.Quotient.mk 𝔞 (finsetMonomial J)))

private def chartMap2 : MvPolynomial ι B →ₐ[B] LocalizedQuotientRing 𝔞 c J :=
  (IsScalarTower.toAlgHom B (LocalizedAtX 𝔞 c) (LocalizedQuotientRing 𝔞 c J)).comp
    ((IsScalarTower.toAlgHom B (MvPolynomial ι B ⧸ 𝔞) (LocalizedAtX 𝔞 c)).comp
      (Ideal.Quotient.mkₐ B 𝔞))

private theorem chartMap_apply (p : MvPolynomial ι B) :
    chartMap2 𝔞 c J p = algebraMap (LocalizedAtX 𝔞 c) (LocalizedQuotientRing 𝔞 c J)
      (algebraMap (MvPolynomial ι B ⧸ 𝔞) (LocalizedAtX 𝔞 c) (Ideal.Quotient.mk 𝔞 p)) :=
  rfl

variable {J} in
private theorem isUnit_chartMap_X {i : ι} (hi : i ∈ J) : IsUnit (chartMap2 𝔞 c J (X i)) := by
  refine isUnit_of_dvd_unit (map_dvd _ (X_dvd_indicatorMonomial hi)) ?_
  rw [chartMap_apply]
  exact IsLocalization.Away.algebraMap_isUnit _

private def laurentMonomialEval (a : ι → ℤ) : LocalizedQuotientRing 𝔞 c J :=
  ∏ i, if h : i ∈ J then ↑((isUnit_chartMap_X 𝔞 c h).unit ^ a i)
    else chartMap2 𝔞 c J (X i) ^ (a i).toNat

private theorem laurentMonomialEval_zero : laurentMonomialEval 𝔞 c J 0 = 1 := by
  simp [laurentMonomialEval]

variable {J} in
private theorem laurentMonomialEval_add {a b : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (hb : ∀ i ∉ J, 0 ≤ b i) :
    laurentMonomialEval 𝔞 c J (a + b) = laurentMonomialEval 𝔞 c J a * laurentMonomialEval 𝔞 c J b := by
  rw [laurentMonomialEval, laurentMonomialEval, laurentMonomialEval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, zpow_add]
  · simp only [h, dite_false, Pi.add_apply, Int.toNat_add (ha i h) (hb i h), pow_add]

variable {J} in
private theorem laurentMonomialEval_neg_mul_self {a : ι → ℤ} (ha : ∀ i ∉ J, a i = 0) :
    laurentMonomialEval 𝔞 c J (-a) * laurentMonomialEval 𝔞 c J a = 1 := by
  rw [← laurentMonomialEval_add _ _ (fun i hi => by simp [ha i hi]) (fun i hi => (ha i hi).ge),
    neg_add_cancel, laurentMonomialEval_zero]

private theorem laurentMonomialEval_toLaurent (d : ι →₀ ℕ) :
    laurentMonomialEval 𝔞 c J (expToInt ι d) = chartMap2 𝔞 c J (monomial d 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    laurentMonomialEval]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, expToInt]
  · simp [h, expToInt]

private def laurentEval : LaurentRing ι B →ₗ[B] LocalizedQuotientRing 𝔞 c J :=
  Finsupp.linearCombination B (laurentMonomialEval 𝔞 c J) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap

private theorem laurentEval_apply (f : LaurentRing ι B) :
    laurentEval 𝔞 c J f = f.coeff.sum fun a r => r • laurentMonomialEval 𝔞 c J a := by
  simp [laurentEval, Finsupp.linearCombination_apply]

private theorem laurentEval_single (a : ι → ℤ) (r : B) :
    laurentEval 𝔞 c J (AddMonoidAlgebra.single a r) = r • laurentMonomialEval 𝔞 c J a := by
  simp [laurentEval]

variable {J} in
private theorem laurentEval_mul_of_supported {f g : LaurentRing ι B} (hf : NonnegExponentsOutside J f) (hg : NonnegExponentsOutside J g) :
    laurentEval 𝔞 c J (f * g) = laurentEval 𝔞 c J f * laurentEval 𝔞 c J g := by
  rw [AddMonoidAlgebra.mul_def, map_finsuppSum, laurentEval_apply, laurentEval_apply,
    Finsupp.sum_mul]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [laurentEval_single, laurentMonomialEval_add _ _ (fun i hi => hf a ha i hi)
    (fun i hi => hg b hb i hi), smul_mul_smul_comm]

private theorem laurentEval_toLaurent (p : MvPolynomial ι B) :
    laurentEval 𝔞 c J (toLaurent2 ι B p) = chartMap2 𝔞 c J p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [toLaurent_monomial, laurentEval_single, laurentMonomialEval_toLaurent, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {J} in
private theorem laurentEval_single_mul_toLaurent {a : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (p : MvPolynomial ι B) :
    laurentEval 𝔞 c J (AddMonoidAlgebra.single a 1 * toLaurent2 ι B p) =
      laurentMonomialEval 𝔞 c J a * chartMap2 𝔞 c J p := by
  rw [laurentEval_mul_of_supported _ _ (supportedOn_single ha 1) (nonnegExponentsOutside_toLaurent J p), laurentEval_single,
    one_smul, laurentEval_toLaurent]

end Ring

section PrimeSplitting

variable [DecidableEq ι] [Fintype ι] (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) {J : Finset ι}

private theorem exists_pow_mul_mem_of_localize_eq_zero (hc : c ∈ J) {q : MvPolynomial ι B}
    (hq : chartMap2 𝔞 c J q = 0) : ∃ K : ℕ, finsetMonomial J ^ K * q ∈ 𝔞 := by
  rw [chartMap_apply, IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap
    (MvPolynomial ι B ⧸ 𝔞) (LocalizedAtX 𝔞 c) (Ideal.Quotient.mk 𝔞 (finsetMonomial J))))] at hq
  obtain ⟨⟨_, hm⟩, hqEq⟩ := hq
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  have hn : algebraMap (MvPolynomial ι B ⧸ 𝔞) (LocalizedAtX 𝔞 c)
      (Ideal.Quotient.mk 𝔞 (finsetMonomial J ^ n * q)) = 0 := by
    rwa [map_mul, map_pow, map_mul, map_pow]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk 𝔞 (X c)))] at hn
  obtain ⟨⟨_, hk⟩, hnEq⟩ := hn
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hk
  have hMemIdeal3 : X c ^ k * (finsetMonomial J ^ n * q) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact hnEq
  obtain ⟨t, ht⟩ := pow_dvd_pow_of_dvd (X_dvd_indicatorMonomial (B := B) hc) k
  refine ⟨k + n, ?_⟩
  have : finsetMonomial J ^ (k + n) * q = t * (X c ^ k * (finsetMonomial J ^ n * q)) := by
    rw [pow_add, ht]
    ring
  rw [this]
  exact 𝔞.mul_mem_left t hMemIdeal3

private theorem exists_supported_preimage (hc : c ∈ J) (y : LocalizedQuotientRing 𝔞 c J) :
    ∃ f, NonnegExponentsOutside J f ∧ laurentEval 𝔞 c J f = y := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap (MvPolynomial ι B ⧸ 𝔞)
    (LocalizedAtX 𝔞 c) (Ideal.Quotient.mk 𝔞 (finsetMonomial J))) y
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk 𝔞 (X c)) a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  set b : ι →₀ ℕ := n • indicatorExponent J + Finsupp.single c m
  have hb : ∀ i ∉ J, expToInt ι b i = 0 := fun i hi => by
    have hci : c ≠ i := fun h => hi (h ▸ hc)
    simp [expToInt, b, indicatorExponent, hi, hci]
  have hMonomialEq : (monomial b 1 : MvPolynomial ι B) = finsetMonomial J ^ n * X c ^ m := by
    rw [indicatorMonomial_pow, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hy : y * chartMap2 𝔞 c J (monomial b 1) = chartMap2 𝔞 c J q := by
    rw [hMonomialEq, map_mul, map_pow, map_pow, chartMap_apply, chartMap_apply, ← mul_assoc, ha,
      ← map_pow, ← map_mul, hr, chartMap_apply]
  refine ⟨AddMonoidAlgebra.single (-expToInt ι b) 1 * toLaurent2 ι B q,
    supportedOn_single_mul (fun i hi => by simp [hb i hi]) (nonnegExponentsOutside_toLaurent J q), ?_⟩
  rw [laurentEval_single_mul_toLaurent _ _ (fun i hi => by simp [hb i hi]), ← hy,
    ← laurentMonomialEval_toLaurent, mul_left_comm, laurentMonomialEval_neg_mul_self _ _ hb, mul_one]

end PrimeSplitting

section Complex

variable [DecidableEq ι] [Fintype ι] (C : GradedFreeComplex ι B) (J : Finset ι)

private def supportedVectors (n : ℕ) : Submodule B (Fin n → LaurentRing ι B) :=
  Submodule.pi Set.univ fun _ => supportedSubmodule J

omit [DecidableEq ι] [Fintype ι] in
private theorem mem_supportedVectors_iff {J : Finset ι} {n : ℕ} {v : Fin n → LaurentRing ι B} :
    v ∈ supportedVectors J n ↔ ∀ l, NonnegExponentsOutside J (v l) := by
  simp [supportedVectors, Submodule.mem_pi, mem_supportedSubmodule_iff]

private abbrev laurentDiffZero :
    (Fin (C.rank 1) → LaurentRing ι B) →ₗ[B] (Fin (C.rank 0) → LaurentRing ι B) :=
  (Matrix.mulVecLin ((C.diff 0).map (toLaurent2 ι B))).restrictScalars B

private abbrev SupportedCokernel :=
  supportedVectors J (C.rank 0) ⧸ (Submodule.map (laurentDiffZero C) (supportedVectors J (C.rank 1))).comap
    (supportedVectors J (C.rank 0)).subtype

omit [DecidableEq ι] [Fintype ι] in
private theorem laurentDiffZero_smul_toLaurent (s : LaurentRing ι B)
    (p : Fin (C.rank 1) → MvPolynomial ι B) :
    laurentDiffZero C (s • (toLaurent2 ι B ∘ p)) = s • (toLaurent2 ι B ∘ (C.diff 0).mulVec p) := by
  funext k
  simp [RingHom.map_mulVec]

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι)

private abbrev chartEvalVector :
    (Fin (C.rank 0) → LaurentRing ι B) →ₗ[B] (Fin (C.rank 0) → LocalizedQuotientRing 𝔞 c J) :=
  LinearMap.compLeft (laurentEval 𝔞 c J) _

variable {C J 𝔞 c}

private theorem chartEvalVector_diff_eq_zero
    (hSpanIff2 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {w : Fin (C.rank 1) → LaurentRing ι B} (hw : ∀ l, NonnegExponentsOutside J (w l)) :
    chartEvalVector C J 𝔞 c (laurentDiffZero C w) = 0 := by
  obtain ⟨N, p, rfl⟩ := exists_common_shift_of_supportedOn w hw
  have hmem := (hSpanIff2 _).1 ⟨p, rfl⟩
  funext k
  rw [laurentDiffZero_smul_toLaurent]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  rw [laurentEval_single_mul_toLaurent _ _ (neg_blockShift_nonneg_off _), chartMap_apply,
    Ideal.Quotient.eq_zero_iff_mem.2 (hmem k), map_zero, map_zero, mul_zero]

private theorem exists_supported_lift_of_eval_zero (hc : c ∈ J)
    (hSpanIff2 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {v : Fin (C.rank 0) → LaurentRing ι B} (hWitness : ∀ k, NonnegExponentsOutside J (v k))
    (h0 : chartEvalVector C J 𝔞 c v = 0) : ∃ w, (∀ l, NonnegExponentsOutside J (w l)) ∧ laurentDiffZero C w = v := by
  obtain ⟨N, p, rfl⟩ := exists_common_shift_of_supportedOn v hWitness
  have hp : ∀ k, chartMap2 𝔞 c J (p k) = 0 := fun k => by
    have h := congrFun h0 k
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [laurentEval_single_mul_toLaurent _ _ (neg_blockShift_nonneg_off _)] at h
    have hu := laurentMonomialEval_neg_mul_self 𝔞 c (J := J) (a := blockShift J N)
      (fun i hi => by simp [blockShift, hi])
    calc chartMap2 𝔞 c J (p k)
        = laurentMonomialEval 𝔞 c J (blockShift J N) *
          (laurentMonomialEval 𝔞 c J (-blockShift J N) * chartMap2 𝔞 c J (p k)) := by
          rw [← mul_assoc, mul_comm (laurentMonomialEval _ _ _ (blockShift J N)), hu, one_mul]
      _ = 0 := by rw [h, mul_zero]
  choose K hK using fun k => exists_pow_mul_mem_of_localize_eq_zero 𝔞 c hc (hp k)
  set K' := ∑ k, K k
  have hK' : ∀ k, ((finsetMonomial J : MvPolynomial ι B) ^ K' • p) k ∈ 𝔞 := fun k => by
    have hle : K k ≤ K' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [Pi.smul_apply, smul_eq_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact 𝔞.mul_mem_left _ (hK k)
  obtain ⟨u, hu⟩ := (hSpanIff2 _).2 hK'
  refine ⟨AddMonoidAlgebra.single (-blockShift J ↑(N + K')) (1 : B) • (toLaurent2 ι B ∘ u),
    fun l => supportedOn_single_mul (neg_blockShift_nonneg_off _) (nonnegExponentsOutside_toLaurent J _), ?_⟩
  have he : -blockShift J ↑(N + K') + blockShift J ↑K' = -blockShift J N := by
    funext i
    simp only [blockShift, Pi.add_apply, Pi.neg_apply]
    split_ifs <;> push_cast; ring
  rw [laurentDiffZero_smul_toLaurent, hu]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul,
    toLaurent_indicatorMonomial_pow, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, he]

private def quotientToLocalization
    (hSpanIff2 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    SupportedCokernel C J →ₗ[B] (Fin (C.rank 0) → LocalizedQuotientRing 𝔞 c J) :=
  Submodule.liftQ _ (chartEvalVector C J 𝔞 c ∘ₗ (supportedVectors J (C.rank 0)).subtype) (by
    rintro ⟨v, hWitness⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change laurentDiffZero C w = v at hwv
    rw [LinearMap.mem_ker]
    change chartEvalVector C J 𝔞 c v = 0
    rw [← hwv]
    exact chartEvalVector_diff_eq_zero hSpanIff2 (mem_supportedVectors_iff.1 hw))

private theorem cokernelEval_bijective (hc : c ∈ J)
    (hSpanIff2 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    Function.Bijective (quotientToLocalization (J := J) (c := c) hSpanIff2) := by
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_), fun y => ?_⟩
  · rintro ⟨v, hWitness⟩ h0
    obtain ⟨w, hw, hwv⟩ :=
      exists_supported_lift_of_eval_zero hc hSpanIff2 (mem_supportedVectors_iff.1 hWitness) (LinearMap.mem_ker.1 h0)
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨w, mem_supportedVectors_iff.2 hw, hwv⟩)
  · choose f hf using fun k => exists_supported_preimage 𝔞 c hc (y k)
    refine ⟨Submodule.Quotient.mk ⟨f, mem_supportedVectors_iff.2 fun k => (hf k).1⟩, ?_⟩
    funext k
    exact (hf k).2

omit [DecidableEq ι] [Fintype ι] in
private theorem flat_supportedCokernel [Finite ι] (hc : c ∈ J)
    (hSpanIff2 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    [Module.Flat B (LocalizedAtX 𝔞 c)] : Module.Flat B (SupportedCokernel C J) := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Flat B (Fin (C.rank 0) → LocalizedQuotientRing 𝔞 c J) := Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype B (Fin (C.rank 0)) fun _ => LocalizedQuotientRing 𝔞 c J).symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ (cokernelEval_bijective hc hSpanIff2))

end Complex

section Retract

variable [Fintype ι] (C : GradedFreeComplex ι B) (J : Finset ι) (d : ℤ)

private def projectGraded (k : ℕ) :
    (Fin (C.rank k) → LaurentRing ι B) →ₗ[B] (Fin (C.rank k) → LaurentRing ι B) :=
  LinearMap.pi fun l => degreeProjection (d - C.twist k l) ∘ₗ LinearMap.proj l

private theorem projectGraded_mem {k : ℕ} {v : Fin (C.rank k) → LaurentRing ι B}
    (hWitness : ∀ l, NonnegExponentsOutside J (v l)) : projectGraded C d k v ∈ C.supportedGradedPiece k J d :=
  fun l => ⟨supportedOn_degreeProjection _ (hWitness l), isHomogeneous_iff_mem_degreeSubmodule.2 (degreeProjection_mem _ _)⟩

private theorem projectGraded_of_mem {k : ℕ} {v : Fin (C.rank k) → LaurentRing ι B}
    (hWitness : v ∈ C.supportedGradedPiece k J d) : projectGraded C d k v = v :=
  funext fun l => degreeProjection_of_mem (isHomogeneous_iff_mem_degreeSubmodule.1 (hWitness l).2)

private theorem gradedSupported_le_supported (k : ℕ) :
    C.supportedGradedPiece k J d ≤ supportedVectors J (C.rank k) :=
  fun _ hWitness => mem_supportedVectors_iff.2 fun l => (hWitness l).1

private theorem projectGraded_comm_diff (w : Fin (C.rank 1) → LaurentRing ι B) :
    projectGraded C d 0 (laurentDiffZero C w) = laurentDiffZero C (projectGraded C d 1 w) := by
  funext k
  simp only [projectGraded, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : C.diff 0 k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := C.homogeneous 0 k l h
  have h1 : C.twist (0 + 1) l = C.twist 1 l := rfl
  have h2 : d - C.twist 0 k = n + (d - C.twist 1 l) := by omega
  rw [h2, degreeProjection_mul_homogeneous _ (toLaurent_mem_degree_of_homogeneous hh)]

private def gradedToSupportedCokernel : C.SupportedGradedCokernel J d →ₗ[B] SupportedCokernel C J :=
  Submodule.mapQ _ _ (Submodule.inclusion (gradedSupported_le_supported C J d 0)) (by
    rintro ⟨v, hWitness⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    exact Submodule.mem_comap.2 (Submodule.mem_comap.2
      (Submodule.mem_map.2 ⟨w, gradedSupported_le_supported C J d 1 hw, hwv⟩)))

private def supportedCokernelToGraded : SupportedCokernel C J →ₗ[B] C.SupportedGradedCokernel J d :=
  Submodule.mapQ _ _ ((projectGraded C d 0 ∘ₗ (supportedVectors J (C.rank 0)).subtype).codRestrict
    (C.supportedGradedPiece 0 J d) fun v => projectGraded_mem C J d (mem_supportedVectors_iff.1 v.2)) (by
    rintro ⟨v, hWitness⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change laurentDiffZero C w = v at hwv
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨projectGraded C d 1 w, projectGraded_mem C J d (mem_supportedVectors_iff.1 hw), ?_⟩))
    rw [← projectGraded_comm_diff, hwv]
    rfl)

private theorem projection_comp_inclusion_eq_id :
    supportedCokernelToGraded C J d ∘ₗ gradedToSupportedCokernel C J d = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
  exact congrArg _ (Subtype.ext (projectGraded_of_mem C J d v.2))

end Retract

theorem flat_supportedGradedCokernel : SupportedCokernelFlat := by
  intro ι B _ _ C 𝔞 _ hSpanIff2 hIdealCond J hBound d
  classical
  obtain ⟨c, hc⟩ := hBound
  have := hIdealCond c
  have := flat_supportedCokernel hc hSpanIff2 (C := C) (𝔞 := 𝔞)
  exact Module.Flat.of_retract (gradedToSupportedCokernel C J d) (supportedCokernelToGraded C J d)
    (projection_comp_inclusion_eq_id C J d)

end ArithmeticCore.AbelianHeights2.AlgebraicTools
