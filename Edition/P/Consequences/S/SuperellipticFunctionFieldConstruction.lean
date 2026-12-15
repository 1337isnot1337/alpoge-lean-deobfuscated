/- Reading edition
Constructs a superelliptic function field model with a derivation sending the parameter to
one by proving irreducibility, the extension degree and the constant field property.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2 IntermediateField

private theorem superelliptic_irreducible_primitive {k : Type*} [Field k] {n : ℕ} {φ : k[X]} {m : k} (hn : 0 < n) (hm : m ≠ 0)
    (hφ : Squarefree φ) (hd : 0 < φ.natDegree) :
    Irreducible (C (C m) * X ^ n - C φ : k[X][X]) ∧ (C (C m) * X ^ n - C φ : k[X][X]).IsPrimitive := by
  have hIndexWeightEq : (C (C m) * X ^ n - C φ : k[X][X]).natDegree = n := by
    rw [natDegree_sub_C, natDegree_C_mul_X_pow n (C m) (C_ne_zero.2 hm)]
  have hcoeff : ∀ i, (C (C m) * X ^ n - C φ : k[X][X]).coeff i =
      (if i = n then C m else 0) - (if i = 0 then φ else 0) := by
    intro i
    rw [coeff_sub, coeff_C_mul_X_pow, coeff_C]
  have hlead : (C (C m) * X ^ n - C φ : k[X][X]).leadingCoeff = C m := by
    rw [leadingCoeff, hIndexWeightEq, hcoeff]
    simp [hn.ne']
  have hunit : IsUnit (C m : k[X]) := isUnit_C.2 (Ne.isUnit hm)
  have hprim : (C (C m) * X ^ n - C φ : k[X][X]).IsPrimitive := by
    intro r hr
    exact isUnit_of_dvd_unit (hlead ▸ (C_dvd_iff_dvd_coeff _ _).1 hr _) hunit
  have hPhiNe : φ ≠ 0 := ne_zero_of_natDegree_gt hd
  obtain ⟨p, hp, hpDvd⟩ := WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_natDegree_pos φ hd) hPhiNe
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
  refine ⟨IsEisensteinAt.irreducible ⟨?_, ?_, ?_⟩ hP hprim (by rw [hIndexWeightEq]; exact hn), hprim⟩
  · rw [hlead, Ideal.mem_span_singleton]
    exact fun h => hp.not_isUnit (isUnit_of_dvd_unit h hunit)
  · intro i hi
    rw [hIndexWeightEq] at hi
    rw [hcoeff, Ideal.mem_span_singleton]
    by_cases hiZero4 : i = 0
    · subst hiZero4
      simp [hn.ne, hpDvd]
    · simp [hi.ne, hiZero4]
  · have h0 : (C (C m) * X ^ n - C φ : k[X][X]).coeff 0 = -φ := by
      rw [hcoeff]
      simp [hn.ne]
    rw [h0, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg, sq]
    exact fun h => hp.not_isUnit (hφ p h)

private theorem superelliptic_minpoly_nat_degree {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ} {φ : k[X]}
    {m : k} (hn : 0 < n) (hm : m ≠ 0) (hφ : Squarefree φ) (hd : 0 < φ.natDegree) {t y : K}
    (ht : Transcendental k t) (hy : algebraMap k K m * y ^ n = aeval t φ) :
    (minpoly k⟮t⟯ y).natDegree = n := by
  obtain ⟨hirr, hprim⟩ := superelliptic_irreducible_primitive hn hm hφ hd
  let e := RatFunc.algEquivOfTranscendental t ht
  let G : k[X][X] := C (C m) * X ^ n - C φ
  have h1 := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 hirr
  let P : k⟮t⟯[X] := (G.map (algebraMap k[X] (RatFunc k))).map (e : RatFunc k →+* k⟮t⟯)
  have hP : Irreducible P := (MulEquiv.irreducible_iff (mapEquiv e.toRingEquiv)).2 h1
  have hcomp : ((algebraMap k⟮t⟯ K).comp (e : RatFunc k →+* k⟮t⟯)).comp (algebraMap k[X] (RatFunc k)) =
      (aeval t).toRingHom := by
    refine RingHom.ext fun g => ?_
    change algebraMap k⟮t⟯ K (e (algebraMap k[X] (RatFunc k) g)) = aeval t g
    rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hEvalZero85 : aeval y P = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    simp [G, eval₂_sub, hy]
  have hPdeg : P.natDegree = n := by
    rw [natDegree_map, natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
      natDegree_sub_C, natDegree_C_mul_X_pow n (C m) (C_ne_zero.2 hm)]
  rw [← minpoly.eq_of_irreducible hP hEvalZero85, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hP.ne_zero)),
    hPdeg]

private theorem superelliptic_extension_finrank {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ} {φ : k[X]}
    {m : k} (hn : 0 < n) (hm : m ≠ 0) (hφ : Squarefree φ) (hd : 0 < φ.natDegree) {t y : K}
    (ht : Transcendental k t) (hy : algebraMap k K m * y ^ n = aeval t φ) (hgen : k⟮t, y⟯ = ⊤) :
    finrank k⟮t⟯ K = n := by
  have hIndexWeightEq := superelliptic_minpoly_nat_degree hn hm hφ hd ht hy
  have hint : IsIntegral k⟮t⟯ y := by
    by_contra h
    rw [minpoly.eq_zero h, natDegree_zero] at hIndexWeightEq
    exact hn.ne hIndexWeightEq
  have htop : k⟮t⟯⟮y⟯ = ⊤ :=
    restrictScalars_injective k (by rw [adjoin_simple_adjoin_simple, restrictScalars_top, hgen])
  rw [← finrank_top', ← htop, adjoin.finrank hint, hIndexWeightEq]

private theorem superelliptic_algebraic_is_constant {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ}
    {φ : k[X]} {m : k} (hn : 0 < n) (hm : m ≠ 0) (hφ : Squarefree φ) (hd : 0 < φ.natDegree) {t y : K}
    (ht : Transcendental k t) (hy : algebraMap k K m * y ^ n = aeval t φ) (hgen : k⟮t, y⟯ = ⊤) (x : K)
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k K c = x := by
  have : FiniteDimensional k k⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
  have ht' : Transcendental k⟮x⟯ t := ht.extendScalars _
  have hy' : algebraMap k⟮x⟯ K (algebraMap k k⟮x⟯ m) * y ^ n = aeval t (φ.map (algebraMap k k⟮x⟯)) := by
    rw [← IsScalarTower.algebraMap_apply, aeval_map_algebraMap, hy]
  have hAdjoinTop : k⟮x⟯⟮t, y⟯ = ⊤ := by
    refine restrictScalars_injective k ?_
    rw [restrictScalars_top, eq_top_iff, ← hgen, adjoin_le_iff, coe_restrictScalars]
    exact subset_adjoin _ _
  have h1 := superelliptic_extension_finrank hn hm hφ hd ht hy hgen
  have h2 := superelliptic_extension_finrank hn ((_root_.map_ne_zero _).2 hm)
    ((PerfectField.separable_iff_squarefree.2 hφ).map.squarefree) (by rwa [natDegree_map]) ht' hy' hAdjoinTop
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (h1 ▸ hn)
  have hle : k⟮t⟯ ≤ (k⟮x⟯⟮t⟯).restrictScalars k := by
    rw [adjoin_simple_le_iff, mem_restrictScalars]
    exact mem_adjoin_simple_self _ _
  have heq := eq_of_le_of_finrank_le' hle (by rw [h1]; exact h2.ge)
  have hxt : x ∈ k⟮t⟯ := by
    rw [heq, mem_restrictScalars]
    exact IntermediateField.algebraMap_mem _ (⟨x, mem_adjoin_simple_self k x⟩ : k⟮x⟯)
  let e := RatFunc.algEquivOfTranscendental t ht
  have halg : IsAlgebraic k (e.symm ⟨x, hxt⟩) :=
    (isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).2 (isAlgebraic_iff.2 hx)
  obtain ⟨c, hc⟩ : ∃ c, e.symm ⟨x, hxt⟩ = RatFunc.C c := by
    by_contra h
    exact RatFunc.transcendental_of_ne_C _ h halg
  refine ⟨c, ?_⟩
  have := congrArg (fun r => (e r : K)) hc
  simp only [AlgEquiv.apply_symm_apply] at this
  rw [this, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  rfl

theorem superelliptic_model_exists : SuperellipticModelExistence := by
  intro k _ _ n φ m hn hm hφ hd
  obtain ⟨hirr, hprim⟩ := superelliptic_irreducible_primitive hn hm hφ hd
  let p : (RatFunc k)[X] := (C (C m) * X ^ n - C φ : k[X][X]).map (algebraMap k[X] (RatFunc k))
  have hp : Irreducible p := (hprim.irreducible_iff_irreducible_map_fraction_map).1 hirr
  have : Fact (Irreducible p) := ⟨hp⟩
  let K := AdjoinRoot p
  let t : K := algebraMap k[X] K X
  let y : K := AdjoinRoot.root p
  have hinj : Function.Injective (algebraMap k[X] K) := by
    rw [IsScalarTower.algebraMap_eq k[X] (RatFunc k) K]
    exact (algebraMap (RatFunc k) K).injective.comp (IsFractionRing.injective _ _)
  have ht : Transcendental k t := (transcendental_algebraMap_iff hinj).2 (transcendental_X k)
  have hAevalAlg : (aeval t).toRingHom = algebraMap k[X] K :=
    RingHom.ext fun g => by simp [t, aeval_algebraMap_apply]
  have hEvalZero85 : (C (C m) * X ^ n - C φ : k[X][X]).eval₂ (aeval t).toRingHom y = 0 := by
    rw [hAevalAlg, IsScalarTower.algebraMap_eq k[X] (RatFunc k) K, ← eval₂_map, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root p
  have hy : algebraMap k K m * y ^ n = aeval t φ := by
    simpa [eval₂_sub, sub_eq_zero] using hEvalZero85
  have hgen : k⟮t, y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hF : ∀ r : RatFunc k, algebraMap (RatFunc k) K r ∈ k⟮t, y⟯ := by
      intro r
      have hq : ∀ q : k[X], algebraMap k[X] K q ∈ k⟮t, y⟯ := fun q => by
        rw [← hAevalAlg]
        refine (Algebra.adjoin_le ?_ : Algebra.adjoin k {t} ≤ (k⟮t, y⟯).toSubalgebra)
          (aeval_mem_adjoin_singleton k t)
        exact Set.singleton_subset_iff.2 (subset_adjoin k _ (by simp))
      rw [← RatFunc.num_div_denom r, map_div₀, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
      exact div_mem (hq _) (hq _)
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hF _) (pow_mem (subset_adjoin k _ (by simp [y])) _)
  have hfin := superelliptic_extension_finrank hn hm hφ hd ht hy hgen
  have hG : (C (C m) * X ^ n - C φ : k[X][X]).natDegree = n := by
    rw [natDegree_sub_C, natDegree_C_mul_X_pow n (C m) (C_ne_zero.2 hm)]
  have : Module.Finite (RatFunc k) K := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale (RatFunc k) K := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale k[X] K := Algebra.FormallyEtale.comp k[X] (RatFunc k) K
  let g : Ω[k[X]⁄k] →ₗ[k[X]] K :=
    ((Algebra.linearMap k[X] K).compDer (derivative' : Derivation k k[X] k[X])).liftKaehlerDifferential
  let D : Derivation k K K := ((LinearMap.liftBaseChange K g).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] K).symm.toLinearMap).compDer
      (KaehlerDifferential.D k K)
  refine ⟨K, inferInstance, inferInstance, t, y, D, ⟨⟨t, ht, Module.finite_of_finrank_pos (hfin ▸ hn)⟩,
    superelliptic_algebraic_is_constant hn hm hφ hd ht hy hgen⟩, ⟨ht, hgen, hEvalZero85, by rw [hG]; exact hn, by rw [hG, hfin]⟩, ?_⟩
  simp [D, t, g, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

end ArithmeticResults.Integral
