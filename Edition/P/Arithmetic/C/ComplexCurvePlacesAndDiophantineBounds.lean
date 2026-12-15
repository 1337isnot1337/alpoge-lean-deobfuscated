/- Reading edition
Develops normalized places, valuation orders, derivations and polynomial estimates over
complex curve function fields, then combines local and global bounds to establish a
conditional uniform gap.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace uniform_power_four_mass_gap2

def IsNormalizedPlace {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) : Prop :=
  IsGeometricValuation ℂ v ∧ ∃ t, secondaryOrder (v t) = 1

def CurveSolutionData (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L]
    [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∃ cl : Valuation L Γ → Fin 4 × Fin 7,
    (∀ v ∈ T, (cl v).2 = 0 ∨ secondaryOrder (v (ratio_scalar_descends c 1 x y (cl v).1)) = (cl v).2) ∧
    ∑ v ∈ T, 84 / branchExponent (cl v).2 + 168 * Φ.totalDegree < ∑ v ∈ T, 84 * (secondaryOrder (v (Polynomial.aeval x f))).toNat

theorem place_trivial_on_base {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {y : L} (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) :
    ∀ P : Polynomial k, P ≠ 0 → P.natDegree = n → v (Polynomial.aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [Polynomial.aeval_C]; exact hk _ (Polynomial.C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) q0, Polynomial.natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem place_value_dim_zero {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {t : L} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) :
    ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => place_trivial_on_base v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ hStepAux5
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => hStepAux5 (Subtype.ext (by simp [e]))
  have h6 : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := h6
  obtain ⟨Q, hQ, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [Polynomial.C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, Polynomial.aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have h7 : v (Polynomial.aeval t Q.divX) ≤ 1 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have hAuxBound := h5 (Q.coeff 0) fun z => hd (Polynomial.X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at hAuxBound
  exact (mul_lt_one_of_lt_of_le h1 h7).ne hAuxBound

theorem curve_function_field_has_parameter {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : IsCurveFunctionField k L) :
    (points2 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (Polynomial.aeval t : Polynomial k →ₐ[k] L).range.toSubring := ⟨t, Polynomial.X, Polynomial.aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * Polynomial.aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨Polynomial.X * P - 1, fun z => by simpa using congrArg (Polynomial.eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨Polynomial.C c, Polynomial.aeval_C t c⟩
  refine ⟨B, h3, fun y hy => place_value_dim_zero B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem finite_dimensional_change_parameter2 {F L : Type} [Field F] [Field L] [Algebra F L] (t₀ t : L)
    (h₀ : Transcendental F t₀) (hfd : FiniteDimensional F⟮t₀⟯ L)
    (ht : Transcendental F t) :
    FiniteDimensional F⟮t⟯ L := by
  have h1 : IsAlgebraic F⟮t₀⟯ t := Algebra.IsAlgebraic.isAlgebraic t
  have halg : IsAlgebraic F⟮t⟯ t₀ :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton (R := F) (A := L) (B := L) h₀ ht
      (isAlgebraic_adjoin_iff.mp h1))
  let fieldTX := IntermediateField.restrictScalars F F⟮t⟯⟮t₀⟯
  let fieldXT := IntermediateField.restrictScalars F F⟮t₀⟯⟮t⟯
  let : Algebra F⟮t⟯ fieldTX := F⟮t⟯⟮t₀⟯.algebra
  let : Module F⟮t⟯ fieldTX := Algebra.toModule
  let : SMul F⟮t⟯ fieldTX := Algebra.toSMul
  let : Algebra F⟮t₀⟯ fieldXT := F⟮t₀⟯⟮t⟯.algebra
  let : Module F⟮t₀⟯ fieldXT := Algebra.toModule
  let : SMul F⟮t₀⟯ fieldXT := Algebra.toSMul
  have : FiniteDimensional F⟮t⟯ fieldTX :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional fieldTX L := by
    unfold fieldTX
    rw [adjoin_simple_comm]
    have : IsScalarTower F⟮t₀⟯ fieldXT L := isScalarTower_mid' F⟮t₀⟯⟮t⟯
    exact .right F⟮t₀⟯ fieldXT L
  have : IsScalarTower F⟮t⟯ fieldTX L := isScalarTower_mid' F⟮t⟯⟮t₀⟯
  exact .trans F⟮t⟯ fieldTX L

theorem aeval_mem_integral_closure {L : Type} [Field L] [Algebra ℂ L] (t : L) (q : Polynomial ℂ) :
    ∃ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q := by
  refine ⟨⟨algebraMap (Algebra.adjoin ℂ {t}) L
    ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
    (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩, ?_⟩
  rfl

theorem eq_one_of_dim_order_zero3 {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  unfold size2 at hl
  unfold secondaryOrder at ho
  rw [dif_neg h0] at hl ho
  rw [← WithZero.coe_unzero h0]
  have : WithZero.unzero h0 = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [this]
  rfl

theorem place_const_eq_one3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  eq_one_of_dim_order_zero3 (v.ne_zero_iff.2 ((map_ne_zero (algebraMap ℂ L)).2 hc)) (hWitness.1 _) (hWitness.2 c)

theorem place_const_mul_le {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    (c : ℂ) (x : L) : v (c • x) ≤ v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Algebra.smul_def, v.map_mul, place_const_eq_one3 hWitness hc, one_mul]

theorem place_value_dim_eq_zero {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {x : L} (hx : v x ≤ 1) (p : Polynomial ℂ) : v (Polynomial.aeval x p) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le (fun i _ => ?_)
  exact (place_const_mul_le hWitness _ _).trans (by rw [v.map_pow]; exact pow_le_one' hx _)

theorem place_aeval_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    (t : L) (q : Polynomial ℂ) (hq : 0 < q.natDegree) (hvAux : v (Polynomial.aeval t q) < 1) :
    v t ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have hPos12 : v t ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hLow4 : v (∑ i ∈ Finset.range q.natDegree, q.coeff i • t ^ i) < v t ^ q.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ hPos12) (fun i hi => ?_)
    refine (place_const_mul_le hWitness _ _).trans_lt ?_
    rw [v.map_pow]
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (q.coeff q.natDegree • t ^ q.natDegree) = v t ^ q.natDegree := by
    rw [Algebra.smul_def, v.map_mul, v.map_pow, place_const_eq_one3 hWitness]
    · rw [one_mul]
    · exact Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt hq)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, v.map_add_eq_of_lt_right (htop ▸ hLow4),
    htop] at hvAux
  exact absurd hvAux (not_lt.2 (one_lt_pow' h hq.ne').le)

theorem place_bounded_on_adjoin {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {t : L} (htLower : v t ≤ 1) (b : integralClosure (Algebra.adjoin ℂ {t}) L) : v b ≤ 1 := by
  have hA : ∀ a : Algebra.adjoin ℂ {t}, v (a : L) ≤ 1 := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact place_value_dim_eq_zero hWitness htLower p
  obtain ⟨p, hpPow, hp⟩ := (b.2 : IsIntegral _ (b : L))
  by_contra h
  rw [not_le] at h
  have hNonneg6 : v b ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hn : p.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.Monic.natDegree_eq_zero hpPow] at hn
    simp [hn] at hp
  have hLow4 : v (∑ i ∈ Finset.range p.natDegree,
      algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff i) * (b : L) ^ i) < v b ^ p.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ hNonneg6) (fun i hi => ?_)
    rw [v.map_mul, v.map_pow]
    refine (mul_le_of_le_one_left' (hA _)).trans_lt ?_
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff p.natDegree) *
      (b : L) ^ p.natDegree) = v b ^ p.natDegree := by
    rw [hpPow.coeff_natDegree, map_one, one_mul, v.map_pow]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hp
  have := v.map_add_eq_of_lt_right (htop ▸ hLow4)
  rw [hp, htop, v.map_zero] at this
  exact pow_ne_zero _ hNonneg6 this.symm

theorem integral_closure_is_dedekind {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) (v : Valuation L Γ)
    (hWitness : IsNormalizedPlace v) (hvAux : v (Polynomial.aeval t q) < 1) :
    (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) ∧
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧ P ≠ ⊥ ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ b ∈ P := by
  have hqPos2 : 0 < q.natDegree := Irreducible.natDegree_pos hq
  have htLower := place_aeval_bound hWitness.1 t q hqPos2 hvAux
  have hB := place_bounded_on_adjoin hWitness.1 htLower
  refine ⟨hB, ?_⟩
  obtain ⟨hFiltrationEq2, hbq⟩ := aeval_mem_integral_closure t q
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra hNonzero
    rw [not_or] at hNonzero
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 hNonzero.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 hNonzero.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro h
    have hm : hFiltrationEq2 ∈ P := by
      show v (hFiltrationEq2 : L) < 1
      rw [hbq]
      exact hvAux
    rw [h, Ideal.mem_bot] at hm
    apply ht
    refine ⟨q, hq.ne_zero, ?_⟩
    rw [← hbq, hm]
    rfl
  · intro b hb
    show v (b : L) < 1
    rw [hb]
    exact hvAux


theorem integral_closure_fraction_field {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) :
    IsDedekindDomain (Algebra.adjoin ℂ {t}) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin ℂ {t}) L) ∧
    IsFractionRing (integralClosure (Algebra.adjoin ℂ {t}) L) L ∧
    Module.Finite (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) := by
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have : IsPrincipalIdealRing (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hA : IsDedekindDomain (Algebra.adjoin ℂ {t}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable ℂ⟮t⟯ L := inferInstance
  exact ⟨hA, IsIntegralClosure.isDedekindDomain (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.finite (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _⟩

theorem exists_prime_uniformizer {B : Type} [CommRing B] [IsDedekindDomain B] (P : Ideal B)
    [P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ p₀ ∈ P, p₀ ≠ 0 ∧ ∀ a : B, a ≠ 0 → ∃ n : ℕ, ∃ c d : B, c ∉ P ∧ d ∉ P ∧ a * d = c * p₀ ^ n := by
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP0 _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨p₀, s₀⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl ϖ
  have hirr : Irreducible (algebraMap B (Localization.AtPrime P) p₀) := by
    have h1 : algebraMap B (Localization.AtPrime P) p₀ =
        ϖ * algebraMap B (Localization.AtPrime P) s₀ := by
      simp only at hs
      rw [← hs, IsLocalization.mk'_spec]
    rw [h1]
    exact (irreducible_mul_isUnit (IsLocalization.map_units _ s₀)).2 hϖ
  refine ⟨p₀, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), ?_⟩
  · by_contra h
    exact hirr.not_isUnit (IsLocalization.map_units _ (⟨p₀, h⟩ : P.primeCompl))
  · intro a ha
    have ha' : algebraMap B (Localization.AtPrime P) a ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 ha
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hirr
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective P.primeCompl (u : Localization.AtPrime P)
    simp only at hcd
    refine ⟨n, c, d, ?_, d.2, ?_⟩
    · intro hc
      have hu' : IsUnit (IsLocalization.mk' (Localization.AtPrime P) c d) := hcd ▸ u.isUnit
      exact ((IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime P) P c d).1 hu') hc
    · apply hinj
      rw [map_mul, map_mul, map_pow, hu, ← hcd, mul_right_comm, IsLocalization.mk'_spec]

theorem eq_of_dim_order_eq2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : size2 γ = size2 δ)
    (ho : secondaryOrder γ = secondaryOrder δ) : γ = δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  unfold size2 at hl
  unfold secondaryOrder at ho
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · exact hl
  · exact neg_inj.1 ho

theorem valuation_order_zpow {γ : Γ} (hγ : γ ≠ 0) (k : ℤ) : secondaryOrder (γ ^ k) = k * secondaryOrder γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  rw [← WithZero.coe_zpow]
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe, toAdd_zpow]
  show -(k • (ofLex (Multiplicative.toAdd a))).2 = k * -(ofLex (Multiplicative.toAdd a)).2
  rw [Prod.smul_snd, smul_eq_mul, mul_neg]

theorem order_pos_of_lt_one {γ : Γ} (hγ : γ ≠ 0) (h1 : γ < 1) (hl : size2 γ = 0) : 0 < secondaryOrder γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold size2 at hl
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  have h2 : Multiplicative.toAdd a < 0 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at h1
    exact h1
  have h3 := Prod.Lex.lt_iff.1 h2
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero] at h3
  rcases h3 with h3 | ⟨-, h3⟩
  · exact absurd h3 (lt_irrefl _)
  · exact neg_pos.2 h3

theorem valuation_order_one2 : secondaryOrder (1 : Γ) = 0 := by
  unfold secondaryOrder
  rw [dif_neg one_ne_zero]
  rfl

theorem place_bound_of_integral_closure {L : Type} [Field L] [Algebra ℂ L] {t : L} {v : Valuation L Γ}
    (hB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) :
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ∈ P ↔ v b < 1 := by
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra hNonzero
    rw [not_or] at hNonzero
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 hNonzero.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 hNonzero.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem exists_prime_of_integral_closure {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (v w : Valuation L Γ) (hWitness : IsNormalizedPlace v) (hw : IsNormalizedPlace w)
    (hBMem : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1)
    (hwB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, w b ≤ 1)
    (hc : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ w b < 1) : v = w := by
  obtain ⟨-, hHeightSum, hFApplied, -⟩ := integral_closure_fraction_field t ht hfd
  obtain ⟨P, hPp, hPApply⟩ := place_bound_of_integral_closure hBMem
  have hGeneratedAux : ∀ b, b ∈ P ↔ w b < 1 := fun b => (hPApply b).trans (hc b)
  have hu : ∀ b, b ∉ P → v b = 1 ∧ w b = 1 := fun b hb =>
    ⟨le_antisymm (hBMem b) (not_lt.1 (fun h => hb ((hPApply b).2 h))),
      le_antisymm (hwB b) (not_lt.1 (fun h => hb ((hGeneratedAux b).2 h)))⟩
  have hP0 : P ≠ ⊥ := by
    intro hP
    obtain ⟨t₁, ht₁⟩ := hWitness.2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) t₁
    have hNonneg6 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [secondaryOrder] at ht₁
    · have hva := (hu a (by rw [hP, Ideal.mem_bot]; exact ha0)).1
      have hvb := (hu b (by rw [hP, Ideal.mem_bot]; exact hNonneg6)).1
      have : v (algebraMap _ L a / algebraMap _ L b) = 1 := by
        rw [map_div₀]
        exact (div_eq_one_iff_eq
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact one_ne_zero)).2
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact hva)
      rw [this, valuation_order_one2] at ht₁
      exact zero_ne_one ht₁
  have : P.IsPrime := hPp
  obtain ⟨p₀, hp₀, hPZeroPos, hrep⟩ := exists_prime_uniformizer P hP0
  have hPowBound8 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 →
      ∃ n : ℕ, v b = v p₀ ^ n ∧ w b = w p₀ ^ n := by
    intro b hb
    obtain ⟨n, c, d, hc', hd', h⟩ := hrep b hb
    have h' : (b : L) * d = c * (p₀ : L) ^ n := by
      have := congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h
      push_cast at this
      exact this
    refine ⟨n, ?_, ?_⟩
    · have := congrArg v h'
      rw [v.map_mul, v.map_mul, v.map_pow, (hu d hd').1, (hu c hc').1, mul_one, one_mul] at this
      exact this
    · have := congrArg w h'
      rw [w.map_mul, w.map_mul, w.map_pow, (hu d hd').2, (hu c hc').2, mul_one, one_mul] at this
      exact this
  have hFAux6 : ∀ x : L, x ≠ 0 → ∃ k : ℤ, v x = v p₀ ^ k ∧ w x = w p₀ ^ k := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) x
    have hNonneg6 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨n, hn1, hn2⟩ := hPowBound8 a ha0
    obtain ⟨m, hm1, hHalfBound⟩ := hPowBound8 b hNonneg6
    have hNz2 : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast hPZeroPos)
    have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast hPZeroPos)
    refine ⟨(n : ℤ) - m, ?_, ?_⟩
    · rw [map_div₀, zpow_sub₀ hNz2, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn1 hm1
    · rw [map_div₀, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn2 hHalfBound
  have hNz2 : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast hPZeroPos)
  have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast hPZeroPos)
  have reduction_main2 : ∀ u : Valuation L Γ, IsNormalizedPlace u → u (p₀ : L) ≠ 0 → u (p₀ : L) < 1 →
      (∀ x : L, x ≠ 0 → ∃ k : ℤ, u x = u p₀ ^ k) → secondaryOrder (u p₀) = 1 := by
    intro u hu' h0 h1 hz
    obtain ⟨t₁, ht₁⟩ := hu'.2
    have hPos12 : t₁ ≠ 0 := by
      rintro rfl
      simp [secondaryOrder] at ht₁
    obtain ⟨k, hk⟩ := hz t₁ hPos12
    rw [hk, valuation_order_zpow h0] at ht₁
    have hpos := order_pos_of_lt_one h0 h1 (hu'.1.1 _)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ht₁ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hg : v (p₀ : L) = w (p₀ : L) := by
    refine eq_of_dim_order_eq2 hNz2 hw0 (by rw [hWitness.1.1, hw.1.1]) ?_
    rw [reduction_main2 v hWitness hNz2 ((hPApply p₀).1 hp₀) (fun x hx => (hFAux6 x hx).imp fun _ h => h.1),
      reduction_main2 w hw hw0 ((hGeneratedAux p₀).1 hp₀) (fun x hx => (hFAux6 x hx).imp fun _ h => h.2)]
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, hkBound5, hkBound6⟩ := hFAux6 x hx
    rw [hkBound5, hkBound6, hg]

def embedDiscreteValue : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem embed_discrete_value_monotone : Monotone embedDiscreteValue := by
  intro a b h
  show toLex ((0 : ℝ), Multiplicative.toAdd a) ≤ toLex ((0 : ℝ), Multiplicative.toAdd b)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem dim_embed_discrete_value (y : WithZero (Multiplicative ℤ)) :
    size2 (WithZero.map' embedDiscreteValue y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [size2]
  | coe a =>
    rw [WithZero.map'_coe]
    unfold size2
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
    rfl

theorem order_embed_discrete_value (a : Multiplicative ℤ) :
    secondaryOrder (WithZero.map' embedDiscreteValue (a : WithZero (Multiplicative ℤ))) =
      -Multiplicative.toAdd a := by
  rw [WithZero.map'_coe]
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem le_one_iff_order_nonneg5 {γ : Γ} (hγ : γ ≠ 0) (hl : size2 γ = 0) : γ ≤ 1 ↔ 0 ≤ secondaryOrder γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold size2 at hl
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe]
  show Multiplicative.toAdd a ≤ 0 ↔ _
  rw [Prod.Lex.le_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem lt_one_iff_order_pos2 {γ : Γ} (hγ : γ ≠ 0) (hl : size2 γ = 0) : γ < 1 ↔ 0 < secondaryOrder γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold size2 at hl
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd a < 0 ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem exists_place_above_prime2 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ v : Valuation L Γ, IsNormalizedPlace v ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 ∧ (v b < 1 ↔ b ∈ P)) ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
        b ∈ P ^ n ↔ (n : ℤ) ≤ secondaryOrder (v b)) := by
  obtain ⟨-, hHeightSum, hFApplied, -⟩ := integral_closure_fraction_field t ht hfd
  let P' : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    ⟨P, hP, hP0⟩
  let v : Valuation L Γ := (IsDedekindDomain.HeightOneSpectrum.valuation L P').map
    (WithZero.map' embedDiscreteValue) (WithZero.map'_mono embed_discrete_value_monotone)
  have hlg : ∀ x, size2 (v x) = 0 := fun x => dim_embed_discrete_value _
  have hBMem : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
      v b = WithZero.map' embedDiscreteValue (P'.intValuation b) := fun b => by
    show WithZero.map' embedDiscreteValue (IsDedekindDomain.HeightOneSpectrum.valuation L P'
      (algebraMap _ L b)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hPowBound8 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
      b ∈ P ^ n ↔ (n : ℤ) ≤ secondaryOrder (v b) := by
    intro b hb n
    have h0 : P'.intValuation b ≠ 0 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero P' b hb
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h0
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem P' b n, hBMem, ← ha,
      order_embed_discrete_value, WithZero.exp, WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
    simp only [toAdd_ofAdd]
    omega
  have hvBNe : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → v b ≠ 0 := fun b hb =>
    v.ne_zero_iff.2 (by exact_mod_cast hb)
  have hle : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [le_one_iff_order_nonneg5 (hvBNe b hb) (hlg _)]
      have := (hPowBound8 b hb 0).1 (by simp)
      exact_mod_cast this
  refine ⟨v, ⟨⟨hlg, fun c => ?_⟩, ?_⟩, fun b => ⟨hle b, ?_⟩, hPowBound8⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [secondaryOrder]
    · obtain ⟨b₁, hb₁⟩ := aeval_mem_integral_closure t (Polynomial.C c)
      obtain ⟨b₂, hb₂⟩ := aeval_mem_integral_closure t (Polynomial.C c⁻¹)
      rw [Polynomial.aeval_C] at hb₁ hb₂
      have h1 : v (algebraMap ℂ L c) ≤ 1 := hb₁ ▸ hle b₁
      have h2 : v (algebraMap ℂ L c⁻¹) ≤ 1 := hb₂ ▸ hle b₂
      have h3 : v (algebraMap ℂ L c) * v (algebraMap ℂ L c⁻¹) = 1 := by
        rw [← v.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, v.map_one]
      have h4 : v (algebraMap ℂ L c) = 1 :=
        le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)
      rw [h4, valuation_order_one2]
  · obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer L P'
    refine ⟨π, ?_⟩
    show secondaryOrder (WithZero.map' embedDiscreteValue _) = 1
    rw [hπ, WithZero.exp, order_embed_discrete_value]
    simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [lt_one_iff_order_pos2 (hvBNe b hb) (hlg _), ← pow_one P, hPowBound8 b hb 1]
      simp only [Nat.cast_one]
      omega


def primePlace {L : Type} [Field L] [Algebra ℂ L] {t : L}
    (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)) : ℕ :=
  letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P)

theorem prime_place_is_place {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    FiniteDimensional ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  obtain ⟨-, hHeightSum, -, hfin⟩ := integral_closure_fraction_field t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have hA : Algebra.FiniteType ℂ (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.FiniteType.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hB : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    Algebra.FiniteType.trans hA (Module.Finite.finiteType _)
  have hQ : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P)
  exact finite_of_finite_type_of_isJacobsonRing ℂ _

set_option maxHeartbeats 800000 in
theorem prime_place_normalized {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) :
    ∃ Ps : Finset (Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)),
      ∃ e : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) → ℕ,
      (∀ P, P ∈ Ps ↔ P.IsPrime ∧ P ≠ ⊥ ∧
        ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      (∀ P ∈ Ps, ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ e P ∧ b ∉ P ^ (e P + 1)) ∧
      ∑ P ∈ Ps, e P * primePlace P =
        finrank ℂ⟮t⟯ L * q.natDegree := by
  obtain ⟨hDA, hHeightSum, hFApplied, hfin⟩ := integral_closure_fraction_field t ht hfd
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have hAB : Function.Injective
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) :=
    fun x y h => Subtype.ext
      (congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h)
  let rationalSubspaceConstant : Algebra.adjoin ℂ {t} := ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) t) := transcendental_iff_injective.1 ht
  let φ : Polynomial ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ {t} :=
    (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ t).symm)
  have hPhiComp : φ q = rationalSubspaceConstant := rfl
  let hAll2 : Ideal (Algebra.adjoin ℂ {t}) := Ideal.span {rationalSubspaceConstant}
  have hpAux2 : hAll2 = Ideal.map φ (Ideal.span {q}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  have hmax : hAll2.IsMaximal := hpAux2 ▸ Ideal.map_isMaximal_of_equiv φ
  have hqPos2 : rationalSubspaceConstant ≠ 0 := fun h => ht ⟨q, hq.ne_zero, congrArg Subtype.val h⟩
  have hp0 : hAll2 ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hqPos2
  have hsum := Ideal.sum_ramification_inertia (integralClosure (Algebra.adjoin ℂ {t}) L)
    ℂ⟮t⟯ L hp0
  have hNatDegreeEq2 : finrank ℂ (Algebra.adjoin ℂ {t} ⧸ hAll2) = q.natDegree := by
    rw [← (Ideal.quotientEquivAlg (Ideal.span {q}) hAll2 φ hpAux2).toLinearEquiv.finrank_eq]
    exact (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hq.ne_zero)
  have hQLe : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
      b = algebraMap _ _ rationalSubspaceConstant := fun b hb => Subtype.ext hb
  have hMapIdeal : Ideal.map
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) hAll2 =
        Ideal.span {algebraMap _ _ rationalSubspaceConstant} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap : ∀ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime →
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) →
      hAll2 = Ideal.comap (algebraMap _ _) P := by
    intro P hP hq'
    refine hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hq' _ rfl
  have hmem : ∀ P,
      P ∈ IsDedekindDomain.primesOverFinset hAll2 (integralClosure (Algebra.adjoin ℂ {t}) L) ↔
        P.IsPrime ∧ P ≠ ⊥ ∧ ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
        (b : L) = Polynomial.aeval t q → b ∈ P := by
    intro P
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    show P.IsPrime ∧ P.LiesOver hAll2 ↔ _
    rw [Ideal.liesOver_iff]
    constructor
    · rintro ⟨hP, hlo⟩
      refine ⟨hP, ?_, ?_⟩
      · rintro rfl
        apply hp0
        rw [hlo]
        exact Ideal.comap_bot_of_injective _ hAB
      · intro b hb
        rw [hQLe b hb]
        have : rationalSubspaceConstant ∈ Ideal.under (Algebra.adjoin ℂ {t}) P := hlo ▸ Ideal.mem_span_singleton_self rationalSubspaceConstant
        exact this
    · rintro ⟨hP, -, hq'⟩
      exact ⟨hP, hcomap P hP hq'⟩
  have he : ∀ P ∈ IsDedekindDomain.primesOverFinset hAll2 (integralClosure (Algebra.adjoin ℂ {t}) L),
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ hAll2.ramificationIdx' P ∧ b ∉ P ^ (hAll2.ramificationIdx' P + 1) := by
    intro P hP b hb
    obtain ⟨hPp, hP0, -⟩ := (hmem P).1 hP
    rw [hQLe b hb]
    have homogeneous_eq_span_variable_pow : ∀ n, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) hAll2 ≤ P ^ n ↔ algebraMap _ _ rationalSubspaceConstant ∈ P ^ n :=
      fun n => by rw [hMapIdeal, Ideal.span_singleton_le_iff_mem]
    obtain ⟨v, -, -, hvSpec⟩ := exists_place_above_prime2 t ht hfd P hPp hP0
    have hNonneg6 :
        algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) rationalSubspaceConstant ≠ 0 :=
      fun h => hqPos2 (hAB (h.trans (map_zero _).symm))
    have hBounded3 : ∃ n, ∀ k, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) hAll2 ≤ P ^ k → k ≤ n :=
      ⟨(secondaryOrder (v (algebraMap _ (integralClosure (Algebra.adjoin ℂ {t}) L) rationalSubspaceConstant))).toNat, fun k hk => by
        have := (hvSpec _ hNonneg6 k).1 ((homogeneous_eq_span_variable_pow k).1 hk)
        omega⟩
    refine ⟨(homogeneous_eq_span_variable_pow _).1 Ideal.le_pow_ramificationIdx', fun h => ?_⟩
    have h2 := Nat.find_spec hBounded3 _ ((homogeneous_eq_span_variable_pow _).2 h)
    rw [← Ideal.ramificationIdx'_eq_find hBounded3] at h2
    omega
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset hAll2 (integralClosure (Algebra.adjoin ℂ {t}) L),
      primePlace P = hAll2.inertiaDeg' P * q.natDegree := by
    intro P hP
    let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
    show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = _
    obtain ⟨hPp, hP0, hq'⟩ := (hmem P).1 hP
    have hc := (hcomap P hPp hq').symm
    have : P.IsMaximal := hPp.isMaximal hP0
    let : Field (Algebra.adjoin ℂ {t} ⧸ hAll2) := Ideal.Quotient.field hAll2
    unfold Ideal.inertiaDeg'
    rw [dif_pos hc]
    let : Algebra (Algebra.adjoin ℂ {t} ⧸ hAll2) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap hc.ge
    let : SMul (Algebra.adjoin ℂ {t} ⧸ hAll2) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toSMul
    let : Module (Algebra.adjoin ℂ {t} ⧸ hAll2) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toModule
    let : Algebra ℂ (Algebra.adjoin ℂ {t} ⧸ hAll2) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (Algebra.adjoin ℂ {t} ⧸ hAll2) := Algebra.toModule
    have : Module.Free ℂ (Algebra.adjoin ℂ {t} ⧸ hAll2) := Module.Free.of_divisionRing ℂ _
    have : Module.Free (Algebra.adjoin ℂ {t} ⧸ hAll2) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Module.Free.of_divisionRing _ _
    have : IsScalarTower ℂ (Algebra.adjoin ℂ {t} ⧸ hAll2)
        (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    rw [← Module.finrank_mul_finrank ℂ (Algebra.adjoin ℂ {t} ⧸ hAll2), hNatDegreeEq2, mul_comm]
  refine ⟨IsDedekindDomain.primesOverFinset hAll2 (integralClosure (Algebra.adjoin ℂ {t}) L),
    fun P => hAll2.ramificationIdx' P, hmem, he, ?_⟩
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [hf P hP, mul_assoc]

theorem prime_place_order_formula {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) : primePlace P = 1 := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  have hfin := prime_place_is_place t ht hfd P hP hP0
  obtain ⟨-, hHeightSum, -, -⟩ := integral_closure_fraction_field t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have : Module.Free ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Module.Free.of_divisionRing ℂ _
  have : Algebra.IsIntegral ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.IsIntegral.of_finite ℂ _
  show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = 1
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem exists_place_over_parameter_value {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (t : L)
    (ht : Transcendental ℂ t) (a : ℂ) :
    FiniteDimensional ℂ⟮t⟯ L ∧ ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ IsNormalizedPlace v ∧ v (t - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (secondaryOrder (v (t - algebraMap ℂ L a))).toNat = finrank ℂ⟮t⟯ L := by
  have hq : Irreducible (Polynomial.X - Polynomial.C a) := Polynomial.irreducible_X_sub_C a
  have hqBound2 : Polynomial.aeval t (Polynomial.X - Polynomial.C a) = t - algebraMap ℂ L a := by
    simp
  rw [← hqBound2]
  obtain ⟨⟨t₀, h₀, htZeroSpec⟩, -⟩ := hL
  have hfd : FiniteDimensional ℂ⟮t⟯ L := finite_dimensional_change_parameter2 t₀ t h₀ htZeroSpec ht
  refine ⟨hfd, ?_⟩
  obtain ⟨Ps, e, hPs, he, hsum⟩ := prime_place_normalized t ht hfd _ hq
  obtain ⟨hFiltrationEq2, hbq⟩ := aeval_mem_integral_closure t (Polynomial.X - Polynomial.C a)
  have hNonneg6 : hFiltrationEq2 ≠ 0 := by
    intro h
    apply ht
    refine ⟨_, hq.ne_zero, ?_⟩
    rw [← hbq, h]
    rfl
  have hex := fun P (hP : P ∈ Ps) =>
    exists_place_above_prime2 t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1
  choose! V hV using hex
  refine ⟨Ps.image V, ?_, ?_⟩
  · intro v
    constructor
    · intro hWitness
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hWitness
      refine ⟨(hV P hP).1, ?_⟩
      rw [← hbq]
      exact ((hV P hP).2.1 hFiltrationEq2).2.2 (((hPs P).1 hP).2.2 hFiltrationEq2 hbq)
    · rintro ⟨hWitness, hvAux⟩
      obtain ⟨hBMem, P, hPp, hP0, hPrimeBound, hc⟩ := integral_closure_is_dedekind t ht hfd _ hq v hWitness hvAux
      have hP : P ∈ Ps := (hPs P).2 ⟨hPp, hP0, hPrimeBound⟩
      refine Finset.mem_image.2 ⟨P, hP, ?_⟩
      refine exists_prime_of_integral_closure t ht hfd (V P) v (hV P hP).1 hWitness
        (fun b => ((hV P hP).2.1 b).1) hBMem ?_
      intro b
      rw [((hV P hP).2.1 b).2, hc b]
  · rw [Finset.sum_image]
    · rw [Polynomial.natDegree_X_sub_C, mul_one] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [prime_place_order_formula t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1, mul_one]
      obtain ⟨h1, h2⟩ := he P hP hFiltrationEq2 hbq
      have k1_2 := ((hV P hP).2.2 hFiltrationEq2 hNonneg6 (e P)).1 h1
      have k2 : ¬ ((e P + 1 : ℕ) : ℤ) ≤ secondaryOrder (V P hFiltrationEq2) := fun h =>
        h2 (((hV P hP).2.2 hFiltrationEq2 hNonneg6 (e P + 1)).2 h)
      rw [← hbq]
      omega
    · intro P hP P' hP' hVAux5
      ext b
      rw [← ((hV P hP).2.1 b).2, ← ((hV P' hP').2.1 b).2, hVAux5]

theorem value_eq_one_of_zero_coordinates (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  have : Multiplicative.toAdd a = toLex (0, 0) := by
    apply_fun ofLex
    ext <;> simp [hl, ho]
  rw [← WithZero.coe_one]; congr 1

theorem value_lt_one_iff_order_pos (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) : γ < 1 ↔ 0 < secondaryOrder γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, ← toLex_ofLex (Multiplicative.toAdd a),
      Prod.Lex.toLex_lt_toLex]
  simp [hl]

theorem place_nonzero_scalar_value {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hWitness : IsGeometricValuation ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  value_eq_one_of_zero_coordinates _ (by rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hc) (hWitness.1 _) (hWitness.2 c)

theorem top_component_aeval_degree_bound (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ degreeOf 1 Φ := by
  rw [(homogeneousComponent Φ.totalDegree Φ).as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  apply monomial_le_degreeOf
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm
  · exact hm
  · exact absurd rfl hm

def bivariateEquiv : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans ((finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℂ (Fin 1))))

theorem bivariate_equiv_x_zero : bivariateEquiv (X 0) = Polynomial.C Polynomial.X := by
  have h : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [bivariateEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_left]
  rw [h, finSuccEquiv_X_succ]
  simp [uniqueAlgEquiv_apply]

theorem bivariate_equiv_x_one : bivariateEquiv (X 1) = Polynomial.X := by
  simp only [bivariateEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero, Polynomial.map_X]

theorem bivariate_equiv_nat_degree (P : MvPolynomial (Fin 2) ℂ) :
    (bivariateEquiv P).natDegree = degreeOf 1 P := by
  simp only [bivariateEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
  rw [Polynomial.natDegree_map_eq_of_injective (AlgEquiv.injective _), natDegree_finSuccEquiv]
  have := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa using this

theorem bivariate_top_coeff_constant (P : MvPolynomial (Fin 2) ℂ) (h : P.totalDegree ≤ degreeOf 1 P) :
    ∃ c : ℂ, (bivariateEquiv P).coeff (degreeOf 1 P) = Polynomial.C c := by
  simp only [bivariateEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  set Q := finSuccEquiv ℂ 1 (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P)
  by_cases h0 : Q.coeff (degreeOf 1 P) = 0
  · exact ⟨0, by simp [h0]⟩
  have h1 : (Q.coeff (degreeOf 1 P)).totalDegree + degreeOf 1 P ≤
      (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree :=
    totalDegree_coeff_finSuccEquiv_add_le _ _ h0
  have h2 : (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree ≤ P.totalDegree :=
    totalDegree_rename_le _ _
  have h3 : (Q.coeff (degreeOf 1 P)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h3
  refine ⟨(Q.coeff (degreeOf 1 P)).coeff 0, ?_⟩
  rw [h3]
  simp [uniqueAlgEquiv_apply]

theorem bivariate_equiv_eval {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval₂ (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y (bivariateEquiv Q) =
      aeval ![x, y] Q := by
  have : (Polynomial.eval₂RingHom (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y).comp
      (bivariateEquiv : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ)) =
      (aeval ![x, y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := bivariateEquiv.commutes r
      simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] at h
      simp [h]
    · intro i
      fin_cases i
      · simp [bivariate_equiv_x_zero]
      · simp [bivariate_equiv_x_one]
  exact RingHom.congr_fun this Q

theorem irreducible_curve_relation {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (hirr : Irreducible Φ)
    (hinf : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (x y : L) (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (h0 : aeval ![x, y] Φ = 0) :
    finrank ℂ⟮x⟯ L = Φ.totalDegree := by
  have hDegreeOne : degreeOf 1 Φ = Φ.totalDegree :=
    le_antisymm (degreeOf_le_totalDegree _ _) (hinf ▸ top_component_aeval_degree_bound Φ)
  set Ψ := bivariateEquiv Φ with hΨ
  have hPsiDegree2 : Ψ.natDegree = Φ.totalDegree := by rw [hΨ, bivariate_equiv_nat_degree, hDegreeOne]
  obtain ⟨c, hc⟩ := bivariate_top_coeff_constant Φ hDegreeOne.ge
  have hlc : Ψ.leadingCoeff = Polynomial.C c := by
    rw [Polynomial.leadingCoeff, hPsiDegree2, ← hDegreeOne]; exact hc
  have hPsiIrreducible : Irreducible Ψ := (MulEquiv.irreducible_iff bivariateEquiv).2 hirr
  have hc0 : c ≠ 0 := by
    intro h
    apply hPsiIrreducible.ne_zero
    rw [← Polynomial.leadingCoeff_eq_zero, hlc, h, Polynomial.C_0]
  set normalizedPsi := Polynomial.C (Polynomial.C c⁻¹) * Ψ with hPhiMon
  have hMon : normalizedPsi.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [hlc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1])
  have hNormalizedIrreducible : Irreducible normalizedPsi := (irreducible_isUnit_mul
    (Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2
        (inv_ne_zero hc0))))).2 hPsiIrreducible
  have hG : Irreducible (normalizedPsi.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) :=
    (hMon.irreducible_iff_irreducible_map_fraction_map).1 hNormalizedIrreducible
  set φ := RatFunc.algEquivOfTranscendental x hx
  set P := (normalizedPsi.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).map φ.toRingEquiv.toRingHom with hP
  have hPirr : Irreducible P :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.toRingEquiv)).2 hG
  have hMonic2 : P.Monic := (hMon.map _).map _
  have hPdeg : P.natDegree = Φ.totalDegree := by
    rw [(hMon.map _).natDegree_map, hMon.natDegree_map, hPhiMon,
      Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.2 (inv_ne_zero hc0)), hPsiDegree2]
  have hPy : Polynomial.aeval y P = 0 := by
    have hg : (algebraMap ℂ⟮x⟯ L).comp ((φ.toRingEquiv.toRingHom).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ))) =
        (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, φ, RatFunc.algEquivOfTranscendental_algebraMap]
      simp
    rw [hP, Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map, hg, hPhiMon,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hΨ, bivariate_equiv_eval, h0, mul_zero]
  have hMin2 : P = minpoly ℂ⟮x⟯ y := minpoly.eq_of_irreducible_of_monic hPirr hPy hMonic2
  have hint : IsIntegral ℂ⟮x⟯ y := ⟨P, hMonic2, hPy⟩
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hxy]; trivial
    have hle := IntermediateField.adjoin_le_subfield ℂ {x, y}
      (K := (IntermediateField.adjoin ℂ⟮x⟯ {y}).toSubfield) ?_ ?_
    · exact hle hz
    · rintro _ ⟨c, rfl⟩
      exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem ⟨algebraMap ℂ L c,
        ℂ⟮x⟯.algebraMap_mem c⟩
    · intro w hw
      rcases hw with h | h
      · rw [h]; exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem (AdjoinSimple.gen ℂ x)
      · rw [Set.mem_singleton_iff.mp h]; exact IntermediateField.subset_adjoin _ _ rfl
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← hMin2,
    hPdeg]

theorem solution_curve_field_data (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : IsPlaneCurveModel n c f Φ L x y) :
    ∃ T : Finset (Valuation L Γ), (∀ v, v ∈ T ↔ IsNormalizedPlace v ∧ v (Polynomial.aeval x f) < 1) ∧
      (∀ v ∈ T, 1 ≤ secondaryOrder (v (Polynomial.aeval x f))) ∧
      ∑ v ∈ T, (secondaryOrder (v (Polynomial.aeval x f))).toNat = Φ.totalDegree * f.natDegree := by
  obtain ⟨hL, hx, hxy, hPhi, -⟩ := hP.field
  have hrank : finrank ℂ⟮x⟯ L = Φ.totalDegree :=
    irreducible_curve_relation Φ hP.exists_torsion_mul_eval_ne_zero.1 (hP.inf _ rfl).1 x y hx hxy hPhi
  set hFixedLeft := f.map (Int.castRingHom ℂ) with hfC
  have hfx : Polynomial.aeval x f = Polynomial.aeval x hFixedLeft := by
    rw [hfC, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hsep : hFixedLeft.Separable := by
    have h := hP.cover.1.1.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
      from RingHom.ext_int _ _] at h
  have hfNeZero2 : hFixedLeft ≠ 0 := fun h => Polynomial.not_separable_zero (h ▸ hsep)
  have hnd : hFixedLeft.roots.Nodup := Polynomial.nodup_roots hsep
  set S := hFixedLeft.roots.toFinset with hS
  have hcard : S.card = f.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hfC,
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
  have hProdBound : hFixedLeft = Polynomial.C hFixedLeft.leadingCoeff * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := hFixedLeft) IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hfv : ∀ v : Valuation L Γ, IsGeometricValuation ℂ v →
      v (Polynomial.aeval x f) = ∏ a ∈ S, v (x - algebraMap ℂ L a) := by
    intro v hWitness
    rw [hfx, hProdBound, map_mul, Polynomial.aeval_C, map_mul,
      place_nonzero_scalar_value v hWitness _ (Polynomial.leadingCoeff_ne_zero.2 hfNeZero2), one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hA : ∀ a : ℂ, ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ IsNormalizedPlace v ∧ v (x - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (secondaryOrder (v (x - algebraMap ℂ L a))).toNat = finrank ℂ⟮x⟯ L :=
    fun a => (exists_place_over_parameter_value hL x hx a).2
  choose IsChartData hScaleLower6 using hA
  have hBase4 : ∀ a b : ℂ, a ≠ b → ∀ v : Valuation L Γ, IsGeometricValuation ℂ v →
      v (x - algebraMap ℂ L a) < 1 → v (x - algebraMap ℂ L b) = 1 := by
    intro a b hab v hWitness h
    have hc := place_nonzero_scalar_value v hWitness (a - b) (sub_ne_zero.2 hab)
    have e : x - algebraMap ℂ L b = algebraMap ℂ L (a - b) + (x - algebraMap ℂ L a) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact h), hc]
  have hValEvalEq : ∀ a ∈ S, ∀ v ∈ IsChartData a, v (Polynomial.aeval x f) = v (x - algebraMap ℂ L a) := by
    intro a ha v hWitness
    obtain ⟨hV5, hva⟩ := ((hScaleLower6 a).1 v).1 hWitness
    rw [hfv v hV5.1, ← Finset.mul_prod_erase S _ ha, Finset.prod_eq_one, mul_one]
    intro b hb
    exact hBase4 a b (Finset.ne_of_mem_erase hb).symm v hV5.1 hva
  have hmem : ∀ v, v ∈ S.biUnion IsChartData ↔ IsNormalizedPlace v ∧ v (Polynomial.aeval x f) < 1 := by
    intro v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hWitness⟩
      refine ⟨(((hScaleLower6 a).1 v).1 hWitness).1, ?_⟩
      rw [hValEvalEq a ha v hWitness]
      exact (((hScaleLower6 a).1 v).1 hWitness).2
    · rintro ⟨hV5, hlt⟩
      rw [hfv v hV5.1] at hlt
      by_contra hno
      simp only [not_exists, not_and] at hno
      have h1 : 1 ≤ ∏ a ∈ S, v (x - algebraMap ℂ L a) := Finset.one_le_prod fun a ha =>
        not_lt.1 fun h => hno a ha (((hScaleLower6 a).1 v).2 ⟨hV5, h⟩)
      exact absurd hlt (not_lt.2 h1)
  have hdisj : (S : Set ℂ).PairwiseDisjoint IsChartData := by
    intro a _ b _ hNonzero
    refine Finset.disjoint_left.2 fun v hWitness hv' => ?_
    obtain ⟨hV5, hva⟩ := ((hScaleLower6 a).1 v).1 hWitness
    exact (((hScaleLower6 b).1 v).1 hv').2.ne (hBase4 a b hNonzero v hV5.1 hva)
  refine ⟨S.biUnion IsChartData, hmem, fun v hWitness => ?_, ?_⟩
  · obtain ⟨hV5, hlt⟩ := (hmem v).1 hWitness
    have hNonzero : v (Polynomial.aeval x f) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, hfx]
      exact fun h => hx ⟨hFixedLeft, hfNeZero2, h⟩
    have := (value_lt_one_iff_order_pos _ hNonzero (hV5.1.1 _)).1 hlt
    omega
  · rw [Finset.sum_biUnion hdisj]
    have hq : ∀ a ∈ S, ∑ v ∈ IsChartData a, (secondaryOrder (v (Polynomial.aeval x f))).toNat =
        finrank ℂ⟮x⟯ L := by
      intro a ha
      rw [← (hScaleLower6 a).2]
      exact Finset.sum_congr rfl fun v hWitness => by rw [hValEvalEq a ha v hWitness]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hcard, hrank, mul_comm]

def orderValue (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_order_value_of_dim_zero (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) : γ = orderValue (secondaryOrder γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold size2 at hl
  unfold secondaryOrder orderValue
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg] at hl ⊢
  congr 1
  rw [← hl]
  rfl

theorem order_value_le_iff (a b : ℤ) : orderValue a ≤ orderValue b ↔ b ≤ a := by
  unfold orderValue
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem order_value_mul (a b : ℤ) :
    orderValue a * orderValue b = orderValue (a + b) := by
  unfold orderValue
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  apply ofLex.injective
  simp
  try ring

theorem order_value_zero : orderValue 0 = 1 := by
  unfold orderValue
  simp
  rfl

theorem order_value_one_pow (k : ℕ) : orderValue 1 ^ k = orderValue k := by
  induction k with
  | zero => simp [order_value_zero]
  | succ k ih => rw [pow_succ, ih, order_value_mul]; push_cast; rfl

theorem place_eq_order_value {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hWitness : IsGeometricValuation ℂ v)
    (x : L) (hx : x ≠ 0) : v x = orderValue (secondaryOrder (v x)) :=
  eq_order_value_of_dim_zero _ ((Valuation.ne_zero_iff v).mpr hx) (hWitness.1 x)

theorem place_nonzero_const_eq_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hWitness : IsGeometricValuation ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [place_eq_order_value v hWitness _ ((map_ne_zero (algebraMap ℂ L)).mpr hc), hWitness.2 c, order_value_zero]

theorem place_const_le_one2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hWitness : IsGeometricValuation ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [place_nonzero_const_eq_one v hWitness c hc]

theorem uniformizer_value_eq {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hWitness : IsGeometricValuation ℂ v)
    (π : L) (hπ : secondaryOrder (v π) = 1) : π ≠ 0 ∧ v π = orderValue 1 := by
  have h0 : π ≠ 0 := by
    rintro rfl
    simp [secondaryOrder] at hπ
  exact ⟨h0, by rw [place_eq_order_value v hWitness π h0, hπ]⟩

theorem uniformizer_value_lt_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hWitness : IsGeometricValuation ℂ v)
    (π : L) (hπ : secondaryOrder (v π) = 1) (x : L) (hx : v x < 1) : v x ≤ v π := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨n, hn⟩ : ∃ n, v x = orderValue n := ⟨_, place_eq_order_value v hWitness x h0⟩
  rw [(uniformizer_value_eq v hWitness π hπ).2, hn, order_value_le_iff]
  rw [hn, ← order_value_zero] at hx
  have : ¬ n ≤ 0 := fun h => (not_le.mpr hx) ((order_value_le_iff _ _).mpr h)
  omega

theorem uniformizer_pow_value {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hWitness : IsGeometricValuation ℂ v)
    (π : L) (hπ : secondaryOrder (v π) = 1) (x : L) (hx : x ≠ 0) : ∃ c : ℕ, v π ^ c ≤ v x := by
  obtain ⟨n, hn⟩ : ∃ n, v x = orderValue n := ⟨_, place_eq_order_value v hWitness x hx⟩
  refine ⟨n.toNat, ?_⟩
  rw [(uniformizer_value_eq v hWitness π hπ).2, order_value_one_pow, hn, order_value_le_iff]
  omega

theorem uniformizer_order_bound {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hWitness : IsGeometricValuation ℂ v) (π : L) (hπ : secondaryOrder (v π) = 1) (a b : ℕ) (hab : a ≤ b) :
    v π ^ b ≤ v π ^ a := by
  rw [(uniformizer_value_eq v hWitness π hπ).2, order_value_one_pow, order_value_one_pow, order_value_le_iff]
  exact_mod_cast hab

theorem uniformizer_transcendental2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hWitness : IsGeometricValuation ℂ v) (π : L) (hπ : secondaryOrder (v π) = 1) : v π < 1 := by
  rw [(uniformizer_value_eq v hWitness π hπ).2, ← order_value_zero]
  refine lt_of_le_of_ne ((order_value_le_iff _ _).mpr (by norm_num)) (fun e => ?_)
  have := (order_value_le_iff 0 1).mp e.ge
  omega

def placeSubalgebra {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hWitness : IsGeometricValuation ℂ v) :
    Subalgebra ℂ L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' c := place_const_le_one2 v hWitness c

theorem mem_place_subalgebra {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hWitness : IsGeometricValuation ℂ v) (x : L) (hx : v x ≤ 1) (g : Polynomial ℂ) :
    v (Polynomial.aeval x g) ≤ 1 := by
  have h := (Polynomial.aeval (⟨x, hx⟩ : placeSubalgebra v hWitness) g).2
  have e : ((Polynomial.aeval (⟨x, hx⟩ : placeSubalgebra v hWitness) g : placeSubalgebra v hWitness) : L) =
      Polynomial.aeval x g :=
    (Polynomial.aeval_algHom_apply (placeSubalgebra v hWitness).val _ g).symm
  rw [← e]
  exact h

def evalNestedPolynomial {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) :
    Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.aeval p0).toRingHom y

theorem eval_nested_polynomial_const {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) (g : Polynomial ℂ) :
    evalNestedPolynomial p0 y (Polynomial.C g) = Polynomial.aeval p0 g := by
  simp [evalNestedPolynomial]

theorem map_eval_nested_polynomial {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (p0 y : A) (P : Polynomial (Polynomial ℂ)) :
    φ (evalNestedPolynomial p0 y P) = evalNestedPolynomial (φ p0) (φ y) P := by
  show φ.toRingHom (Polynomial.eval₂ (Polynomial.aeval p0).toRingHom y P) =
    Polynomial.eval₂ (Polynomial.aeval (φ p0)).toRingHom (φ y) P
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    simp
  · simp

theorem place_subtraction_bound {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hWitness : IsGeometricValuation ℂ v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) (P : Polynomial (Polynomial ℂ)) :
    v (evalNestedPolynomial x y P) ≤ 1 := by
  have h := (evalNestedPolynomial (⟨x, hx⟩ : placeSubalgebra v hWitness) ⟨y, hy⟩ P).2
  have e := map_eval_nested_polynomial (placeSubalgebra v hWitness).val ⟨x, hx⟩ ⟨y, hy⟩ P
  have e2 : evalNestedPolynomial x y P =
      ((evalNestedPolynomial (⟨x, hx⟩ : placeSubalgebra v hWitness) ⟨y, hy⟩ P : placeSubalgebra v hWitness) : L) :=
    e.symm
  rw [e2]
  exact h

theorem place_nested_eval_bound {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hWitness : IsGeometricValuation ℂ v) (p0 x y : L) (hp : v p0 ≤ 1) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : Polynomial (Polynomial ℂ)) :
    v (evalNestedPolynomial p0 x P - evalNestedPolynomial p0 y P) ≤ v (x - y) := by
  set O := placeSubalgebra v hWitness
  let f : Polynomial ℂ →+* O := (Polynomial.aeval (⟨p0, hp⟩ : O)).toRingHom
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : O) ⟨y, hy⟩ (P.map f)
  have e : ∀ z : O, evalNestedPolynomial p0 (z : L) P = (((P.map f).eval z : O) : L) := by
    intro z
    have := map_eval_nested_polynomial O.val ⟨p0, hp⟩ z P
    rw [← Polynomial.eval₂_eq_eval_map]
    exact this.symm
  have e1 := e ⟨x, hx⟩
  have e2 := e ⟨y, hy⟩
  simp only at e1 e2
  rw [e1, e2, ← Subalgebra.coe_sub, hk, Subalgebra.coe_mul, map_mul]
  exact mul_le_of_le_one_right' k.2

theorem uniformizer_polynomial_bound {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hWitness : IsGeometricValuation ℂ v) (π : L) (hπ : secondaryOrder (v π) = 1)
    (hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1) (N : ℕ) :
    ∀ w, v w ≤ 1 → ∃ U : Polynomial ℂ, v (w - Polynomial.aeval π U) ≤ v π ^ N := by
  obtain ⟨hPiNeZero, -⟩ := uniformizer_value_eq v hWitness π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hPiNeZero)
  induction N with
  | zero =>
    intro w hw
    exact ⟨0, by simpa using hw⟩
  | succ N ih =>
    intro w hw
    obtain ⟨g, hg⟩ := hres w hw
    have hle := uniformizer_value_lt_one v hWitness π hπ _ hg
    have hwAux13 : π * ((w - algebraMap ℂ L g) / π) = w - algebraMap ℂ L g := by
      field_simp
    have hw' : v ((w - algebraMap ℂ L g) / π) ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, hwAux13, mul_one]
      exact hle
    obtain ⟨U, hU⟩ := ih _ hw'
    refine ⟨Polynomial.C g + Polynomial.X * U, ?_⟩
    have e : w - Polynomial.aeval π (Polynomial.C g + Polynomial.X * U) =
        π * ((w - algebraMap ℂ L g) / π - Polynomial.aeval π U) := by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, hwAux13]
      ring
    rw [e, map_mul, pow_succ']
    exact mul_le_mul' le_rfl hU

theorem uniformizer_residue_reduction {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (hWitness : IsGeometricValuation ℂ v) (π : L) (hπ : secondaryOrder (v π) = 1) :
    ∀ N : ℕ, ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ v π ^ (N + 1) →
      v (Polynomial.aeval π (Polynomial.derivative G)) ≤ v π ^ N := by
  obtain ⟨hPiNeZero, -⟩ := uniformizer_value_eq v hWitness π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hPiNeZero)
  have hϖ := uniformizer_transcendental2 v hWitness π hπ
  have hint : ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ 1 :=
    fun G => mem_place_subalgebra v hWitness π (le_of_lt hϖ) G
  intro N
  induction N with
  | zero =>
    intro G _
    simpa using hint _
  | succ n ih =>
    intro G hG
    have hDecomp := Polynomial.X_mul_divX_add G
    have hRealization : Polynomial.aeval π G =
        π * Polynomial.aeval π G.divX + algebraMap ℂ L (G.coeff 0) := by
      conv_lhs => rw [← hDecomp]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have hDerivative : Polynomial.derivative G =
        G.divX + Polynomial.X * Polynomial.derivative G.divX := by
      conv_lhs => rw [← hDecomp]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, one_mul, add_zero]
    have hPiAux6 : v π ^ (n + 1 + 1) ≤ v π := by
      simpa using uniformizer_order_bound v hWitness π hπ 1 (n + 1 + 1) (by omega)
    have h0 : G.coeff 0 = 0 := by
      by_contra hc
      have e : algebraMap ℂ L (G.coeff 0) =
          Polynomial.aeval π G - π * Polynomial.aeval π G.divX := by
        rw [hRealization]
        ring
      have h1 : v (algebraMap ℂ L (G.coeff 0)) < 1 := by
        rw [e]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (hG.trans hPiAux6) hϖ) ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hϖ
      rw [place_nonzero_const_eq_one v hWitness _ hc] at h1
      exact lt_irrefl _ h1
    have h1 : v (Polynomial.aeval π G.divX) ≤ v π ^ (n + 1) := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, ← pow_succ']
      have e : π * Polynomial.aeval π G.divX = Polynomial.aeval π G := by
        rw [hRealization, h0, map_zero, add_zero]
      rw [e]
      exact hG
    have h2 := ih G.divX h1
    rw [hDerivative, map_add, map_mul, Polynomial.aeval_X]
    refine (v.map_add _ _).trans (max_le h1 ?_)
    rw [map_mul, pow_succ']
    exact mul_le_mul' le_rfl h2

theorem exists_nested_polynomial_expansion (P : Polynomial (Polynomial ℂ)) :
    ∃ P' : Polynomial (Polynomial ℂ), ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (δ : Derivation ℂ A A) (p0 y : A),
      δ (evalNestedPolynomial p0 y P) = evalNestedPolynomial p0 y P' * δ p0 +
        evalNestedPolynomial p0 y (Polynomial.derivative P) * δ y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    intro A _ _ δ p0 y
    rw [map_add, map_add, Polynomial.derivative_add, map_add, map_add, hp' A δ p0 y,
      hq' A δ p0 y]
    ring
  | monomial n a =>
    refine ⟨Polynomial.monomial n (Polynomial.derivative a), ?_⟩
    intro A _ _ δ p0 y
    simp only [evalNestedPolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem clear_rational_function_denominators {L : Type} [Field L] [Algebra ℂ L] (π : L)
    (p : Polynomial ℂ⟮π⟯) : ∃ (P : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ),
      Polynomial.aeval π s ≠ 0 ∧ P.map (Polynomial.aeval π).toRingHom =
        Polynomial.C (Polynomial.aeval π s) * p.map (algebraMap ℂ⟮π⟯ L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨hMulBound6, s1, hs1, e1⟩ := hp
    obtain ⟨BinaryPolynomial2, s2, hSqrtLe4, e2⟩ := hq
    refine ⟨Polynomial.C s2 * hMulBound6 + Polynomial.C s1 * BinaryPolynomial2, s1 * s2, by simp [hs1, hSqrtLe4], ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e1, e2, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  | monomial n c =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (c : L)).mp c.2
    by_cases hs : Polynomial.aeval π s = 0
    · have hc : c = 0 := by
        apply Subtype.ext
        simp [hrs, hs]
      refine ⟨0, 1, by simp, ?_⟩
      simp [hc]
    · refine ⟨Polynomial.monomial n r, s, hs, ?_⟩
      simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem exists_polynomial_relation_over_param {L : Type} [Field L] [Algebra ℂ L] (π : L) (hπ : Transcendental ℂ π)
    (hfin : FiniteDimensional ℂ⟮π⟯ L) (u : L) :
    ∃ P : Polynomial (Polynomial ℂ), evalNestedPolynomial π u P = 0 ∧
      evalNestedPolynomial π u (Polynomial.derivative P) ≠ 0 := by
  have hex : ∃ n, ∃ P : Polynomial (Polynomial ℂ),
      P ≠ 0 ∧ evalNestedPolynomial π u P = 0 ∧ P.natDegree = n := by
    obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℂ⟮π⟯) u
    obtain ⟨P, s, hs, hP⟩ := clear_rational_function_denominators π p
    refine ⟨P.natDegree, P, ?_, ?_, rfl⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hP
      rcases mul_eq_zero.mp hP.symm with h | h
      · exact hs (Polynomial.C_eq_zero.mp h)
      · exact hp0 (Polynomial.map_injective _ (algebraMap ℂ⟮π⟯ L).injective (by simpa using h))
    · have e : evalNestedPolynomial π u P = (P.map (Polynomial.aeval π).toRingHom).eval u := by
        simp only [evalNestedPolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
      rw [e, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpu,
        mul_zero]
  classical
  obtain ⟨P, hP0, hPEq2, hPrimePowLe⟩ := Nat.find_spec hex
  refine ⟨P, hPEq2, fun hd => ?_⟩
  have hnNonneg : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, eval_nested_polynomial_const] at hPEq2
    apply hπ
    refine ⟨P.coeff 0, ?_, hPEq2⟩
    intro hc
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hdNonneg : Polynomial.derivative P ≠ 0 :=
    fun h => hnNonneg (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative P).natDegree < Nat.find hex := by
    rw [← hPrimePowLe]
    exact Polynomial.natDegree_derivative_lt hnNonneg
  exact Nat.find_min hex hlt ⟨_, hdNonneg, hd, rfl⟩

theorem normalized_place_residue_constant {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (v : Valuation L Γ)
    (hWitness : IsNormalizedPlace v) (π : L) (hπ : secondaryOrder (v π) = 1) (D : Derivation ℂ L L) (u : L) (hu : v u ≤ 1) :
    v (D u) ≤ v (D π) := by
  have hLabelBound : IsGeometricValuation ℂ v := hWitness.1
  have hϖ := uniformizer_transcendental2 v hLabelBound π hπ
  have hPiValue : v π ≤ 1 := le_of_lt hϖ
  have hPiTrans : Transcendental ℂ π := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 π halg
    have := hLabelBound.2 c
    rw [hc, hπ] at this
    exact one_ne_zero this
  have hfin : FiniteDimensional ℂ⟮π⟯ L := (exists_place_over_parameter_value hL π hPiTrans 0).1
  have hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1 := fun w hw =>
    place_value_dim_zero v (fun c hc => place_nonzero_const_eq_one v hLabelBound c hc) hPiTrans hϖ hw
  obtain ⟨P, hP0, hNatDegEq⟩ := exists_polynomial_relation_over_param π hPiTrans hfin u
  obtain ⟨c, hc⟩ := uniformizer_pow_value v hLabelBound π hπ _ hNatDegEq
  obtain ⟨U, hU⟩ := uniformizer_polynomial_bound v hLabelBound π hπ hres (c + 1) u hu
  obtain ⟨P', hP'⟩ := exists_nested_polynomial_expansion P
  have hLc := hP' L D π u
  rw [hP0, map_zero] at hLc
  have hBc := hP' (Polynomial ℂ) Polynomial.derivative' Polynomial.X U
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one] at hBc
  have hPowEq3 : v (Polynomial.aeval π U) ≤ 1 := mem_place_subalgebra v hLabelBound π hPiValue U
  have hEvalPi : ∀ R, Polynomial.aeval π (evalNestedPolynomial Polynomial.X U R) =
      evalNestedPolynomial π (Polynomial.aeval π U) R := by
    intro R
    have := map_eval_nested_polynomial (Polynomial.aeval π : Polynomial ℂ →ₐ[ℂ] L) Polynomial.X U R
    rwa [Polynomial.aeval_X] at this
  have hQ : v (Polynomial.aeval π (evalNestedPolynomial Polynomial.X U P)) ≤ v π ^ (c + 1) := by
    rw [hEvalPi, ← sub_zero (evalNestedPolynomial π (Polynomial.aeval π U) P), ← hP0]
    refine (place_nested_eval_bound v hLabelBound π _ u hPiValue hPowEq3 hu P).trans ?_
    rw [Valuation.map_sub_swap]
    exact hU
  have hDvd2 := uniformizer_residue_reduction v hLabelBound π hπ c _ hQ
  rw [hBc, map_add, map_mul, hEvalPi, hEvalPi] at hDvd2
  have hs : v (Polynomial.aeval π (Polynomial.derivative U)) ≤ 1 :=
    mem_place_subalgebra v hLabelBound π hPiValue _
  have ha := place_nested_eval_bound v hLabelBound π u _ hPiValue hu hPowEq3 P'
  have hb := place_nested_eval_bound v hLabelBound π u _ hPiValue hu hPowEq3 (Polynomial.derivative P)
  have hPowBound8 : v π ^ (c + 1) ≤ v π ^ c := uniformizer_order_bound v hLabelBound π hπ _ _ (by omega)
  set s := Polynomial.aeval π (Polynomial.derivative U)
  set a := evalNestedPolynomial π u P'
  set b := evalNestedPolynomial π u (Polynomial.derivative P)
  set a' := evalNestedPolynomial π (Polynomial.aeval π U) P'
  set b' := evalNestedPolynomial π (Polynomial.aeval π U) (Polynomial.derivative P)
  have hr : v (a + b * s) ≤ v π ^ c := by
    have e : a + b * s = (a - a') + (b - b') * s + (a' + b' * s) := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) hDvd2)
    · exact (ha.trans hU).trans hPowBound8
    · rw [map_mul]
      exact (mul_le_of_le_one_right' hs).trans ((hb.trans hU).trans hPowBound8)
  have hNonneg6 : b ≠ 0 := hNatDegEq
  have e1 : b * ((a + b * s) / b) = a + b * s := by field_simp
  have hAux : D u = (s - (a + b * s) / b) * D π := by
    apply mul_left_cancel₀ hNonneg6
    linear_combination (-1 : L) * hLc + D π * e1
  rw [hAux, map_mul]
  refine mul_le_of_le_one_left' ?_
  refine (v.map_sub _ _).trans (max_le hs ?_)
  have hvb : 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hNonneg6)
  rw [← mul_le_mul_iff_right₀ hvb, ← map_mul, e1, mul_one]
  exact hr.trans hc

theorem unit_value_of_zero_order (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl' : (ofLex (Multiplicative.toAdd g)).1 = 0 := by simpa [size2] using hl
  have ho' : (ofLex (Multiplicative.toAdd g)).2 = 0 := by simpa [secondaryOrder] using ho
  have hg : g = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl'
    · simpa using ho'
  rw [hg]
  rfl

theorem normalized_place_const_le_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hWitness : IsNormalizedPlace v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h0 : v (algebraMap ℂ L c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).mpr hc
    rw [unit_value_of_zero_order _ h0 (hWitness.1.1 _) (hWitness.1.2 c)]

theorem exists_rat_func_derivation (K : Type) [Field K] :
    ∃ d : Derivation K (RatFunc K) (RatFunc K), d RatFunc.X = 1 := by
  have : Algebra.FormallyEtale (Polynomial K) (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial K))
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (Polynomial K) (RatFunc K)
  let g : Ω[Polynomial K⁄K] →ₗ[Polynomial K] RatFunc K :=
    (Algebra.linearMap (Polynomial K) (RatFunc K)).comp
      (KaehlerDifferential.polynomialEquiv K).toLinearMap
  refine ⟨(hb.lift g).compDer (KaehlerDifferential.D K (RatFunc K)), ?_⟩
  change hb.lift g (KaehlerDifferential.D K (RatFunc K) RatFunc.X) = 1
  rw [← RatFunc.algebraMap_X,
    ← KaehlerDifferential.map_D K K (Polynomial K) (RatFunc K), hb.lift_eq]
  simp [g, KaehlerDifferential.polynomialEquiv_D]

theorem exists_derivation_of_finite_extension {L : Type} [Field L] [Algebra ℂ L] (x : L) (hx : Transcendental ℂ x)
    [FiniteDimensional ℂ⟮x⟯ L] : ∃ E : Derivation ℂ L L, E x = 1 := by
  obtain ⟨d, hd⟩ := exists_rat_func_derivation ℂ
  let e := RatFunc.algEquivOfTranscendental x hx
  let d' : Derivation ℂ ℂ⟮x⟯ ℂ⟮x⟯ := Derivation.mk'
    ((e.toLinearEquiv.toLinearMap.comp d.toLinearMap).comp e.symm.toLinearEquiv.toLinearMap)
    (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  have hDerivConst4 : ∀ c : ℂ, d' (algebraMap ℂ ℂ⟮x⟯ c) = 0 := fun c => d'.map_algebraMap c
  have hDerivGen : d' (IntermediateField.AdjoinSimple.gen ℂ x) = 1 := by
    change e (d (e.symm _)) = 1
    rw [RatFunc.algEquivOfTranscendental_symm_gen, hd, map_one]
  let : Differential ℂ⟮x⟯ :=
    ⟨Derivation.mk' d'.toLinearMap.toAddMonoidHom.toIntLinearMap (fun a b => d'.leibniz a b)⟩
  let := Differential.differentialFiniteDimensional ℂ⟮x⟯ L
  have := Differential.differentialAlgebraFiniteDimensional (F := ℂ⟮x⟯) (K := L)
  have hE : ∀ u : ℂ⟮x⟯, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ⟮x⟯ L u) =
      algebraMap ℂ⟮x⟯ L (d' u) := fun u => by
    rw [DifferentialAlgebra.deriv_algebraMap]
    rfl
  have hc : ∀ c : ℂ, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ L c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hE, hDerivConst4, map_zero]
  refine ⟨Derivation.mk'
    { toFun := (Differential.deriv : Derivation ℤ L L)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c u => by
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => Derivation.leibniz _ a b), ?_⟩
  change (Differential.deriv : Derivation ℤ L L) x = 1
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℂ x, hE, hDerivGen, map_one]

theorem derivation_vanishes_on_adjoin2 {L : Type} [Field L] [Algebra ℂ L] (x : L) (F : Derivation ℂ L L)
    (hF : F x = 0) : ∀ c ∈ ℂ⟮x⟯, F c = 0 := by
  let K0 : IntermediateField ℂ L :=
    { carrier := {u | F u = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.map_add, ha, hb, add_zero]
      zero_mem' := by simp
      algebraMap_mem' := fun c => F.map_algebraMap c
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [F.leibniz_inv, ha, smul_zero] }
  have hle : ℂ⟮x⟯ ≤ K0 := IntermediateField.adjoin_simple_le_iff.mpr hF
  exact fun c hc => hle hc

theorem derivation_zero_of_parameter_zero {L : Type} [Field L] [Algebra ℂ L] (x : L) [FiniteDimensional ℂ⟮x⟯ L]
    (F : Derivation ℂ L L) (hF : F x = 0) (u : L) : F u = 0 := by
  have hk := derivation_vanishes_on_adjoin2 x F hF
  let F' : Derivation ℂ⟮x⟯ L L := Derivation.mk'
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun c u => by
        rw [Algebra.smul_def, F.leibniz, show F (algebraMap ℂ⟮x⟯ L c) = 0 from hk _ c.2]
        simp [Algebra.smul_def] }
    (fun a b => F.leibniz a b)
  have hu : IsIntegral ℂ⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hsep : (minpoly ℂ⟮x⟯ u).Separable := (minpoly.irreducible hu).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval ℂ⟮x⟯ u)
  have h := F'.map_aeval (minpoly ℂ⟮x⟯ u) u
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  have h2 : F' u = F u := rfl
  rw [h2] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd

theorem exists_curve_parameter_derivation {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (x : L)
    (hx : Transcendental ℂ x) :
    (∃ E : Derivation ℂ L L, E x = 1) ∧ ∀ E : Derivation ℂ L L, E x = 1 →
      (∀ ω : Ω[L⁄ℂ], ω = E.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ L x) ∧
      ∀ ω ∈ regularDifferentials2 ℂ L, ∀ v : Valuation L Γ, IsNormalizedPlace v → ∀ π : L, secondaryOrder (v π) = 1 →
        v (E.liftKaehlerDifferential ω) ≤ v (E π) := by
  have hfin : FiniteDimensional ℂ⟮x⟯ L := (exists_place_over_parameter_value hL x hx 0).1
  refine ⟨exists_derivation_of_finite_extension x hx, fun E hE => ?_⟩
  have hEst : ∀ u : L, KaehlerDifferential.D ℂ L u = E u • KaehlerDifferential.D ℂ L x := by
    intro u
    let G : Derivation ℂ L Ω[L⁄ℂ] := KaehlerDifferential.D ℂ L -
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)).compDer E
    have hG : ∀ φ : Module.Dual L Ω[L⁄ℂ], φ (G u) = 0 := by
      intro φ
      have := derivation_zero_of_parameter_zero x (φ.compDer G) (by simp [G, hE]) u
      simpa using this
    have := (Module.forall_dual_apply_eq_zero_iff L (G u)).mp hG
    simpa [G, sub_eq_zero] using this
  have auxiliaryBlockCompatibility : (LinearMap.id : Ω[L⁄ℂ] →ₗ[L] Ω[L⁄ℂ]) =
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)) ∘ₗ
        E.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext u
    simp [hEst u, hE]
  refine ⟨fun ω => ?_, ?_⟩
  · have := congrArg (fun f => f ω) auxiliaryBlockCompatibility
    simpa using this
  intro ω hω v hWitness π hπ
  have hO : ∀ c : ℂ, algebraMap ℂ L c ∈ v.valuationSubring := fun c =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (normalized_place_const_le_one v hWitness c)
  have h1 := (Submodule.mem_iInf _).mp hω v.valuationSubring
  have h2 := (Submodule.mem_iInf _).mp h1 hO
  clear h1 hω
  induction h2 using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hs
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]
    have hc' : v c ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hc
    have hu' : v u ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hu
    exact (mul_le_of_le_one_left' hc').trans (normalized_place_residue_constant hL v hWitness π hπ E u hu')
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ha hb)
  | smul a b _ hb =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (normalized_place_const_le_one v hWitness a)).trans hb

theorem eq_one_of_zero_dim_and_order {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  have h1 : ofLex (Multiplicative.toAdd a) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl (by omega)
  have h3 : a = 1 := by
    change Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd a))) = 1
    rw [h1]
    rfl
  rw [h3]
  rfl

theorem lt_one_of_order_one2 {γ : Γ} (hl : size2 γ = 0) (ho : secondaryOrder γ = 1) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change toLex (ofLex (Multiplicative.toAdd a)) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem normalized_place_const_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsNormalizedPlace v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  refine eq_one_of_zero_dim_and_order ?_ (hWitness.1.1 _) (hWitness.1.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap ℂ L).injective]
  exact hc

theorem normalized_place_scalar_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsNormalizedPlace v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (normalized_place_const_eq_one hWitness c hc).le

theorem normalized_place_uniformizer_exists {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L)
    {v : Valuation L Γ} (hWitness : IsNormalizedPlace v) (z : L) (hz : v z ≤ 1) :
    ∃ c : ℂ, v (z - algebraMap ℂ L c) < 1 := by
  obtain ⟨π, hπ⟩ := hWitness.2
  have hPiValue : v π < 1 := lt_one_of_order_one2 (hWitness.1.1 π) hπ
  have hStepError : Transcendental ℂ π := by
    intro ha
    obtain ⟨c, hc⟩ := hL.2 π ha
    have h0 := hWitness.1.2 c
    rw [hc, hπ] at h0
    exact one_ne_zero h0
  have := (exists_place_over_parameter_value hL π hStepError 0).1
  exact place_value_dim_zero v (fun c hc => normalized_place_const_eq_one hWitness c hc) hStepError hPiValue hz

theorem normalized_place_local_expansion {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (v : Valuation L Γ)
    (hWitness : IsNormalizedPlace v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    ∃ x0 hyPos : ℂ, ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P) < 1 ↔ MvPolynomial.eval ![x0, hyPos] P = 0 := by
  obtain ⟨x0, hx0⟩ := normalized_place_uniformizer_exists hL hWitness x hx
  obtain ⟨hyPos, hy0⟩ := normalized_place_uniformizer_exists hL hWitness y hy
  have hz : ∀ i : Fin 2, v (![x, y] i) ≤ 1 := fun i => by
    fin_cases i
    · simpa using hx
    · simpa using hy
  have hzAux : ∀ i : Fin 2, v (![x, y] i - algebraMap ℂ L (![x0, hyPos] i)) < 1 := fun i => by
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] P)) < 1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have e : MvPolynomial.aeval ![x, y] (p + q) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] (p + q))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] p)) +
            (MvPolynomial.aeval ![x, y] q - algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] q)) := by
        simp only [map_add]; ring
      rw [e]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hp hq)
    | mul_X p i hp =>
      have e : MvPolynomial.aeval ![x, y] (p * MvPolynomial.X i) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] (p * MvPolynomial.X i))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] p)) *
              ![x, y] i +
            algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] p) *
              (![x, y] i - algebraMap ℂ L (![x0, hyPos] i)) := by
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
      rw [e]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ v (MvPolynomial.aeval ![x, y] p -
              algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] p)) * 1 :=
              mul_le_mul' le_rfl (hz i)
          _ < 1 := by rwa [mul_one]
      · rw [map_mul]
        calc _ ≤ 1 * v (![x, y] i - algebraMap ℂ L (![x0, hyPos] i)) :=
              mul_le_mul' (normalized_place_scalar_bound hWitness _) le_rfl
          _ < 1 := by rw [one_mul]; exact hzAux i
  refine ⟨x0, hyPos, fun P => ?_⟩
  have hk := key P
  constructor
  · intro h
    by_contra hNonzero
    have e1 := normalized_place_const_eq_one hWitness _ hNonzero
    have e2 : algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] P) = MvPolynomial.aeval ![x, y] P -
        (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, hyPos] P)) := by ring
    have := lt_of_le_of_lt (v.map_sub _ _) (max_lt h hk)
    rw [← e2, e1] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, map_zero, sub_zero] at hk
    exact hk

def valueAtOrder (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem order_value_at_order (k : ℤ) : secondaryOrder (valueAtOrder k) = k := by
  unfold secondaryOrder valueAtOrder
  simp

theorem value_at_order_lt_iff (k l : ℤ) : valueAtOrder k < valueAtOrder l ↔ l < k := by
  unfold valueAtOrder
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem value_at_order_add (k l : ℤ) :
    valueAtOrder (k + l) = valueAtOrder k * valueAtOrder l := by
  unfold valueAtOrder
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem place_value_at_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a : L} (ha : a ≠ 0) : v a = valueAtOrder (secondaryOrder (v a)) := by
  have h0 : v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hlg := hWitness.1 a
  rw [← hz] at hlg ⊢
  unfold size2 at hlg
  unfold secondaryOrder valueAtOrder
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg ⊢
  rw [neg_neg, ← hlg]
  rfl

theorem place_order_mul {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (v (a * b)) = secondaryOrder (v a) + secondaryOrder (v b) := by
  rw [map_mul, place_value_at_order hWitness ha, place_value_at_order hWitness hb, ← value_at_order_add]
  simp only [order_value_at_order]

theorem place_order_div {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a < v b ↔ secondaryOrder (v b) < secondaryOrder (v a) := by
  rw [place_value_at_order hWitness ha, place_value_at_order hWitness hb, value_at_order_lt_iff, order_value_at_order,
    order_value_at_order]

theorem place_order_comparison {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ secondaryOrder (v b) ≤ secondaryOrder (v a) := by
  rw [← not_lt, ← not_lt, place_order_div hWitness hb ha]

theorem place_order_sum_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a = v b ↔ secondaryOrder (v a) = secondaryOrder (v b) := by
  constructor
  · intro h; rw [h]
  · intro h; rw [place_value_at_order hWitness ha, place_value_at_order hWitness hb, h]

theorem order_of_unit_value : secondaryOrder (1 : Γ) = 0 := by
  have : (1 : Γ) = valueAtOrder 0 := by
    unfold valueAtOrder
    simp
    rfl
  rw [this, order_value_at_order]

theorem place_order_inv {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < secondaryOrder (v a) := by
  have h := place_order_div hWitness ha one_ne_zero
  rwa [map_one, order_of_unit_value] at h

theorem place_order_pow {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a : L} (ha : a ≠ 0) : v a ≤ 1 ↔ 0 ≤ secondaryOrder (v a) := by
  have h := place_order_comparison hWitness ha one_ne_zero
  rwa [map_one, order_of_unit_value] at h

theorem place_order_nonneg_iff {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a : L} (ha : a ≠ 0) : v a = 1 ↔ secondaryOrder (v a) = 0 := by
  have h := place_order_sum_bound hWitness ha one_ne_zero
  rwa [map_one, order_of_unit_value] at h

theorem place_order_pos_iff {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a : L} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (v (a ^ n)) = n * secondaryOrder (v a) := by
  induction n with
  | zero => simp [order_of_unit_value]
  | succ n ih =>
    rw [pow_succ, place_order_mul hWitness (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem place_order_zero_iff {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a : L} (ha : a ≠ 0) : secondaryOrder (v a⁻¹) = - secondaryOrder (v a) := by
  have h := place_order_mul hWitness ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, order_of_unit_value] at h
  omega

theorem place_nonzero_scalar_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [place_order_nonneg_iff hWitness ((map_ne_zero _).mpr hc)]
  exact hWitness.2 c

theorem place_scalar_le_one2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_nonzero_scalar_order hWitness hc).le

theorem exists_local_constant_approximation {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L)
    {v : Valuation L Γ} (hWitness : IsNormalizedPlace v) {π : L} (hπ : secondaryOrder (v π) = 1) (D : Derivation ℂ L L)
    {g : L} (hg : g ≠ 0) (hm : 1 ≤ secondaryOrder (v g)) :
    (D π = 0 → D g = 0) ∧
      (D π ≠ 0 → D g ≠ 0 ∧ secondaryOrder (v (D g)) = secondaryOrder (v g) - 1 + secondaryOrder (v (D π))) := by
  have hp := hWitness.1
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    simp [secondaryOrder] at hπ
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, secondaryOrder (v g) = (m : ℤ) + 1 := ⟨(secondaryOrder (v g) - 1).toNat, by omega⟩
  have hPiMemMaximal2 : π ^ m ≠ 0 := pow_ne_zero _ hPiNeZero
  have hPiPowNe2 : π ^ (m + 1) ≠ 0 := pow_ne_zero _ hPiNeZero
  set w := g / π ^ (m + 1) with hw
  have hw0 : w ≠ 0 := div_ne_zero hg hPiPowNe2
  have hMain : g = π ^ (m + 1) * w := by rw [hw]; field_simp
  have hOrderZero5 : secondaryOrder (v w) = 0 := by
    have := place_order_mul hp hPiPowNe2 hw0
    rw [← hMain, place_order_pos_iff hp hPiNeZero, hπ] at this
    push_cast at this
    omega
  have hWlEq : v w ≤ 1 := (place_order_pow hp hw0).mpr hOrderZero5.ge
  have hC := normalized_place_residue_constant hL v hWitness π hπ D w hWlEq
  have hKey : D g = ((m + 1 : ℕ) : L) * π ^ m * w * D π + π ^ (m + 1) * D w := by
    rw [hMain, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  constructor
  · intro h0
    rw [h0, map_zero] at hC
    have : D w = 0 := (Valuation.zero_iff v).mp (le_antisymm hC zero_le')
    rw [hKey, h0, this]
    ring
  · intro h0
    have hn1 : ((m + 1 : ℕ) : L) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℂ L)).mpr
        (show ((m + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
      rwa [map_natCast] at this
    have hT1 : ((m + 1 : ℕ) : L) * π ^ m * w * D π ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 hPiMemMaximal2) hw0) h0
    have hOrderSuccZero : secondaryOrder (v (((m + 1 : ℕ) : L))) = 0 := by
      have h1 := place_nonzero_scalar_order hp (c := ((m + 1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m)
      rw [map_natCast] at h1
      rw [h1, order_of_unit_value]
    have hOrderDerivTerm : secondaryOrder (v (((m + 1 : ℕ) : L) * π ^ m * w * D π)) = m + secondaryOrder (v (D π)) := by
      rw [place_order_mul hp (mul_ne_zero (mul_ne_zero hn1 hPiMemMaximal2) hw0) h0,
        place_order_mul hp (mul_ne_zero hn1 hPiMemMaximal2) hw0, place_order_mul hp hn1 hPiMemMaximal2,
        place_order_pos_iff hp hPiNeZero, hπ, hOrderZero5, hOrderSuccZero]
      ring
    have hlt : v (π ^ (m + 1) * D w) < v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      by_cases hDiffAux : D w = 0
      · rw [hDiffAux, mul_zero, map_zero]
        exact (Valuation.pos_iff v).mpr hT1
      · rw [place_order_div hp (mul_ne_zero hPiPowNe2 hDiffAux) hT1, hOrderDerivTerm,
          place_order_mul hp hPiPowNe2 hDiffAux, place_order_pos_iff hp hPiNeZero, hπ]
        have := (place_order_comparison hp hDiffAux h0).mp hC
        push_cast
        linarith
    have hVal2 : v (D g) = v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      rw [hKey]
      exact Valuation.map_add_eq_of_lt_left v hlt
    have hDerivNe7 : D g ≠ 0 := by
      intro h
      rw [h, map_zero] at hVal2
      exact hT1 ((Valuation.zero_iff v).mp hVal2.symm)
    refine ⟨hDerivNe7, ?_⟩
    rw [(place_order_sum_bound hp hDerivNe7 hT1).mp hVal2, hOrderDerivTerm, hm']
    ring

def boundedSubalgebra {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v) :
    Subalgebra ℂ L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (Valuation.map_add v a b).trans (max_le ha hb)
  algebraMap_mem' c := place_scalar_le_one2 hWitness c

theorem polynomial_eval_mem_bounded_subalgebra {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) (p : Polynomial ℂ) {t : L} (ht : v t ≤ 1) :
    v (Polynomial.aeval t p) ≤ 1 := by
  have h : Polynomial.aeval t p ∈ boundedSubalgebra hWitness :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
      (Polynomial.aeval_mem_adjoin_singleton ℂ t)
  exact h

theorem place_polynomial_eval_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {p : Polynomial ℂ} (hp : p.Separable) {t : L} (ht : v t ≤ 1)
    (hPoint4 : v (Polynomial.aeval t p) < 1) :
    v (Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
  obtain ⟨a, b, hab⟩ := hp
  have h := congrArg (Polynomial.aeval t) hab
  simp only [map_add, map_mul, map_one] at h
  have h1 : v (Polynomial.aeval t a * Polynomial.aeval t p) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomial_eval_mem_bounded_subalgebra hWitness a ht)) hPoint4
  have hb := polynomial_eval_mem_bounded_subalgebra hWitness b ht
  have hd := polynomial_eval_mem_bounded_subalgebra hWitness (Polynomial.derivative p) ht
  have h2 : v (Polynomial.aeval t b * Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
    by_contra hNonzero
    have hlt := lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hb hd) hNonzero
    have := Valuation.map_add_lt v h1 hlt
    rw [h, map_one] at this
    exact lt_irrefl _ this
  rw [map_mul] at h2
  apply le_antisymm hd
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have := lt_of_le_of_lt (mul_le_of_le_one_left' hb) hlt
  rw [h2] at this
  exact lt_irrefl _ this

theorem derivation_bivariate_chain_rule {L : Type} [Field L] [Algebra ℂ L] (D : Derivation ℂ L L) (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) :
    D (aeval ![a, b] P) = aeval ![a, b] (pderiv 0 P) * D a + aeval ![a, b] (pderiv 1 P) * D b := by
  induction P using MvPolynomial.induction_on
  next c =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
    simp
  next p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  next p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem bivariate_aeval_expansion {L : Type} [Field L] [Algebra ℂ L] (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) : aeval ![a, b] P ∈ Algebra.adjoin ℂ ({a, b} : Set L) := by
  induction P using MvPolynomial.induction_on
  next c =>
    simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℂ ({a, b} : Set L)) c
  next p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  next p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert a {b})
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert_of_mem a (Set.mem_singleton b))

theorem local_derivation_order_bound {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L)
    {v : Valuation L Γ} (hWitness : IsNormalizedPlace v) {π : L} (hπ : secondaryOrder (v π) = 1) {a b : L}
    (hab : ℂ⟮a, b⟯ = ⊤) (ha : v a ≤ 1) (hb : v b ≤ 1) (G : MvPolynomial (Fin 2) ℂ)
    (hG : aeval ![a, b] G = 0) (hyEq3 : v (aeval ![a, b] (pderiv 1 G)) = 1)
    (hCastNonneg2 : Derivation ℂ L L) (hENonneg : hCastNonneg2 a = 1) {q : Polynomial ℂ} (hq : q.Separable)
    (hqPos2 : Polynomial.aeval a q ≠ 0) (hqa : v (Polynomial.aeval a q) < 1) :
    secondaryOrder (v (Polynomial.aeval a q)) = 1 ∧ hCastNonneg2 π ≠ 0 ∧ secondaryOrder (v (hCastNonneg2 π)) = 0 := by
  have hp := hWitness.1
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    simp [secondaryOrder] at hπ
  set φ := aeval ![a, b] (pderiv 1 G) with hφ
  have hPhiNonneg : φ ≠ 0 := by
    intro h
    rw [h, map_zero] at hyEq3
    exact zero_ne_one hyEq3
  set R := Algebra.adjoin ℂ ({a, b} : Set L) with hR
  have hR2 : ∀ r ∈ R, v r ≤ 1 := by
    intro r hr
    have hle : R ≤ boundedSubalgebra hp := Algebra.adjoin_le (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb)
    exact hle hr
  set D : Derivation ℂ L L := φ • hCastNonneg2 with hD
  have hDerivDef : ∀ g, D g = φ * hCastNonneg2 g := fun g => rfl
  have hEstimateAux : φ * hCastNonneg2 b = - aeval ![a, b] (pderiv 0 G) := by
    have h := derivation_bivariate_chain_rule hCastNonneg2 a b G
    rw [hG, map_zero, hENonneg] at h
    linear_combination -h
  have hDAux8 : ∀ r ∈ R, D r ∈ R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [hDerivDef, hENonneg, mul_one]
        exact bivariate_aeval_expansion _ _ _
      · rw [hDerivDef, hEstimateAux]
        exact neg_mem (bivariate_aeval_expansion _ _ _)
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  set t := Polynomial.aeval a q with ht
  have htReal : t ∈ R := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
    (Polynomial.aeval_mem_adjoin_singleton ℂ a)
  have hDNe : D t = φ * Polynomial.aeval a (Polynomial.derivative q) := by
    rw [hDerivDef, ht, Derivation.map_aeval, hENonneg, smul_eq_mul, mul_one]
  have hq' := place_polynomial_eval_bound hp hq ha hqa
  have hValDtOne : v (D t) = 1 := by rw [hDNe, map_mul, hyEq3, hq', one_mul]
  have hDtNe : D t ≠ 0 := by
    intro h
    rw [h, map_zero] at hValDtOne
    exact zero_ne_one hValDtOne
  have hOrderDtZero : secondaryOrder (v (D t)) = 0 := (place_order_nonneg_iff hp hDtNe).mp hValDtOne
  have he : 1 ≤ secondaryOrder (v t) := (place_order_inv hp hqPos2).mp hqa
  obtain ⟨hz, hnz⟩ := exists_local_constant_approximation hL hWitness hπ D hqPos2 he
  have hDPiNe : D π ≠ 0 := fun h => hDtNe (hz h)
  have hOrderDPi : secondaryOrder (v (D π)) = 1 - secondaryOrder (v t) := by
    have := (hnz hDPiNe).2
    omega
  have hDivEq2 : ∀ n : ℕ, ∀ A ∈ R, A ≠ 0 → secondaryOrder (v A) = n → secondaryOrder (v t) ∣ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA hNonneg hAn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨_, h2⟩ := exists_local_constant_approximation hL hWitness hπ D hNonneg (by omega)
        obtain ⟨hDANe, hDAOrder⟩ := h2 hDPiNe
        have hDA4 := hDAux8 A hA
        have hControl4 : 0 ≤ secondaryOrder (v (D A)) := (place_order_pow hp hDANe).mp (hR2 _ hDA4)
        rw [hDAOrder, hAn, hOrderDPi] at hControl4
        obtain ⟨k, hkBound5, hkBound6⟩ : ∃ k : ℕ, (k : ℤ) = n - secondaryOrder (v t) ∧ k < n :=
          ⟨(n - secondaryOrder (v t)).toNat, by omega, by omega⟩
        have h3 := ih k hkBound6 (D A) hDA4 hDANe (by rw [hDAOrder, hAn, hOrderDPi, hkBound5]; ring)
        have h4 := dvd_add h3 (dvd_refl (secondaryOrder (v t)))
        rwa [hkBound5, sub_add_cancel] at h4
  have hPiMem2 : π ∈ ℂ⟮a, b⟯ := by
    rw [hab]
    exact IntermediateField.mem_top
  obtain ⟨A, hA, B, hB, hAB⟩ := IntermediateField.mem_adjoin_iff_div.mp hPiMem2
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact hPiNeZero hAB
  have hNonneg : A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact hPiNeZero hAB
  have hOrder10 : secondaryOrder (v π) = secondaryOrder (v A) - secondaryOrder (v B) := by
    rw [hAB, div_eq_mul_inv, place_order_mul hp hNonneg (inv_ne_zero hB0),
      place_order_zero_iff hp hB0]
    ring
  have hA1 := (place_order_pow hp hNonneg).mp (hR2 A hA)
  have hB1 := (place_order_pow hp hB0).mp (hR2 B hB)
  have hAConditions := hDivEq2 (secondaryOrder (v A)).toNat A hA hNonneg (Int.toNat_of_nonneg hA1).symm
  have hBAux := hDivEq2 (secondaryOrder (v B)).toNat B hB hB0 (Int.toNat_of_nonneg hB1).symm
  rw [Int.toNat_of_nonneg hA1] at hAConditions
  rw [Int.toNat_of_nonneg hB1] at hBAux
  have he1 : secondaryOrder (v t) ∣ 1 := by
    rw [← hπ, hOrder10]
    exact dvd_sub hAConditions hBAux
  have hte : secondaryOrder (v t) = 1 := Int.eq_one_of_dvd_one (by omega) he1
  have hBaseDerivPiNe : hCastNonneg2 π ≠ 0 := by
    intro h
    apply hDPiNe
    rw [hDerivDef, h, mul_zero]
  refine ⟨hte, hBaseDerivPiNe, ?_⟩
  have h5 := place_order_mul hp hPhiNonneg hBaseDerivPiNe
  rw [← hDerivDef, hOrderDPi, hte, (place_order_nonneg_iff hp hPhiNonneg).mp hyEq3] at h5
  omega

theorem place_bivariate_eval_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) (P : MvPolynomial (Fin 2) ℂ) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (aeval ![a, b] P) ≤ 1 := by
  have hle : Algebra.adjoin ℂ ({a, b} : Set L) ≤ boundedSubalgebra hWitness := Algebra.adjoin_le (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb)
  exact hle (bivariate_aeval_expansion a b P)

theorem aeval_polynomial_in_first_variable {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval a p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem aeval_polynomial_in_second_variable {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval b p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem place_eval_of_nonzero_polynomial {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {p : Polynomial ℂ} (hp : p ≠ 0) {t : L} (ht : 1 < v t) :
    1 ≤ v (Polynomial.aeval t p) := by
  have hPos12 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hY : secondaryOrder (v t) < 0 := by
    have h3 := (place_order_div hWitness one_ne_zero hPos12).mp (by rwa [map_one])
    rwa [map_one, order_of_unit_value] at h3
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hComparison5 : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hT : t ^ p.natDegree ≠ 0 := pow_ne_zero _ hPos12
  have hlead : v (p.coeff p.natDegree • t ^ p.natDegree) = v (t ^ p.natDegree) := by
    rw [Algebra.smul_def, map_mul, place_nonzero_scalar_order hWitness hComparison5, one_mul]
  have hlt : v (∑ i ∈ Finset.range p.natDegree, p.coeff i • t ^ i) <
      v (p.coeff p.natDegree • t ^ p.natDegree) := by
    rw [hlead]
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT)
    intro i hi
    refine lt_of_le_of_lt (b := v (t ^ i)) ?_ ?_
    · rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' (place_scalar_le_one2 hWitness _)
    · rw [place_order_div hWitness (pow_ne_zero _ hPos12) hT, place_order_pos_iff hWitness hPos12,
        place_order_pos_iff hWitness hPos12]
      have hi' := Finset.mem_range.mp hi
      have h5 : (0 : ℤ) < (p.natDegree : ℤ) - (i : ℤ) := by omega
      nlinarith [mul_neg_of_pos_of_neg h5 hY]
  rw [Valuation.map_add_eq_of_lt_right v hlt, hlead, ← map_one v,
    place_order_comparison hWitness one_ne_zero hT, map_one, order_of_unit_value, place_order_pos_iff hWitness hPos12]
  nlinarith


theorem eval_polynomial_in_first_variable (a b : ℂ) (p : Polynomial ℂ) :
    MvPolynomial.eval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval a p := by
  rw [← aeval_polynomial_in_first_variable a b p]
  rfl

theorem bivariate_aeval_support_sum {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) (a b : L) :
    aeval ![a, b] Φ = ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (a ^ m 0 * b ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem support_exponents_le_total_degree (Φ : MvPolynomial (Fin 2) ℂ) {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

def leadingFormAtOne (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ)

theorem leading_form_at_one_eq_sum (Φ : MvPolynomial (Fin 2) ℂ) :
    leadingFormAtOne Φ = ∑ m ∈ Φ.support with m 0 + m 1 = Φ.totalDegree,
      Polynomial.C (Φ.coeff m) * Polynomial.X ^ m 1 := by
  unfold leadingFormAtOne
  rw [homogeneousComponent_apply, map_sum]
  apply Finset.sum_congr
  · ext m
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  · intro m _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]

theorem irreducible_leading_form_degree (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ)
    (hdeg : (leadingFormAtOne Φ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hc : (leadingFormAtOne Φ).coeff Φ.totalDegree = 0 := by
    rw [leading_form_at_one_eq_sum, Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · simp only [Finset.mem_filter] at hm
      have hm0 : m 0 = 0 := by omega
      have hms : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp [hm0, h]
      rw [hms, h0]
    · rfl
  have htop : leadingFormAtOne Φ = 0 := by
    by_contra hNonzero
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr hNonzero
    rw [Polynomial.leadingCoeff, hdeg, hc] at h1
    exact h1 rfl
  have hD : Φ.totalDegree = 0 := by rw [← hdeg, htop, Polynomial.natDegree_zero]
  have hΦ : Φ = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD]
    rw [hD, Finsupp.single_zero] at h0
    rw [h0, map_zero]
  rw [hΦ] at hirr
  exact not_irreducible_zero hirr

theorem place_leading_form_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) (Φ : MvPolynomial (Fin 2) ℂ)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {x y : L} (h : aeval ![x, y] Φ = 0)
    (hx : x ≠ 0) : ¬ (1 < v y ∧ v x < v y) := by
  rintro ⟨h1, h2⟩
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h1
  set D := Φ.totalDegree with hD
  set ms := Finsupp.single (1 : Fin 2) D with hQuotMem3
  have hms : ms ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hc
  rw [bivariate_aeval_support_sum, ← Finset.add_sum_erase _ _ hms] at h
  have hcLarge : algebraMap ℂ L (Φ.coeff ms) ≠ 0 := (map_ne_zero _).mpr hc
  have hCoeffOrderZero : secondaryOrder (v (algebraMap ℂ L (Φ.coeff ms))) = 0 := by
    rw [place_nonzero_scalar_order hWitness hc, order_of_unit_value]
  have hPointwise : algebraMap ℂ L (Φ.coeff ms) * (x ^ ms 0 * y ^ ms 1) =
      algebraMap ℂ L (Φ.coeff ms) * y ^ D := by
    simp [ms]
  have hY : secondaryOrder (v y) < 0 := by
    have h3 := (place_order_div hWitness one_ne_zero hy).mp (by rwa [map_one])
    rwa [map_one, order_of_unit_value] at h3
  have hXY : secondaryOrder (v y) < secondaryOrder (v x) := (place_order_div hWitness hx hy).mp h2
  have hT0 : algebraMap ℂ L (Φ.coeff ms) * y ^ D ≠ 0 := mul_ne_zero hcLarge (pow_ne_zero _ hy)
  have hlt : v (∑ m ∈ Φ.support.erase ms, algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) <
      v (algebraMap ℂ L (Φ.coeff ms) * y ^ D) := by
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT0)
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have hNonzero := Finset.ne_of_mem_erase hm
    have hdeg := support_exponents_le_total_degree Φ hm'
    have hxy0 : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine lt_of_le_of_lt (b := v (x ^ m 0 * y ^ m 1)) ?_ ?_
    · rw [map_mul]
      exact mul_le_of_le_one_left' (place_scalar_le_one2 hWitness _)
    · rw [place_order_div hWitness hxy0 hT0, place_order_mul hWitness hcLarge (pow_ne_zero _ hy),
        place_order_mul hWitness (pow_ne_zero _ hx) (pow_ne_zero _ hy), place_order_pos_iff hWitness hx,
        place_order_pos_iff hWitness hy, place_order_pos_iff hWitness hy, hCoeffOrderZero]
      rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
      · have hm1 : m 1 < D := by
          rcases Nat.lt_or_ge (m 1) D with h4 | h4
          · exact h4
          · exfalso
            apply hNonzero
            ext i
            fin_cases i <;> simp [ms, h0]; omega
        have h5 : (0 : ℤ) < (D : ℤ) - (m 1 : ℤ) := by omega
        rw [h0]
        push_cast
        nlinarith [mul_neg_of_pos_of_neg h5 hY]
      · have h5 : (0 : ℤ) < (m 0 : ℤ) := by omega
        have h6 : (0 : ℤ) ≤ (D : ℤ) - (m 0 : ℤ) - (m 1 : ℤ) := by omega
        nlinarith [mul_pos h5 (sub_pos.mpr hXY), mul_nonpos_of_nonneg_of_nonpos h6 hY.le]
  rw [hPointwise] at h
  have h3 := Valuation.map_add_eq_of_lt_left v hlt
  rw [h, map_zero] at h3
  exact hT0 ((Valuation.zero_iff v).mp h3.symm)

theorem curve_relation_div_first_coord {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) {x y : L}
    (hx : x ≠ 0) (h : aeval ![x, y] Φ = 0) : ∃ H : MvPolynomial (Fin 2) ℂ,
      Polynomial.aeval (y * x⁻¹) (leadingFormAtOne Φ) + x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H = 0 := by
  set D := Φ.totalDegree with hD
  refine ⟨∑ m ∈ Φ.support with ¬ (m 0 + m 1 = D),
    MvPolynomial.C (Φ.coeff m) * X 0 ^ (D - (m 0 + m 1) - 1) * X 1 ^ (m 1), ?_⟩
  have hDegree : ∑ m ∈ Φ.support,
      (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) = 0 := by
    rw [← Finset.mul_sum, ← bivariate_aeval_support_sum, h, mul_zero]
  rw [← hDegree, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 0 + m 1 = D)
    (fun m => (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1))), leading_form_at_one_eq_sum,
    map_sum, map_sum, Finset.mul_sum]
  have hxx : ∀ k : ℕ, x⁻¹ ^ k * x ^ k = 1 := fun k => by
    rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hD, ← hm.2]
    linear_combination (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1) * hxx (m 0)
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    have hdeg := support_exponents_le_total_degree Φ hm.1
    obtain ⟨k, hk⟩ : ∃ k, D = m 0 + m 1 + k + 1 := ⟨D - (m 0 + m 1) - 1, by omega⟩
    have hk' : D - (m 0 + m 1) - 1 = k := by omega
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hk', hk]
    linear_combination
      (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1 * x⁻¹ ^ k * x⁻¹) * hxx (m 0)

theorem separable_int_polynomial_eval {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable ∧
      ∀ z : L, Polynomial.aeval z (f.map (Int.castRingHom ℂ)) = Polynomial.aeval z f := by
  refine ⟨?_, fun z => ?_⟩
  · have h : f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [h]
    exact hf.map
  · rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]


theorem solution_local_order_estimates (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : IsPlaneCurveModel n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (v : Valuation L Γ) (hWitness : IsNormalizedPlace v) (π : L) (hπ : secondaryOrder (v π) = 1) :
    (v (Polynomial.aeval x f) < 1 → secondaryOrder (v (E π)) = 1 - secondaryOrder (v (Polynomial.aeval x f))) ∧
    (v x ≤ 1 → v (Polynomial.aeval x f) = 1 → secondaryOrder (v (E π)) = 0) ∧
    (1 < v x → secondaryOrder (v x) = -1 ∧ secondaryOrder (v (E π)) = 2) := by
  obtain ⟨hL, hxScale, hxy, hΦ, -⟩ := hP.field
  have hp := hWitness.1
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    simp [secondaryOrder] at hπ
  obtain ⟨hdeg, hsep, -⟩ := hP.inf (leadingFormAtOne Φ) rfl
  have hCoeffBound := irreducible_leading_form_degree Φ hP.exists_torsion_mul_eval_ne_zero.1 hdeg
  obtain ⟨hSeparable, hfx⟩ := separable_int_polynomial_eval (L := L) f hP.cover.1.1
  set hqFixed := f.map (Int.castRingHom ℂ) with hfq
  have hMatNe : hqFixed ≠ 0 := hSeparable.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxScale isAlgebraic_zero
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hxLe : v x ≤ 1 := by
      by_contra hgt
      have h1 := place_eval_of_nonzero_polynomial hp hMatNe (lt_of_not_ge hgt)
      rw [hfx] at h1
      exact absurd hlt (not_lt.mpr h1)
    rw [← hfx] at hlt ⊢
    have hu := place_polynomial_eval_bound hp hSeparable hxLe hlt
    have hEvalNe18 : Polynomial.aeval x hqFixed ≠ 0 := fun h => hxScale ⟨hqFixed, hMatNe, h⟩
    have he := (place_order_inv hp hEvalNe18).mp hlt
    obtain ⟨hz, hnz⟩ := exists_local_constant_approximation hL hWitness hπ E hEvalNe18 he
    have hEMatrix : E (Polynomial.aeval x hqFixed) = Polynomial.aeval x (Polynomial.derivative hqFixed) := by
      rw [Derivation.map_aeval, hE, smul_eq_mul, mul_one]
    have hEAux15 : E (Polynomial.aeval x hqFixed) ≠ 0 := by
      rw [hEMatrix]
      intro h
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have hEPiNe : E π ≠ 0 := fun h => hEAux15 (hz h)
    have h1 := (hnz hEPiNe).2
    rw [(place_order_nonneg_iff hp hEAux15).mp (by rw [hEMatrix]; exact hu)] at h1
    omega
  · intro hxLe hf1
    have hValLe : v y ≤ 1 := by
      by_contra hgt
      replace hgt := lt_of_not_ge hgt
      exact place_leading_form_bound hp Φ hCoeffBound hΦ hx0 ⟨hgt, lt_of_le_of_lt hxLe hgt⟩
    obtain ⟨x0, hyPos, hEPrime⟩ := normalized_place_local_expansion hL v hWitness x y hxLe hValLe
    have hPhi : MvPolynomial.eval ![x0, hyPos] Φ = 0 :=
      (hEPrime Φ).mp (by rw [hΦ, map_zero]; exact zero_lt_one)
    have hfNeZero2 : Polynomial.aeval x0 f ≠ 0 := by
      intro h0
      have h1 := (hEPrime (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) hqFixed)).mpr (by
        rw [eval_polynomial_in_first_variable, (separable_int_polynomial_eval (L := ℂ) f hP.cover.1.1).2 x0, h0])
      rw [aeval_polynomial_in_first_variable, hfx, hf1] at h1
      exact lt_irrefl _ h1
    have hpy : MvPolynomial.eval ![x0, hyPos] (pderiv 1 Φ) ≠ 0 := by
      intro h0
      exact hfNeZero2 (hP.cover.2 x0 hyPos hPhi (Or.inl h0))
    have hyEq3 : v (aeval ![x, y] (pderiv 1 Φ)) = 1 := by
      apply le_antisymm (place_bivariate_eval_bound hp _ hxLe hValLe)
      by_contra hlt
      exact hpy ((hEPrime (pderiv 1 Φ)).mp (lt_of_not_ge hlt))
    have hEvalQ2 : Polynomial.aeval x (Polynomial.X - Polynomial.C x0) ≠ 0 := fun h =>
      hxScale ⟨_, Polynomial.X_sub_C_ne_zero x0, h⟩
    have hqa : v (Polynomial.aeval x (Polynomial.X - Polynomial.C x0)) < 1 := by
      have h1 := (hEPrime (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.X - Polynomial.C x0))).mpr (by rw [eval_polynomial_in_first_variable]; simp)
      rwa [aeval_polynomial_in_first_variable] at h1
    exact (local_derivation_order_bound hL hWitness hπ hxy hxLe hValLe _ hΦ hyEq3 E hE
      (Polynomial.separable_X_sub_C) hEvalQ2 hqa).2.2
  · intro hgt
    have hs0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have period_constant_pos : secondaryOrder (v x) < 0 := by
      have h3 := (place_order_div hp one_ne_zero hx0).mp (by rwa [map_one])
      rwa [map_one, order_of_unit_value] at h3
    have hsle : v x⁻¹ < 1 := by
      rw [place_order_inv hp hs0, place_order_zero_iff hp hx0]
      omega
    have hWlEq : v (y * x⁻¹) ≤ 1 := by
      by_cases hy0 : y = 0
      · simp [hy0]
      have hyx : v y ≤ v x := by
        by_contra h
        replace h := lt_of_not_ge h
        exact place_leading_form_bound hp Φ hCoeffBound hΦ hx0 ⟨lt_trans hgt h, h⟩
      rw [place_order_pow hp (mul_ne_zero hy0 hs0), place_order_mul hp hy0 hs0,
        place_order_zero_iff hp hx0]
      have := (place_order_comparison hp hy0 hx0).mp hyx
      omega
    obtain ⟨H, hH⟩ := curve_relation_div_first_coord Φ hx0 hΦ
    set G : MvPolynomial (Fin 2) ℂ :=
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (leadingFormAtOne Φ) + X 0 * H with hGEq2
    have hG : aeval ![x⁻¹, y * x⁻¹] G = 0 := by
      rw [hGEq2, map_add, aeval_polynomial_in_second_variable, map_mul, MvPolynomial.aeval_X]
      simpa using hH
    have hEvalEq16 : pderiv 1 G = Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.derivative (leadingFormAtOne Φ)) + X 0 * pderiv 1 H := by
      rw [hGEq2, map_add, Derivation.map_aeval, Derivation.leibniz, pderiv_X, pderiv_X]
      simp
    have hValEvalLtOne : v (Polynomial.aeval (y * x⁻¹) (leadingFormAtOne Φ)) < 1 := by
      have h1 : Polynomial.aeval (y * x⁻¹) (leadingFormAtOne Φ) =
          -(x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H) := by
        linear_combination hH
      rw [h1, Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (place_bivariate_eval_bound hp H hsle.le hWlEq)) hsle
    have hWeightSpan := place_polynomial_eval_bound hp hsep hWlEq hValEvalLtOne
    have hyEq3 : v (aeval ![x⁻¹, y * x⁻¹] (pderiv 1 G)) = 1 := by
      rw [hEvalEq16, map_add, aeval_polynomial_in_second_variable, map_mul, MvPolynomial.aeval_X]
      have h1 : v (![x⁻¹, y * x⁻¹] 0 * aeval ![x⁻¹, y * x⁻¹] (pderiv 1 H)) <
          v (Polynomial.aeval (y * x⁻¹) (Polynomial.derivative (leadingFormAtOne Φ))) := by
        rw [hWeightSpan, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (place_bivariate_eval_bound hp _ hsle.le hWlEq)) hsle
      rw [Valuation.map_add_eq_of_lt_left v h1, hWeightSpan]
    have hab : ℂ⟮x⁻¹, y * x⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hxy]
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have hs : x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
      have hw : y * x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ :=
        IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hz with rfl | rfl
      · simpa using inv_mem hs
      · have h1 := mul_mem hw (inv_mem hs)
        rwa [inv_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at h1
    set hCastNonneg2 : Derivation ℂ L L := (-(x ^ 2)) • E with hValDef
    have hENonneg : hCastNonneg2 x⁻¹ = 1 := by
      show -(x ^ 2) * E x⁻¹ = 1
      rw [Derivation.leibniz_inv, hE, smul_eq_mul, mul_one]
      field_simp
    obtain ⟨h1, h2, h3⟩ := local_derivation_order_bound hL hWitness hπ hab hsle.le hWlEq G hG hyEq3 hCastNonneg2 hENonneg
      Polynomial.separable_X (by simpa using hs0) (by simpa using hsle)
    simp only [Polynomial.aeval_X] at h1
    rw [place_order_zero_iff hp hx0] at h1
    refine ⟨by omega, ?_⟩
    have hEPiNe : E π ≠ 0 := by
      intro h
      apply h2
      show -(x ^ 2) * E π = 0
      rw [h, mul_zero]
    have hx2 : -(x ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx0)
    have h4 := place_order_mul hp hx2 hEPiNe
    rw [show -(x ^ 2) * E π = hCastNonneg2 π from rfl, h3, Valuation.map_neg, place_order_pos_iff hp hx0] at h4
    omega

theorem valuation_order_mul6 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [secondaryOrder, ← WithZero.coe_mul]
  ring

theorem order_zpow_of_ne_zero (a : Γ) (ha : a ≠ 0) (k : ℤ) : secondaryOrder (a ^ k) = k * secondaryOrder a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [secondaryOrder, ← WithZero.coe_zpow]

theorem le_iff_order_ge_of_dim_eq (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (h : size2 a = size2 b) :
    a ≤ b ↔ secondaryOrder b ≤ secondaryOrder a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [secondaryOrder, size2] at h ⊢
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [h]

theorem order_one_eq_zero : secondaryOrder (1 : Γ) = 0 := by
  simp [secondaryOrder]
  rfl

theorem place_le_iff_order_ge {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ secondaryOrder (v b) ≤ secondaryOrder (v a) :=
  le_iff_order_ge_of_dim_eq _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb) (by rw [hWitness.1, hWitness.1])

theorem place_le_one_iff_order_nonneg {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < secondaryOrder (v a) := by
  have h := place_le_iff_order_ge hWitness one_ne_zero ha
  rw [v.map_one, order_one_eq_zero] at h
  rw [← not_le, h, not_le]

theorem place_lt_one_iff_order_pos {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {a : L} (ha : a ≠ 0) : 1 < v a ↔ secondaryOrder (v a) < 0 := by
  have h2 := place_le_iff_order_ge hWitness ha one_ne_zero
  rw [v.map_one, order_one_eq_zero] at h2
  rw [← not_le, h2, not_le]

theorem valuation_order_map_mul2 {L : Type} [Field L] (v : Valuation L Γ) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (v (a * b)) = secondaryOrder (v a) + secondaryOrder (v b) := by
  rw [v.map_mul]
  exact valuation_order_mul6 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb)

theorem valuation_order_map_zpow {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) (k : ℤ) : secondaryOrder (v (a ^ k)) = k * secondaryOrder (v a) := by
  rw [map_zpow₀]
  exact order_zpow_of_ne_zero _ ((v.ne_zero_iff).mpr ha) k

theorem valuation_order_map_inv {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) : secondaryOrder (v a⁻¹) = -secondaryOrder (v a) := by
  have h := valuation_order_map_zpow v ha (-1)
  rw [zpow_neg_one] at h
  rw [h]; ring

theorem exists_finite_order_support {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (g : L) (hg : g ≠ 0) :
    ∃ Z : Finset (Valuation L Γ), (∀ v ∈ Z, IsNormalizedPlace v) ∧ (∀ v, IsNormalizedPlace v → v ∉ Z → secondaryOrder (v g) = 0) ∧
      ∑ v ∈ Z, secondaryOrder (v g) = 0 := by
  by_cases ht : Transcendental ℂ g
  · have hti : Transcendental ℂ g⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    obtain ⟨-, T1, h1, s1⟩ := exists_place_over_parameter_value hL g ht 0
    obtain ⟨-, hMulLe17, h2, s2⟩ := exists_place_over_parameter_value hL g⁻¹ hti 0
    simp only [map_zero, sub_zero] at h1 h2 s1 s2
    have hadj : ℂ⟮g⁻¹⟯ = ℂ⟮g⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self ℂ g)
      · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self ℂ g⁻¹)
    rw [hadj] at s2
    have hdis : Disjoint T1 hMulLe17 := by
      rw [Finset.disjoint_left]
      intro v hv1 hVSpec3
      have a1 := (h1 v).1 hv1
      have a2 := (h2 v).1 hVSpec3
      have b1 := (place_le_one_iff_order_nonneg a1.1.1 hg).1 a1.2
      have b2 := (place_le_one_iff_order_nonneg a2.1.1 (inv_ne_zero hg)).1 a2.2
      rw [valuation_order_map_inv v hg] at b2
      omega
    refine ⟨T1 ∪ hMulLe17, ?_, ?_, ?_⟩
    · intro v hWitness
      rcases Finset.mem_union.mp hWitness with h | h
      · exact ((h1 v).1 h).1
      · exact ((h2 v).1 h).1
    · intro v hWitness hn
      have n1 : ¬ v g < 1 := fun h => hn (Finset.mem_union_left _ ((h1 v).2 ⟨hWitness, h⟩))
      have hFirstBound4 : ¬ v g⁻¹ < 1 := fun h => hn (Finset.mem_union_right _ ((h2 v).2 ⟨hWitness, h⟩))
      rw [place_le_one_iff_order_nonneg hWitness.1 hg] at n1
      rw [place_le_one_iff_order_nonneg hWitness.1 (inv_ne_zero hg), valuation_order_map_inv v hg] at hFirstBound4
      omega
    · rw [Finset.sum_union hdis]
      have e1 : ∑ v ∈ T1, secondaryOrder (v g) = (finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s1]
        push_cast
        refine Finset.sum_congr rfl fun v hWitness => ?_
        have := (place_le_one_iff_order_nonneg ((h1 v).1 hWitness).1.1 hg).1 ((h1 v).1 hWitness).2
        rw [Int.toNat_of_nonneg this.le]
      have e2 : ∑ v ∈ hMulLe17, secondaryOrder (v g) = -(finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s2]
        push_cast
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v hWitness => ?_
        have := (place_le_one_iff_order_nonneg ((h2 v).1 hWitness).1.1 (inv_ne_zero hg)).1 ((h2 v).1 hWitness).2
        rw [Int.toNat_of_nonneg this.le, valuation_order_map_inv v hg]
        ring
      rw [e1, e2]
      ring
  · obtain ⟨c, hc⟩ := hL.2 g (not_not.mp ht)
    refine ⟨∅, by simp, fun v hWitness _ => ?_, by simp⟩
    rw [← hc]
    exact hWitness.1.2 c

theorem order_sum_over_finite_places {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) (g : L)
    (hg : g ≠ 0) (U : Finset (Valuation L Γ)) (hU : ∀ v ∈ U, IsNormalizedPlace v)
    (hout : ∀ v, IsNormalizedPlace v → v ∉ U → secondaryOrder (v g) = 0) : ∑ v ∈ U, secondaryOrder (v g) = 0 := by
  obtain ⟨Z, hDataZ, hZAux14, hSizeBound19⟩ := exists_finite_order_support hL g hg
  have e1 : ∑ v ∈ U, secondaryOrder (v g) = ∑ v ∈ U ∪ Z, secondaryOrder (v g) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro v hWitness hn
    have hz : v ∈ Z := by
      rcases Finset.mem_union.mp hWitness with h | h
      · exact absurd h hn
      · exact h
    rw [hout v (hDataZ v hz) hn]
  have e2 : ∑ v ∈ Z, secondaryOrder (v g) = ∑ v ∈ U ∪ Z, secondaryOrder (v g) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro v hWitness hn
    have hu : v ∈ U := by
      rcases Finset.mem_union.mp hWitness with h | h
      · exact h
      · exact absurd h hn
    rw [hZAux14 v (hU v hu) hn]
  rw [e1, ← e2, hSizeBound19]

theorem place_nonzero_int_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    (n : ℤ) (hn : n ≠ 0) : v (n : L) = 1 := by
  have e : algebraMap ℂ L (n : ℂ) = (n : L) := map_intCast _ n
  have h0 : (n : L) ≠ 0 := by
    rw [← e]
    exact (map_ne_zero _).2 (Int.cast_ne_zero.mpr hn)
  have reduction_main2 : secondaryOrder (v (n : L)) = 0 := by
    rw [← e]
    exact hWitness.2 (n : ℂ)
  apply le_antisymm
  · rw [← v.map_one, place_le_iff_order_ge hWitness h0 one_ne_zero, v.map_one, order_one_eq_zero, reduction_main2]
  · rw [← v.map_one, place_le_iff_order_ge hWitness one_ne_zero h0, v.map_one, order_one_eq_zero, reduction_main2]

theorem place_int_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    (n : ℤ) : v (n : L) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (place_nonzero_int_eq_one hWitness n hn).le

theorem place_int_polynomial_eval_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    (f : Polynomial ℤ) (x : L) (hx : v x ≤ 1) : v (Polynomial.aeval x f) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [zsmul_eq_mul, v.map_mul, v.map_pow]
  exact mul_le_one' (place_int_le_one hWitness _) (pow_le_one' hx i)

theorem place_int_polynomial_eval_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) (f : Polynomial ℤ) (hf : f ≠ 0) (x : L) (hx : 1 < v x) :
    secondaryOrder (v (Polynomial.aeval x f)) = f.natDegree * secondaryOrder (v x) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxBound6 : secondaryOrder (v x) < 0 := (place_lt_one_iff_order_pos hWitness hx0).1 hx
  set n := f.natDegree with hn
  have hlc : f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hCoeffNeZero : (f.coeff n : L) * x ^ n ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0)
  have hPowBound8 : ∀ i : ℕ, secondaryOrder (v (x ^ i)) = i * secondaryOrder (v x) := by
    intro i
    have := valuation_order_map_zpow v hx0 (i : ℤ)
    rwa [zpow_natCast] at this
  have hOrderLeadingTerm : secondaryOrder (v ((f.coeff n : L) * x ^ n)) = n * secondaryOrder (v x) := by
    rw [valuation_order_map_mul2 v (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0),
      place_nonzero_int_eq_one hWitness _ hlc, order_one_eq_zero, hPowBound8]
    ring
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hlt : v (∑ i ∈ Finset.range n, f.coeff i • x ^ i) < v (f.coeff n • x ^ n) := by
    rw [zsmul_eq_mul]
    apply v.map_sum_lt ((v.ne_zero_iff).mpr hCoeffNeZero)
    intro i hi
    rw [zsmul_eq_mul]
    have hi' := Finset.mem_range.mp hi
    by_cases hc : f.coeff i = 0
    · rw [hc]
      simp only [Int.cast_zero, zero_mul, v.map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hCoeffNeZero)
    · have h0 : (f.coeff i : L) * x ^ i ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0)
      rw [← not_le, place_le_iff_order_ge hWitness hCoeffNeZero h0, hOrderLeadingTerm,
        valuation_order_map_mul2 v (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0), place_nonzero_int_eq_one hWitness _ hc,
        order_one_eq_zero, hPowBound8]
      have : (i : ℤ) < n := by exact_mod_cast hi'
      rw [not_le]
      nlinarith
  rw [v.map_add_eq_of_lt_right hlt, zsmul_eq_mul, hOrderLeadingTerm]

theorem affine_monomial_top_coeff {K : Type} [Field K] (p0 p1 q0 hFirstProduct r : K) (a b : ℕ) :
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X) ^ b)).natDegree ≤ a + b ∧
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X) ^ b)).coeff (a + b) =
      r * (p1 ^ a * hFirstProduct ^ b) := by
  have hA : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have hB : (Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have combinedOffset : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).coeff 1 = p1 := by simp
  have modelInst : (Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X).coeff 1 = hFirstProduct := by simp
  have hAa : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).natDegree ≤ a := by
    simpa using Polynomial.natDegree_pow_le_of_le a hA
  have hBb : ((Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X) ^ b).natDegree ≤ b := by
    simpa using Polynomial.natDegree_pow_le_of_le b hB
  have hCoeffPowP : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).coeff a = p1 ^ a := by
    simpa [combinedOffset] using Polynomial.coeff_pow_of_natDegree_le (m := a) hA
  have hCoeffPowQ : ((Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X) ^ b).coeff b = hFirstProduct ^ b := by
    simpa [modelInst] using Polynomial.coeff_pow_of_natDegree_le (m := b) hB
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_mul_le.trans (add_le_add hAa hBb)), ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hAa hBb, hCoeffPowP, hCoeffPowQ]

theorem affine_substitution_top_coeff {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (D : ℕ)
    (hD : Φ.totalDegree ≤ D) (p0 p1 q0 hFirstProduct : K) :
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X] Φ).natDegree ≤ D ∧
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X] Φ).coeff D =
      MvPolynomial.eval ![p1, hFirstProduct] (homogeneousComponent D Φ) := by
  have hsum : ∀ d : Fin 2 →₀ ℕ, (d.sum fun _ e => e) = d 0 + d 1 := by
    intro d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hExp : MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X] Φ = ∑ d ∈ Φ.support,
      Polynomial.C (Φ.coeff d) *
        ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ d 0 *
          (Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X) ^ d 1) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  rw [hExp]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    have := MvPolynomial.le_totalDegree hd
    rw [hsum] at this
    exact (affine_monomial_top_coeff p0 p1 q0 hFirstProduct _ (d 0) (d 1)).1.trans (by omega)
  · rw [Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 := MvPolynomial.le_totalDegree hd
    rw [hsum] at h1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    split_ifs with h
    · rw [← h, (affine_monomial_top_coeff p0 p1 q0 hFirstProduct _ (d 0) (d 1)).2, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (affine_monomial_top_coeff p0 p1 q0 hFirstProduct _ (d 0) (d 1)).1 (by omega)

theorem eval_dehomogenized_at_one (H : MvPolynomial (Fin 2) ℂ) (r : ℂ) :
    Polynomial.eval r (MvPolynomial.aeval ![1, Polynomial.X] H) = MvPolynomial.eval ![1, r] H := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have e : (fun i => Polynomial.aeval r (![(1 : Polynomial ℂ), Polynomial.X] i)) = ![1, r] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  rfl

theorem solution_affine_substitution (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : IsPlaneCurveModel n c f Φ L x y) :
    ∃ hNonneg7 approxPoint : ℂ, MvPolynomial.eval ![hNonneg7, approxPoint] Φ = 0 ∧ ratio_scalar_descends c 1 hNonneg7 approxPoint 0 = 0 := by
  have hD : 1 ≤ Φ.totalDegree := by
    by_contra h0
    have hAtZero : Φ.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hAtZero
    have hirr := hP.exists_torsion_mul_eval_ne_zero.1
    rw [hc] at hirr
    by_cases hz : Φ.coeff 0 = 0
    · rw [hz, map_zero] at hirr
      exact hirr.ne_zero rfl
    · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  set H := homogeneousComponent Φ.totalDegree Φ with hH
  obtain ⟨hAtInfinity, -, hcop⟩ := hP.inf (MvPolynomial.aeval ![1, Polynomial.X] H) rfl
  set t := MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X] H with ht
  have hTopPos : t ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hAtInfinity
    omega
  have key : ∃ p0 p1 q0 hFirstProduct : ℂ,
      (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
        Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X] Φ).coeff Φ.totalDegree ≠ 0 ∧
      ∀ s : ℂ, ratio_scalar_descends c 1 (p0 + p1 * s) (q0 + hFirstProduct * s) 0 = 0 := by
    by_cases h2 : c 0 2 = 0
    · have h1 : c 0 1 ≠ 0 := by
        intro h1
        have hl : ratio_scalar_descends c 0 1 (Polynomial.X : Polynomial ℂ) 0 = 0 := by simp [ratio_scalar_descends, h1, h2]
        have hu := hcop 0
        rw [hl, isCoprime_zero_right] at hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨-(c 0 0 : ℂ) / (c 0 1 : ℂ), 0, 0, 1, ?_, ?_⟩
      · rw [(affine_substitution_top_coeff Φ _ le_rfl _ _ _ _).2]
        have hHStep := homogeneousComponent_isHomogeneous Φ.totalDegree Φ
        have hHAux : H.totalDegree ≤ Φ.totalDegree := by
          by_cases hHNonneg : H = 0
          · rw [hHNonneg, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · exact (hHStep.totalDegree hHNonneg).le
        have := (affine_substitution_top_coeff (K := ℂ) H _ hHAux 1 0 0 1).2
        rw [MvPolynomial.homogeneousComponent_eq_self hHStep] at this
        rw [← this]
        have e : MvPolynomial.aeval ![Polynomial.C (1 : ℂ) + Polynomial.C 0 * Polynomial.X,
            Polynomial.C 0 + Polynomial.C 1 * Polynomial.X] H = t := by
          rw [ht]
          congr 1
          ext i
          fin_cases i <;> simp
        rw [e]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hTopPos
        rwa [Polynomial.leadingCoeff, hAtInfinity] at hlc
      · intro s
        have : ((c 0 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h1
        simp only [ratio_scalar_descends, h2]
        field_simp
        push_cast
        ring
    · refine ⟨0, 1, -(c 0 0 : ℂ) / (c 0 2 : ℂ), -(c 0 1 : ℂ) / (c 0 2 : ℂ), ?_, ?_⟩
      · rw [(affine_substitution_top_coeff Φ _ le_rfl _ _ _ _).2]
        obtain ⟨u, w, huw⟩ := hcop 0
        intro h0
        have := congrArg (Polynomial.eval (-(c 0 1 : ℂ) / (c 0 2 : ℂ))) huw
        have h2' : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ht, eval_dehomogenized_at_one,
          hH, h0] at this
        simp only [ratio_scalar_descends, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_intCast,
          Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_add,
          mul_one] at this
        field_simp at this
        ring_nf at this
        simp at this
      · intro s
        have : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        simp only [ratio_scalar_descends]
        field_simp
        ring
  obtain ⟨p0, p1, q0, hFirstProduct, hSelection, hLin2⟩ := key
  set g := MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
    Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X] Φ with hg
  have hgd : g.natDegree = Φ.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (affine_substitution_top_coeff Φ _ le_rfl _ _ _ _).1 hSelection
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h, Polynomial.natDegree_zero] at hgd
    omega
  obtain ⟨t0, hPos12⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree hg0, hgd]
    exact_mod_cast (by omega : Φ.totalDegree ≠ 0))
  refine ⟨p0 + p1 * t0, q0 + hFirstProduct * t0, ?_, hLin2 t0⟩
  rw [Polynomial.IsRoot, hg, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply] at hPos12
  have e : (fun i => Polynomial.aeval t0 (![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C hFirstProduct * Polynomial.X] i)) = ![p0 + p1 * t0, q0 + hFirstProduct * t0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at hPos12
  exact hPos12

theorem solution_leading_form_constraint (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : IsPlaneCurveModel n c f Φ L x y) : 0 < f.natDegree := by
  obtain ⟨hNonneg7, approxPoint, h1, h2⟩ := solution_affine_substitution n c f Φ x y hP
  have hx := hP.cover.2 hNonneg7 approxPoint h1 (Or.inr ⟨0, h2⟩)
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  by_contra h0
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
  rw [hc, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hx
  rw [hx, map_zero] at hc
  exact hfNeZero2 hc

theorem solution_place_order_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : IsPlaneCurveModel n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsNormalizedPlace v ∧ v (Polynomial.aeval x f) < 1)
    (φ : L) (hφ : φ ≠ 0) (S : Finset (Valuation L Γ)) (m : Valuation L Γ → ℤ)
    (hS : ∀ v ∈ S, IsNormalizedPlace v) (hm : ∀ v, v ∉ S → m v = 0)
    (hreg : ∀ v, IsNormalizedPlace v → ∀ π : L, secondaryOrder (v π) = 1 → v φ ≤ v (π ^ m v * E π)) :
    2 * (Φ.totalDegree : ℤ) + ∑ v ∈ S, m v ≤ ∑ v ∈ T, (secondaryOrder (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hxt : Transcendental ℂ x := hP.field.2.1
  have hx0 : x ≠ 0 := hxt.ne_zero
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  have hMapEq12 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (algebraMap ℤ ℂ))).2 hfNeZero2
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h
    apply hxt
    refine ⟨f.map (algebraMap ℤ ℂ), hMapEq12, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact h
  have hdeg := solution_leading_form_constraint n c f Φ x y hP
  have hPiNeZero : ∀ (v : Valuation L Γ) (π : L), secondaryOrder (v π) = 1 → π ≠ 0 := by
    rintro v π h rfl
    simp [secondaryOrder] at h
  obtain ⟨existsTest, hXPowLeZ, hXSupport, -⟩ := exists_finite_order_support hL x hx0
  set P := existsTest.filter (fun v => 1 < v x) with hPEq
  have hP' : ∀ v, v ∈ P ↔ IsNormalizedPlace v ∧ 1 < v x := by
    intro v
    rw [hPEq, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hXPowLeZ v h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hn
      have h3 := hXSupport v h1 hn
      have h4 := (place_lt_one_iff_order_pos h1.1 hx0).1 h2
      omega
  have hSimplePoles : ∀ v ∈ P, secondaryOrder (v x) = -1 := by
    intro v hWitness
    obtain ⟨hv1, hVSpec3⟩ := (hP' v).1 hWitness
    obtain ⟨π, hπ⟩ := hv1.2
    exact ((solution_local_order_estimates n c f Φ x y hP E hE v hv1 π hπ).2.2 hVSpec3).1
  have hPf : ∀ v ∈ P, secondaryOrder (v (Polynomial.aeval x f)) = -(f.natDegree : ℤ) := by
    intro v hWitness
    rw [place_int_polynomial_eval_order ((hP' v).1 hWitness).1.1 f hfNeZero2 x ((hP' v).1 hWitness).2, hSimplePoles v hWitness]
    ring
  have hOrderT2 : ∀ v ∈ T, 0 < secondaryOrder (v (Polynomial.aeval x f)) := fun v hWitness =>
    (place_le_one_iff_order_nonneg ((hT v).1 hWitness).1.1 hfx).1 ((hT v).1 hWitness).2
  have hdis : Disjoint T P := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := hOrderT2 v h1
    rw [hPf v h2] at this
    omega
  have hunit : ∀ v, IsNormalizedPlace v → v ∉ T → v ∉ P → v x ≤ 1 ∧ v (Polynomial.aeval x f) = 1 := by
    intro v hWitness h1 h2
    have hx1 : v x ≤ 1 := not_lt.mp fun h => h2 ((hP' v).2 ⟨hWitness, h⟩)
    refine ⟨hx1, le_antisymm (place_int_polynomial_eval_bound hWitness.1 f x hx1) ?_⟩
    exact not_lt.mp fun h => h1 ((hT v).2 ⟨hWitness, h⟩)
  have hLengthAux2 : ∀ v ∈ T ∪ P, IsNormalizedPlace v := by
    intro v hWitness
    rcases Finset.mem_union.mp hWitness with h | h
    · exact ((hT v).1 h).1
    · exact ((hP' v).1 h).1
  have hSumAux14 := order_sum_over_finite_places hL _ hfx (T ∪ P) hLengthAux2 (by
    intro v hWitness hn
    rw [Finset.mem_union, not_or] at hn
    rw [(hunit v hWitness hn.1 hn.2).2, order_one_eq_zero])
  have hPoleSum : ∑ v ∈ P, secondaryOrder (v (Polynomial.aeval x f)) = ∑ v ∈ P, -(f.natDegree : ℤ) :=
    Finset.sum_congr rfl fun v hWitness => by rw [hPf v hWitness]
  rw [Finset.sum_union hdis, hPoleSum] at hSumAux14
  obtain ⟨T', hT', -, hsum'⟩ := solution_curve_field_data n c f Φ x y hP
  have hTLeSq : T' = T := Finset.ext fun v => by rw [hT', hT]
  subst hTLeSq
  have hSumDegree2 : ∑ v ∈ T', secondaryOrder (v (Polynomial.aeval x f)) = (Φ.totalDegree : ℤ) * f.natDegree := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hsum'
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v hWitness => ?_
    rw [Int.toNat_of_nonneg (hOrderT2 v hWitness).le]
  have hProdEq : (P.card : ℤ) = Φ.totalDegree := by
    have e : ∑ v ∈ P, -(f.natDegree : ℤ) = -(f.natDegree : ℤ) * P.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hSumDegree2, e] at hSumAux14
    have hd : (0 : ℤ) < f.natDegree := by exact_mod_cast hdeg
    have : (f.natDegree : ℤ) * ((Φ.totalDegree : ℤ) - P.card) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  obtain ⟨hPhiFinite, hZSpec, hPhiSupport2, -⟩ := exists_finite_order_support hL φ hφ
  set U := S ∪ (T' ∪ P) ∪ hPhiFinite with hUDef2
  have hU : ∀ v ∈ U, IsNormalizedPlace v := by
    intro v hWitness
    rcases Finset.mem_union.mp hWitness with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hS v h
      · exact hLengthAux2 v h
    · exact hZSpec v h
  have hPhiSum2 := order_sum_over_finite_places hL φ hφ U hU (fun v hWitness hn => hPhiSupport2 v hWitness fun h =>
    hn (Finset.mem_union_right _ h))
  let w : Valuation L Γ → ℤ := fun v =>
    (if v ∈ T' then 1 - secondaryOrder (v (Polynomial.aeval x f)) else 0) + (if v ∈ P then 2 else 0)
  have hPointwise : ∀ v ∈ U, m v + w v ≤ secondaryOrder (v φ) := by
    intro v hWitness
    have hv1 := hU v hWitness
    obtain ⟨π, hπ⟩ := hv1.2
    have hπ' := hPiNeZero v π hπ
    have h := hreg v hv1 π hπ
    have hENonneg : E π ≠ 0 := by
      intro h0
      rw [h0, mul_zero, v.map_zero, le_zero_iff, v.zero_iff] at h
      exact hφ h
    have hNonzero : π ^ m v * E π ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ') hENonneg
    rw [place_le_iff_order_ge hv1.1 hφ hNonzero, valuation_order_map_mul2 v (zpow_ne_zero _ hπ') hENonneg,
      valuation_order_map_zpow v hπ', hπ] at h
    obtain ⟨pairedRowProduct, BinaryField, IntegralScalingHeightBound⟩ := solution_local_order_estimates n c f Φ x y hP E hE v hv1 π hπ
    have hw : w v = secondaryOrder (v (E π)) := by
      by_cases h1 : v ∈ T'
      · have h2 : v ∉ P := Finset.disjoint_left.mp hdis h1
        simp only [w, h1, h2, ite_true, ite_false, add_zero]
        rw [pairedRowProduct ((hT v).1 h1).2]
      · by_cases h2 : v ∈ P
        · simp only [w, h1, h2, ite_true, ite_false, zero_add]
          rw [(IntegralScalingHeightBound ((hP' v).1 h2).2).2]
        · simp only [w, h1, h2, ite_false, add_zero]
          obtain ⟨hx1, hf1⟩ := hunit v hv1 h1 h2
          rw [BinaryField hx1 hf1]
    rw [hw]
    linarith
  have hsub : ∀ {A : Finset (Valuation L Γ)}, A ⊆ U → ∀ g : Valuation L Γ → ℤ,
      ∑ v ∈ U, (if v ∈ A then g v else 0) = ∑ v ∈ A, g v := by
    intro A hA g
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
  have hSU : S ⊆ U := fun v h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hTU : T' ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hU4 : P ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hPowLeS : ∑ v ∈ U, m v = ∑ v ∈ S, m v := by
    symm
    apply Finset.sum_subset hSU
    intro v _ hn
    rw [hm v hn]
  have hUnitAt : ∑ v ∈ U, w v = ∑ v ∈ T', (1 - secondaryOrder (v (Polynomial.aeval x f))) +
      ∑ v ∈ P, (2 : ℤ) := by
    simp only [w, Finset.sum_add_distrib]
    rw [hsub hTU, hsub hU4]
  have hDegree : ∑ v ∈ U, (m v + w v) ≤ ∑ v ∈ U, secondaryOrder (v φ) := Finset.sum_le_sum hPointwise
  rw [Finset.sum_add_distrib, hPowLeS, hUnitAt, hPhiSum2, Finset.sum_const, nsmul_eq_mul] at hDegree
  have k1_2 : ∑ v ∈ T', (secondaryOrder (v (Polynomial.aeval x f)) - 1) =
      -∑ v ∈ T', (1 - secondaryOrder (v (Polynomial.aeval x f))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [k1_2]
  linarith

def discreteOrderValue (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem order_discrete_order_value (n : ℤ) : secondaryOrder (discreteOrderValue n) = n := by
  unfold secondaryOrder discreteOrderValue
  rw [dif_neg WithZero.coe_ne_zero]
  simp

theorem discrete_order_value_mul (m n : ℤ) :
    discreteOrderValue m * discreteOrderValue n = discreteOrderValue (m + n) := by
  unfold discreteOrderValue
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex (((0 : ℝ), -m) + ((0 : ℝ), -n)) = _
  simp only [Prod.mk_add_mk, add_zero]
  ring_nf

theorem discrete_order_value_zero : discreteOrderValue 0 = 1 := by
  unfold discreteOrderValue
  simp
  rfl

theorem discrete_order_value_le_iff (m n : ℤ) : discreteOrderValue m ≤ discreteOrderValue n ↔ n ≤ m := by
  unfold discreteOrderValue
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem discrete_order_value_lt_iff (m n : ℤ) : discreteOrderValue m < discreteOrderValue n ↔ n < m := by
  rw [lt_iff_not_ge, discrete_order_value_le_iff]
  omega

theorem eq_discrete_order_value (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) : γ = discreteOrderValue (secondaryOrder γ) := by
  unfold size2 at hl
  unfold secondaryOrder discreteOrderValue
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  have hx : ∀ q : ℝ ×ₗ ℤ, (ofLex q).1 = 0 → q = toLex ((0 : ℝ), (ofLex q).2) := by
    intro q hq
    rw [← hq]
    rfl
  exact congrArg Multiplicative.ofAdd (hx _ hl)

theorem discrete_order_one : secondaryOrder (1 : Γ) = 0 := by
  rw [← discrete_order_value_zero, order_discrete_order_value]

theorem valuation_order_zero7 : secondaryOrder (0 : Γ) = 0 := by
  unfold secondaryOrder
  simp

theorem place_eq_discrete_order_value {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) {g : L} (hg : g ≠ 0) : v g = discreteOrderValue (secondaryOrder (v g)) :=
  eq_discrete_order_value _ ((Valuation.ne_zero_iff v).2 hg) (hWitness.1 g)

theorem base_place_order_mul {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    secondaryOrder (v (g * h)) = secondaryOrder (v g) + secondaryOrder (v h) := by
  rw [map_mul, place_eq_discrete_order_value hWitness hg, place_eq_discrete_order_value hWitness hh, discrete_order_value_mul, order_discrete_order_value,
    order_discrete_order_value, order_discrete_order_value]

theorem base_place_order_inv {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) {g : L} (hg : g ≠ 0) (n : ℕ) : secondaryOrder (v (g ^ n)) = n * secondaryOrder (v g) := by
  induction n with
  | zero => simp [discrete_order_one]
  | succ k ih =>
    rw [pow_succ, base_place_order_mul hWitness (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem base_place_order_div {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) {g : L} (hg : g ≠ 0) : secondaryOrder (v g⁻¹) = - secondaryOrder (v g) := by
  have h := base_place_order_mul hWitness hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one] at h
  have h1 := discrete_order_one
  omega

theorem base_place_order_pow {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ secondaryOrder (v h) ≤ secondaryOrder (v g) := by
  rw [place_eq_discrete_order_value hWitness hg, place_eq_discrete_order_value hWitness hh, discrete_order_value_le_iff, order_discrete_order_value,
    order_discrete_order_value]

theorem base_place_order_zpow {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g < v h ↔ secondaryOrder (v h) < secondaryOrder (v g) := by
  rw [place_eq_discrete_order_value hWitness hg, place_eq_discrete_order_value hWitness hh, discrete_order_value_lt_iff, order_discrete_order_value,
    order_discrete_order_value]

theorem base_place_order_add_bound {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ secondaryOrder (v g) := by
  rw [place_eq_discrete_order_value hWitness hg, ← discrete_order_value_zero, discrete_order_value_le_iff, order_discrete_order_value]

theorem base_place_order_sub_bound {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) {g : L} (hg : g ≠ 0) : v g < 1 ↔ 0 < secondaryOrder (v g) := by
  rw [place_eq_discrete_order_value hWitness hg, ← discrete_order_value_zero, discrete_order_value_lt_iff, order_discrete_order_value]

theorem base_place_order_comparison {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) {q : K} (hq : q ≠ 0) : v (algebraMap K L q) = 1 := by
  rw [place_eq_discrete_order_value hWitness ((map_ne_zero _).2 hq), hWitness.2 q, discrete_order_value_zero]

theorem base_place_order_nonneg {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) (q : K) : v (algebraMap K L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [base_place_order_comparison hWitness hq]

theorem base_place_order_pos {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation K v) (c : ℤ) : v (c : L) ≤ 1 := by
  have h := base_place_order_nonneg hWitness (c : K)
  rwa [map_intCast] at h

theorem base_place_order_const {K L : Type} [Field K] [Field L] [Algebra K L]
    {v : Valuation L Γ} (hWitness : IsGeometricValuation K v) {g : L} (hg : g ≠ 0) (h : secondaryOrder (v g) = 0) : v g = 1 := by
  rw [place_eq_discrete_order_value hWitness hg, h, discrete_order_value_zero]

theorem place_polynomial_order_estimate {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) (P : Polynomial ℂ) {r : L} (hr : v r ≤ 1) :
    v (Polynomial.aeval r P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (base_place_order_nonneg hWitness _) (pow_le_one' hr i)

theorem zero_sum_surjection_row_constraint (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = ratio_scalar_descends c z x y) :
    Matrix.det (fun i j : Fin 3 => c (Fin.castSucc i) j) ≠ 0 := by
  obtain ⟨hOneLeZ2, x1, one_le_y, h1⟩ := hon ![1, -1, 0, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨topGram, scaled_C_zero_add_beta_le_C_zero_aux, y2, h2⟩ := hon ![0, 1, -1, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨three_term_ratio_bound, cubic_constant_bound_le_n, hCubeAux, h3⟩ := hon ![0, 0, 1, -1] (by simp [Fin.sum_univ_four])
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  let P : Matrix (Fin 3) (Fin 3) ℤ := fun j k => ![![hOneLeZ2, x1, one_le_y], ![topGram, scaled_C_zero_add_beta_le_C_zero_aux, y2], ![three_term_ratio_bound, cubic_constant_bound_le_n, hCubeAux]] k j
  have hBTau : B * P = !![1, 0, 0; -1, 1, 0; 0, -1, 1] := by
    ext i k
    have e1 := congrFun h1 (Fin.castSucc i)
    have e2 := congrFun h2 (Fin.castSucc i)
    have e3 := congrFun h3 (Fin.castSucc i)
    simp only [ratio_scalar_descends] at e1 e2 e3
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [B, P] at e1 e2 e3 ⊢ <;> linarith
  have hDetAux4 : B.det * P.det = 1 := by
    rw [← Matrix.det_mul, hBTau, Matrix.det_fin_three]
    simp
  intro h
  change B.det = 0 at h
  rw [h, zero_mul] at hDetAux4
  exact zero_ne_one hDetAux4

theorem zero_sum_surjection_rank_bound (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = ratio_scalar_descends c z x y)
    (K : Type) [Field K] [CharZero K] (x0 hyPos : K) : ∃ i, ratio_scalar_descends c 1 x0 hyPos i ≠ 0 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := zero_sum_surjection_row_constraint c hon
  by_contra imported_bound_spec
  simp only [not_exists, ne_eq, not_not] at imported_bound_spec
  let legendreConnectionMatrix : Matrix (Fin 3) (Fin 3) K := fun i j => (c (Fin.castSucc i) j : K)
  have hBK : (Int.castRingHom K).mapMatrix B = legendreConnectionMatrix := by
    ext i j
    rfl
  have hK : legendreConnectionMatrix.det ≠ 0 := by
    rw [← hBK, ← RingHom.map_det]
    simpa using hB
  have hWitness : Matrix.mulVec legendreConnectionMatrix ![1, x0, hyPos] = 0 := by
    ext i
    have := imported_bound_spec (Fin.castSucc i)
    simp only [ratio_scalar_descends] at this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, legendreConnectionMatrix]
    fin_cases i <;> simpa using this
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hK hWitness) 0
  simp at h0

theorem zero_sum_surjection_coeff_constraint (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = ratio_scalar_descends c z x y)
    {L : Type} [Field L] [Algebra ℂ L] (x y g : L) (hg : g ≠ 0) (a : Fin 4 → ℂ)
    (ha : ∀ i, ratio_scalar_descends c 1 x y i = algebraMap ℂ L (a i) * g) : ∃ q : ℂ, x = algebraMap ℂ L q := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := zero_sum_surjection_row_constraint c hon
  let A := B.adjugate
  have hAB : A * B = B.det • (1 : Matrix (Fin 3) (Fin 3) ℤ) := Matrix.adjugate_mul B
  let u : Fin 3 → L := ![1, x, y]
  have hl : ∀ k, ratio_scalar_descends c 1 x y (Fin.castSucc k) = ∑ j, (B k j : L) * u j := by
    intro k
    simp [ratio_scalar_descends, Fin.sum_univ_three, B, u]
  have hMulAux12 : ∀ r j, ∑ k, (A r k : L) * (B k j : L) = if r = j then (B.det : L) else 0 := by
    intro r j
    have e := congrFun (congrFun hAB r) j
    rw [Matrix.mul_apply] at e
    have e' := congrArg (fun z : ℤ => (z : L)) e
    simp only [Int.cast_sum, Int.cast_mul] at e'
    rw [e']
    simp [Matrix.one_apply]
  have key : ∀ r, ∑ k, (A r k : L) * ratio_scalar_descends c 1 x y (Fin.castSucc k) = (B.det : L) * u r := by
    intro r
    simp_rw [hl, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hMulAux12]
    simp
  let α : Fin 3 → ℂ := fun r => ∑ k, (A r k : ℂ) * a (Fin.castSucc k)
  have hα : ∀ r, algebraMap ℂ L (α r) * g = (B.det : L) * u r := by
    intro r
    rw [← key r]
    simp only [α, map_sum, map_mul, map_intCast, Finset.sum_mul, ha, mul_assoc]
  have h0 := hα 0
  have h1 := hα 1
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  have hd : (B.det : L) ≠ 0 := by exact_mod_cast hB
  have ha0 : algebraMap ℂ L (α 0) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h0
    exact hd h0.symm
  refine ⟨α 1 / α 0, ?_⟩
  rw [map_div₀, eq_div_iff ha0]
  apply mul_right_cancel₀ hg
  linear_combination x * h0 - h1

theorem one_le_total_degree_of_irreducible3 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.1 h0
  rw [hC] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.2 hq).map C)

theorem fin_two_finsupp_degree (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem solution_top_coeff_nonzero (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : IsPlaneCurveModel n c f Φ L x y) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hpos := one_le_total_degree_of_irreducible3 Φ hP.exists_torsion_mul_eval_ne_zero.1
  have hdeg := (hP.inf _ rfl).1
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [homogeneousComponent_apply, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have hm1 : m 1 < Φ.totalDegree := by
      rw [fin_two_finsupp_degree] at hm
      by_contra hc
      have hm0 : m 0 = 0 := by omega
      apply hm.1
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp <;> omega
      rw [this, h0]
    calc (algebraMap ℂ (Polynomial ℂ) (Φ.coeff m) * Polynomial.X ^ m 1).natDegree
        ≤ m 1 := by
          rw [Polynomial.algebraMap_apply]
          exact Polynomial.natDegree_C_mul_X_pow_le _ _
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem curve_bound_of_top_coeff_ne_zero (Φ : MvPolynomial (Fin 2) ℂ)
    (hlead : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v) (x y : L) (hx : x ≠ 0) (hΦ : aeval ![x, y] Φ = 0)
    (h1 : 1 < v y) (h2 : v x < v y) : False := by
  set de := Φ.totalDegree with hde
  set ms : Fin 2 →₀ ℕ := Finsupp.single 1 de with hms
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_of_ge zero_le h1
  have hySpec : secondaryOrder (v y) < 0 := by
    have := (base_place_order_zpow hWitness one_ne_zero hy).1 (by rwa [map_one])
    rwa [map_one, discrete_order_one] at this
  have hOrderYLtX : secondaryOrder (v y) < secondaryOrder (v x) := (base_place_order_zpow hWitness hx hy).1 h2
  let t : (Fin 2 →₀ ℕ) → L := fun m => algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)
  have hsum : aeval ![x, y] Φ = ∑ m ∈ Φ.support, t m := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [t, Fin.prod_univ_two]
  have hLeadMemSupport : ms ∈ Φ.support := MvPolynomial.mem_support_iff.2 hlead
  have reduction_main2 : ∀ m, Φ.coeff m ≠ 0 →
      t m ≠ 0 ∧ secondaryOrder (v (t m)) = m 0 * secondaryOrder (v x) + m 1 * secondaryOrder (v y) := by
    intro m hm
    have hNonzero : algebraMap ℂ L (Φ.coeff m) ≠ 0 := (map_ne_zero _).2 hm
    have h0 : secondaryOrder (v (algebraMap ℂ L (Φ.coeff m))) = 0 := hWitness.2 (Φ.coeff m)
    have hxy : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine ⟨mul_ne_zero hNonzero hxy, ?_⟩
    rw [base_place_order_mul hWitness hNonzero hxy, base_place_order_mul hWitness (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      base_place_order_inv hWitness hx, base_place_order_inv hWitness hy, h0, zero_add]
  obtain ⟨htBound6, hto⟩ := reduction_main2 ms (MvPolynomial.mem_support_iff.1 hLeadMemSupport)
  have hlt : v (∑ m ∈ Φ.support.erase ms, t m) < v (t ms) := by
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff v).2 htBound6)
    intro m hm
    rw [Finset.mem_erase, MvPolynomial.mem_support_iff] at hm
    obtain ⟨hmn, hmo⟩ := reduction_main2 m hm.2
    rw [base_place_order_zpow hWitness hmn htBound6, hto, hmo]
    have third_joint_of_generation_and_bounds : m 0 + m 1 ≤ de := by
      have := le_totalDegree (MvPolynomial.mem_support_iff.2 hm.2)
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    have hLeBound : ((m 0 : ℕ) : ℤ) + (m 1 : ℕ) ≤ (de : ℤ) := by exact_mod_cast third_joint_of_generation_and_bounds
    have e1 : ((ms 0 : ℕ) : ℤ) = 0 := by simp [ms]
    have e2 : ((ms 1 : ℕ) : ℤ) = de := by simp [ms]
    rw [e1, e2]
    by_cases h0 : m 0 = 0
    · have hFirst : m 1 < de := by
        by_contra hc
        apply hm.1
        ext i
        fin_cases i <;> simp [ms] <;> omega
      have hDegreeAux17 : ((m 1 : ℕ) : ℤ) < de := by exact_mod_cast hFirst
      rw [h0]
      push_cast
      nlinarith
    · have hAtZero : (1 : ℤ) ≤ ((m 0 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith [mul_le_mul_of_nonneg_left hOrderYLtX.le (by omega : (0 : ℤ) ≤ ((m 0 : ℕ) : ℤ)),
        mul_nonneg (by omega : (0 : ℤ) ≤ (de : ℤ)     - (m 0 : ℕ) - (m 1 : ℕ))
          (by omega : (0 : ℤ) ≤ - secondaryOrder (v y))]
  have hNz2 : v (aeval ![x, y] Φ) = v (t ms) := by
    rw [hsum, ← Finset.add_sum_erase _ _ hLeadMemSupport, Valuation.map_add_eq_of_lt_left _ hlt]
  rw [hΦ, map_zero] at hNz2
  exact (Valuation.ne_zero_iff v).2 htBound6 hNz2.symm

theorem curve_place_coordinate_bound (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v) (x y : L) (hΦ : aeval ![x, y] Φ = 0) (hx : x ≠ 0)
    (hs : v x⁻¹ < 1) (hr : v (y / x) ≤ 1) :
    v (Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
  set de := Φ.totalDegree with hde
  set r := y / x with hrDef2
  have hy : y = r * x := by rw [hrDef2]; field_simp
  set T : (Fin 2 →₀ ℕ) → L :=
    fun m => algebraMap ℂ L (Φ.coeff m) * r ^ (m 1) * x⁻¹ ^ (de - (m 0 + m 1)) with hT
  have hdeg : ∀ m ∈ Φ.support, m 0 + m 1 ≤ de := by
    intro m hm
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hsum : x ^ de * ∑ m ∈ Φ.support, T m = 0 := by
    rw [← hΦ]
    conv_rhs => rw [Φ.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hdeg m hm
    obtain ⟨k, hk⟩ : ∃ k, de = m 0 + m 1 + k := ⟨de - (m 0 + m 1), by omega⟩
    rw [hk, show m 0 + m 1 + k - (m 0 + m 1) = k by omega, hy, mul_pow, inv_pow]
    field_simp
    ring
  have hSum : ∑ m ∈ Φ.support, T m = 0 :=
    (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hx)
  have htop : Polynomial.aeval r
      (aeval ![1, Polynomial.X] (homogeneousComponent de Φ) : Polynomial ℂ) =
      ∑ m ∈ Φ.support with m.degree = de, T m := by
    rw [homogeneousComponent_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hHalfBound : m 0 + m 1 = de := by
      have := (Finset.mem_filter.1 hm).2
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using this
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, hHalfBound, Nat.sub_self, pow_zero, mul_one]
    simp
  have hRest : v (∑ m ∈ Φ.support with ¬ m.degree = de, T m) < 1 := by
    apply Valuation.map_sum_lt v one_ne_zero
    intro m hm
    obtain ⟨hm1, hHalfBound⟩ := Finset.mem_filter.1 hm
    have hlt : m 0 + m 1 < de := by
      have h := hdeg m hm1
      have : m.degree = m 0 + m 1 := by simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    simp only [hT, map_mul, map_pow]
    have h1 : v (algebraMap ℂ L (Φ.coeff m)) * v r ^ (m 1) ≤ 1 :=
      mul_le_one' (base_place_order_nonneg hWitness _) (pow_le_one' hr _)
    have h2 : v x⁻¹ ^ (de - (m 0 + m 1)) < 1 := pow_lt_one' hs (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  have hsplit := Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m.degree = de) T
  rw [hSum, ← htop] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit, Valuation.map_neg]
  exact hRest

theorem solution_coordinate_order_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : IsPlaneCurveModel n c f Φ L x y) {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v) (hx : 1 < v x) :
    ∀ j, v (ratio_scalar_descends c 1 x y j) = v x := by
  have hΦ := hP.field.2.2.2.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxo : secondaryOrder (v x) < 0 :=
    lt_of_not_ge fun h => (not_le.2 hx) ((base_place_order_add_bound hWitness hx0).2 h)
  have hs : v x⁻¹ < 1 := (base_place_order_sub_bound hWitness (inv_ne_zero hx0)).2 (by
    rw [base_place_order_div hWitness hx0]
    omega)
  have hyx : v y ≤ v x := by
    by_contra h
    push Not at h
    exact curve_bound_of_top_coeff_ne_zero Φ (solution_top_coeff_nonzero n c f Φ x y hP) hWitness x y hx0 hΦ (lt_trans hx h) h
  have hr : v (y / x) ≤ 1 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [div_eq_mul_inv, base_place_order_add_bound hWitness (mul_ne_zero hy0 (inv_ne_zero hx0)),
      base_place_order_mul hWitness hy0 (inv_ne_zero hx0), base_place_order_div hWitness hx0]
    have := (base_place_order_pow hWitness hy0 hx0).1 hyx
    omega
  intro j
  have htop := curve_place_coordinate_bound Φ hWitness x y hΦ hx0 hs hr
  obtain ⟨A, B, hAB⟩ := (hP.inf _ rfl).2.2 j
  have he := congrArg (Polynomial.aeval (y / x)) hAB
  simp only [map_add, map_mul, map_one] at he
  have hl : Polynomial.aeval (y / x) (ratio_scalar_descends c (0 : Polynomial ℂ) 1 Polynomial.X j) =
      (c j 1 : L) + (c j 2 : L) * (y / x) := by
    simp [ratio_scalar_descends]
  rw [hl] at he
  set l := (c j 1 : L) + (c j 2 : L) * (y / x) with hlDef
  have hA := place_polynomial_order_estimate hWitness A hr
  have hB := place_polynomial_order_estimate hWitness B hr
  have h1 : v (Polynomial.aeval (y / x) A * Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hA) htop
  have h2 : v (Polynomial.aeval (y / x) B * l) = 1 := by
    have : Polynomial.aeval (y / x) B * l = 1 + -(Polynomial.aeval (y / x) A *
        Polynomial.aeval (y / x)
          (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) := by
      rw [← he]
      ring
    rw [this, Valuation.map_add_eq_of_lt_left, map_one]
    rw [Valuation.map_neg, map_one]
    exact h1
  have hLamBound2 : v l ≤ 1 := by
    rw [hlDef]
    apply Valuation.map_add_le v (base_place_order_pos hWitness _)
    rw [map_mul]
    exact mul_le_one' (base_place_order_pos hWitness _) hr
  have hlv : v l = 1 := by
    refine le_antisymm hLamBound2 ?_
    rw [map_mul] at h2
    calc (1 : Γ) = v (Polynomial.aeval (y / x) B) * v l := h2.symm
      _ ≤ v l := mul_le_of_le_one_left' hB
  have hLin2 : ratio_scalar_descends c 1 x y j = x * (l + (c j 0 : L) * x⁻¹) := by
    simp only [ratio_scalar_descends, hlDef]
    field_simp
    ring
  rw [hLin2, map_mul, Valuation.map_add_eq_of_lt_left, hlv, mul_one]
  rw [hlv, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (base_place_order_pos hWitness _)) hs

theorem map_int_polynomial_aeval {A : Type} [CommRing A] (φ : MvPolynomial (Fin 2) ℂ →+* A)
    (f : Polynomial ℤ) :
    φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) = Polynomial.aeval (φ (X 0)) f :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom (X 0) f).symm

theorem solution_polynomial_relation (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : IsPlaneCurveModel n c f Φ L x y) (v : Valuation L Γ) (hWitness : IsNormalizedPlace v) (hx : v x ≤ 1) :
    (∀ i, v (ratio_scalar_descends c 1 x y i) ≤ 1) ∧ (∃ j, v (ratio_scalar_descends c 1 x y j) = 1) ∧
      (∀ i, v (ratio_scalar_descends c 1 x y i) < 1 → v (Polynomial.aeval x f) < 1) := by
  have hLabelBound : IsGeometricValuation ℂ v := hWitness.1
  have hx0 : x ≠ 0 := fun h => hP.field.2.1 (h ▸ isAlgebraic_zero)
  have hy : v y ≤ 1 := by
    by_contra hy
    replace hy := not_le.1 hy
    exact curve_bound_of_top_coeff_ne_zero Φ (solution_top_coeff_nonzero n c f Φ x y hP) hLabelBound x y hx0 hP.field.2.2.2.1 hy
      (lt_of_le_of_lt hx hy)
  have hle : ∀ i, v (ratio_scalar_descends c 1 x y i) ≤ 1 := by
    intro i
    unfold ratio_scalar_descends
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [mul_one]; exact base_place_order_pos hLabelBound _
    · rw [map_mul]; exact mul_le_one' (base_place_order_pos hLabelBound _) hx
    · rw [map_mul]; exact mul_le_one' (base_place_order_pos hLabelBound _) hy
  obtain ⟨x0, hyPos, hE⟩ := normalized_place_local_expansion hP.field.1 v hWitness x y hx hy
  have hLin2 : ∀ i, v (ratio_scalar_descends c 1 x y i) < 1 ↔ ratio_scalar_descends c 1 x0 hyPos i = 0 := by
    intro i
    have h := hE (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1)
    simpa [ratio_scalar_descends] using h
  have hPhi : eval ![x0, hyPos] Φ = 0 := by
    have h := (hE Φ).1
    rw [hP.field.2.2.2.1, map_zero] at h
    exact h zero_lt_one
  have hfAux2 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := map_int_polynomial_aeval (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom f
    simpa using h
  have hfC : eval ![x0, hyPos] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x0 f := by
    have h := map_int_polynomial_aeval (eval ![x0, hyPos]) f
    simpa using h
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := zero_sum_surjection_rank_bound c hP.jet_block_map_eq_top ℂ x0 hyPos
    exact ⟨j, le_antisymm (hle j) (not_lt.1 fun h => hj ((hLin2 j).1 h))⟩
  · intro i hi
    have h0 : Polynomial.aeval x0 f = 0 := hP.cover.2 x0 hyPos hPhi (Or.inr ⟨i, (hLin2 i).1 hi⟩)
    have h := (hE (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)).2
    rw [hfC, hfAux2] at h
    exact h h0

theorem solution_valuation_constraints (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : IsPlaneCurveModel n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsNormalizedPlace v ∧ v (Polynomial.aeval x f) < 1) :
    (∀ v, IsNormalizedPlace v → ∀ i, 1 ≤ normalizedCoordOrder v (ratio_scalar_descends c 1 x y) i →
      v ∈ T ∧ normalizedCoordOrder v (ratio_scalar_descends c 1 x y) i = secondaryOrder (v (ratio_scalar_descends c 1 x y i))) ∧
    (¬ AtNormalizedPlaces ℂ (ratio_scalar_descends c 1 x y) (fun _ e => e = 0 ∨ 7 ≤ e) →
      ∃ v ∈ T, ∃ i, 1 ≤ secondaryOrder (v (ratio_scalar_descends c 1 x y i)) ∧ secondaryOrder (v (ratio_scalar_descends c 1 x y i)) ≤ 6) ∧
    ∃ i j, Transcendental ℂ (ratio_scalar_descends c 1 x y i / ratio_scalar_descends c 1 x y j) := by
  have hField := hP.field
  have hx0 : x ≠ 0 := fun h => hField.2.1 (h ▸ isAlgebraic_zero)
  have hNonzero : ∀ i, ratio_scalar_descends c 1 x y i ≠ 0 := hField.2.2.2.2.2.1
  have hnA : ∀ v : Valuation L Γ, ∃ j, n746359 v (ratio_scalar_descends c 1 x y) = v (ratio_scalar_descends c 1 x y j) := by
    intro v
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (ratio_scalar_descends c 1 x y i))
    exact ⟨j, hj⟩
  have hUpperEstimate : ∀ v : Valuation L Γ, IsGeometricValuation ℂ v → ∀ i, 1 < v x → normalizedCoordOrder v (ratio_scalar_descends c 1 x y) i = 0 := by
    intro v hWitness i hx
    have h := solution_coordinate_order_bound n c f Φ x y hP hWitness hx
    obtain ⟨j, hj⟩ := hnA v
    unfold normalizedCoordOrder
    rw [hj, h i, h j, sub_self]
  have hBase4 : ∀ v : Valuation L Γ, (∀ i, v (ratio_scalar_descends c 1 x y i) ≤ 1) →
      (∃ j, v (ratio_scalar_descends c 1 x y j) = 1) → n746359 v (ratio_scalar_descends c 1 x y) = 1 := by
    intro v hle ⟨j, hj⟩
    refine le_antisymm (Finset.sup_le fun i _ => hle i) ?_
    rw [← hj]
    exact Finset.le_sup (f := fun i => v (ratio_scalar_descends c 1 x y i)) (Finset.mem_univ j)
  have hfo : ∀ v, IsNormalizedPlace v → v x ≤ 1 → ∀ i,
      normalizedCoordOrder v (ratio_scalar_descends c 1 x y) i = secondaryOrder (v (ratio_scalar_descends c 1 x y i)) ∧ 0 ≤ secondaryOrder (v (ratio_scalar_descends c 1 x y i)) ∧
        (1 ≤ secondaryOrder (v (ratio_scalar_descends c 1 x y i)) → v ∈ T) := by
    intro v hWitness hx i
    obtain ⟨hle, hj, hf⟩ := solution_polynomial_relation n c f Φ x y hP v hWitness hx
    refine ⟨?_, (base_place_order_add_bound hWitness.1 (hNonzero i)).1 (hle i), fun h1 =>
      (hT v).2 ⟨hWitness, hf i ((base_place_order_sub_bound hWitness.1 (hNonzero i)).2 (by omega))⟩⟩
    unfold normalizedCoordOrder
    rw [hBase4 v hle hj, discrete_order_one, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v hWitness i hi
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, -, h3⟩ := hfo v hWitness hx i
      exact ⟨h3 (by omega), h1⟩
    · have := hUpperEstimate v hWitness.1 i (not_le.1 hx)
      omega
  · intro hW
    simp only [AtNormalizedPlaces, not_forall, not_or, not_le] at hW
    obtain ⟨v, hWitness, ht, i, hiBound3, hWitnessSpec14⟩ := hW
    have hnp : IsNormalizedPlace v := ⟨hWitness, ht⟩
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hfo v hnp hx i
      rw [h1] at hiBound3 hWitnessSpec14
      exact ⟨v, h3 (by omega), i, by omega, by omega⟩
    · have := hUpperEstimate v hWitness i (not_le.1 hx)
      omega
  · by_contra hno
    simp only [not_exists] at hno
    have ha : ∀ i, ∃ a : ℂ, ratio_scalar_descends c 1 x y i = algebraMap ℂ L a * ratio_scalar_descends c 1 x y 0 := by
      intro i
      have haLe4 : IsAlgebraic ℂ (ratio_scalar_descends c 1 x y i / ratio_scalar_descends c 1 x y 0) := by
        have h := hno i 0
        unfold Transcendental at h
        exact not_not.1 h
      obtain ⟨a, ha⟩ := hField.1.2 _ haLe4
      exact ⟨a, by rw [ha, div_mul_cancel₀ _ (hNonzero 0)]⟩
    choose a ha using ha
    obtain ⟨q, hq⟩ := zero_sum_surjection_coeff_constraint c hP.jet_block_map_eq_top x y _ (hNonzero 0) a ha
    exact hField.2.1 (hq ▸ isAlgebraic_algebraMap q)

theorem valuation_subring_contains_aeval {L : Type} [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) (q : Polynomial ℂ) {x : L} (hx : x ∈ O) :
    Polynomial.aeval x q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hO c) (pow_mem hx n)

theorem mem_valuation_subring_of_sq_mem {L : Type} [Field L] (O : ValuationSubring L) {x : L}
    (hx : x ^ 2 ∈ O) : x ∈ O := by
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0 : x = 0
    · rw [h0]; exact zero_mem O
    · have : x = x ^ 2 * x⁻¹ := by field_simp
      rw [this]; exact mul_mem hx h

theorem valuation_lt_one_of_inv_not_mem3 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ∈ O)
    (hx' : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  rw [map_inv₀] at hx'
  refine lt_of_le_of_ne hx fun h => hx' ?_
  rw [h, inv_one]

theorem valuation_inv_gt_one_of_not_mem {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx0 : x ≠ 0)
    (hx : x ∈ O) (hx' : x⁻¹ ∈ O) : O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  have h1 : (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := by
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  refine le_antisymm hx ?_
  calc (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := h1
    _ ≤ 1 * O.valuation x := mul_le_mul_left hx' _
    _ = O.valuation x := one_mul _

theorem cubic_polynomial_eval_bound {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ)
    (hdeg : p.natDegree = 3) (x : L) :
    Polynomial.aeval x p = algebraMap ℂ L (p.coeff 0) + algebraMap ℂ L (p.coeff 1) * x +
      algebraMap ℂ L (p.coeff 2) * x ^ 2 + algebraMap ℂ L (p.coeff 3) * x ^ 3 ∧
    Polynomial.aeval x (Polynomial.derivative p) = algebraMap ℂ L (p.coeff 1) +
      2 * algebraMap ℂ L (p.coeff 2) * x + 3 * algebraMap ℂ L (p.coeff 3) * x ^ 2 := by
  have hp : p = ∑ i ∈ Finset.range 4, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hdeg]
  constructor
  · conv_lhs => rw [hp]
    simp [Finset.sum_range_succ]
  · conv_lhs => rw [hp]
    have h2 : (algebraMap ℂ L) 2 = 2 := map_ofNat _ 2
    simp [Finset.sum_range_succ]
    linear_combination (x ^ 2 * algebraMap ℂ L (p.coeff 3)) * h2

theorem squarefree_cubic_relation {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (hdeg : p.natDegree = 3) (hz : z ≠ 0)
    (hFAux6 : z ^ 2 = Polynomial.aeval t p)
    (hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t)
    (O : ValuationSubring L) (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) :
    ∃ c ∈ O, ∃ u ∈ O, z⁻¹ • KaehlerDifferential.D ℂ L t = c • KaehlerDifferential.D ℂ L u := by
  have hmem : ∀ x, x ∈ O ↔ O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff x).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h2 : (2 : L) ∈ O := by have h := hO 2; rwa [map_ofNat] at h
  have hPow20 : (2 : L) ≠ 0 := two_ne_zero
  set P' := Polynomial.aeval t (Polynomial.derivative p) with hP'
  by_cases ht : t ∈ O
  · have hEvalMem3 : z ∈ O := mem_valuation_subring_of_sq_mem O (hFAux6 ▸ valuation_subring_contains_aeval O hO p ht)
    by_cases hzi : z⁻¹ ∈ O
    · exact ⟨z⁻¹, hzi, t, ht, rfl⟩
    have hzAux2 := valuation_lt_one_of_inv_not_mem3 O hEvalMem3 hzi
    obtain ⟨a, b, hab⟩ : IsCoprime p (Polynomial.derivative p) :=
      PerfectField.separable_iff_squarefree.mpr hp
    have hRealization := congrArg (Polynomial.aeval t) hab
    simp only [map_add, map_mul, map_one] at hRealization
    rw [← hFAux6, ← hP'] at hRealization
    have ha := (hmem _).1 (valuation_subring_contains_aeval O hO a ht)
    have hb := (hmem _).1 (valuation_subring_contains_aeval O hO b ht)
    have hDerivMem10 := (hmem _).1 (valuation_subring_contains_aeval O hO (Polynomial.derivative p) ht)
    have hv1 : O.valuation P' = 1 := by
      by_contra hNonzero
      have hlt : O.valuation P' < 1 := lt_of_le_of_ne hDerivMem10 hNonzero
      have h1 : O.valuation (Polynomial.aeval t a * z ^ 2) < 1 := by
        rw [map_mul, map_pow]
        calc _ ≤ 1 * O.valuation z ^ 2 := mul_le_mul_left ha _
          _ < 1 := by rw [one_mul]; exact pow_lt_one' hzAux2 two_ne_zero
      have h2 : O.valuation (Polynomial.aeval t b * P') < 1 := by
        rw [map_mul]
        calc _ ≤ 1 * O.valuation P' := mul_le_mul_left hb _
          _ < 1 := by rw [one_mul]; exact hlt
      have := O.valuation.map_add_lt h1 h2
      rw [hRealization, map_one] at this
      exact lt_irrefl _ this
    have hPolyNeZero : P' ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
    refine ⟨2 * P'⁻¹, mul_mem h2 ?_, z, hEvalMem3, ?_⟩
    · rw [hmem, map_inv₀, hv1, inv_one]
    · have e : (2 * P'⁻¹) • KaehlerDifferential.D ℂ L z =
          (z⁻¹ * P'⁻¹) • ((2 * z) • KaehlerDifferential.D ℂ L z) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e, hK, smul_smul]; congr 1; field_simp
  ·
    have hti : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
    have hPos12 : t ≠ 0 := by rintro rfl; exact ht (zero_mem O)
    have hvs : O.valuation t⁻¹ < 1 := valuation_lt_one_of_inv_not_mem3 O hti (by rwa [inv_inv])
    have hp0 : p ≠ 0 := by rintro rfl; simp at hdeg
    have hc3 : p.coeff 3 ≠ 0 := by
      rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    obtain ⟨hExp, hNotDvd3⟩ := cubic_polynomial_eval_bound (L := L) p hdeg t
    set a0 := algebraMap ℂ L (p.coeff 0)
    set a1 := algebraMap ℂ L (p.coeff 1)
    set a2 := algebraMap ℂ L (p.coeff 2)
    set a3 := algebraMap ℂ L (p.coeff 3) with haLower2
    set s := t⁻¹ with hs
    have hVal : O.valuation a3 = 1 := by
      refine valuation_inv_gt_one_of_not_mem O ?_ (hO _) ?_
      · rw [haLower2]; exact (map_ne_zero _).mpr hc3
      · rw [haLower2, ← map_inv₀]; exact hO _
    have hUpper : ∀ w ∈ O, O.valuation (s * w) < 1 := by
      intro w hw
      rw [map_mul, mul_comm]
      calc _ ≤ 1 * O.valuation s := mul_le_mul_left ((hmem _).1 hw) _
        _ < 1 := by rw [one_mul]; exact hvs
    have hi : ∀ i, algebraMap ℂ L (p.coeff i) ∈ O := fun i => hO _
    set A := a3 + s * (a2 + s * (a1 + s * a0)) with hA
    set B := -a3 + s * (s * (a1 + s * (2 * a0))) with hB
    have hvAux7 : O.valuation A = 1 := by
      rw [hA, O.valuation.map_add_eq_of_lt_left, hVal]
      rw [hVal]; refine hUpper _ (add_mem (hi 2) (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (hi 0)))))
    have hBMem : O.valuation B = 1 := by
      rw [hB, O.valuation.map_add_eq_of_lt_left, O.valuation.map_neg, hVal]
      rw [O.valuation.map_neg, hVal]; refine hUpper _ (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (mul_mem h2 (hi 0)))))
    have hNonneg : A ≠ 0 := by intro h; rw [h, map_zero] at hvAux7; exact zero_ne_one hvAux7
    have hB0 : B ≠ 0 := by intro h; rw [h, map_zero] at hBMem; exact zero_ne_one hBMem
    have hCoeffAux4 : A⁻¹ ∈ O := by rw [hmem, map_inv₀, hvAux7, inv_one]
    have hBi : B⁻¹ ∈ O := by rw [hmem, map_inv₀, hBMem, inv_one]
    have hAnalyticAux : z ^ 2 = t ^ 3 * A := by
      rw [hFAux6, hExp, hA, hs]; field_simp; ring
    have hQ : 2 * z ^ 2 - t * P' = t ^ 3 * B := by
      rw [hFAux6, hExp, hP', hNotDvd3, hB, hs]; field_simp; ring
    have hu : t * z⁻¹ ∈ O := by
      apply mem_valuation_subring_of_sq_mem
      have : (t * z⁻¹) ^ 2 = s * A⁻¹ := by
        rw [hs, mul_pow, inv_pow, hAnalyticAux]; field_simp
      rw [this]; exact mul_mem hti hCoeffAux4
    refine ⟨2 * A * B⁻¹, mul_mem (mul_mem h2 (add_mem (hi 3) (mul_mem hti
      (add_mem (hi 2) (mul_mem hti (add_mem (hi 1) (mul_mem hti (hi 0)))))))) hBi,
      t * z⁻¹, hu, ?_⟩
    have hDz : KaehlerDifferential.D ℂ L z = ((2 * z)⁻¹ * P') • KaehlerDifferential.D ℂ L t := by
      rw [← smul_smul, ← hK, smul_smul, inv_mul_cancel₀ (mul_ne_zero hPow20 hz), one_smul]
    rw [Derivation.leibniz, Derivation.leibniz_inv, hDz, smul_smul, smul_smul, ← add_smul,
      smul_smul]
    congr 1
    have htP : t * P' = 2 * (t ^ 3 * A) - t ^ 3 * B := by rw [← hQ, hAnalyticAux]; ring
    have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have hBLe2 : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have key : 2 * A * B⁻¹ * (z⁻¹ - t * P' * z⁻¹ ^ 3 / 2) = z⁻¹ := by
      linear_combination (-A * B⁻¹ * z⁻¹ ^ 3) * htP + (2 * A * B⁻¹ * z⁻¹ ^ 3 - z⁻¹ ^ 3) * hAnalyticAux +
        (t ^ 3 * A * z⁻¹ ^ 3) * hBLe2 + (1 - 2 * A * B⁻¹) * z⁻¹ * (z * z⁻¹ + 1) * hw
    linear_combination -key

theorem curve_function_field_of_cubic_data {L : Type} [Field L] [Algebra ℂ L] {p : Polynomial ℂ} {t z : L}
    (hD : QuadraticPolynomialModel p t z) : IsCurveFunctionField ℂ L := by
  refine ⟨⟨t, hD.1, FiniteDimensional.of_finrank_pos (by rw [hD.2.2.2]; norm_num)⟩, fun x hx => ?_⟩
  have : FiniteDimensional ℂ ℂ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := ℂ⟮x⟯)).2
    (IntermediateField.AdjoinSimple.gen ℂ x)
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hc, IntermediateField.AdjoinSimple.algebraMap_gen]

theorem squarefree_cubic_place_bound {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (hdeg : p.natDegree = 3) (hD : QuadraticPolynomialModel p t z) :
    z⁻¹ • KaehlerDifferential.D ℂ L t ∈ regularDifferentials2 ℂ L ∧ z⁻¹ • KaehlerDifferential.D ℂ L t ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hdeg
  have hz : z ≠ 0 := by
    rintro rfl
    apply hD.1
    exact ⟨p, hp0, by rw [← hD.2.2.1]; ring⟩
  have hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t := by
    rw [← Derivation.map_aeval, ← hD.2.2.1, Derivation.leibniz_pow, mul_smul, two_smul,
      two_smul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [regularDifferentials2, Submodule.mem_iInf]
    intro O
    rw [Submodule.mem_iInf]
    intro hO
    apply Submodule.subset_span
    obtain ⟨c, hc, u, hu, h⟩ := squarefree_cubic_relation p t z hp hdeg hz hD.2.2.1 hK O hO
    exact ⟨c, hc, u, hu, h⟩
  · obtain ⟨E, hE⟩ := (exists_curve_parameter_derivation (curve_function_field_of_cubic_data hD) t hD.1).1
    intro h0
    have := congrArg E.liftKaehlerDifferential h0
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hE, map_zero, smul_eq_mul,
      mul_one] at this
    exact hz (inv_eq_zero.mp this)

def lexIntValue (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_lex_int_value_neg_order (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) :
    γ = lexIntValue (-secondaryOrder γ) := by
  unfold size2 at hl
  unfold secondaryOrder lexIntValue
  rw [dif_neg h0] at hl ⊢
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  rw [neg_neg, ← hl]
  simp

theorem lex_int_value_le_iff (k l : ℤ) : lexIntValue k ≤ lexIntValue l ↔ k ≤ l := by
  unfold lexIntValue
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem lex_int_value_mul (k l : ℤ) :
    lexIntValue k * lexIntValue l = lexIntValue (k + l) := by
  unfold lexIntValue
  rw [← WithZero.coe_mul, ← ofAdd_add]
  show ((Multiplicative.ofAdd (toLex ((0 : ℝ) + 0, k + l)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    _
  rw [zero_add]

theorem lex_int_value_zero : lexIntValue 0 = 1 := rfl

theorem lex_int_value_injective (k l : ℤ) (h : lexIntValue k = lexIntValue l) : k = l :=
  le_antisymm ((lex_int_value_le_iff k l).1 h.le) ((lex_int_value_le_iff l k).1 h.ge)

theorem solution_discrete_value_estimate (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : IsPlaneCurveModel n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsNormalizedPlace v ∧ v (Polynomial.aeval x f) < 1) (hg : 2 ≤ genus2 ℂ L) :
    2 * (Φ.totalDegree : ℤ) < ∑ v ∈ T, (secondaryOrder (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hx := hP.field.2.1
  have hD0 := exists_curve_parameter_derivation hL x hx
  obtain ⟨E, hE⟩ := hD0.1
  have hD := hD0.2 E hE
  have hg' : 2 ≤ finrank ℂ (regularDifferentials2 ℂ L) := hg
  obtain ⟨omega_inl, h1⟩ : ∃ omega_inl : regularDifferentials2 ℂ L, omega_inl ≠ 0 := by
    by_contra h
    push Not at h
    have := finrank_le_one (R := ℂ) (0 : regularDifferentials2 ℂ L) (fun w => ⟨0, by simp [h w]⟩)
    omega
  obtain ⟨omega_inr_inl, h2⟩ : ∃ omega_inr_inl : regularDifferentials2 ℂ L, ∀ c : ℂ, c • omega_inl ≠ omega_inr_inl := by
    by_contra h
    push Not at h
    have := finrank_le_one omega_inl h
    omega
  set phiPrime := E.liftKaehlerDifferential (omega_inl : Ω[L⁄ℂ]) with hφ1
  set hPeriodic := E.liftKaehlerDifferential (omega_inr_inl : Ω[L⁄ℂ]) with hφ2
  have e1 : (omega_inl : Ω[L⁄ℂ]) = phiPrime • KaehlerDifferential.D ℂ L x := hD.1 omega_inl
  have e2 : (omega_inr_inl : Ω[L⁄ℂ]) = hPeriodic • KaehlerDifferential.D ℂ L x := hD.1 omega_inr_inl
  have hPhiPrimeNe : phiPrime ≠ 0 := by
    intro h
    apply h1
    ext1
    rw [e1, h, zero_smul]
    simp
  have hPeriodicNe : hPeriodic ≠ 0 := by
    intro h
    apply h2 0
    ext1
    rw [e2, h, zero_smul]
    simp
  set ψ := hPeriodic / phiPrime with hψ
  have hPsiZeroAux : ψ ≠ 0 := div_ne_zero hPeriodicNe hPhiPrimeNe
  have hPsiProp : phiPrime * ψ = hPeriodic := by
    rw [hψ]
    field_simp
  have hPsiDiff : ∀ c : ℂ, algebraMap ℂ L c ≠ ψ := by
    intro c hc
    apply h2 c
    ext1
    rw [Submodule.coe_smul, e1, e2, ← hPsiProp, ← hc, mul_comm, mul_smul, algebraMap_smul]
  have ht : Transcendental ℂ ψ⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 ψ (by simpa using halg.inv)
    exact hPsiDiff c hc
  have hA := exists_place_over_parameter_value hL ψ⁻¹ ht 0
  have := hA.1
  obtain ⟨T', hT', hsum⟩ := hA.2
  have hpos : 0 < finrank ℂ⟮ψ⁻¹⟯ L := Module.finrank_pos
  have hNonzero : ∑ v ∈ T', (secondaryOrder (v (ψ⁻¹ - algebraMap ℂ L 0))).toNat ≠ 0 := by
    rw [hsum]
    omega
  obtain ⟨v0, hv0Mem, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonzero
  obtain ⟨hN, hlt⟩ := (hT' v0).1 hv0Mem
  rw [map_zero, sub_zero] at hlt
  have hG := solution_place_order_bound n c f Φ x y hP E hE T hT phiPrime hPhiPrimeNe {v0}
    (fun v => if v = v0 then 1 else 0) (by simpa using hN) (fun v hWitness => by simp at hWitness; simp [hWitness]) ?_
  · simp only [Finset.sum_singleton, ite_true] at hG
    omega
  intro v hWitness π hπ
  by_cases hVEq : v = v0
  · subst hVEq
    simp only [ite_true, zpow_one, map_mul]
    have hTwoLeE : v hPeriodic ≤ v (E π) := hD.2 _ omega_inr_inl.2 v hWitness π hπ
    have hEPiNe : E π ≠ 0 := by
      intro h
      rw [h, map_zero] at hTwoLeE
      exact hPeriodicNe ((Valuation.zero_iff v).1 (le_antisymm hTwoLeE zero_le))
    have hPiNe : π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      simp [secondaryOrder] at hπ
    have r : ∀ g : L, g ≠ 0 → v g = lexIntValue (-secondaryOrder (v g)) := fun g hg =>
      eq_lex_int_value_neg_order _ ((Valuation.ne_zero_iff v).2 hg) (hN.1.1 g)
    have m1 : v phiPrime * v ψ = v hPeriodic := by rw [← map_mul, hPsiProp]
    have hBound2_2 : v ψ⁻¹ * v ψ = 1 := by rw [← map_mul, inv_mul_cancel₀ hPsiZeroAux, map_one]
    rw [r phiPrime hPhiPrimeNe, r ψ hPsiZeroAux, r hPeriodic hPeriodicNe, lex_int_value_mul] at m1
    rw [r ψ⁻¹ (inv_ne_zero hPsiZeroAux), r ψ hPsiZeroAux, lex_int_value_mul, ← lex_int_value_zero] at hBound2_2
    rw [r ψ⁻¹ (inv_ne_zero hPsiZeroAux), ← lex_int_value_zero, lt_iff_not_ge, lex_int_value_le_iff] at hlt
    rw [r hPeriodic hPeriodicNe, r (E π) hEPiNe, lex_int_value_le_iff] at hTwoLeE
    rw [r phiPrime hPhiPrimeNe, r π hPiNe, r (E π) hEPiNe, hπ, lex_int_value_mul, lex_int_value_le_iff]
    have hFirstProduct := lex_int_value_injective _ _ m1
    have hDeltaLe4 := lex_int_value_injective _ _ hBound2_2
    omega
  · simp only [hVEq, ite_false, zpow_zero, one_mul]
    exact hD.2 _ omega_inl.2 v hWitness π hπ

theorem divisor_quotient_lt_eighty_four (a : Fin 7) (ha : a ≠ 0) : 84 / branchExponent a < 84 := by
  revert ha; revert a; decide

theorem solution_weighted_order_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : IsPlaneCurveModel n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsNormalizedPlace v ∧ v (Polynomial.aeval x f) < 1) (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (hdeg : p.natDegree = 3) (hD : QuadraticPolynomialModel p t z)
    (hW : ¬ AtNormalizedPlaces ℂ (ratio_scalar_descends c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e) :
    CurveSolutionData c f Φ x y T := by
  obtain ⟨hL, hx, -⟩ := hP.field
  obtain ⟨⟨E, hE⟩, hNonvanish7⟩ := exists_curve_parameter_derivation hL x hx
  obtain ⟨hCoeff2, hDAux5⟩ := hNonvanish7 E hE
  obtain ⟨hω, hOmega2⟩ := squarefree_cubic_place_bound p t z hp hdeg hD
  set ω := z⁻¹ • KaehlerDifferential.D ℂ L t with hExpDef
  have hφ : E.liftKaehlerDifferential ω ≠ 0 := by
    intro h0
    apply hOmega2
    rw [hCoeff2 ω, h0, zero_smul]
  have hG := solution_place_order_bound n c f Φ x y hP E hE T hT (E.liftKaehlerDifferential ω) hφ ∅
    (fun _ => 0) (fun v hWitness => by simp at hWitness) (fun _ _ => rfl)
    (fun v hWitness π hπ => by simpa using hDAux5 ω hω v hWitness π hπ)
  simp only [Finset.sum_empty, add_zero] at hG
  obtain ⟨T', hT', hStepAux3, -⟩ := solution_curve_field_data n c f Φ x y hP
  have hTLeSq : T' = T := by
    ext v; rw [hT', hT]
  subst hTLeSq
  obtain ⟨v0, hNz2, i, h1, h6⟩ := (solution_valuation_constraints n c f Φ x y hP T' hT).2.1 hW
  let a0 : Fin 7 := ⟨(secondaryOrder (v0 (ratio_scalar_descends c 1 x y i))).toNat, by omega⟩
  have ha0 : a0 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [a0] at this; omega
  refine ⟨fun v => if v = v0 then (i, a0) else (0, 0), ?_, ?_⟩
  · intro v _
    by_cases hWitness : v = v0
    · right; subst hWitness; simp [a0]; omega
    · left; simp [hWitness]
  · have hle : ∀ v ∈ T', 84 / branchExponent (if v = v0 then (i, a0) else (0, 0)).2 ≤ 84 :=
      fun v _ => Nat.div_le_self 84 _
    have hlt : ∃ v ∈ T', 84 / branchExponent (if v = v0 then (i, a0) else (0, 0)).2 < 84 := by
      refine ⟨v0, hNz2, ?_⟩
      have e : (if v0 = v0 then (i, a0) else ((0 : Fin 4), (0 : Fin 7))) = (i, a0) := by simp
      rw [e]
      exact divisor_quotient_lt_eighty_four a0 ha0
    have hs := Finset.sum_lt_sum hle hlt
    have key : ∀ v ∈ T', ((84 * (secondaryOrder (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (secondaryOrder (v (Polynomial.aeval x f)) - 1) := by
      intro v hWitness
      have h1 := hStepAux3 v hWitness
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T', 84 * (secondaryOrder (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        ((∑ v ∈ T', 84 : ℕ) : ℤ) + 84 * ∑ v ∈ T', (secondaryOrder (v (Polynomial.aeval x f)) - 1) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast; rfl
    have hs' : ((∑ v ∈ T', 84 / branchExponent (if v = v0 then (i, a0) else (0, 0)).2 : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 : ℕ) : ℤ) := by exact_mod_cast hs
    have goal : ((∑ v ∈ T', 84 / branchExponent (if v = v0 then (i, a0) else (0, 0)).2 +
        168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 * (secondaryOrder (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [hz]; push_cast at hs' ⊢; linarith
    exact_mod_cast goal

def orderEmbeddingValue (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem order_embedding_value_order (k : ℤ) : secondaryOrder (orderEmbeddingValue k) = k := by
  simp [orderEmbeddingValue, secondaryOrder]

theorem order_embedding_value_ne_zero (k : ℤ) : orderEmbeddingValue k ≠ 0 := by
  simp [orderEmbeddingValue]

theorem order_embedding_value_add (a b : ℤ) :
    orderEmbeddingValue (a + b) = orderEmbeddingValue a * orderEmbeddingValue b := by
  simp only [orderEmbeddingValue, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add]
  simp only [Prod.mk_add_mk, add_zero, neg_add_rev, add_comm]

theorem order_embedding_value_zero : orderEmbeddingValue 0 = 1 := by
  simp [orderEmbeddingValue]; rfl

theorem order_embedding_value_le_iff (a b : ℤ) : orderEmbeddingValue a ≤ orderEmbeddingValue b ↔ b ≤ a := by
  simp only [orderEmbeddingValue, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨by trivial, by omega⟩

theorem eq_order_embedding_value (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) : γ = orderEmbeddingValue (secondaryOrder γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl ⊢
  simp only [orderEmbeddingValue, neg_neg]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_ofAdd]
  apply ofLex.injective
  ext
  · simpa using hl
  · simp

theorem place_eq_order_embedding_value {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {g : L} (hg : g ≠ 0) : v g = orderEmbeddingValue (secondaryOrder (v g)) :=
  eq_order_embedding_value _ ((Valuation.ne_zero_iff v).mpr hg) (hWitness.1 g)

theorem function_order_mul {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    secondaryOrder (v (g * h)) = secondaryOrder (v g) + secondaryOrder (v h) := by
  have h1 := place_eq_order_embedding_value hWitness hg
  have h2 := place_eq_order_embedding_value hWitness hh
  rw [map_mul]
  generalize secondaryOrder (v g) = A at h1 ⊢
  generalize secondaryOrder (v h) = B at h2 ⊢
  rw [h1, h2, ← order_embedding_value_add, order_embedding_value_order]

theorem function_order_div {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ secondaryOrder (v h) ≤ secondaryOrder (v g) := by
  have h1 := place_eq_order_embedding_value hWitness hg
  have h2 := place_eq_order_embedding_value hWitness hh
  generalize secondaryOrder (v g) = A at h1 ⊢
  generalize secondaryOrder (v h) = B at h2 ⊢
  rw [h1, h2, order_embedding_value_le_iff]

theorem function_order_one : secondaryOrder (1 : Γ) = 0 := by
  rw [← order_embedding_value_zero, order_embedding_value_order]

theorem function_order_inv {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ secondaryOrder (v g) := by
  have := function_order_div hWitness hg one_ne_zero
  rwa [map_one, function_order_one] at this

theorem function_order_pow {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {g : L} (hg : g ≠ 0) : v g = 1 ↔ secondaryOrder (v g) = 0 := by
  constructor
  · intro h; rw [h, function_order_one]
  · intro h; rw [place_eq_order_embedding_value hWitness hg, h, order_embedding_value_zero]

theorem function_order_nonzero_const {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [function_order_pow hWitness (by
    intro h; apply hq; exact (algebraMap ℂ L).injective (by rw [h, map_zero]))]
  exact hWitness.2 q

theorem aeval_ne_zero_of_transcendental2 {L : Type} [Field L] [Algebra ℂ L] {t : L} (ht : Transcendental ℂ t)
    {g : Polynomial ℂ} (hg : g ≠ 0) : Polynomial.aeval t g ≠ 0 :=
  fun h => ht ⟨g, hg, h⟩

theorem place_const_mul_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) (q : ℂ) (u : L) : v (q • u) ≤ v u := by
  rw [Algebra.smul_def, map_mul]
  by_cases hq : q = 0
  · simp [hq]
  · rw [function_order_nonzero_const hWitness hq, one_mul]

theorem place_parameter_polynomial_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {t : L} (htLower : v t ≤ 1) (g : Polynomial ℂ) : v (Polynomial.aeval t g) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  refine (place_const_mul_bound hWitness _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' htLower i

theorem place_parameter_eval_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {t : L} (htLower : 1 ≤ v t) (g : Polynomial ℂ) :
    v (Polynomial.aeval t g) ≤ v t ^ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i hi
  refine (place_const_mul_bound hWitness _ _).trans ?_
  rw [map_pow]
  exact pow_le_pow_right₀ htLower (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem place_parameter_difference_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {t : L} (htLower : 1 < v t) {g : Polynomial ℂ} (hg : g ≠ 0) :
    v (Polynomial.aeval t g) = v t ^ g.natDegree := by
  have hlead : v (Polynomial.aeval t (Polynomial.C g.leadingCoeff * Polynomial.X ^ g.natDegree))
      = v t ^ g.natDegree := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, map_pow,
      function_order_nonzero_const hWitness (Polynomial.leadingCoeff_ne_zero.mpr hg), one_mul]
  have hlt : v (Polynomial.aeval t g.eraseLead) < v t ^ g.natDegree := by
    rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact (place_parameter_eval_order hWitness htLower.le _).trans_lt (pow_lt_pow_right₀ htLower h)
    · rw [h, map_zero, map_zero]
      exact pow_pos (zero_lt_one.trans htLower) _
  conv_lhs => rw [← g.eraseLead_add_C_mul_X_pow]
  rw [map_add, v.map_add_eq_of_lt_right (hlead ▸ hlt), hlead]

theorem place_parameter_factor_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {t : L} (htLower : v t ≤ 1) {π g : Polynomial ℂ} (hπ : Irreducible π)
    (hValPi : v (Polynomial.aeval t π) < 1) (hg : ¬ π ∣ g) : v (Polynomial.aeval t g) = 1 := by
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hπ).mpr hg
  have h1 := congrArg (Polynomial.aeval t) huw
  simp only [map_add, map_mul, map_one] at h1
  refine le_antisymm (place_parameter_polynomial_bound hWitness htLower g) (not_lt.mp fun hlt => ?_)
  have hA : v (Polynomial.aeval t u * Polynomial.aeval t π) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t u) * v (Polynomial.aeval t π)
        ≤ 1 * v (Polynomial.aeval t π) :=
          mul_le_mul_of_nonneg_right (place_parameter_polynomial_bound hWitness htLower u) zero_le'
      _ = v (Polynomial.aeval t π) := one_mul _
      _ < 1 := hValPi
  have hB : v (Polynomial.aeval t w * Polynomial.aeval t g) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t w) * v (Polynomial.aeval t g)
        ≤ 1 * v (Polynomial.aeval t g) :=
          mul_le_mul_of_nonneg_right (place_parameter_polynomial_bound hWitness htLower w) zero_le'
      _ = v (Polynomial.aeval t g) := one_mul _
      _ < 1 := hlt
  have := v.map_add (Polynomial.aeval t u * Polynomial.aeval t π)
    (Polynomial.aeval t w * Polynomial.aeval t g)
  rw [h1, map_one] at this
  exact absurd (this.trans_lt (max_lt hA hB)) (lt_irrefl 1)

theorem place_parameter_pole_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {t : L} (hStepError : Transcendental ℂ t) (htLower : v t ≤ 1) {π : Polynomial ℂ}
    (hπ : Irreducible π) (hPiValue : secondaryOrder (v (Polynomial.aeval t π)) = 1) {g : Polynomial ℂ}
    (hg : g ≠ 0) (k : ℕ) : π ^ k ∣ g ↔ (k : ℤ) ≤ secondaryOrder (v (Polynomial.aeval t g)) := by
  have hPiNeZero : Polynomial.aeval t π ≠ 0 := aeval_ne_zero_of_transcendental2 hStepError hπ.ne_zero
  have hValPi : v (Polynomial.aeval t π) < 1 := by
    refine lt_of_le_of_ne (place_parameter_polynomial_bound hWitness htLower π) fun h => ?_
    rw [function_order_pow hWitness hPiNeZero] at h
    omega
  induction k generalizing g with
  | zero =>
    simp only [pow_zero, one_dvd, Nat.cast_zero, true_iff]
    exact (function_order_inv hWitness (aeval_ne_zero_of_transcendental2 hStepError hg)).mp (place_parameter_polynomial_bound hWitness htLower g)
  | succ k ih =>
    constructor
    · rintro ⟨q, rfl⟩
      have hq : π ^ k * q ≠ 0 := by
        intro h0; apply hg; rw [pow_succ, mul_assoc, mul_comm π, ← mul_assoc, h0, zero_mul]
      have e1 : π ^ (k + 1) * q = π * (π ^ k * q) := by ring
      rw [e1, map_mul, function_order_mul hWitness hPiNeZero (aeval_ne_zero_of_transcendental2 hStepError hq), hPiValue]
      have := (ih hq).mp (dvd_mul_right _ _)
      push_cast; omega
    · intro hk
      have hWeightEq : π ∣ g := by
        by_contra hn
        have := (function_order_pow hWitness (aeval_ne_zero_of_transcendental2 hStepError hg)).mp (place_parameter_factor_order hWitness htLower hπ hValPi hn)
        omega
      obtain ⟨g1, rfl⟩ := hWeightEq
      have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      rw [map_mul, function_order_mul hWitness hPiNeZero (aeval_ne_zero_of_transcendental2 hStepError hg1), hPiValue] at hk
      have := (ih hg1).mpr (by push_cast at hk ⊢; omega)
      rw [pow_succ, mul_comm (π ^ k) π]
      exact mul_dvd_mul_left π this


theorem order_embedding_value_pow (k : ℤ) (n : ℕ) : orderEmbeddingValue k ^ n = orderEmbeddingValue (n * k) := by
  induction n with
  | zero => simp [order_embedding_value_zero]
  | succ n ih => rw [pow_succ, ih, ← order_embedding_value_add]; push_cast; ring_nf

theorem place_polynomial_order_at_pole {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hWitness : IsGeometricValuation ℂ v) {t : L} (htLower : 1 < v t) (reduction_main2 : secondaryOrder (v t) = -1) {g : Polynomial ℂ}
    (hg : g ≠ 0) : secondaryOrder (v (Polynomial.aeval t g)) = -(g.natDegree : ℤ) := by
  have hPos12 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at htLower
    exact not_lt.mpr zero_le' htLower
  rw [place_parameter_difference_order hWitness htLower hg, place_eq_order_embedding_value hWitness hPos12, reduction_main2, order_embedding_value_pow, order_embedding_value_order]
  ring

theorem generator_transcendental {L : Type} [Field L] [Algebra ℂ L] {t x : L} (hx : Transcendental ℂ x)
    (ht : ℂ⟮t⟯ = ⊤) : Transcendental ℂ t := by
  intro halg
  have h1 := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  exact hx (IntermediateField.isAlgebraic_iff.mp (h1.isAlgebraic ⟨x, hxm⟩))

theorem function_order_comparison {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    {g : L} (hg : g ≠ 0) : v g < 1 ↔ 1 ≤ secondaryOrder (v g) := by
  have h := function_order_div hWitness one_ne_zero hg
  rw [map_one, function_order_one] at h
  constructor
  · intro hlt
    have := mt h.mpr (not_le.mpr hlt)
    omega
  · intro h1
    exact not_le.mp fun hle => by have := h.mp hle; omega


theorem derivation_determined_by_generator {L : Type} [Field L] [Algebra ℂ L] {t x : L} (ht : ℂ⟮t⟯ = ⊤)
    (E : Derivation ℂ L L) (hE : E x = 1) : E t ≠ 0 := by
  intro h0
  have hx : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ x).mp hx
  have hz : ∀ p : Polynomial ℂ, E (Polynomial.aeval t p) = 0 := by
    intro p; rw [Derivation.map_aeval, h0, smul_zero]
  have h1 : E x = 0 := by rw [hrs, Derivation.leibniz_div, hz, hz]; simp
  rw [hE] at h1
  exact one_ne_zero h1


theorem rational_generator_derivation {L : Type} [Field L] [Algebra ℂ L] {t : L} (hStepError : Transcendental ℂ t)
    (ht : ℂ⟮t⟯ = ⊤) (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ (U : Fin 4 → Polynomial ℂ) (h : L), h ≠ 0 ∧ (∀ i, ℓ i = h * Polynomial.aeval t (U i)) ∧
      ∀ π : Polynomial ℂ, Irreducible π → ∃ i, ¬ π ∣ U i := by
  classical
  have hmem : ∀ i, ∃ r s : Polynomial ℂ,
      ℓ i = Polynomial.aeval t r / Polynomial.aeval t s := by
    intro i
    have : ℓ i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff ℂ (ℓ i)).mp this
  choose P Q hPQ using hmem
  have hQ : ∀ i, Polynomial.aeval t (Q i) ≠ 0 := by
    intro i h0
    apply hℓ i
    rw [hPQ i, h0, div_zero]
  set D : Polynomial ℂ := ∏ j, Q j with hD
  have hDNe : Polynomial.aeval t D ≠ 0 := by
    rw [hD, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
  set U' : Fin 4 → Polynomial ℂ := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j with hU'
  have hEllMul : ∀ i, ℓ i * Polynomial.aeval t D = Polynomial.aeval t (U' i) := by
    intro i
    rw [hD, hU', map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun j => Polynomial.aeval t (Q j)) (Finset.mem_univ i), hPQ i]
    field_simp [hQ i]
  obtain ⟨U, hUg, hStepLe2⟩ := Finset.extract_gcd U' Finset.univ_nonempty
  set g := Finset.univ.gcd U' with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have := (Finset.gcd_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    have h2 := hEllMul 0
    rw [this, map_zero] at h2
    exact mul_ne_zero (hℓ 0) hDNe h2
  have hgt : Polynomial.aeval t g ≠ 0 := aeval_ne_zero_of_transcendental2 hStepError hg0
  refine ⟨U, Polynomial.aeval t g / Polynomial.aeval t D, div_ne_zero hgt hDNe, ?_, ?_⟩
  · intro i
    have h2 := hEllMul i
    rw [hUg i (Finset.mem_univ i), map_mul] at h2
    field_simp
    rw [h2]
  · intro π hπ
    by_contra imported_bound_spec
    push_neg at imported_bound_spec
    have : π ∣ Finset.univ.gcd U := Finset.dvd_gcd fun i _ => imported_bound_spec i
    rw [hStepLe2] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one this)


theorem four_function_order_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hWitness : IsGeometricValuation ℂ v)
    (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) (μ : ℤ) (hμ : ∃ j, secondaryOrder (v (ℓ j)) = μ)
    (hle : ∀ j, μ ≤ secondaryOrder (v (ℓ j))) (i : Fin 4) : normalizedCoordOrder v ℓ i = secondaryOrder (v (ℓ i)) - μ := by
  obtain ⟨j, hj⟩ := hμ
  have hsup : n746359 v ℓ = v (ℓ j) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      rw [function_order_div hWitness (hℓ k) (hℓ j), hj]
      exact hle k
    · exact Finset.le_sup (f := fun k => v (ℓ k)) (Finset.mem_univ j)
  show secondaryOrder (v (ℓ i)) - secondaryOrder (n746359 v ℓ) = secondaryOrder (v (ℓ i)) - μ
  rw [hsup, hj]

theorem exists_least_small_positive_order (o : Fin 4 → ℤ) : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 7 ∧ (a ≤ 6 → ∃ i, o i = a) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → (a : ℤ) ≤ o i := by
  by_cases h : ∃ i, 1 ≤ o i ∧ o i ≤ 6
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj, hMin2⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => 1 ≤ o i ∧ o i ≤ 6) o ⟨i, by simp [hi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hMin2
    refine ⟨(o j).toNat, by omega, by omega, fun _ => ⟨j, by omega⟩, fun k hkBound5 hMulBound24 => ?_⟩
    have := hMin2 k ⟨hkBound5, hMulBound24⟩
    omega
  · push_neg at h
    refine ⟨7, by omega, le_refl _, fun h7 => by omega, fun i hi1 hSixBound2 => ?_⟩
    have := h i hi1
    omega

theorem exists_minimal_order_index (o : Fin 4 → ℤ) : ∃ p : Fin 4 × Fin 7, (p.2 = 0 ∨ o p.1 = p.2) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → p.2 ≠ 0 ∧ (p.2 : ℤ) ≤ o i := by
  obtain ⟨a, hA7, hPowSeven2, hex, hle⟩ := exists_least_small_positive_order o
  by_cases h6 : a ≤ 6
  · obtain ⟨i, hi⟩ := hex h6
    refine ⟨(i, ⟨a, by omega⟩), Or.inr (by simpa using hi), fun k hkBound5 hMulBound24 => ⟨?_, ?_⟩⟩
    · intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    · simpa using hle k hkBound5 hMulBound24
  · refine ⟨(0, 0), Or.inl rfl, fun k hkBound5 hMulBound24 => ?_⟩
    have := hle k hkBound5 hMulBound24
    omega

theorem weighted_order_gap_bound (a b : Fin 7) (ha : a ≠ 0) (hab : a ≤ b) :
    10 * (7 - ((b : ℕ) : ℤ)) + 12 ≤ 84 - ((84 / branchExponent a : ℕ) : ℤ) := by
  revert a b; decide


theorem irreducible_complex_nat_degree {π : Polynomial ℂ} (hπ : Irreducible π) : π.natDegree = 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible ℂ hπ)

theorem curve_parameter_finite_extension {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) {t : L}
    (hStepError : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) (a : ℂ) :
    ∃ v : Valuation L Γ, IsNormalizedPlace v ∧ v t ≤ 1 ∧ v (t - algebraMap ℂ L a) < 1 ∧
      secondaryOrder (v (t - algebraMap ℂ L a)) = 1 := by
  obtain ⟨-, T, hT, hsum⟩ := exists_place_over_parameter_value hL t hStepError a
  have hfr : Module.finrank ℂ⟮t⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht
  rw [hfr] at hsum
  have ha0 : t - algebraMap ℂ L a ≠ 0 := fun h0 =>
    hStepError ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [h0]⟩
  obtain ⟨v, hWitness⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨hV5, hValLtOne10⟩ := (hT v).mp hWitness
  have hOrderOne2 : 1 ≤ secondaryOrder (v (t - algebraMap ℂ L a)) := (function_order_comparison hV5.1 ha0).mp hValLtOne10
  have hle : (secondaryOrder (v (t - algebraMap ℂ L a))).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (secondaryOrder (v (t - algebraMap ℂ L a))).toNat)
      (fun _ _ => Nat.zero_le _) hWitness
  have htLower : v t ≤ 1 := by
    have e : t = (t - algebraMap ℂ L a) + algebraMap ℂ L a := by ring
    rw [e]
    refine v.map_add_le hValLtOne10.le ?_
    by_cases ha : a = 0
    · simp [ha]
    · rw [function_order_nonzero_const hV5.1 ha]
  exact ⟨v, hV5, htLower, hValLtOne10, by omega⟩

theorem curve_parameter_place_estimate {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) {t : L}
    (hStepError : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) {π : Polynomial ℂ} (hπ : Irreducible π) :
    ∃ v : Valuation L Γ, IsNormalizedPlace v ∧ v t ≤ 1 ∧ v (Polynomial.aeval t π) < 1 ∧
      secondaryOrder (v (Polynomial.aeval t π)) = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root π (Polynomial.degree_pos_of_irreducible hπ).ne'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hQLower2 : IsUnit q := (hπ.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C a)
  obtain ⟨u, hu, hUQBound⟩ := Polynomial.isUnit_iff.mp hQLower2
  obtain ⟨v, hV5, htLower, hlt, reduction_main2⟩ := curve_parameter_finite_extension hL hStepError ht a
  have hu0 : u ≠ 0 := hu.ne_zero
  have hVal2 : v (Polynomial.aeval t π) = v (t - algebraMap ℂ L a) := by
    rw [hq, ← hUQBound, map_mul, Polynomial.aeval_C, map_mul, function_order_nonzero_const hV5.1 hu0, mul_one]
    simp
  exact ⟨v, hV5, htLower, hVal2 ▸ hlt, hVal2 ▸ reduction_main2⟩

theorem curve_parameter_global_order_bound {L : Type} [Field L] [Algebra ℂ L] (hL : IsCurveFunctionField ℂ L) {t : L}
    (hStepError : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) :
    ∃ w : Valuation L Γ, IsNormalizedPlace w ∧ 1 < w t ∧ secondaryOrder (w t) = -1 ∧
      ∀ v : Valuation L Γ, IsNormalizedPlace v → 1 < v t → v = w := by
  have hGeneric : Transcendental ℂ t⁻¹ := fun h => hStepError (IsAlgebraic.inv_iff.mp h)
  obtain ⟨-, T, hT, hsum⟩ := exists_place_over_parameter_value hL t⁻¹ hGeneric 0
  have ht' : ℂ⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have hfr : Module.finrank ℂ⟮t⁻¹⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht'
  rw [hfr] at hsum
  simp only [map_zero, sub_zero] at hT hsum
  have hPos12 : t ≠ 0 := by
    rintro rfl
    exact hStepError (isAlgebraic_zero)
  have hti : t⁻¹ ≠ 0 := inv_ne_zero hPos12
  have hPointwise : ∀ v ∈ T, 1 ≤ (secondaryOrder (v t⁻¹)).toNat := by
    intro v hWitness
    obtain ⟨hV5, hValLtOne10⟩ := (hT v).mp hWitness
    have h1 := (function_order_comparison hV5.1 hti).mp hValLtOne10
    omega
  obtain ⟨w, hw⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have huniq : ∀ v ∈ T, v = w := by
    intro v hWitness
    by_contra hNonzero
    have hsub : ({v, w} : Finset (Valuation L Γ)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hWitness
      · exact hw
    have := Finset.sum_le_sum_of_subset (f := fun v => (secondaryOrder (v t⁻¹)).toNat) hsub
    rw [Finset.sum_pair hNonzero, hsum] at this
    have := hPointwise v hWitness
    have := hPointwise w hw
    omega
  have hWlEq : (secondaryOrder (w t⁻¹)).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (secondaryOrder (v t⁻¹)).toNat) (fun _ _ => Nat.zero_le _) hw
  obtain ⟨hNSetAux, hSmallDiff⟩ := (hT w).mp hw
  have hOrdInvT : secondaryOrder (w t⁻¹) = 1 := by
    have := (function_order_comparison hNSetAux.1 hti).mp hSmallDiff
    omega
  have hOrderNonpos2 : ∀ v : Valuation L Γ, IsGeometricValuation ℂ v → secondaryOrder (v t) = -secondaryOrder (v t⁻¹) := by
    intro v hWitness
    have := function_order_mul hWitness hPos12 hti
    rw [mul_inv_cancel₀ hPos12, map_one, function_order_one] at this
    omega
  have hwt : secondaryOrder (w t) = -1 := by rw [hOrderNonpos2 w hNSetAux.1, hOrdInvT]
  refine ⟨w, hNSetAux, ?_, hwt, ?_⟩
  · have := (function_order_inv hNSetAux.1 hPos12).not.mpr (by omega)
    exact not_le.mp this
  · intro v hV5 hvt
    apply huniq v
    rw [hT v]
    refine ⟨hV5, ?_⟩
    rw [function_order_comparison hV5.1 hti]
    have : ¬ 0 ≤ secondaryOrder (v t) := fun h => absurd ((function_order_inv hV5.1 hPos12).mpr h) (not_le.mpr hvt)
    have := hOrderNonpos2 v hV5.1
    omega

theorem solution_global_gap_estimate (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : IsPlaneCurveModel n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ IsNormalizedPlace v ∧ v (Polynomial.aeval x f) < 1) (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (hG6 : FourPolynomialDegreeBound ℂ) :
    CurveSolutionData c f Φ x y T := by
  classical
  have hL : IsCurveFunctionField ℂ L := hP.field.1
  have hStepError : Transcendental ℂ t := generator_transcendental hP.field.2.1 ht
  obtain ⟨w, hNSetAux, hw1, hwSpec8, hwu⟩ := curve_parameter_global_order_bound hL hStepError ht
  obtain ⟨E, hExistsE⟩ := (exists_curve_parameter_derivation hL x hP.field.2.1).1
  obtain ⟨ell3, hEllNonneg, hEllLower3⟩ := hP.field.2.2.2.2
  obtain ⟨U, h, hhNonneg2, hU, hcop⟩ := rational_generator_derivation hStepError ht (ratio_scalar_descends c 1 x y) hEllNonneg
  have hU3 : ∀ i, U i ≠ 0 := fun i h0 => hEllNonneg i (by rw [hU i, h0, map_zero, mul_zero])
  have hUSum : ∑ i, U i = 0 := by
    by_contra hNonzero
    apply aeval_ne_zero_of_transcendental2 hStepError hNonzero
    have h2 : h * Polynomial.aeval t (∑ i, U i) = 0 := by
      rw [map_sum, Finset.mul_sum, ← ell3]
      exact Finset.sum_congr rfl fun i _ => (hU i).symm
    exact (mul_eq_zero.mp h2).resolve_left hhNonneg2
  have hUNondegenerate : ∀ i j, i ≠ j → U i + U j ≠ 0 := by
    intro i j hij h0
    apply hEllLower3 i j hij
    rw [hU i, hU j, ← mul_add, ← map_add, h0, map_zero, mul_zero]
  obtain ⟨i0, -, hiBound3⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (U i).natDegree)
  set hInvol := Finset.univ.sup (fun i => (U i).natDegree) with hDegreeLe
  have hdBound2 : ∀ i, (U i).natDegree ≤ hInvol := fun i =>
    Finset.le_sup (f := fun i => (U i).natDegree) (Finset.mem_univ i)
  have hdPos : 0 < hInvol := by
    rcases Nat.eq_zero_or_pos hInvol with h0 | h0
    · exfalso
      obtain ⟨-, -, i, j, hij⟩ := solution_valuation_constraints n c f Φ x y hP T hT
      have hc : ∀ k, ratio_scalar_descends c 1 x y k = h * algebraMap ℂ L ((U k).coeff 0) := by
        intro k
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (show (U k).natDegree = 0 by have := hdBound2 k; omega)
        rw [hU k, hc, Polynomial.aeval_C, Polynomial.coeff_C_zero]
      apply hij
      rw [hc i, hc j, mul_div_mul_left _ _ hhNonneg2, ← map_div₀]
      exact isAlgebraic_algebraMap _
    · exact h0
  have hfin := fun (π : Polynomial ℂ) (hπ : Irreducible π) => curve_parameter_place_estimate hL hStepError ht hπ
  choose! vp hIrrMem hValPLt hPiEq5 hPiCoprime using hfin
  have hA := fun π : Polynomial ℂ =>
    exists_least_small_positive_order (fun i => secondaryOrder (vp π (Polynomial.aeval t (U i))))
  choose action2 hTermEq5 hActionLe hExistsIndex2 hValLower using hA
  obtain ⟨aI, haIPos, haILe, haIMem, haISpec⟩ :=
    exists_least_small_positive_order (fun i => (hInvol : ℤ) - (U i).natDegree)
  set Fs := (UniqueFactorizationMonoid.normalizedFactors (∏ i, U i)).toFinset with hFs
  have hProd3 : ∏ i, U i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hU3 i
  have hIrred : ∀ π ∈ Fs, Irreducible π := fun π hπ =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have hFsMonic : ∀ π ∈ Fs, π.Monic := by
    intro π hπ
    have := UniqueFactorizationMonoid.normalize_normalized_factor π (Multiset.mem_toFinset.mp hπ)
    rw [← this]; exact Polynomial.monic_normalize (hIrred π hπ).ne_zero
  set m := ∏ π ∈ Fs, π ^ (7 - action2 π) with hm
  set r := 7 - aI with hr
  have hdeg : ∀ i, (U i).natDegree = hInvol ∨
      ((U i).natDegree < hInvol ∧ (U i).natDegree + 7 ≤ hInvol + r) := by
    intro i
    rcases (hdBound2 i).eq_or_lt with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_cases h6 : hInvol - (U i).natDegree ≤ 6
      · have := haISpec i (by omega) (by omega)
        omega
      · omega
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (hIrred π hπ).ne_zero
  have hDivEq2 : ∀ i π', Irreducible π' → π' ∣ U i → π' ^ 7 ∣ U i * m := by
    intro i π' hπ' hWeightEq
    obtain ⟨π, hPiMem2, hAssociated⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hProd3 hπ' (hWeightEq.trans (Finset.dvd_prod_of_mem U (Finset.mem_univ i)))
    have hPiF : π ∈ Fs := Multiset.mem_toFinset.mpr hPiMem2
    have hirr := hIrred π hPiF
    refine (pow_dvd_pow_of_dvd hAssociated.dvd 7).trans ?_
    have hmul := place_parameter_pole_bound (hIrrMem π hirr).1 hStepError (hValPLt π hirr) hirr (hPiCoprime π hirr) (hU3 i)
    have hkBound5 : (1 : ℤ) ≤ secondaryOrder (vp π (Polynomial.aeval t (U i))) := by
      have := (hmul 1).mp (by rw [pow_one]; exact hAssociated.symm.dvd.trans hWeightEq)
      exact_mod_cast this
    by_cases h7 : (7 : ℤ) ≤ secondaryOrder (vp π (Polynomial.aeval t (U i)))
    · exact Dvd.dvd.mul_right ((hmul 7).mpr (by exact_mod_cast h7)) _
    · have hale := hValLower π i hkBound5 (by omega)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, secondaryOrder (vp π (Polynomial.aeval t (U i))) = k :=
        ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      have h1 : π ^ k ∣ U i := (hmul k).mpr (by omega)
      have h2 : π ^ (7 - action2 π) ∣ m := Finset.dvd_prod_of_mem (fun π => π ^ (7 - action2 π)) hPiF
      calc π ^ 7 ∣ π ^ (k + (7 - action2 π)) := pow_dvd_pow _ (by omega)
        _ = π ^ k * π ^ (7 - action2 π) := pow_add _ _ _
        _ ∣ U i * m := mul_dvd_mul h1 h2
  have hFour := hG6 U m hInvol r hUSum hU3 hUNondegenerate hcop hdPos ⟨i0, hiBound3.symm⟩ hdeg hm0 hDivEq2
  have hdm : m.natDegree = ∑ π ∈ Fs, (7 - action2 π) * π.natDegree := by
    rw [hm, Polynomial.natDegree_prod_of_monic _ _ (fun π hπ => (hFsMonic π hπ).pow _)]
    exact Finset.sum_congr rfl fun π _ => Polynomial.natDegree_pow _ _
  have hLimit := derivation_determined_by_generator ht E hExistsE
  have hPos12 : t ≠ 0 := fun h0 => hStepError (h0 ▸ isAlgebraic_zero)
  have hG := solution_place_order_bound n c f Φ x y hP E hExistsE T hT (E t) hLimit {w}
    (fun v => if v = w then -2 else 0)
    (by intro v hWitness; rw [Finset.mem_singleton] at hWitness; rw [hWitness]; exact hNSetAux)
    (by intro v hWitness; rw [Finset.mem_singleton] at hWitness; simp [hWitness]) (by
      intro v hWitness π hπ
      by_cases hvw : v = w
      · rw [if_pos hvw]
        subst hvw
        have hinv : v t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1
        have hC' := normalized_place_residue_constant hL v hWitness π hπ E t⁻¹ hinv.le
        have hOrdInvTv : secondaryOrder (v t⁻¹) = 1 := by
          have := function_order_mul hWitness.1 hPos12 (inv_ne_zero hPos12)
          rw [mul_inv_cancel₀ hPos12, map_one, function_order_one] at this
          omega
        have hPiNeZero : π ≠ 0 := by
          rintro rfl
          rw [map_zero] at hπ
          simp [secondaryOrder] at hπ
        have hPiTrans : v π = v t⁻¹ := by
          rw [place_eq_order_embedding_value hWitness.1 hPiNeZero, place_eq_order_embedding_value hWitness.1 (inv_ne_zero hPos12), hπ, hOrdInvTv]
        have hPowTwentyTwo : t ^ 2 * t⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hPos12, one_pow]
        have key : E t = -(t ^ 2) * E t⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(E t)) * hPowTwentyTwo
        have hz : (v t)⁻¹ ^ (-2 : ℤ) = v t ^ 2 := by
          rw [inv_zpow', neg_neg]; exact zpow_ofNat _ 2
        rw [key, map_mul, Valuation.map_neg, map_pow, map_mul, map_zpow₀, hPiTrans, map_inv₀ v t, hz]
        exact mul_le_mul_right hC' _
      · simp only [if_neg hvw, zpow_zero, one_mul]
        exact normalized_place_residue_constant hL v hWitness π hπ E t (by
          by_contra h1; push_neg at h1; exact hvw (hwu v hWitness h1)))
  rw [Finset.sum_singleton, if_pos rfl] at hG
  obtain ⟨T', hT', hTPrimeSpec2, -⟩ := solution_curve_field_data n c f Φ x y hP
  have hTB : ∀ v ∈ T, 1 ≤ secondaryOrder (v (Polynomial.aeval x f)) := fun v hWitness =>
    hTPrimeSpec2 v ((hT' v).mpr ((hT v).mp hWitness))
  have hH := (solution_valuation_constraints n c f Φ x y hP T hT).1
  have hClosed4 := fun v : Valuation L Γ => exists_minimal_order_index (fun i => secondaryOrder (v (ratio_scalar_descends c 1 x y i)))
  choose cl hConstLower hPowUpper using hClosed4
  have hspec : ∀ π ∈ Fs, action2 π ≤ 6 →
      vp π ∈ T ∧ (cl (vp π)).2 ≠ 0 ∧ ((cl (vp π)).2 : ℕ) ≤ action2 π := by
    intro π hπ h6
    have hirr := hIrred π hπ
    have hWitness := (hIrrMem π hirr).1
    obtain ⟨i, hi⟩ := hExistsIndex2 π h6
    have hOrdEq2 : ∀ j, secondaryOrder (vp π (ratio_scalar_descends c 1 x y j)) =
        secondaryOrder (vp π h) + secondaryOrder (vp π (Polynomial.aeval t (U j))) := by
      intro j; rw [hU j, function_order_mul hWitness hhNonneg2 (aeval_ne_zero_of_transcendental2 hStepError (hU3 j))]
    have hnn : ∀ j, 0 ≤ secondaryOrder (vp π (Polynomial.aeval t (U j))) := fun j =>
      (function_order_inv hWitness (aeval_ne_zero_of_transcendental2 hStepError (hU3 j))).mp (place_parameter_polynomial_bound hWitness (hValPLt π hirr) _)
    obtain ⟨hInvJNonneg, hj0⟩ := hcop π hirr
    have hz : secondaryOrder (vp π (Polynomial.aeval t (U hInvJNonneg))) = 0 :=
      (function_order_pow hWitness (aeval_ne_zero_of_transcendental2 hStepError (hU3 hInvJNonneg))).mp
        (place_parameter_factor_order hWitness (hValPLt π hirr) hirr (hPiEq5 π hirr) hj0)
    have hValEq := four_function_order_bound hWitness (ratio_scalar_descends c 1 x y) hEllNonneg (secondaryOrder (vp π h))
      ⟨hInvJNonneg, by rw [hOrdEq2, hz, add_zero]⟩ (fun j => by rw [hOrdEq2]; linarith [hnn j]) i
    have hrel : normalizedCoordOrder (vp π) (ratio_scalar_descends c 1 x y) i = action2 π := by rw [hValEq, hOrdEq2, hi]; ring
    obtain ⟨hVZero, hab⟩ := hH (vp π) (hIrrMem π hirr) i (by rw [hrel]; exact_mod_cast hTermEq5 π)
    have habs : secondaryOrder (vp π (ratio_scalar_descends c 1 x y i)) = action2 π := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := hPowUpper (vp π) i (by rw [habs]; exact_mod_cast hTermEq5 π)
      (by rw [habs]; exact_mod_cast h6)
    exact ⟨hVZero, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hSmallAI : aI ≤ 6 → w ∈ T ∧ (cl w).2 ≠ 0 ∧ ((cl w).2 : ℕ) ≤ aI := by
    intro h6
    obtain ⟨i, hi⟩ := haIMem h6
    have hOrdEq2 : ∀ j, secondaryOrder (w (ratio_scalar_descends c 1 x y j)) = secondaryOrder (w h) - (U j).natDegree := by
      intro j
      rw [hU j, function_order_mul hNSetAux.1 hhNonneg2 (aeval_ne_zero_of_transcendental2 hStepError (hU3 j)),
        place_polynomial_order_at_pole hNSetAux.1 hw1 hwSpec8 (hU3 j)]
      ring
    have hValEq := four_function_order_bound hNSetAux.1 (ratio_scalar_descends c 1 x y) hEllNonneg (secondaryOrder (w h) - hInvol)
      ⟨i0, by rw [hOrdEq2, hiBound3]⟩ (fun j => by rw [hOrdEq2]; have := hdBound2 j; omega) i
    have hrel : normalizedCoordOrder w (ratio_scalar_descends c 1 x y) i = aI := by rw [hValEq, hOrdEq2]; omega
    obtain ⟨hVZero, hab⟩ := hH w hNSetAux i (by rw [hrel]; exact_mod_cast haIPos)
    have habs : secondaryOrder (w (ratio_scalar_descends c 1 x y i)) = aI := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := hPowUpper w i (by rw [habs]; exact_mod_cast haIPos)
      (by rw [habs]; exact_mod_cast h6)
    exact ⟨hVZero, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hinj : ∀ π ∈ Fs, ∀ π' ∈ Fs, vp π = vp π' → π = π' := by
    intro π hπ π' hπ' heq
    by_contra hNonzero
    have hirr := hIrred π hπ
    have hIrreducible2 := hIrred π' hπ'
    have hNotDvd2 : ¬ π' ∣ π := fun hd => hNonzero (Polynomial.eq_of_monic_of_associated (hFsMonic π hπ)
      (hFsMonic π' hπ') (hIrreducible2.associated_of_dvd hirr hd).symm)
    have h1 := place_parameter_factor_order (hIrrMem π' hIrreducible2).1 (hValPLt π' hIrreducible2) hIrreducible2 (hPiEq5 π' hIrreducible2) hNotDvd2
    rw [← heq] at h1
    have h2 := hPiEq5 π hirr
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hNormEq : ∀ π ∈ Fs, vp π ≠ w := by
    intro π hπ heq
    have := hValPLt π (hIrred π hπ)
    rw [heq] at this
    exact absurd hw1 (not_lt.mpr this)
  have hNonneg29 : ∀ v, (0 : ℤ) ≤ 84 - ((84 / branchExponent (cl v).2 : ℕ) : ℤ) := fun v => by
    have := Nat.div_le_self 84 (branchExponent (cl v).2); omega
  set pairedRowProduct := Fs.filter (fun π => action2 π ≤ 6) with hOneLeF
  have hMemFilter3 : ∀ π ∈ pairedRowProduct, π ∈ Fs ∧ action2 π ≤ 6 := fun π hπ => Finset.mem_filter.mp hπ
  have hK1 : ∑ π ∈ pairedRowProduct, (π.natDegree : ℤ) * (10 * (7 - (action2 π : ℤ)) + 12) ≤
      ∑ v ∈ pairedRowProduct.image vp, (84 - ((84 / branchExponent (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.sum_image (fun π hπ π' hπ' => hinj π (hMemFilter3 π hπ).1 π' (hMemFilter3 π' hπ').1)]
    apply Finset.sum_le_sum
    intro π hπ
    obtain ⟨hPiF, h6⟩ := hMemFilter3 π hπ
    obtain ⟨-, hc0, hcle⟩ := hspec π hPiF h6
    rw [irreducible_complex_nat_degree (hIrred π hPiF), Nat.cast_one, one_mul]
    have := weighted_order_gap_bound (cl (vp π)).2 ⟨action2 π, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
    simpa using this
  have hsub : pairedRowProduct.image vp ⊆ T := by
    intro v hWitness
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hWitness
    exact (hspec π (hMemFilter3 π hπ).1 (hMemFilter3 π hπ).2).1
  have hK : ∑ π ∈ pairedRowProduct, (π.natDegree : ℤ) * (10 * (7 - (action2 π : ℤ)) + 12) +
      (if aI ≤ 6 then 10 * (7 - (aI : ℤ)) + 12 else 0) ≤
      ∑ v ∈ T, (84 - ((84 / branchExponent (cl v).2 : ℕ) : ℤ)) := by
    split_ifs with h6
    · obtain ⟨hTEstimate, hc0, hcle⟩ := hSmallAI h6
      have hwn : w ∉ pairedRowProduct.image vp := by
        intro hm'
        obtain ⟨π, hπ, he⟩ := Finset.mem_image.mp hm'
        exact hNormEq π (hMemFilter3 π hπ).1 he
      have hw' := weighted_order_gap_bound (cl w).2 ⟨aI, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
      calc _ ≤ ∑ v ∈ insert w (pairedRowProduct.image vp), (84 - ((84 / branchExponent (cl v).2 : ℕ) : ℤ)) := by
            rw [Finset.sum_insert hwn]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hTEstimate hsub)
            (fun v _ _ => hNonneg29 v)
    · rw [add_zero]
      exact hK1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hNonneg29 v))
  have hNatDegreeEq4 : m.natDegree = ∑ π ∈ pairedRowProduct, (7 - action2 π) * π.natDegree := by
    rw [hdm, hOneLeF, Finset.sum_filter_of_ne]
    intro π _ hNonzero
    by_contra h
    exact hNonzero (by rw [show 7 - action2 π = 0 by have := hActionLe π; omega, zero_mul])
  have hcast : ∀ π, ((7 - action2 π : ℕ) : ℤ) = 7 - action2 π := fun π => by have := hActionLe π; omega
  have hLin2 : ∑ π ∈ pairedRowProduct, (π.natDegree : ℤ) * (10 * (7 - (action2 π : ℤ)) + 12) =
      10 * (m.natDegree : ℤ) + 12 * ∑ π ∈ pairedRowProduct, (π.natDegree : ℤ) := by
    rw [hNatDegreeEq4]
    simp only [Nat.cast_sum, Nat.cast_mul, hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hS : (m.natDegree : ℤ) ≤ 6 * ∑ π ∈ pairedRowProduct, (π.natDegree : ℤ) := by
    rw [hNatDegreeEq4, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro π _
    have h1 := hTermEq5 π
    rw [Nat.cast_mul, hcast]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e1 : ((∑ v ∈ T, 84 * (secondaryOrder (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (secondaryOrder (v (Polynomial.aeval x f)) - 1) + 84 * ∑ v ∈ T, (1 : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v hWitness
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by linarith [hTB v hWitness])]
    push_cast
    ring
  have e2 : ((∑ v ∈ T, 84 / branchExponent (cl v).2 : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (1 : ℤ) - ∑ v ∈ T, (84 - ((84 / branchExponent (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  refine ⟨cl, fun v _ => hConstLower v, ?_⟩
  have hFinite : ((∑ v ∈ T, 84 / branchExponent (cl v).2 + 168 * Φ.totalDegree : ℕ) : ℤ) <
      ((∑ v ∈ T, 84 * (secondaryOrder (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_add, e1, e2]
    rw [hLin2] at hK
    have hFourteenLe : (14 : ℤ) ≤ m.natDegree + r := by exact_mod_cast hFour
    split_ifs at hK with h6
    · have hr' : (r : ℤ) = 7 - aI := by omega
      omega
    · have hr' : (r : ℤ) = 0 := by omega
      omega
  exact_mod_cast hFinite

end uniform_power_four_mass_gap2

theorem uniform_power_four_mass_gap2 : ReductionImplication := by
  intro hG6 hSetAux hValIff n c f Φ L _ _ x y hP
  obtain ⟨T, hT, hStepAux3, hsum⟩ := uniform_power_four_mass_gap2.solution_curve_field_data n c f Φ x y hP
  have hFewOpt : uniform_power_four_mass_gap2.CurveSolutionData c f Φ x y T → PlaceCountInequality c f Φ x y := by
    rintro ⟨cl, hClosed4, hlt⟩
    refine ⟨T, cl, fun v => (hT v).trans (by simp only [uniform_power_four_mass_gap2.IsNormalizedPlace, and_assoc]), hClosed4, ?_⟩
    have hTPowerLower : ∑ v ∈ T, 84 * (secondaryOrder (v (Polynomial.aeval x f))).toNat = 84 * Φ.totalDegree * f.natDegree := by
      rw [mul_assoc, ← hsum, Finset.mul_sum]
    exact lt_of_lt_of_eq hlt hTPowerLower
  by_cases hg : 2 ≤ genus2 ℂ L
  · left
    apply hFewOpt
    have h2 := uniform_power_four_mass_gap2.solution_discrete_value_estimate n c f Φ x y hP T hT hg
    refine ⟨fun _ => (0, 0), fun v _ => Or.inl rfl, ?_⟩
    have hm : branchExponent 0 = 1 := rfl
    simp only [hm, Nat.div_one]
    have key : ∀ v ∈ T, ((84 * (secondaryOrder (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (secondaryOrder (v (Polynomial.aeval x f)) - 1) := by
      intro v hWitness
      have h1 := hStepAux3 v hWitness
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T, 84 + 168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T, 84 * (secondaryOrder (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact_mod_cast hz
  · have hg1 : genus2 ℂ L ≤ 1 := by omega
    by_cases hW : AtNormalizedPlaces ℂ (ratio_scalar_descends c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e
    · right
      obtain ⟨hs0, hNonzero, hNondeg⟩ := hP.field.2.2.2.2
      obtain ⟨-, -, hStepError⟩ := uniform_power_four_mass_gap2.solution_valuation_constraints n c f Φ x y hP T hT
      exact hValIff L (ratio_scalar_descends c 1 x y) hP.field.1 hg1 hs0 hNonzero hNondeg hStepError hW
    · left
      apply hFewOpt
      rcases hSetAux ℂ L hP.field.1 hg1 (uniform_power_four_mass_gap2.curve_function_field_has_parameter hP.field.1) with ⟨t, ht⟩ | ⟨p, t, z, hp, hdeg, hD⟩
      · exact uniform_power_four_mass_gap2.solution_global_gap_estimate         n c f Φ x y hP T hT t ht (hG6 ℂ)
      · exact uniform_power_four_mass_gap2.solution_weighted_order_bound         n c f Φ x y hP T hT p t z hp hdeg hD hW

end ArithmeticCore.DiophantineExamples.Field
