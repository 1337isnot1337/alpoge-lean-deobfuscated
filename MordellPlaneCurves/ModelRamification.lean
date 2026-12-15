import MordellPlaneCurves.Basic
import MordellPlaneCurves.RiemannRochAssembly

/-!
# Local integral basis and ramification of integral curve models

Standalone translation of project 11 model-ramification modules:
- `P.M12492` (lines 1–151): valuation characterization of integrality over `k[x]`, minimal
  polynomial coefficients, and degree bound on traces
- `P.M91713` (lines 1–57): conductor containment `f'(y) * f ∈ k[x, y]` for finite-integral `f`
- `P.M86631` (lines 1–33): Riemann–Roch dimension drop when subtracting two places above `2g + 1`
- `P.M36400` (lines 1–289): proof of `MordellPlaneCurvesReading.model_ramification : ModelRamificationProp`,
  showing `Δ(b) = 0` at ramified places `2 ≤ e` and realizing a uniformizer multiple of `Δ`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open _root_.MordellPlaneCurvesReading.FunctionField hiding Place
open NumberField Polynomial IntermediateField Module WithZero

-- Project 11 · P.M12492 · lines 12–151
section IntegralPolynomialCriterion

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem isIntegral_poly_of_isIntegral_adjoin {x f : F} [Algebra k[X] F]
    (hA : ∀ q, algebraMap k[X] F q = aeval x q)
    (hf : IsIntegral (Algebra.adjoin k {x}) f) : IsIntegral k[X] f := by
  obtain ⟨p, pm, hp⟩ := hf
  let φ : k[X] →+* Algebra.adjoin k {x} :=
    (aeval (⟨x, Algebra.self_mem_adjoin_singleton k x⟩ : Algebra.adjoin k {x})).toRingHom
  have hφ : Function.Surjective φ := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, rfl⟩ := ha
    exact ⟨q, Subtype.ext (by simp [φ, aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts p).2 fun n => hφ _) pm
  refine ⟨q, hqm, ?_⟩
  have e : (algebraMap (Algebra.adjoin k {x}) F).comp φ = algebraMap k[X] F :=
    ringHom_ext (fun a => by simp [φ, hA]) (by simp [φ, hA])
  rw [← e, ← eval₂_map, hq]
  exact hp

omit [IsAlgClosed k] [HasParameter k F] in
private theorem algebraMap_poly_eq_aeval_gen {x : F} [Algebra k[X] k⟮x⟯] [Algebra k[X] F]
    [IsScalarTower k[X] k⟮x⟯ F] (e : ∀ q, algebraMap k[X] F q = aeval x q) (q : k[X]) :
    algebraMap k[X] k⟮x⟯ q = aeval (AdjoinSimple.gen k x) q := by
  apply (algebraMap k⟮x⟯ F).injective
  rw [← IsScalarTower.algebraMap_apply, e, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem val_le_one_of_isIntegral (A : Subalgebra k F) {f : F} (hf : IsIntegral A f)
    (P : FunctionField.Place k F) (hP : ∀ a ∈ A, P.1 a ≤ 1) : P.1 f ≤ 1 := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring]
    exact hf
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  exact h1 ⟨P.1.valuationSubring, fun a ha => hP a ha⟩

variable {x : F} (hx : isSeparatingParameter k x)
include hx

-- Project 11 · P.M12492 · v844292
/-- Integrality over `k[x]` is equivalent to nonnegativity of `P.ord` at all finite places
(`0 ≤ P.ord x`). -/
theorem isIntegral_adjoin_iff_ord_nonneg (f : F) :
    IsIntegral (Algebra.adjoin k {x}) f ↔
      ∀ P : FunctionField.Place k F, 0 ≤ P.ord x → 0 ≤ P.ord f := by
  constructor
  · intro hf P hP
    rw [FunctionField.Place.ord_nonneg_iff_val_le_one] at hP ⊢
    refine val_le_one_of_isIntegral _ hf P fun a ha => ?_
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, rfl⟩ := ha
    exact valuation_aeval_le_one P hP q
  · intro h
    refine isIntegral_of_valuation_bounds _ (fun P hP => ?_)
      ⟨x, Algebra.self_mem_adjoin_singleton k x, hx.1⟩
    rw [← FunctionField.Place.ord_nonneg_iff_val_le_one]
    exact h P ((FunctionField.Place.ord_nonneg_iff_val_le_one P x).2
      (hP x (Algebra.self_mem_adjoin_singleton k x)))

-- Project 11 · P.M12492 · w691509
/-- Coefficients of `minpoly k⟮x⟯ f` lie in `k[x]` whenever `f` is integral at all finite
places of `x`. -/
theorem minpoly_coeff_eq_aeval_gen (f : F)
    (hf : ∀ P : FunctionField.Place k F, 0 ≤ P.ord x → 0 ≤ P.ord f) (i : ℕ) :
    ∃ q : Polynomial k, (minpoly k⟮x⟯ f).coeff i =
      Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x) q := by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower (k := k) hx.1
  have hi : IsIntegral k[X] f :=
    isIntegral_poly_of_isIntegral_adjoin e ((isIntegral_adjoin_iff_ord_nonneg hx f).2 hf)
  refine ⟨(minpoly k[X] f).coeff i, ?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hi, coeff_map]
  exact algebraMap_poly_eq_aeval_gen e _

omit hx in
private theorem trace_eq_aeval_of_ord_nonneg {t : F} (ht : isSeparatingParameter k t)
    (L : IntermediateField k F) (hL : L = k⟮t⟯) (g : F)
    (hg : ∀ P : FunctionField.Place k F, 0 ≤ P.ord t → 0 ≤ P.ord g) :
    ∃ q : k[X], (Algebra.trace L F g : F) = aeval t q := by
  subst hL
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower (k := k) ht.1
  have := finite_dimensional_of_transcendental ht.1
  have hi : IsIntegral k[X] (Algebra.trace k⟮t⟯ F g) :=
    Algebra.isIntegral_trace (isIntegral_poly_of_isIntegral_adjoin e ((isIntegral_adjoin_iff_ord_nonneg ht g).2 hg))
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  refine ⟨q, ?_⟩
  change algebraMap k⟮t⟯ F _ = _
  rw [← hq, ← IsScalarTower.algebraMap_apply, e]

-- Project 11 · P.M12492 · w200143
/-- Functions in `L(m · (x)∞)` have polynomial trace in `k[x]` of degree at most `m`. -/
theorem trace_eq_aeval_natDegree_le (m : ℕ) (f : F)
    (hf : f ∈ riemannRochSpace ((m : ℤ) • (principalDivisor k x)⁻)) :
    ∃ q : Polynomial k, q.natDegree ≤ m ∧
      Algebra.trace k⟮x⟯ F f = Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x) q := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, by simp, by simp⟩
  have x0 : x ≠ 0 := fun h => hx.1 (h ▸ isAlgebraic_zero)
  have hord : ∀ P : FunctionField.Place k F, -((m : ℤ) * max (-P.ord x) 0) ≤ P.ord f := fun P => by
    have := (mem_riemann_roch_iff_neg_le_order hf0).1 hf P
    rwa [Finsupp.smul_apply, smul_eq_mul,
      show (principalDivisor k x)⁻ P = (principalDivisor k x P)⁻ from rfl, negPart_def,
      principal_divisor_apply] at this
  have hxi : ∀ P : FunctionField.Place k F, P.ord x⁻¹ = -P.ord x := fun P => by
    simpa using P.ord_zpow x (-1)
  have e1 : k⟮x⟯ = k⟮x⁻¹⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
  have hsep : isSeparatingParameter k x⁻¹ :=
    ⟨fun c => hx.1 (IsAlgebraic.inv_iff.1 c), by rw [← e1]; exact hx.2⟩
  obtain ⟨q, hq⟩ := trace_eq_aeval_of_ord_nonneg hx k⟮x⟯ rfl f fun P hP => by
    have := hord P
    rwa [max_eq_right (by omega), mul_zero, neg_zero] at this
  have hord_inv : ∀ P : FunctionField.Place k F, 0 ≤ P.ord x⁻¹ → 0 ≤ P.ord (f * x ^ (-(m : ℤ))) :=
    fun P hP => by
    have := hord P
    rw [hxi] at hP
    rw [P.ord_mul hf0 (zpow_ne_zero _ x0), P.ord_zpow, max_eq_left (by omega)] at *
    nlinarith
  obtain ⟨r, hr⟩ := trace_eq_aeval_of_ord_nonneg hsep k⟮x⟯ e1 _ hord_inv
  have hmem : x ^ (-(m : ℤ)) ∈ k⟮x⟯ := zpow_mem (mem_adjoin_simple_self k x) _
  have htrace : (Algebra.trace k⟮x⟯ F (f * x ^ (-(m : ℤ))) : F) =
      x ^ (-(m : ℤ)) * (Algebra.trace k⟮x⟯ F f : F) := by
    have : f * x ^ (-(m : ℤ)) = (⟨_, hmem⟩ : k⟮x⟯) • f := by
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [this, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul]
  rw [htrace, hq] at hr
  refine ⟨q, ?_, ?_⟩
  · rcases eq_or_ne q 0 with rfl | q0
    · simp
    let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero x0)
    have hrefl := eval₂_reflect_mul_pow (algebraMap k F) x⁻¹ r.natDegree r le_rfl
    rw [invOf_eq_inv, inv_inv] at hrefl
    have h4 : x ^ (-(m : ℤ)) * aeval x q =
        aeval x (reflect r.natDegree r) * x⁻¹ ^ r.natDegree := by
      rw [hr, aeval_def, ← hrefl, ← aeval_def]
    have key : aeval x (X ^ r.natDegree * q) = aeval x (X ^ m * reflect r.natDegree r) := by
      simp only [map_mul, map_pow, aeval_X]
      rw [zpow_neg, zpow_natCast, inv_pow] at h4
      field_simp at h4 ⊢
      linear_combination h4
    have hpoly := transcendental_iff_injective.1 hx.1 key
    have h1 := congrArg natDegree hpoly
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) q0, natDegree_X_pow] at h1
    have h2 := natDegree_mul_le (p := (X : k[X]) ^ m) (q := reflect r.natDegree r)
    have h3 := natDegree_reflect_le (N := r.natDegree) (p := r)
    rw [natDegree_X_pow, max_self] at *
    omega
  · apply (algebraMap k⟮x⟯ F).injective
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hq

end IntegralPolynomialCriterion

-- Project 11 · P.M91713 · lines 13–57
section ConductorMembership

open scoped IntermediateField.algebraAdjoinAdjoin Pointwise

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

-- Project 11 · P.M91713 · w143389
/-- For an integral generator `y` over `k[x]`, multiplying any finite-integral element `f` by
`P'(y)` lands in `k[x, y]`, where `P = minpoly k⟮x⟯ y`. -/
theorem aeval_derivative_minpoly_mul_mem_adjoin {x : F} (hx : isSeparatingParameter k x) {y : F}
    (hy : ∀ P : FunctionField.Place k F, 0 ≤ P.ord x → 0 ≤ P.ord y)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) (f : F)
    (hf : ∀ P : FunctionField.Place k F, 0 ≤ P.ord x → 0 ≤ P.ord f) :
    Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) * f ∈ Algebra.adjoin k {x, y} := by
  classical
  have : FiniteDimensional k⟮x⟯ F := finite_dimensional_of_transcendental hx.1
  have : Algebra.IsSeparable k⟮x⟯ F := hx.2
  have : UniqueFactorizationMonoid (Algebra.adjoin k {x}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin (h := hx.1)
  have hyInt : IsIntegral (Algebra.adjoin k {x}) y := (isIntegral_adjoin_iff_ord_nonneg hx y).mpr hy
  have hfInt : IsIntegral (Algebra.adjoin k {x}) f := (isIntegral_adjoin_iff_ord_nonneg hx f).mpr hf
  have hyK : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have htopK : k⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen
  have htop : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyK.isAlgebraic, htopK]
    rfl
  have key := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {x}) k⟮x⟯ htop hyInt
  have hmem : f ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {x}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have ha' : IsIntegral (Algebra.adjoin k {x}) a := adjoin_le_integralClosure hyInt ha
    have ht := Algebra.isIntegral_trace (L := k⟮x⟯) (hfInt.mul ha')
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨r, hr⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, rfl⟩ := hmem
  have hd0 : Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul, Set.insert_eq,
    Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hs

end ConductorMembership

-- Project 11 · P.M86631 · lines 12–33
section RiemannRochTwoPoints

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

-- Project 11 · P.M86631 · w344039
/-- For a divisor of degree at least `2g + 1`, subtracting two points drops
`riemannRochDim` by two. The two points may coincide. -/
theorem riemannRochDim_sub_two_points {D : FunctionField.Divisor k F}
    (hD : 2 * (genus k F : ℤ) + 1 ≤ D.degree) (P Q : FunctionField.Place k F) :
    (riemannRochDim (D - point P - point Q) : ℤ) = riemannRochDim D - 2 := by
  obtain ⟨ω, W, hW⟩ := exists_differential_with_divisor (k := k) (F := F)
  have hC := hW.is_canonical_divisor
  have hWdeg := hC.degree_and_dim.1
  have key : ∀ E : FunctionField.Divisor k F, 2 * (genus k F : ℤ) - 2 < E.degree →
      (riemannRochDim E : ℤ) + genus k F = E.degree + 1 := fun E hE => by
    have h := hC E
    have : riemannRochDim (W - E) = 0 := by
      rw [riemannRochDim, riemann_roch_eq_bot_of_degree_neg (by rw [map_sub]; omega), finrank_bot]
    rw [this] at h
    simpa using h
  have hP : (point P : FunctionField.Divisor k F).degree = 1 := Finsupp.degree_single P 1
  have hQ : (point Q : FunctionField.Divisor k F).degree = 1 := Finsupp.degree_single Q 1
  have a := key D (by omega)
  have b := key (D - point P - point Q) (by rw [map_sub, map_sub]; omega)
  rw [map_sub, map_sub] at b
  omega

end RiemannRochTwoPoints

-- Project 11 · P.M36400 · lines 11–289
section ModelRamificationProof

private theorem exists_local_uniformizer_integral_at_finite_places {Ω : Type} [Field Ω]
    [Algebra AlgebraicNumbers Ω] [HasParameter AlgebraicNumbers Ω] {t : Ω}
    (ht : Transcendental AlgebraicNumbers t) (v : FunctionField.Place AlgebraicNumbers Ω)
    (hv : 0 ≤ v.ord t) :
    ∃ T : Ω, v.1 T = exp (-1) ∧
      ∀ P : FunctionField.Place AlgebraicNumbers Ω, 0 ≤ P.ord t → 0 ≤ P.ord T := by
  classical
  set E : FunctionField.Divisor AlgebraicNumbers Ω :=
      (2 * genus AlgebraicNumbers Ω + 1) • (principalDivisor AlgebraicNumbers t)⁻ with
    hE_def
  have hE_fin : ∀ P : FunctionField.Place AlgebraicNumbers Ω, 0 ≤ P.ord t → E P = 0 := fun P hP => by
    have h1 : (principalDivisor AlgebraicNumbers t)⁻ P =
        (principalDivisor AlgebraicNumbers t P)⁻ := rfl
    rw [hE_def, Finsupp.smul_apply, h1, principal_divisor_apply, negPart_eq_zero.2 hP, smul_zero]
  have hE : 2 * (genus AlgebraicNumbers Ω : ℤ) + 1 ≤ E.degree := by
    have h1 := degree_pole_divisor_eq_finrank (k := AlgebraicNumbers) ht
    have : FiniteDimensional AlgebraicNumbers⟮t⟯ Ω := finite_dimensional_of_transcendental ht
    have h2 : 0 < finrank AlgebraicNumbers⟮t⟯ Ω := finrank_pos
    rw [hE_def, map_nsmul, h1, nsmul_eq_mul]
    push_cast
    nlinarith
  have h2 := riemannRochDim_sub_two_points hE v v
  have h3 := (dim_bounds_sub_place E v).2
  have hnle : ¬ riemannRochSpace (E - point v) ≤
      riemannRochSpace (E - point v - point v) := fun h => by
    have := Submodule.finrank_mono h
    simp only [riemannRochDim] at h2 h3
    omega
  obtain ⟨T, hT, hT'⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨T, ?_, fun P hP => ?_⟩
  · rw [valuation_eq_of_mem_not_mem_sub_point hT hT', Finsupp.sub_apply, hE_fin v hv,
      Finsupp.single_eq_same]
    rfl
  · have hT_E : T ∈ riemannRochSpace E :=
      divisor_space_mono (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hT
    have := mem_riemann_roch_iff_valuation_le.1 hT_E P
    rw [hE_fin P hP, WithZero.exp_zero] at this
    exact (FunctionField.Place.ord_nonneg_iff_val_le_one P T).2 this

-- Project 11 · P.M36400 · w495891
/-- At a ramified place over `t = b`, we have `Δ(b) = 0`. A linear combination of the
bounded monomials `t ^ a * y ^ j` divided by `Δ(t)` has valuation `exp (-1)` there. -/
theorem model_ramification : ModelRamificationProp := by
  intro K _ _ δ Λ M i Ω _ _ C y v b e hgen hOver he
  classical
  have : HasParameter AlgebraicNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  have : FiniteDimensional AlgebraicNumbers⟮C.t⟯ Ω := C.finite
  have ht : isSeparatingParameter AlgebraicNumbers C.t := ⟨C.transcendental, inferInstance⟩
  let w : FunctionField.Place AlgebraicNumbers Ω := v
  set ψ : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hψ
  set ev : AlgebraicNumbers[X][X] →+* Ω := eval₂RingHom (aeval C.t).toRingHom y with hev
  have hcomp_eval : (aeval C.t).toRingHom.comp (mapRingHom ψ) =
      eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t := by
    refine RingHom.ext fun q => ?_
    simp [aeval_def, eval₂_map, hψ, RingHom.comp_assoc]
  have hevalModel : ∀ P, evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y P =
      ev (P.map (mapRingHom ψ)) := by
    intro P
    rw [hev, coe_eval₂RingHom, eval₂_map, hcomp_eval]
    rfl
  set gk : AlgebraicNumbers[X][X] := M.g.map (mapRingHom ψ) with hgk
  set Bk : AlgebraicNumbers[X][X] := M.B.map (mapRingHom ψ) with hBk
  set Δk : AlgebraicNumbers[X] := M.Δ.map ψ with hΔk
  set Δval : Ω := aeval C.t Δk with hΔval
  have hgm : gk.Monic := M.monic.map _
  have hN : gk.natDegree = M.g.natDegree := M.monic.natDegree_map _
  have hg0 : ev gk = 0 := by rw [← hevalModel]; exact hgen.1
  have hev_C : ∀ q : AlgebraicNumbers[X], ev (Polynomial.C q) = aeval C.t q := fun q => by
    rw [hev, coe_eval₂RingHom, eval₂_C]; rfl
  have hΔ_eq : evalModel ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ) = Δval := by
    rw [hevalModel, Polynomial.map_C, hev_C]; rfl
  have hΔ_deriv : Δval = ev Bk * ev (derivative gk) := by
    obtain ⟨Q, hQ⟩ := M.derivDiv
    have := congrArg (fun P => ev (P.map (mapRingHom ψ))) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul] at this
    rw [← hgk, hg0, zero_mul, ← derivative_map, ← hgk, ← hBk, hev_C, sub_eq_zero] at this
    rw [this]
    rfl
  have hψ_inj : Function.Injective ψ := i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have hΔk0 : Δk ≠ 0 := (Polynomial.map_ne_zero_iff hψ_inj).2 M.ne_zero
  have hΔ0 : Δval ≠ 0 := fun h => C.transcendental ⟨Δk, hΔk0, h⟩
  have hy_int : IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) y := by
    let ρ : AlgebraicNumbers[X] →+* Algebra.adjoin AlgebraicNumbers {C.t} :=
      (aeval (⟨C.t, Algebra.self_mem_adjoin_singleton AlgebraicNumbers C.t⟩ :
          Algebra.adjoin AlgebraicNumbers {C.t})).toRingHom
    refine ⟨gk.map ρ, hgm.map ρ, ?_⟩
    have hρ : (algebraMap (Algebra.adjoin AlgebraicNumbers {C.t}) Ω).comp ρ =
        (aeval C.t).toRingHom :=
      RingHom.ext fun q => by simp [ρ, aeval_subalgebra_coe]
    rw [eval₂_map, hρ]
    exact hg0
  have hy := (isIntegral_adjoin_iff_ord_nonneg ht y).1 hy_int
  have hvt : w.1 C.t ≤ 1 := by
    have h1 : w.1 (C.t - algebraMap AlgebraicNumbers Ω b) ≤ 1 := by
      rw [show w.1 _ = v.1 _ from rfl, hOver.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    simpa using w.1.map_add_le h1 (valuation_constant_le_one w b)
  have hvy : w.1 y ≤ 1 :=
    (FunctionField.Place.ord_nonneg_iff_val_le_one w y).1
      (hy w ((FunctionField.Place.ord_nonneg_iff_val_le_one w _).2 hvt))
  obtain ⟨T, hTv, hT_fin⟩ := exists_local_uniformizer_integral_at_finite_places C.transcendental w
    ((FunctionField.Place.ord_nonneg_iff_val_le_one w _).2 hvt)
  let L := AlgebraicNumbers⟮C.t⟯
  let ιL : AlgebraicNumbers[X] →+* L :=
    (aeval (AdjoinSimple.gen AlgebraicNumbers C.t)).toRingHom
  have hcomp : (algebraMap L Ω).comp ιL = (aeval C.t).toRingHom := RingHom.ext fun q => by
    simp [ιL, ← aeval_algebraMap_apply]
  set gt : L[X] := gk.map ιL with hgt
  have hgt_root : aeval y gt = 0 := by rw [aeval_def, hgt, eval₂_map, hcomp]; exact hg0
  have hyL : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have hLtop : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective AlgebraicNumbers
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen.2.1
  have hminpoly : minpoly L y = gt := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyL) (hgm.map ιL)
      (minpoly.dvd L y hgt_root) ?_).symm
    rw [hgm.natDegree_map, hN, ← hgen.2.2, ← IntermediateField.adjoin.finrank hyL, hLtop,
      IntermediateField.finrank_top']
    exact le_rfl
  have hgy : aeval y (derivative (minpoly L y)) = ev (derivative gk) := by
    rw [hminpoly, hgt, derivative_map, aeval_def, eval₂_map, hcomp]
    rfl
  have hE := aeval_derivative_minpoly_mul_mem_adjoin ht hy hgen.2.1 T hT_fin
  rw [hgy] at hE
  have hrep : ∀ f ∈ Algebra.adjoin AlgebraicNumbers {C.t, y},
      ∃ F : AlgebraicNumbers[X][X], ev F = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Polynomial.C X, by rw [hev_C, aeval_X]⟩
      · exact ⟨X, by rw [hev, coe_eval₂RingHom, eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C (Polynomial.C r), by rw [hev_C, aeval_C]⟩
    | add a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F + G, map_add _ _ _⟩
    | mul a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F * G, map_mul _ _ _⟩
  obtain ⟨F0, hF0⟩ := hrep _ hE
  have hP : Δval * T = ev (Bk * F0) := by rw [map_mul, hF0, hΔ_deriv]; ring
  have hev_le_one : ∀ F : AlgebraicNumbers[X][X], w.1 (ev F) ≤ 1 := fun F => by
    rw [hev, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (valuation_aeval_le_one w hvt _) (pow_le_one' hvy _)
  have hmem : ∀ F : AlgebraicNumbers[X][X],
      ev F ∈ Algebra.adjoin AlgebraicNumbers {C.t, y} := fun F => by
    rw [hev, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton AlgebraicNumbers C.t)
    · exact Algebra.subset_adjoin (by simp)
  have hord_tb : w.ord (C.t - algebraMap AlgebraicNumbers Ω b) = e := by
    rw [ord_eq_neg_of_valuation_eq_exp (n := -(e : ℤ)) hOver.2, neg_neg]
  have hord_T : w.ord T = 1 := by rw [ord_eq_neg_of_valuation_eq_exp hTv, neg_neg]
  have hT0 : T ≠ 0 := fun h => by simp [h, FunctionField.Place.ord] at hord_T
  have hΔb : Δk.eval b = 0 := by
    by_contra hΔb0
    set Dz := dualDerivation AlgebraicNumbers w.u with hDz
    have hΔ_unit : w.1 Δval = 1 := by
      have hdiv := modByMonic_add_div Δk (X - Polynomial.C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at hdiv
      have hsplit : Δval = algebraMap AlgebraicNumbers Ω (Δk.eval b) +
          (C.t - algebraMap AlgebraicNumbers Ω b) * aeval C.t (Δk /ₘ (X - Polynomial.C b)) := by
        conv_lhs => rw [hΔval, ← hdiv]
        simp
      have h1 : w.1 (algebraMap AlgebraicNumbers Ω (Δk.eval b)) = 1 := w.2.2 _ hΔb0
      rw [hsplit, Valuation.map_add_eq_of_lt_left, h1]
      rw [h1, map_mul, show w.1 _ = v.1 _ from rfl, hOver.2]
      refine (mul_le_of_le_one_right' (valuation_aeval_le_one w hvt _)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hDzt : w.1 (Dz C.t) < 1 := by
      have h0 : C.t - algebraMap AlgebraicNumbers Ω b ≠ 0 := fun h => by
        have := hOver.2
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      have := valuation_uniformizer_deriv_le w h0
      rw [map_sub, Derivation.map_algebraMap, sub_zero, hord_tb] at this
      refine this.trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hDz_poly : ∀ q : AlgebraicNumbers[X], w.1 (Dz (aeval C.t q)) < 1 := fun q => by
      rw [Derivation.map_aeval, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (valuation_aeval_le_one w hvt _)).trans_lt hDzt
    have hDzy : w.1 (Dz y) < 1 := by
      have hd := deriv_aeval_sub_aeval_derivative_mul Dz gt y
      rw [hgt_root, map_zero, zero_sub, ← hminpoly, hgy, hminpoly] at hd
      have hsum : w.1 (ev (derivative gk) * Dz y) < 1 := by
        rw [← Valuation.map_neg, hd]
        refine w.1.map_sum_lt one_ne_zero fun j _ => ?_
        have hc : ((gt.coeff j : L) : Ω) = aeval C.t (gk.coeff j) := by
          rw [hgt, coeff_map]
          exact congrArg (fun f => f (gk.coeff j)) hcomp
        rw [hc, map_mul, map_pow]
        exact (mul_le_of_le_one_left' (pow_le_one' hvy _)).trans_lt (hDz_poly _)
      have : w.1 (Δval * Dz y) < 1 := by
        rw [hΔ_deriv, mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (hev_le_one _)).trans_lt hsum
      rwa [map_mul, hΔ_unit, one_mul] at this
    let S : Subalgebra AlgebraicNumbers Ω :=
      { carrier := {f | w.1 f ≤ 1 ∧ w.1 (Dz f) < 1}
        mul_mem' := fun {a c} ha hc => by
          refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hc.1, ?_⟩
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine w.1.map_add_lt ?_ ?_
          · rw [map_mul]; exact (mul_le_of_le_one_left' ha.1).trans_lt hc.2
          · rw [map_mul]; exact (mul_le_of_le_one_left' hc.1).trans_lt ha.2
        add_mem' := fun {a c} ha hc =>
          ⟨w.1.map_add_le ha.1 hc.1, by rw [map_add]; exact w.1.map_add_lt ha.2 hc.2⟩
        algebraMap_mem' := fun r =>
          ⟨valuation_constant_le_one w r, by rw [Derivation.map_algebraMap, map_zero]; exact zero_lt_one⟩ }
    have hadj_le : Algebra.adjoin AlgebraicNumbers {C.t, y} ≤ S := Algebra.adjoin_le (by
      rintro f (rfl | rfl)
      · exact ⟨hvt, hDzt⟩
      · exact ⟨hvy, hDzy⟩)
    have hprod_mem := hadj_le (hmem (Bk * F0))
    have hΔ_mem : Δval ∈ S := by rw [hΔval, ← hev_C]; exact hadj_le (hmem _)
    rw [← hP] at hprod_mem
    have hDzT : w.1 (Dz T) = 1 := by
      obtain ⟨h1, h2⟩ := deriv_order_eq_order_sub_one w hT0
          (by rw [hord_T, Int.cast_one]; exact one_ne_zero)
      rw [FunctionField.Place.val_eq_exp_neg_ord w h1, h2, hord_T, sub_self, neg_zero,
        WithZero.exp_zero]
    have hlt : w.1 (T * Dz Δval) < w.1 (Δval * Dz T) := by
      rw [map_mul, map_mul, hΔ_unit, hDzT, one_mul]
      have hT_le : w.1 T ≤ 1 := by rw [hTv, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_of_le_one_left' hT_le).trans_lt hΔ_mem.2
    have := hprod_mem.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w.1.map_add_eq_of_lt_left hlt, map_mul,
      hΔ_unit, hDzT, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rw [evalModel, eval₂_C, coe_eval₂RingHom, ← eval_map]
    exact hΔb
  set W : AlgebraicNumbers[X] := Δk * (X - Polynomial.C b) with hW
  have hW0 : W ≠ 0 := mul_ne_zero hΔk0 (X_sub_C_ne_zero b)
  have hWdeg : W.natDegree ≤ 2 * δ ^ 3 + 1 := by
    rw [hW, natDegree_mul hΔk0 (X_sub_C_ne_zero b), natDegree_X_sub_C]
    have h1 : Δk.natDegree ≤ M.Δ.natDegree := natDegree_map_le
    have h2 := (M.sized.2.2.1.2 0).1
    rw [coeff_C_zero] at h2
    omega
  have hW_eval : aeval C.t W = Δval * (C.t - algebraMap AlgebraicNumbers Ω b) := by
    simp [hW, hΔval]
  set R := (Bk * F0) %ₘ gk with hR
  have hgk_ne_one : gk ≠ 1 := fun h => by
    rw [h, map_one] at hg0
    exact one_ne_zero hg0
  have hRdeg : R.natDegree < gk.natDegree := natDegree_modByMonic_lt _ hgm hgk_ne_one
  have hR_eval : ev (Bk * F0) = ev R := by
    conv_lhs => rw [← modByMonic_add_div (Bk * F0) gk]
    rw [map_add, map_mul, hg0, zero_mul, add_zero]
  set s : Ω := ∑ j ∈ Finset.range gk.natDegree, aeval C.t (R.coeff j % W) * y ^ j with hs
  set h : Ω := ∑ j ∈ Finset.range gk.natDegree, aeval C.t (R.coeff j / W) * y ^ j with hh
  have hsplit : ev R = s + aeval C.t W * h := by
    rw [hev, coe_eval₂RingHom, eval₂_eq_sum_range' _ hRdeg, hs, hh, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← EuclideanDomain.mod_add_div (R.coeff j) W]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    ring
  have hs_div : s / Δval = T + -((C.t - algebraMap AlgebraicNumbers Ω b) * h) := by
    have h1 : Δval * T = s + Δval * (C.t - algebraMap AlgebraicNumbers Ω b) * h := by
      rw [hP, hR_eval, hsplit, hW_eval]
    rw [div_eq_iff hΔ0]
    linear_combination (-1 : Ω) * h1
  have hh_le : w.1 h ≤ 1 := by
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (valuation_aeval_le_one w hvt _) (pow_le_one' hvy _)
  have hs_val : w.1 (s / Δval) = exp (-1) := by
    rw [hs_div, w.1.map_add_eq_of_lt_left, hTv]
    rw [Valuation.map_neg, map_mul, show w.1 (C.t - _) = v.1 _ from rfl, hOver.2, hTv]
    refine (mul_le_of_le_one_right' hh_le).trans_lt ?_
    rw [WithZero.exp_lt_exp]
    omega
  have hs_span : s ∈ Submodule.span AlgebraicNumbers
      (Set.range fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hjδ : j < δ := (Finset.mem_range.1 hj).trans_le (hN ▸ M.degree)
    have hmod_deg : (R.coeff j % W).natDegree < 2 * δ ^ 3 + 1 := by
      by_cases h0 : R.coeff j % W = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_natDegree h0 (degree_mod_lt _ hW0)).trans_le hWdeg
    rw [aeval_eq_sum_range' hmod_deg, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨a, Finset.mem_range.1 ha⟩, ⟨j, hjδ⟩), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicNumbers).1 hs_span
  refine ⟨c, ?_⟩
  rw [hc, hΔ_eq]
  exact hs_val

end ModelRamificationProof

end MordellPlaneCurvesReading
