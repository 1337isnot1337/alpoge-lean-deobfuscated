/- Reading edition
Constructs embeddings, compatible derivations and discrete valuations for cubic function
fields and combines them with changes of Weierstrass coordinates to establish a
conditional transfer result.
-/

import P.Arithmetic.C.CubicTransferAndDiagonalCurveReductions

noncomputable section

namespace ArithmeticCore.PadicCubicGrowth

open Classical ArithmeticCore.ValuationComplexes Polynomial IntermediateField Module

namespace imported_model_of_transfer_hypothesis

structure WeierstrassDifferentialModel {K F : Type} [Field K] [Field F] [Algebra K F] (W : WeierstrassCurve K)
    (D : Derivation K F F) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F W.a₁ * x * y + algebraMap K F W.a₃ * y =
    x ^ 3 + algebraMap K F W.a₂ * x ^ 2 + algebraMap K F W.a₄ * x + algebraMap K F W.a₆
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F W.a₁ * x + algebraMap K F W.a₃

def normalizedWeierstrassCurve {K : Type} [Field K] (α : K) : WeierstrassCurve K := ⟨α, 0, 1, 0, 0⟩

theorem special_curve_discriminant {K : Type} [Field K] (α : K) : (normalizedWeierstrassCurve α).Δ = α ^ 3 - 27 := by
  simp only [normalizedWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem special_curve_c4 {K : Type} [Field K] (α : K) : (normalizedWeierstrassCurve α).c₄ = α * (α ^ 3 - 24) := by
  simp only [normalizedWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem j_mul_discriminant_eq_c4_cube {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    W.j * W.Δ = W.c₄ ^ 3 := by
  rw [WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ', mul_right_comm, Units.inv_mul, one_mul]

theorem special_curve_data_of_theta_data {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {α : K} {x y : F} (h : WeierstrassDifferentialModel (normalizedWeierstrassCurve α) D x y) : NormalizedWeierstrassModel D α x y where
  eq := by
    have h1 := h.eq
    simp only [normalizedWeierstrassCurve, map_zero, map_one, zero_mul, add_zero, one_mul] at h1
    linear_combination h1
  free := h.free
  gen := h.gen
  field := by simpa only [normalizedWeierstrassCurve, map_one] using h.field

theorem map_aeval_eq_aeval_map4 {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c)) (t : L) (P : k[X]) :
    j (aeval t P) = aeval (j t) (P.map e) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext c
  simp [hj]

theorem exists_not_mem_of_point {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L}
    (hO : O ∈ points2 k L) {t : L} (ht : Transcendental k t) : ∃ g, g ∉ O := by
  by_cases htMemO : t ∈ O
  · obtain ⟨c, hc⟩ := hO.2 t htMemO
    have h0 : t - algebraMap k L c ≠ 0 := by
      intro h
      apply ht
      rw [sub_eq_zero] at h
      rw [h]
      exact isAlgebraic_algebraMap c
    refine ⟨(t - algebraMap k L c)⁻¹, fun hm => ?_⟩
    have h1 := (O.valuation_le_one_iff _).2 hm
    rw [map_inv₀] at h1
    have hpos : 0 < O.valuation (t - algebraMap k L c) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
    exact not_lt.2 ((inv_le_one₀ hpos).1 h1) hc
  · exact ⟨t, htMemO⟩

theorem ratfunc_sq_ne_cubic {K : Type} [Field K] (g : K[X]) (hg : g.natDegree = 3)
    (b : RatFunc K) : b ^ 2 ≠ algebraMap K[X] (RatFunc K) g := by
  intro hb
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hhNonneg2 : algebraMap K[X] (RatFunc K) g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hg0
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    exact hhNonneg2 (by rw [← hb]; ring)
  have h1 := congrArg RatFunc.intDegree hb
  rw [pow_two, RatFunc.intDegree_mul hBNeZero hBNeZero, RatFunc.intDegree_polynomial, hg] at h1
  omega

theorem aeval_ratfunc_X_eq_algebraMap {K : Type} [Field K] (q : K[X]) :
    aeval (RatFunc.X : RatFunc K) q = algebraMap K[X] (RatFunc K) q := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem exists_cubic_function_field (K : Type) [Field K] (g : K[X]) (hg : g.natDegree = 3) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (X Y : F), QuadraticPolynomialModel g X Y := by
  obtain ⟨p, hp⟩ : ∃ p : (RatFunc K)[X], p = X ^ 2 - C (algebraMap K[X] (RatFunc K) g) :=
    ⟨_, rfl⟩
  have hirr : Irreducible p := hp ▸ X_pow_sub_C_irreducible_of_prime Nat.prime_two
    (ratfunc_sq_ne_cubic g hg)
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hp0 : p ≠ 0 := hirr.ne_zero
  have hinj : Function.Injective (algebraMap (RatFunc K) (AdjoinRoot p)) :=
    (algebraMap (RatFunc K) (AdjoinRoot p)).injective
  obtain ⟨x, hxd⟩ : ∃ x : AdjoinRoot p, x = algebraMap (RatFunc K) (AdjoinRoot p) RatFunc.X :=
    ⟨_, rfl⟩
  have hx : Transcendental K x := by
    rw [hxd]
    exact (transcendental_algebraMap_iff hinj).2 RatFunc.transcendental_X
  have hPolyBound4 : ∀ q : K[X], algebraMap (RatFunc K) (AdjoinRoot p) (algebraMap K[X] (RatFunc K) q)
      = aeval x q := by
    intro q
    rw [hxd, aeval_algebraMap_apply, aeval_ratfunc_X_eq_algebraMap]
  have hAux : ∀ r : RatFunc K, ((RatFunc.algEquivOfTranscendental x hx r : K⟮x⟯) : AdjoinRoot p)
      = algebraMap (RatFunc K) (AdjoinRoot p) r := by
    intro r
    rw [RatFunc.algEquivOfTranscendental_apply]
    conv_rhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, hPolyBound4, hPolyBound4]
  refine ⟨AdjoinRoot p, inferInstance, inferInstance, x, AdjoinRoot.root p, hx, ?_, ?_, ?_⟩
  · suffices hz : ∀ z, z ∈ K⟮x, AdjoinRoot.root p⟯ from eq_top_iff.2 fun z _ => hz z
    intro z
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    induction q using Polynomial.induction_on' with
    | add hFirstProduct hSecondProduct h1 h2 =>
      rw [map_add]
      exact add_mem h1 h2
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      refine mul_mem ?_ (pow_mem (subset_adjoin K _ (by simp)) _)
      have hm : AdjoinRoot.of p a ∈ K⟮x⟯ := by
        rw [← AdjoinRoot.algebraMap_eq, ← hAux a]
        exact SetLike.coe_mem _
      exact adjoin.mono K _ _ (by simp) hm
  · have e2 : aeval (AdjoinRoot.root p) (X ^ 2 - C (algebraMap K[X] (RatFunc K) g)) = 0 := by
      rw [AdjoinRoot.aeval_eq, ← hp, AdjoinRoot.mk_self]
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, hPolyBound4] at e2
    exact e2
  · have hr : finrank (RatFunc K) (AdjoinRoot p) = 2 := by
      rw [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim, hp,
        natDegree_X_pow_sub_C]
    rw [← hr]
    exact (Algebra.finrank_eq_of_equiv_equiv (RatFunc.algEquivOfTranscendental x hx).toRingEquiv
      (RingEquiv.refl _) (RingHom.ext fun r => hAux r)).symm

theorem exists_adjoin_simple_embedding {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (t : L) (ht : Transcendental k t) (X : F)
    (hX : Transcendental K X) :
    ∃ φ : k⟮t⟯ →+* F, (∀ c, φ (algebraMap k k⟮t⟯ c) = algebraMap K F (e c)) ∧
      φ (AdjoinSimple.gen k t) = X := by
  let g : k[X] →+* F := eval₂RingHom ((algebraMap K F).comp e) X
  have hg : ∀ P : k[X], g P = aeval X (P.map e) := by
    intro P
    simp only [g, coe_eval₂RingHom, aeval_def, eval₂_map]
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    rw [hg] at hP
    have h0 : P.map e = 0 := (transcendental_iff_injective.1 hX).eq_iff.1 (by rw [hP, map_zero])
    exact (Polynomial.map_eq_zero_iff e.injective).1 h0
  refine ⟨(IsFractionRing.lift (K := RatFunc k) hinj).comp
    (RatFunc.algEquivOfTranscendental t ht).symm.toRingEquiv.toRingHom, ?_, ?_⟩
  · intro c
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), IsFractionRing.lift_algebraMap, hg]
    simp
  · simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_ringEquiv,
      RatFunc.algEquivOfTranscendental_symm_gen]
    rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap, hg]
    simp

theorem exists_quadratic_field_embedding {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (f : k[X]) (t y : L) (X Y : F) (h : QuadraticPolynomialModel f t y)
    (h' : QuadraticPolynomialModel (f.map e) X Y) :
    ∃ j : L →+* F, (∀ c, j (algebraMap k L c) = algebraMap K F (e c)) ∧ j t = X ∧ j y = Y := by
  obtain ⟨ht, hgen, hyf, hdeg⟩ := h
  obtain ⟨φ, hφc, hφt⟩ := exists_adjoin_simple_embedding e t ht X h'.1
  let _ : Algebra k⟮t⟯ F := φ.toAlgebra
  have hfin : FiniteDimensional k⟮t⟯ L := Module.finite_of_finrank_eq_succ hdeg
  have hyi : IsIntegral k⟮t⟯ y := IsIntegral.of_finite k⟮t⟯ y
  have htop : k⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]
  let pb := (IntermediateField.adjoin.powerBasis hyi).map
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have hpb : pb.gen = y := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  let exists_finite_type_of_affine : k⟮t⟯ := aeval (AdjoinSimple.gen k t) f
  have hq : minpoly k⟮t⟯ y = Polynomial.X ^ 2 - C exists_finite_type_of_affine := by
    have hm : (Polynomial.X ^ 2 - C exists_finite_type_of_affine : k⟮t⟯[X]).Monic := by
      apply Polynomial.monic_X_pow_sub_C
      norm_num
    have hRoot5 : aeval y (Polynomial.X ^ 2 - C exists_finite_type_of_affine : k⟮t⟯[X]) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, exists_finite_type_of_affine]
      rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hyf, sub_self]
    have hd : (minpoly k⟮t⟯ y).natDegree = 2 := by
      rw [← IntermediateField.adjoin.finrank hyi, htop, IntermediateField.finrank_top', hdeg]
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyi) hm
      (minpoly.dvd _ _ hRoot5) ?_).symm
    rw [hd, Polynomial.natDegree_X_pow_sub_C]
  have hY : aeval Y (minpoly k⟮t⟯ pb.gen) = 0 := by
    rw [hpb, hq]
    simp only [map_sub, map_pow, aeval_X, aeval_C, RingHom.algebraMap_toAlgebra, exists_finite_type_of_affine]
    rw [map_aeval_eq_aeval_map4 e φ hφc, hφt, h'.2.2.1, sub_self]
  refine ⟨(pb.lift Y hY).toRingHom, ?_, ?_, ?_⟩
  · intro c
    rw [IsScalarTower.algebraMap_apply k k⟮t⟯ L]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      RingHom.algebraMap_toAlgebra, hφc]
  · have h1 : (pb.lift Y hY) (algebraMap k⟮t⟯ L (AdjoinSimple.gen k t)) = X := by
      rw [AlgHom.commutes, RingHom.algebraMap_toAlgebra, hφt]
    rw [AdjoinSimple.algebraMap_gen] at h1
    exact h1
  · have : y = pb.gen := hpb.symm
    rw [this]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerBasis.lift_gen]

def evalQuotientDerivative {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K) (a b : k[X]) : K :=
  (aeval τ (derivative a) * aeval τ b - aeval τ a * aeval τ (derivative b)) / aeval τ b ^ 2

theorem eval_quotient_derivative_congr {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K)
    (hτ : Transcendental k τ) (a b c e : k[X]) (hb : aeval τ b ≠ 0) (he : aeval τ e ≠ 0)
    (h : aeval τ a / aeval τ b = aeval τ c / aeval τ e) :
    evalQuotientDerivative τ a b = evalQuotientDerivative τ c e := by
  have hinj : Function.Injective (aeval τ : k[X] →ₐ[k] K) := transcendental_iff_injective.1 hτ
  have h1 : a * e = c * b := by
    apply hinj
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hb he).1 h
  have h2 := congrArg (fun p => aeval τ p) (congrArg derivative h1)
  simp only [derivative_mul, map_add, map_mul] at h2
  have hFirst := congrArg (fun p => aeval τ p) h1
  simp only [map_mul] at hFirst
  unfold evalQuotientDerivative
  rw [div_eq_div_iff (pow_ne_zero _ hb) (pow_ne_zero _ he)]
  linear_combination (aeval τ b * aeval τ e) * h2 -
    (aeval τ (derivative b) * aeval τ e + aeval τ b * aeval τ (derivative e)) * hFirst

theorem eval_quotient_derivative_mul {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K)
    (a b c e : k[X]) (hb : aeval τ b ≠ 0) (he : aeval τ e ≠ 0) :
    evalQuotientDerivative τ (a * c) (b * e) = aeval τ a / aeval τ b * evalQuotientDerivative τ c e +
      aeval τ c / aeval τ e * evalQuotientDerivative τ a b := by
  unfold evalQuotientDerivative
  simp only [derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem eval_quotient_derivative_add {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K)
    (a b c e : k[X]) (hb : aeval τ b ≠ 0) (he : aeval τ e ≠ 0) :
    evalQuotientDerivative τ (a * e + c * b) (b * e) = evalQuotientDerivative τ a b + evalQuotientDerivative τ c e := by
  unfold evalQuotientDerivative
  simp only [derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem exists_derivation_of_quotient_repr {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K)
    (hτ : Transcendental k τ)
    (hrep : ∀ g : K, ∃ r s : k[X], aeval τ s ≠ 0 ∧ g = aeval τ r / aeval τ s) :
    ∃ d : Derivation k K K, d τ = 1 := by
  choose r s hs hg using hrep
  have key : ∀ g (a b : k[X]), aeval τ b ≠ 0 → g = aeval τ a / aeval τ b →
      evalQuotientDerivative τ (r g) (s g) = evalQuotientDerivative τ a b := fun g a b hb hgRelation =>
    eval_quotient_derivative_congr τ hτ _ _ _ _ (hs g) hb ((hg g).symm.trans hgRelation)
  let dl : K →ₗ[k] K :=
    { toFun := fun g => evalQuotientDerivative τ (r g) (s g)
      map_add' := by
        intro g1 g2
        change evalQuotientDerivative τ (r (g1 + g2)) (s (g1 + g2)) =
          evalQuotientDerivative τ (r g1) (s g1) + evalQuotientDerivative τ (r g2) (s g2)
        have h1 := hs g1
        have h2 := hs g2
        rw [key (g1 + g2) (r g1 * s g2 + r g2 * s g1) (s g1 * s g2)
          (by rw [map_mul]; exact mul_ne_zero h1 h2)
          (by conv_lhs => rw [hg g1, hg g2]
              simp only [map_add, map_mul]
              field_simp),
          eval_quotient_derivative_add τ _ _ _ _ h1 h2]
      map_smul' := by
        intro c g
        change evalQuotientDerivative τ (r (c • g)) (s (c • g)) = c • evalQuotientDerivative τ (r g) (s g)
        have h1 := hs g
        rw [key (c • g) (C c * r g) (s g) h1
          (by conv_lhs => rw [Algebra.smul_def, hg g]
              rw [map_mul, aeval_C]
              ring)]
        unfold evalQuotientDerivative
        simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, aeval_C,
          Algebra.smul_def]
        field_simp }
  refine ⟨Derivation.mk' dl ?_, ?_⟩
  · intro g1 g2
    change evalQuotientDerivative τ (r (g1 * g2)) (s (g1 * g2)) =
      g1 • evalQuotientDerivative τ (r g2) (s g2) + g2 • evalQuotientDerivative τ (r g1) (s g1)
    rw [key (g1 * g2) (r g1 * r g2) (s g1 * s g2)
      (by rw [map_mul]; exact mul_ne_zero (hs g1) (hs g2))
      (by rw [map_mul, map_mul, mul_div_mul_comm, ← hg, ← hg]),
      eval_quotient_derivative_mul τ _ _ _ _ (hs g1) (hs g2), ← hg g1, ← hg g2, smul_eq_mul, smul_eq_mul]
  · change evalQuotientDerivative τ (r τ) (s τ) = 1
    rw [key τ X 1 (by simp) (by simp)]
    simp [evalQuotientDerivative]

theorem exists_derivation_gen_eq_one {k L : Type} [Field k] [Field L] [Algebra k L] (t : L)
    (ht : Transcendental k t) :
    ∃ d : Derivation k k⟮t⟯ k⟮t⟯, d (AdjoinSimple.gen k t) = 1 := by
  set τ := AdjoinSimple.gen k t
  have hMapEq12 : ∀ p : k[X], algebraMap k⟮t⟯ L (aeval τ p) = aeval t p := fun p => by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hinj := (algebraMap k⟮t⟯ L).injective
  refine exists_derivation_of_quotient_repr τ ?_ ?_
  · rw [transcendental_iff_injective] at ht ⊢
    intro p q hpq
    apply ht
    rw [← hMapEq12, ← hMapEq12, hpq]
  · intro g
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (g : L)).1 g.2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      apply hinj
      change (g : L) = _
      rw [hrs, hs, div_zero]
      simp
    · refine ⟨r, s, fun h0 => hs ?_, ?_⟩
      · rw [← hMapEq12, h0, map_zero]
      · apply hinj
        rw [map_div₀, hMapEq12, hMapEq12]
        exact hrs

theorem exists_quadratic_field_derivation {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] (f : k[X])
    (t y : L) (h : QuadraticPolynomialModel f t y) :
    ∃ E : Derivation k L L, E t = 2 * y ∧ E y = aeval t (derivative f) := by
  obtain ⟨d, hd⟩ := exists_derivation_gen_eq_one t h.1
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : FiniteDimensional k⟮t⟯ L := Module.finite_of_finrank_pos (by rw [h.2.2.2]; norm_num)
  let : Differential k⟮t⟯ := ⟨d.restrictScalars ℤ⟩
  let : Differential L := Differential.differentialFiniteDimensional k⟮t⟯ L
  have : DifferentialAlgebra k⟮t⟯ L := Differential.differentialAlgebraFiniteDimensional
  set D : Derivation ℤ L L := Differential.deriv
  have hEvalNe : ∀ a : k⟮t⟯, D (algebraMap k⟮t⟯ L a) = algebraMap k⟮t⟯ L (d a) := fun a =>
    DifferentialAlgebra.deriv_algebraMap a
  have hk : ∀ c : k, D (algebraMap k L c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply k k⟮t⟯ L, hEvalNe, d.map_algebraMap, map_zero]
  let D' : Derivation k L L := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, D.leibniz, hk, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def] }
    (fun a b => D.leibniz a b)
  have hDerivT2 : D' t = 1 := by
    change D t = 1
    rw [← AdjoinSimple.algebraMap_gen k t, hEvalNe, hd, map_one]
  have hy := congrArg D' h.2.2.1
  rw [Derivation.leibniz_pow, Derivation.map_aeval, hDerivT2] at hy
  refine ⟨(2 * y) • D', ?_, ?_⟩
  · rw [Derivation.smul_apply, hDerivT2, smul_eq_mul, mul_one]
  · rw [Derivation.smul_apply, smul_eq_mul]
    simp only [nsmul_eq_mul, smul_eq_mul, mul_one, Nat.cast_ofNat] at hy
    linear_combination hy

theorem derivations_commute_of_generators {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c)) (t y : L) (hgen : k⟮t, y⟯ = ⊤)
    (E : Derivation k L L) (D : Derivation K F F) (ht : D (j t) = j (E t))
    (hy : D (j y) = j (E y)) : ∀ g, D (j g) = j (E g) := by
  let S : IntermediateField k L :=
    { carrier := {g | D (j g) = j (E g)}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, hb, map_add, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, Derivation.map_one_eq_zero, map_zero]
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_add, ha, hb, map_add, map_add]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
      algebraMap_mem' := by
        intro c
        simp only [Set.mem_ofPred_eq]
        rw [hj, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_inv₀, Derivation.leibniz_inv, Derivation.leibniz_inv, ha, smul_eq_mul,
          smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀] }
  have hle : k⟮t, y⟯ ≤ S := by
    rw [adjoin_le_iff]
    intro g hg
    rcases hg with rfl | hg
    · exact ht
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hy
  intro g
  exact hle (hgen ▸ IntermediateField.mem_top : g ∈ k⟮t, y⟯)

theorem y_not_mem_adjoin_x {K F : Type} [Field K] [Field F] [Algebra K F] (g : K[X]) (X Y : F)
    (h : QuadraticPolynomialModel g X Y) : Y ∉ K⟮X⟯ := by
  intro hY
  have h1 : (K⟮X⟯)⟮Y⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    exact ⟨⟨Y, hY⟩, rfl⟩
  have h2 : (K⟮X⟯)⟮Y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact h.2.1
  have h3 := IntermediateField.bot_eq_top_iff_finrank_eq_one.1 (h1.symm.trans h2)
  have h4 := h.2.2.2
  omega

theorem exists_linear_repr_in_y {k L : Type} [Field k] [Field L] [Algebra k L] (f : k[X]) (t y : L)
    (h : QuadraticPolynomialModel f t y) (g : L) : ∃ a b : k⟮t⟯, g = (a : L) + (b : L) * y := by
  have hy := y_not_mem_adjoin_x f t y h
  have hli : LinearIndependent k⟮t⟯ ![(1 : L), y] := by
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply, mul_one] at hsu
    have hu : u = 0 := by
      by_contra hu
      have hu' : (u : L) ≠ 0 := fun h0 => hu (by exact_mod_cast h0)
      apply hy
      have hyv : y = -((s : L) / (u : L)) := by
        field_simp
        linear_combination hsu
      rw [hyv]
      exact (k⟮t⟯).neg_mem ((k⟮t⟯).div_mem s.2 u.2)
    refine ⟨?_, hu⟩
    rw [hu] at hsu
    simpa using hsu
  have hfin : FiniteDimensional k⟮t⟯ L := FiniteDimensional.of_finrank_pos (by rw [h.2.2.2]; omega)
  have homogeneous_eq_span_variable_pow := hli.span_eq_top_of_card_eq_finrank' (by rw [h.2.2.2]; rfl)
  have hg : g ∈ Submodule.span k⟮t⟯ (Set.range ![(1 : L), y]) := by rw [homogeneous_eq_span_variable_pow]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).1 hg
  refine ⟨c 0, c 1, ?_⟩
  rw [← hc, Fin.sum_univ_two]
  simp [Algebra.smul_def]

theorem exists_quotient_repr_of_adjoin {k L : Type} [Field k] [Field L] [Algebra k L] (t : L) (a : k⟮t⟯) :
    ∃ r s : k[X], s ≠ 0 ∧ (a : L) = aeval t r / aeval t s := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (a : L)).1 a.2
  by_cases hs : s = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    rw [hrs, hs]
    simp
  · exact ⟨r, s, hs, hrs⟩

theorem exists_common_denominator_adjoin {k L : Type} [Field k] [Field L] [Algebra k L] (t : L)
    (ht : Transcendental k t) {n : ℕ} (a : Fin n → k⟮t⟯) :
    ∃ R : k[X], R ≠ 0 ∧ ∀ i, ∃ P : k[X], aeval t R * (a i : L) = aeval t P := by
  choose r s hs hrs using fun i => exists_quotient_repr_of_adjoin t (a i)
  refine ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => hs i, fun i => ?_⟩
  refine ⟨r i * ∏ l ∈ Finset.univ.erase i, s l, ?_⟩
  have hsi : aeval t (s i) ≠ 0 := fun h0 => hs i (transcendental_iff.1 ht _ h0)
  rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), hrs i, map_mul, map_mul]
  field_simp

theorem exists_common_denominator_quadratic {k L : Type} [Field k] [Field L] [Algebra k L] (f : k[X]) (t y : L)
    (h : QuadraticPolynomialModel f t y) {n : ℕ} (g : Fin n → L) :
    ∃ R : k[X], R ≠ 0 ∧ ∃ P Q : Fin n → k[X],
      ∀ i, aeval t R * g i = aeval t (P i) + aeval t (Q i) * y := by
  choose a b hab using fun i => exists_linear_repr_in_y f t y h (g i)
  obtain ⟨hSizeBound8, hR1, hP⟩ := exists_common_denominator_adjoin t h.1 a
  obtain ⟨hVolumeBound, hSqBound, hQ⟩ := exists_common_denominator_adjoin t h.1 b
  choose P hP using hP
  choose Q hQ using hQ
  refine ⟨hSizeBound8 * hVolumeBound, mul_ne_zero hR1 hSqBound, fun i => P i * hVolumeBound, fun i => Q i * hSizeBound8, fun i => ?_⟩
  rw [hab i, map_mul, map_mul, map_mul]
  linear_combination (aeval t hVolumeBound) * hP i + aeval t hSizeBound8 * y * hQ i

theorem polys_eq_zero_of_independent_coeffs {k K : Type} [Field k] [Field K] (e : k →+* K) (n : ℕ) (c : Fin n → K)
    (hc : ∀ a : Fin n → k, ∑ i, e (a i) * c i = 0 → a = 0) (P : Fin n → k[X])
    (hP : ∑ i, C (c i) * (P i).map e = 0) : P = 0 := by
  have hm : ∀ m, (fun i => (P i).coeff m) = 0 := by
    intro m
    apply hc
    have h1 := congrArg (fun p => coeff p m) hP
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  funext i
  ext m
  simpa using congrFun (hm m) i

theorem constants_independent_over_image {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (f : k[X]) (t y : L) (X Y : F) (h : QuadraticPolynomialModel f t y)
    (h' : QuadraticPolynomialModel (f.map e) X Y) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c)) (hjAux : j t = X) (hyAux5 : j y = Y)
    (n : ℕ) (c : Fin n → K) (hc : ∀ a : Fin n → k, ∑ i, e (a i) * c i = 0 → a = 0)
    (g : Fin n → L) (hs : ∑ i, algebraMap K F (c i) * j (g i) = 0) : g = 0 := by
  subst hjAux hyAux5
  obtain ⟨R, hR, P, Q, hPQ⟩ := exists_common_denominator_quadratic f t y h g
  have hAB : aeval (j t) (∑ i, C (c i) * (P i).map e) +
      aeval (j t) (∑ i, C (c i) * (Q i).map e) * j y = 0 := by
    have h0 : j (aeval t R) * ∑ i, algebraMap K F (c i) * j (g i) = 0 := by rw [hs, mul_zero]
    rw [← h0, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := congrArg j (hPQ i)
    simp only [map_mul, map_add] at hi
    simp only [map_mul, aeval_C]
    rw [← map_aeval_eq_aeval_map4 e j hj, ← map_aeval_eq_aeval_map4 e j hj]
    linear_combination -(algebraMap K F (c i)) * hi
  have hY := y_not_mem_adjoin_x (f.map e) (j t) (j y) h'
  have hB0 : aeval (j t) (∑ i, C (c i) * (Q i).map e) = 0 := by
    by_contra hB0
    apply hY
    rw [IntermediateField.mem_adjoin_simple_iff]
    refine ⟨-(∑ i, C (c i) * (P i).map e), ∑ i, C (c i) * (Q i).map e, ?_⟩
    rw [map_neg]
    field_simp
    linear_combination hAB
  have hNonneg : aeval (j t) (∑ i, C (c i) * (P i).map e) = 0 := by
    rw [hB0, zero_mul, add_zero] at hAB
    exact hAB
  have hP0 := polys_eq_zero_of_independent_coeffs e n c hc P (transcendental_iff.1 h'.1 _ hNonneg)
  have hQNonneg := polys_eq_zero_of_independent_coeffs e n c hc Q (transcendental_iff.1 h'.1 _ hB0)
  have hRBound : aeval t R ≠ 0 := fun h0 => hR (transcendental_iff.1 h.1 _ h0)
  funext i
  have hi := hPQ i
  rw [hP0, hQNonneg] at hi
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, mul_eq_zero] at hi
  exact hi.resolve_left hRBound

theorem one_excluded_of_linear_disjointness {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c))
    (hLogD : ∀ (n : ℕ) (c : Fin n → K), (∀ a : Fin n → k, ∑ i, e (a i) * c i = 0 → a = 0) →
      ∀ g : Fin n → L, ∑ i, algebraMap K F (c i) * j (g i) = 0 → g = 0)
    (O : ValuationSubring L) (hO : ∀ c : k, algebraMap k L c ∈ O) :
    ∀ (n : ℕ) (c : Fin n → K) (m : Fin n → L), (∀ i, O.valuation (m i) < 1) →
      ∑ i, algebraMap K F (c i) * j (m i) ≠ 1 := by
  have hc1 : ∀ x : k, O.valuation (algebraMap k L x) ≤ 1 :=
    fun x => (O.valuation_le_one_iff _).2 (hO x)
  have hExpFactor : ∀ (x : k) (y : L), O.valuation y < 1 → O.valuation (algebraMap k L x * y) < 1 :=
    fun x y hy => by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc1 x)) hy
  intro n
  induction n with
  | zero => intro c m _; simp
  | succ n ih =>
    intro c m hm hsum
    have hOneLe : ∃ a : Fin (n + 2) → k,
        ∑ i, e (a i) * (Fin.cons 1 c : Fin (n + 2) → K) i = 0 ∧ a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 := hLogD (n + 2) (Fin.cons 1 c) hcon (Fin.cons (-1) m) (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, map_one, map_neg, one_mul, hsum]
        ring)
      have h1 := congrFun h0 0
      simp at h1
    obtain ⟨a, ha, ha0⟩ := hOneLe
    rw [Fin.sum_univ_succ] at ha
    simp only [Fin.cons_zero, Fin.cons_succ, mul_one] at ha
    obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), a p.succ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp only [hcon, map_zero, zero_mul, Finset.sum_const_zero, add_zero, map_eq_zero] at ha
      apply ha0
      ext i
      induction i using Fin.cases with
      | zero => simp [ha]
      | succ i => simp [hcon i]
    rw [Fin.sum_univ_succAbove _ p] at ha
    rw [Fin.sum_univ_succAbove _ p] at hsum
    set r := a p.succ with hr
    obtain ⟨u, huDef⟩ : ∃ u : L, u = 1 + algebraMap k L (a 0 / r) * m p := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : Fin n → L,
        ∀ i, x i = m (p.succAbove i) - algebraMap k L (a (p.succAbove i).succ / r) * m p :=
      ⟨_, fun _ => rfl⟩
    have hu : O.valuation u = 1 := by
      rw [huDef]
      exact O.valuation.map_one_add_of_lt (hExpFactor _ _ (hm p))
    have hu0 : u ≠ 0 := fun h => by
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have preliminary_input_proof : algebraMap K F (e r) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hp)
    have hRadius : algebraMap K F (e r) * (algebraMap K F (e r))⁻¹ = 1 := mul_inv_cancel₀ preliminary_input_proof
    have ha' := congrArg (algebraMap K F) ha
    simp only [map_add, map_mul, map_sum, map_zero] at ha'
    have hs : ∑ i, algebraMap K F (c (p.succAbove i)) * j (x i) =
        ∑ i, algebraMap K F (c (p.succAbove i)) * j (m (p.succAbove i)) -
          (∑ i, algebraMap K F (e (a (p.succAbove i).succ)) * algebraMap K F (c (p.succAbove i)))
            * j (m p) / algebraMap K F (e r) := by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx, map_sub, map_mul, hj, map_div₀, map_div₀]
      ring
    have hAux : j u = ∑ i, algebraMap K F (c (p.succAbove i)) * j (x i) := by
      rw [hs, huDef, map_add, map_one, map_mul, hj, map_div₀, map_div₀]
      linear_combination (j (m p) / algebraMap K F (e r)) * ha' - hsum
        - (algebraMap K F (c p) * j (m p)) * hRadius
    have hUnitAux : j u ≠ 0 := (_root_.map_ne_zero j).2 hu0
    refine ih (fun i => c (p.succAbove i)) (fun i => x i / u) (fun i => ?_) ?_
    · rw [Valuation.map_div, hu, div_one, hx]
      exact Valuation.map_sub_lt _ (hm _) (hExpFactor _ _ (hm p))
    · simp only [map_div₀, mul_div_assoc']
      rw [← Finset.sum_div, ← hAux, div_self hUnitAux]

theorem sum_constants_mul_small_ne_one {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c))
    (hLogD : ∀ (n : ℕ) (c : Fin n → K), (∀ a : Fin n → k, ∑ i, e (a i) * c i = 0 → a = 0) →
      ∀ g : Fin n → L, ∑ i, algebraMap K F (c i) * j (g i) = 0 → g = 0)
    (O : ValuationSubring L) (hO : ∀ c : k, algebraMap k L c ∈ O)
    (n : ℕ) (c : Fin n → K) (m : Fin n → L) (hm : ∀ i, O.valuation (m i) < 1) :
    ∑ i, algebraMap K F (c i) * j (m i) ≠ 1 := by
  exact one_excluded_of_linear_disjointness e j hj hLogD O hO n c m hm

theorem mul_mem_span_of_small_elements {K L F : Type} [Field K] [Field L] [Field F] [Algebra K F]
    (j : L →+* F) (O : ValuationSubring L) (a : F)
    (ha : a ∈ Subring.closure (Set.range (algebraMap K F) ∪ j '' O)) (x : F)
    (hx : x ∈ Submodule.span K (j '' {m | O.valuation m < 1})) :
    a * x ∈ Submodule.span K (j '' {m | O.valuation m < 1}) := by
  induction ha using Subring.closure_induction generalizing x with
  | mem y hy =>
    rcases hy with ⟨c, rfl⟩ | ⟨o, ho, rfl⟩
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ c hx
    · induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨m, hm, rfl⟩ := hz
        refine Submodule.subset_span ⟨o * m, ?_, by rw [map_mul]⟩
        change O.valuation (o * m) < 1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff o).2 ho)) hm
      | zero => simp
      | add z w _ _ hz hw => rw [mul_add]; exact Submodule.add_mem _ hz hw
      | smul c z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz
  | zero => simp
  | one => simpa using hx
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ (ha x hx) (hb x hx)
  | neg a _ ha => rw [neg_mul]; exact Submodule.neg_mem _ (ha x hx)
  | mul a b _ _ ha hb => rw [mul_assoc]; exact ha _ (hb x hx)

theorem exists_valuation_extension_of_ne_one {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c)) (O : ValuationSubring L)
    (h1 : ∀ (n : ℕ) (c : Fin n → K) (m : Fin n → L), (∀ i, O.valuation (m i) < 1) →
      ∑ i, algebraMap K F (c i) * j (m i) ≠ 1) :
    ∃ V : ValuationSubring F, (∀ c : K, algebraMap K F c ∈ V) ∧ ∀ g, j g ∈ V ↔ g ∈ O := by
  classical
  set A := Subring.closure (Set.range (algebraMap K F) ∪ j '' O) with hA
  set T := Submodule.span K (j '' {m | O.valuation m < 1}) with hT
  let I : Ideal A := Ideal.span {a : A | ∃ m, O.valuation m < 1 ∧ (a : F) = j m}
  have hValMem2 : ∀ o ∈ O, j o ∈ A := fun o ho => Subring.subset_closure (Or.inr ⟨o, ho, rfl⟩)
  have hIdealLe3 : ∀ y ∈ I, (y : F) ∈ T := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, hm, hz⟩ := hz
      rw [hz]
      exact Submodule.subset_span ⟨m, hm, rfl⟩
    | zero => simp
    | add z w _ _ hz hw => rw [Subring.coe_add]; exact Submodule.add_mem _ hz hw
    | smul r z _ hz =>
      rw [smul_eq_mul, Subring.coe_mul]
      exact mul_mem_span_of_small_elements j O r r.2 z hz
  have hI : I ≠ ⊤ := by
    intro htop
    have hOneLeTPow : (1 : F) ∈ T := by
      have := hIdealLe3 1 (htop ▸ Submodule.mem_top)
      simpa using this
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hOneLeTPow
    choose m hm hjm using fun i => (g i).2
    apply h1 n c m hm
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, hjm]
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨B, fun c => hAB (Subring.subset_closure (Or.inl ⟨c, rfl⟩)),
    fun g => ⟨fun hg => ?_, fun hg => hAB (hValMem2 g hg)⟩⟩
  by_contra hIntegralBound4
  have hWitness : 1 < O.valuation g := not_le.1 (fun h => hIntegralBound4 ((O.valuation_le_one_iff g).1 h))
  have hg0 : g ≠ 0 := fun h => hIntegralBound4 (h ▸ O.zero_mem)
  have hNormLe : O.valuation g⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hWitness
  have hgi : g⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hNormLe.le
  have hmem : j g⁻¹ ∈ B.nonunits :=
    hIB ⟨⟨j g⁻¹, hValMem2 _ hgi⟩, Ideal.subset_span ⟨g⁻¹, hNormLe, rfl⟩, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hmem
  have h2 := (B.valuation_le_one_iff (j g)).2 hg
  have h3 : B.valuation (j g⁻¹ * j g) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) hmem
  rw [← map_mul, inv_mul_cancel₀ hg0, map_one, map_one] at h3
  exact lt_irrefl _ h3

theorem aeval_mem_valuation_subring10 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht : t ∈ P)
    (p : k[X]) : aeval t p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hk a) (pow_mem ht n)

theorem valuation_constant_eq_one2 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {c : k} (hc : c ≠ 0) :
    P.valuation (algebraMap k L c) = 1 := by
  have h1 := (P.valuation_le_one_iff _).2 (hk c)
  have h2 := (P.valuation_le_one_iff _).2 (hk c⁻¹)
  have h0 : 0 < P.valuation (algebraMap k L c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem valuation_aeval_eq_one_of_coeff_zero2 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : p.coeff 0 ≠ 0) :
    P.valuation (aeval t p) = 1 := by
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := p)
  have hsplit : aeval t p = algebraMap k L (p.coeff 0) + t * aeval t r := by
    have e : p = C (p.coeff 0) + X * r := by rw [← hr]; ring
    conv_lhs => rw [e]
    simp
  have htP : t ∈ P := (P.valuation_le_one_iff _).1 ht.le
  have hr1 : P.valuation (aeval t r) ≤ 1 :=
    (P.valuation_le_one_iff _).2 (aeval_mem_valuation_subring10 P hk htP r)
  have hlt : P.valuation (t * aeval t r) < P.valuation (algebraMap k L (p.coeff 0)) := by
    rw [valuation_constant_eq_one2 P hk hp, map_mul]
    exact (mul_le_of_le_one_right' hr1).trans_lt ht
  rw [hsplit, Valuation.map_add_eq_of_lt_left _ hlt, valuation_constant_eq_one2 P hk hp]

theorem valuation_aeval_eq_pow2 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : aeval t p ≠ 0) :
    ∃ n : ℕ, P.valuation (aeval t p) = P.valuation t ^ n := by
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (by simp)
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  generalize rootMultiplicity 0 p = n at hq
  refine ⟨n, ?_⟩
  have hqPos2 : q.coeff 0 ≠ 0 := by
    intro h; apply hdvd; simpa [X_dvd_iff] using h
  rw [hq]
  simp only [map_mul, map_pow, aeval_X, map_zero, sub_zero]
  rw [valuation_aeval_eq_one_of_coeff_zero2 P hk ht q hqPos2, mul_one]

theorem valuation_adjoin_mul_pow_eq_pow2 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (a : L) (ha : a ∈ k⟮t⟯) (ha0 : a ≠ 0) :
    ∃ m n : ℕ, P.valuation a * P.valuation t ^ m = P.valuation t ^ n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  have hs : aeval t s ≠ 0 := by intro h; apply ha0; rw [h, div_zero]
  have hr : aeval t r ≠ 0 := by intro h; apply ha0; rw [h, zero_div]
  obtain ⟨m, hm⟩ := valuation_aeval_eq_pow2 P hk ht s hs
  obtain ⟨n, hn⟩ := valuation_aeval_eq_pow2 P hk ht r hr
  refine ⟨m, n, ?_⟩
  rw [← hm, ← hn, ← map_mul, div_mul_cancel₀ _ hs]

theorem sum_ne_zero_of_distinct_valuations {L : Type} [Field L] (P : ValuationSubring L) {ι : Type}
    [Fintype ι] (y : ι → L) (hy : ∃ i, y i ≠ 0)
    (hd : ∀ i j, i ≠ j → y i ≠ 0 → y j ≠ 0 → P.valuation (y i) ≠ P.valuation (y j)) :
    ∑ i, y i ≠ 0 := by
  obtain ⟨i0, hiBound3⟩ := hy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => P.valuation (y i))
    ⟨i0, Finset.mem_univ _⟩
  have hyi : y i ≠ 0 := by
    intro h
    have := hi i0 (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact hiBound3 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hpos : 0 < P.valuation (y i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hyi)
  have hlt : P.valuation (∑ j ∈ Finset.univ.erase i, y j) < P.valuation (y i) := by
    apply Valuation.map_sum_lt _ hpos.ne'
    intro j hj
    rcases eq_or_ne (y j) 0 with h | h
    · rw [h, map_zero]; exact hpos
    · exact lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hd j i (Finset.ne_of_mem_erase hj) h hyi)
  intro h
  have e := Valuation.map_add_eq_of_lt_left P.valuation hlt
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), h, map_zero] at e
  exact hyi ((Valuation.zero_iff _).1 e.symm)

theorem exists_pair_equal_values_mod_powers {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (x : Fin (finrank k⟮t⟯ L + 1) → L)
    (hx : ∀ i, x i ≠ 0) : ∃ i j, i ≠ j ∧ ∃ m n : ℕ,
      P.valuation (x i) * P.valuation t ^ m = P.valuation (x j) * P.valuation t ^ n := by
  by_contra hcon
  push Not at hcon
  set v := P.valuation with hWitness
  have hli : LinearIndependent k⟮t⟯ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hNonzero
    push Not at hNonzero
    apply sum_ne_zero_of_distinct_valuations P (fun i => (g i : L) * x i)
    · obtain ⟨i, hi⟩ := hNonzero
      exact ⟨i, mul_ne_zero (by simpa using hi) (hx i)⟩
    · intro i j hij hyi hyAux6 heq
      have hgi : (g i : L) ≠ 0 := left_ne_zero_of_mul hyi
      have hGMul : (g j : L) ≠ 0 := left_ne_zero_of_mul hyAux6
      obtain ⟨m768693, secondFactor, hi⟩ := valuation_adjoin_mul_pow_eq_pow2 P hk ht _ (g i).2 hgi
      obtain ⟨metric_and_inverse_scale_bounds, hLow5, hj⟩ := valuation_adjoin_mul_pow_eq_pow2 P hk ht _ (g j).2 hGMul
      rw [map_mul, map_mul] at heq
      apply hcon i j hij (secondFactor + metric_and_inverse_scale_bounds) (hLow5 + m768693)
      calc v (x i) * v t ^ (secondFactor + metric_and_inverse_scale_bounds)
          = v (x i) * (v (g i : L) * v t ^ m768693) * v t ^ metric_and_inverse_scale_bounds := by rw [hi, pow_add, mul_assoc]
        _ = (v (g i : L) * v (x i)) * (v t ^ m768693 * v t ^ metric_and_inverse_scale_bounds) := by ac_rfl
        _ = (v (g j : L) * v (x j)) * (v t ^ m768693 * v t ^ metric_and_inverse_scale_bounds) := by rw [heq]
        _ = v (x j) * (v (g j : L) * v t ^ metric_and_inverse_scale_bounds) * v t ^ m768693 := by ac_rfl
        _ = v (x j) * v t ^ (hLow5 + m768693) := by rw [hj, pow_add, mul_assoc]
    · exact hg
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem mul_pow_lt_of_exponent_lt2 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (hGamma2 : γ ≤ 1) (ha : γ ≤ a) (hb1 : b < 1) {m n : ℕ} (hmn : m < n) :
    b * γ ^ n < a * γ ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hd : γ ^ (d + 1) ≤ γ := by
    calc γ ^ (d + 1) = γ ^ d * γ := pow_succ _ _
      _ ≤ 1 * γ := mul_le_mul_left (pow_le_one' hGamma2 d) γ
      _ = γ := one_mul γ
  have h1 : b * γ ^ (d + 1) < a := by
    calc b * γ ^ (d + 1) < 1 * γ ^ (d + 1) := mul_lt_mul_of_pos_right hb1 (pow_pos hγ _)
      _ = γ ^ (d + 1) := one_mul _
      _ ≤ a := hd.trans ha
  rw [show m + d + 1 = (d + 1) + m by omega, pow_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h1 (pow_pos hγ m)

theorem eq_of_mul_pow_eq_in_interval {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (ha : γ ≤ a) (hb : γ ≤ b) (hA7 : a < 1) (hb1 : b < 1) {m n : ℕ}
    (h : a * γ ^ m = b * γ ^ n) : a = b := by
  have hGamma2 : γ ≤ 1 := ha.trans hA7.le
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd h (ne_of_gt (mul_pow_lt_of_exponent_lt2 hγ hGamma2 ha hb1 hmn))
  · exact mul_right_cancel₀ (pow_ne_zero _ hγ.ne') h
  · exact absurd h (ne_of_lt (mul_pow_lt_of_exponent_lt2 hγ hGamma2 hb hA7 hmn))

theorem exists_pow_le_of_power_relation2 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ c : Γ}
    (hγ : 0 < γ) (hGamma2 : γ ≤ 1) (hc : 0 < c) (hc1 : c < 1) {i j m n : ℕ} (hij : i < j)
    (h : c ^ i * γ ^ m = c ^ j * γ ^ n) : ∃ N : ℕ, γ ^ N ≤ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h' : γ ^ m = c ^ (d + 1) * γ ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero i hc.ne')
    rw [h, show i + d + 1 = i + (d + 1) by omega, pow_add, mul_assoc]
  have hle : γ ^ m ≤ c * γ ^ n := by
    rw [h']
    have hcd : c ^ (d + 1) ≤ c := by
      calc c ^ (d + 1) = c ^ d * c := pow_succ _ _
        _ ≤ 1 * c := mul_le_mul_left (pow_le_one' hc1.le d) c
        _ = c := one_mul c
    exact mul_le_mul_left hcd _
  rcases le_or_gt n m with hnm | hnm
  · refine ⟨m - n, ?_⟩
    have e : γ ^ m = γ ^ (m - n) * γ ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
    rw [e] at hle
    exact le_of_mul_le_mul_right hle (pow_pos hγ n)
  · exfalso
    have h1 : c * γ ^ n < γ ^ n := by
      calc c * γ ^ n < 1 * γ ^ n := mul_lt_mul_of_pos_right hc1 (pow_pos hγ n)
        _ = γ ^ n := one_mul _
    have h2 : γ ^ n ≤ γ ^ m := pow_le_pow_right_of_le_one' hGamma2 hnm.le
    exact absurd (hle.trans_lt h1) (not_lt.2 h2)

theorem exists_valuation_pow_le_of_finite_dim {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (hPos12 : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (f : L) (hfNeZero2 : f ≠ 0)
    (hf : P.valuation f < 1) : ∃ N : ℕ, P.valuation t ^ N ≤ P.valuation f := by
  obtain ⟨i, j, hij, m, n, h⟩ :=
    exists_pair_equal_values_mod_powers P hk ht (fun i => f ^ (i : ℕ)) (fun i => pow_ne_zero _ hfNeZero2)
  simp only [map_pow] at h
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPos12)
  have hc : 0 < P.valuation f := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hfNeZero2)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
  · exact exists_pow_le_of_power_relation2 hγ ht.le hc hf hlt h
  · exact exists_pow_le_of_power_relation2 hγ ht.le hc hf hlt h.symm

theorem finite_valuation_interval {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (hPos12 : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] :
    {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  have homogeneous_eq_span_variable_pow : ∀ i : ℕ, ∃ f : L, P.valuation f = (e i : P.ValueGroup) := fun i => by
    obtain ⟨f, hf, -⟩ := (e i).2
    exact ⟨f, hf⟩
  choose f hf using homogeneous_eq_span_variable_pow
  have hmem : ∀ i, P.valuation t ≤ P.valuation (f i) ∧ P.valuation (f i) < 1 := fun i => by
    obtain ⟨_, _, h1, h2⟩ := (e i).2
    rw [hf]
    exact ⟨h1, h2⟩
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPos12)
  have hNonzero : ∀ i, f i ≠ 0 := fun i =>
    (Valuation.ne_zero_iff _).1 (hγ.trans_le (hmem i).1).ne'
  obtain ⟨i, j, hij, m, n, h⟩ :=
    exists_pair_equal_values_mod_powers P hk ht (fun i => f (i : ℕ)) (fun i => hNonzero i)
  apply hij
  apply Fin.val_injective
  apply e.injective
  apply Subtype.ext
  rw [← hf, ← hf]
  exact eq_of_mul_pow_eq_in_interval hγ (hmem i).1 (hmem j).1 (hmem i).2 (hmem j).2 h

theorem exists_pow_le_of_finite_interval2 {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hfin : {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite)
    (hPiNeZero : 0 < P.valuation π) (hPiValue : P.valuation π < 1) :
    ∃ M : ℕ, P.valuation π ^ M ≤ P.valuation t := by
  by_contra hcon
  push Not at hcon
  have hanti := pow_right_strictAnti₀ hPiNeZero hPiValue
  apply Set.infinite_range_of_injective (f := fun M : ℕ => P.valuation π ^ (M + 1))
    (hanti.injective.comp (add_left_injective 1))
  apply hfin.subset
  rintro _ ⟨M, rfl⟩
  refine ⟨π ^ (M + 1), map_pow _ _ _, (hcon _).le, ?_⟩
  have := hanti (Nat.succ_pos M)
  simpa using this

theorem valuation_eq_pow_of_maximal_value {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hPiTrans : P.valuation t ≤ P.valuation π) (hPiNeZero : 0 < P.valuation π)
    (hmax : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π) (K : ℕ) :
    ∀ f : L, P.valuation π ^ K ≤ P.valuation f → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
  induction K with
  | zero =>
    intro f h1 h2
    rw [pow_zero] at h1
    exact absurd h2 (not_lt.2 h1)
  | succ K ih =>
    intro f hK hf1
    by_cases hfπ : P.valuation π ≤ P.valuation f
    · exact ⟨1, by rw [pow_one]; exact le_antisymm (hmax f (hPiTrans.trans hfπ) hf1) hfπ⟩
    · push Not at hfπ
      have hPiNe : π ≠ 0 := (Valuation.ne_zero_iff _).1 hPiNeZero.ne'
      obtain ⟨n, hn⟩ := ih (f / π) (by rw [map_div₀, le_div_iff₀ hPiNeZero, ← pow_succ]; exact hK)
        (by rw [map_div₀, div_lt_one₀ hPiNeZero]; exact hfπ)
      refine ⟨n + 1, ?_⟩
      have e : f = f / π * π := (div_mul_cancel₀ f hPiNe).symm
      rw [e, map_mul, hn, pow_succ]

theorem finite_dimensional_change_parameter3 {k L : Type} [Field k] [Field L] [Algebra k L] (t0 : L)
    (hPos12 : Transcendental k t0) (hfin : FiniteDimensional k⟮t0⟯ L) (t : L)
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ L := by
  have : Algebra.IsAlgebraic k⟮t0⟯ L := Algebra.IsAlgebraic.of_finite k⟮t0⟯ L
  have halg : IsAlgebraic k⟮t⟯ t0 :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton hPos12 ht
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic t)))
  let fieldTX := IntermediateField.restrictScalars k k⟮t⟯⟮t0⟯
  let fieldXT := IntermediateField.restrictScalars k k⟮t0⟯⟮t⟯
  let : Algebra k⟮t⟯ fieldTX := k⟮t⟯⟮t0⟯.algebra
  let : Module k⟮t⟯ fieldTX := Algebra.toModule
  let : SMul k⟮t⟯ fieldTX := Algebra.toSMul
  let : Algebra k⟮t0⟯ fieldXT := k⟮t0⟯⟮t⟯.algebra
  let : Module k⟮t0⟯ fieldXT := Algebra.toModule
  let : SMul k⟮t0⟯ fieldXT := Algebra.toSMul
  have : FiniteDimensional k⟮t⟯ fieldTX :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional fieldTX L := by
    unfold fieldTX
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮t0⟯ fieldXT L := isScalarTower_mid' k⟮t0⟯⟮t⟯
    exact .right k⟮t0⟯ fieldXT L
  have : IsScalarTower k⟮t⟯ fieldTX L := isScalarTower_mid' k⟮t⟯⟮t0⟯
  exact .trans k⟮t⟯ fieldTX L

theorem exists_small_finite_parameter {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (g : K[X]) (X Y : F) (h : QuadraticPolynomialModel g X Y) (V : ValuationSubring F)
    (hV : ∀ c : K, algebraMap K F c ∈ V) (hNonzero : V ≠ ⊤) :
    ∃ t : F, t ≠ 0 ∧ V.valuation t < 1 ∧ FiniteDimensional K⟮t⟯ F := by
  obtain ⟨s, hs⟩ : ∃ s : F, s ∉ V := by
    by_contra hcon
    push Not at hcon
    exact hNonzero (top_unique fun x _ => hcon x)
  have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ V.zero_mem)
  have hlt : 1 < V.valuation s := by
    rw [← not_le, V.valuation_le_one_iff]
    exact hs
  have ht : Transcendental K s⁻¹ := by
    intro halg
    have hint : IsIntegral K s⁻¹ := halg.isIntegral
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K s⁻¹
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint))
    apply hs
    have e : s = algebraMap K F c⁻¹ := by rw [map_inv₀, hc, inv_inv]
    rw [e]
    exact hV _
  have hX : FiniteDimensional K⟮X⟯ F :=
    Module.finite_of_finrank_pos (by rw [h.2.2.2]; norm_num)
  refine ⟨s⁻¹, inv_ne_zero hs0, ?_, finite_dimensional_change_parameter3 X h.1 hX s⁻¹ ht⟩
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hlt

theorem exists_uniformizer {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (g : K[X]) (X Y : F) (h : QuadraticPolynomialModel g X Y) (V : ValuationSubring F)
    (hV : ∀ c : K, algebraMap K F c ∈ V) (hNonzero : V ≠ ⊤) :
    ∃ π : F, π ≠ 0 ∧ V.valuation π < 1 ∧
      ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1 := by
  obtain ⟨t, hPos12, ht, hfin⟩ := exists_small_finite_parameter g X Y h V hV hNonzero
  have hk : ∀ c : K, algebraMap K F c ∈ V := hV
  have hγ : 0 < V.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPos12)
  obtain ⟨a, ⟨π, hPiVanish, hPiTrans, hPiValue⟩, hmax⟩ := Set.exists_max_image _ id
    (finite_valuation_interval V hk hPos12 ht) ⟨V.valuation t, t, rfl, le_rfl, ht⟩
  subst hPiVanish
  have hPiNeZero : 0 < V.valuation π := hγ.trans_le hPiTrans
  have hMaximal : ∀ f : F, V.valuation t ≤ V.valuation f → V.valuation f < 1 →
      V.valuation f ≤ V.valuation π := fun f h1 h2 => hmax _ ⟨f, rfl, h1, h2⟩
  obtain ⟨M, hM⟩ := exists_pow_le_of_finite_interval2 V (finite_valuation_interval V hk hPos12 ht) hPiNeZero hPiValue
  have hLow4 : ∀ f : F, f ≠ 0 → V.valuation f < 1 →
      ∃ n : ℕ, V.valuation f = V.valuation π ^ n := by
    intro f hfNeZero2 hf1
    obtain ⟨N, hN⟩ := exists_valuation_pow_le_of_finite_dim V hk hPos12 ht f hfNeZero2 hf1
    apply valuation_eq_pow_of_maximal_value V hPiTrans hPiNeZero hMaximal (M * N) f _ hf1
    calc V.valuation π ^ (M * N) = (V.valuation π ^ M) ^ N := pow_mul _ _ _
      _ ≤ V.valuation t ^ N := pow_le_pow_left' hM N
      _ ≤ V.valuation f := hN
  refine ⟨π, (Valuation.ne_zero_iff _).1 hPiNeZero.ne', hPiValue, ?_⟩
  intro f hfNeZero2
  rcases lt_trichotomy (V.valuation f) 1 with h | h | h
  · obtain ⟨n, hn⟩ := hLow4 f hfNeZero2 h
    refine ⟨-(n : ℤ), ?_⟩
    rw [map_mul, map_zpow₀, hn, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hPiNeZero.ne')]
  · exact ⟨0, by rw [zpow_zero, mul_one, h]⟩
  · have hf' : V.valuation f⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    obtain ⟨n, hn⟩ := hLow4 f⁻¹ (inv_ne_zero hfNeZero2) hf'
    refine ⟨n, ?_⟩
    rw [map_inv₀] at hn
    rw [map_mul, map_zpow₀, zpow_natCast, ← hn, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hfNeZero2)]

def intToLex2 : ℤ →+ ℝ ×ₗ ℤ where
  toFun n := toLex ((0 : ℝ), n)
  map_zero' := rfl
  map_add' a b := by
    show ((0 : ℝ), a + b) = ((0 : ℝ), a) + ((0 : ℝ), b)
    simp

def discreteValueToLex : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative intToLex2)

theorem discrete_value_to_lex_exp (k : ℤ) :
    discreteValueToLex (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem strictMono_discrete_value_to_lex : StrictMono discreteValueToLex := by
  intro x y h
  rcases eq_or_ne y 0 with rfl | hy
  · exact absurd h (not_lt_zero)
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]; exact WithZero.zero_lt_coe _
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [WithZero.coe_lt_coe] at h
  simp only [discreteValueToLex, WithZero.map'_coe, WithZero.coe_lt_coe]
  show toLex ((0 : ℝ), Multiplicative.toAdd a) < toLex ((0 : ℝ), Multiplicative.toAdd b)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem monotone_discrete_value_to_lex : Monotone discreteValueToLex := strictMono_discrete_value_to_lex.monotone

theorem dim_discrete_value_to_lex (x : WithZero (Multiplicative ℤ)) : size2 (discreteValueToLex x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [size2]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  simp only [discreteValueToLex, WithZero.map'_coe]
  rw [size2, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem order_discrete_value_to_lex_exp (k : ℤ) : secondaryOrder (discreteValueToLex (WithZero.exp k)) = -k := by
  rw [discrete_value_to_lex_exp, secondaryOrder, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem discrete_value_to_lex_le_one_iff {x : WithZero (Multiplicative ℤ)} :
    discreteValueToLex x ≤ 1 ↔ x ≤ 1 := by
  rw [← map_one discreteValueToLex]; exact strictMono_discrete_value_to_lex.le_iff_le

def unitNormalizingExponent {F : Type} [Field F] (V : ValuationSubring F) (π : F)
    (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) (a : F) : ℤ :=
  if h : a = 0 then 0 else Classical.choose (hu a h)

theorem valuation_eq_pow_neg_unit_exponent {F : Type} [Field F] (V : ValuationSubring F) (π : F)
    (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) {a : F} (ha : a ≠ 0) :
    V.valuation a = V.valuation π ^ (-unitNormalizingExponent V π hu a) := by
  have h := Classical.choose_spec (hu a ha)
  rw [map_mul, map_zpow₀] at h
  rw [unitNormalizingExponent, dif_neg ha, zpow_neg]
  exact eq_inv_of_mul_eq_one_left h

theorem uniformizer_zpow_le_iff {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hPiNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (i k : ℤ) :
    V.valuation π ^ i ≤ V.valuation π ^ k ↔ k ≤ i :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPiNeZero)) hπ

theorem unit_exponent_eq_neg_of_value_eq_pow {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hPiNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1)
    {a : F} (ha : a ≠ 0) {k : ℤ} (hk : V.valuation a = V.valuation π ^ k) :
    unitNormalizingExponent V π hu a = -k := by
  rw [valuation_eq_pow_neg_unit_exponent V π hu ha] at hk
  have h1 := (uniformizer_zpow_le_iff V hPiNeZero hπ _ _).1 hk.le
  have h2 := (uniformizer_zpow_le_iff V hPiNeZero hπ _ _).1 hk.ge
  omega

theorem valuation_le_iff_unit_exponent_le {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hPiNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    V.valuation a ≤ V.valuation b ↔ unitNormalizingExponent V π hu a ≤ unitNormalizingExponent V π hu b := by
  rw [valuation_eq_pow_neg_unit_exponent V π hu ha, valuation_eq_pow_neg_unit_exponent V π hu hb, uniformizer_zpow_le_iff V hPiNeZero hπ]
  exact neg_le_neg_iff

theorem unit_exponent_one {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hPiNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) :
    unitNormalizingExponent V π hu 1 = 0 := by
  have h : V.valuation 1 = V.valuation π ^ (0 : ℤ) := by rw [map_one, zpow_zero]
  rw [unit_exponent_eq_neg_of_value_eq_pow V hPiNeZero hπ hu one_ne_zero h, neg_zero]

theorem unit_exponent_mul {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hPiNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    unitNormalizingExponent V π hu (a * b) = unitNormalizingExponent V π hu a + unitNormalizingExponent V π hu b := by
  have hg : V.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hPiNeZero
  have h : V.valuation (a * b) = V.valuation π ^
      (-unitNormalizingExponent V π hu a + -unitNormalizingExponent V π hu b) := by
    rw [map_mul, zpow_add₀ hg, ← valuation_eq_pow_neg_unit_exponent V π hu ha, ← valuation_eq_pow_neg_unit_exponent V π hu hb]
  rw [unit_exponent_eq_neg_of_value_eq_pow V hPiNeZero hπ hu (mul_ne_zero ha hb) h]
  omega

def discreteValue {F : Type} [Field F] (V : ValuationSubring F) (π : F)
    (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) (a : F) :
    WithZero (Multiplicative ℤ) :=
  if a = 0 then 0 else WithZero.exp (unitNormalizingExponent V π hu a)

def discreteValuation {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hPiNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) :
    Valuation F (WithZero (Multiplicative ℤ)) where
  toFun := discreteValue V π hu
  map_zero' := by simp [discreteValue]
  map_one' := by
    show discreteValue V π hu 1 = 1
    rw [discreteValue, if_neg one_ne_zero, unit_exponent_one V hPiNeZero hπ hu, WithZero.exp_zero]
  map_mul' a b := by
    show discreteValue V π hu (a * b) = discreteValue V π hu a * discreteValue V π hu b
    by_cases ha : a = 0
    · simp [discreteValue, ha]
    by_cases hb : b = 0
    · simp [discreteValue, hb]
    rw [discreteValue, discreteValue, discreteValue, if_neg (mul_ne_zero ha hb), if_neg ha,
      if_neg hb, unit_exponent_mul V hPiNeZero hπ hu ha hb, WithZero.exp_add]
  map_add_le_max' a b := by
    show discreteValue V π hu (a + b) ≤ max (discreteValue V π hu a) (discreteValue V π hu b)
    by_cases ha : a = 0
    · simp [discreteValue, ha]
    by_cases hb : b = 0
    · simp [discreteValue, hb]
    by_cases hab : a + b = 0
    · rw [discreteValue, if_pos hab]
      exact zero_le'
    rw [discreteValue, discreteValue, discreteValue, if_neg ha, if_neg hb, if_neg hab]
    rcases le_max_iff.1 (V.valuation.map_add a b) with h | h
    · exact le_max_of_le_left
        (WithZero.exp_le_exp.2 ((valuation_le_iff_unit_exponent_le V hPiNeZero hπ hu hab ha).1 h))
    · exact le_max_of_le_right
        (WithZero.exp_le_exp.2 ((valuation_le_iff_unit_exponent_le V hPiNeZero hπ hu hab hb).1 h))

theorem discrete_valuation_apply {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hPiNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1)
    (a : F) : discreteValuation V hPiNeZero hπ hu a = discreteValue V π hu a :=
  rfl

theorem exists_place_of_uniformizer {K F : Type} [Field K] [Field F] [Algebra K F] (V : ValuationSubring F)
    (hV : ∀ c : K, algebraMap K F c ∈ V) (π : F) (hPiNeZero : π ≠ 0) (hπ : V.valuation π < 1)
    (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) :
    ∃ u : Valuation F Γ, IsGeometricValuation K u ∧ ∀ a, u a ≤ 1 ↔ a ∈ V := by
  refine ⟨(discreteValuation V hPiNeZero hπ hu).map discreteValueToLex monotone_discrete_value_to_lex,
    ⟨fun g => ?_, fun c => ?_⟩, fun a => ?_⟩
  · rw [Valuation.map_apply]
    exact dim_discrete_value_to_lex _
  · rw [Valuation.map_apply, discrete_valuation_apply]
    by_cases hc : algebraMap K F c = 0
    · rw [discreteValue, if_pos hc, map_zero, secondaryOrder, dif_pos rfl]
    have hle : V.valuation (algebraMap K F c) ≤ 1 := (V.valuation_le_one_iff _).2 (hV c)
    have hinv : (V.valuation (algebraMap K F c))⁻¹ ≤ 1 := by
      rw [← map_inv₀, ← map_inv₀]
      exact (V.valuation_le_one_iff _).2 (hV c⁻¹)
    have hpos : 0 < V.valuation (algebraMap K F c) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
    have h1 : V.valuation (algebraMap K F c) = V.valuation π ^ (0 : ℤ) := by
      rw [zpow_zero]
      exact le_antisymm hle ((inv_le_one₀ hpos).1 hinv)
    rw [discreteValue, if_neg hc, unit_exponent_eq_neg_of_value_eq_pow V hPiNeZero hπ hu hc h1, order_discrete_value_to_lex_exp]
    simp
  · rw [Valuation.map_apply, discrete_value_to_lex_le_one_iff, discrete_valuation_apply,
      ← V.valuation_le_one_iff]
    by_cases ha : a = 0
    · simp [discreteValue, ha]
    have h := valuation_le_iff_unit_exponent_le V hPiNeZero hπ hu ha one_ne_zero
    rw [map_one, unit_exponent_one V hPiNeZero hπ hu] at h
    have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := WithZero.exp_zero.symm
    rw [discreteValue, if_neg ha, e0, WithZero.exp_le_exp, h]

theorem exists_theta_data_of_squarefree_cubic {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    (g : K[X]) (hsq : Squarefree g) (hg : g.natDegree = 3) (X Y : F) (h : QuadraticPolynomialModel g X Y)
    (D : Derivation K F F) (hD : D X = 2 * Y) :
    ∃ (W : WeierstrassCurve K) (x y : F), W.IsElliptic ∧ WeierstrassDifferentialModel W D x y := by
  set a := g.coeff 3 with haDef
  set b := g.coeff 2 with hbDef2
  set c := g.coeff 1 with hcDef
  set d := g.coeff 0 with hdDef
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have ha : a ≠ 0 := by
    rw [haDef, ← hg]
    exact leadingCoeff_ne_zero.2 hg0
  have hgAux2 : g = C a * Polynomial.X ^ 3 + C b * Polynomial.X ^ 2 + C c * Polynomial.X + C d := by
    conv_lhs => rw [g.as_sum_range' 4 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]
    ring
  let P : _root_.Cubic K := ⟨a, b, c, d⟩
  have hgPower : P.toPoly = g := by
    rw [hgAux2]
    rfl
  have hNodup2 : (_root_.Cubic.map (RingHom.id K) P).roots.Nodup := by
    rw [_root_.Cubic.map_roots, Polynomial.map_id, hgPower]
    exact nodup_roots (PerfectField.separable_iff_squarefree.2 hsq)
  have hdisc : P.discr ≠ 0 :=
    (_root_.Cubic.discr_ne_zero_iff_roots_nodup (φ := RingHom.id K) ha
      (IsAlgClosed.splits _)).2 hNodup2
  let W : WeierstrassCurve K := ⟨0, b, 0, a * c, a ^ 2 * d⟩
  have hΔ : W.Δ = 16 * a ^ 2 * P.discr := by
    simp only [W, P, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, _root_.Cubic.discr]
    ring
  have hW : W.IsElliptic := by
    refine ⟨IsUnit.mk0 _ ?_⟩
    rw [hΔ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hdisc
  have hY : Y ^ 2 = algebraMap K F a * X ^ 3 + algebraMap K F b * X ^ 2 +
      algebraMap K F c * X + algebraMap K F d := by
    rw [h.2.2.1, hgAux2]
    simp [aeval_def, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_X_pow]
  have haF : algebraMap K F a ≠ 0 := (_root_.map_ne_zero _).2 ha
  refine ⟨W, algebraMap K F a * X, algebraMap K F a * Y, hW, ?_, ?_, ?_, ?_⟩
  · simp only [W, map_zero, zero_mul, add_zero, map_mul, map_pow]
    linear_combination (algebraMap K F a) ^ 2 * hY
  · intro halg
    apply h.1
    have h1 : X = algebraMap K F a⁻¹ * (algebraMap K F a * X) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    rw [h1]
    exact (isAlgebraic_algebraMap _).mul halg
  · rw [eq_top_iff, ← h.2.1, adjoin_le_iff]
    have key : ∀ w : F, algebraMap K F a * w ∈ K⟮algebraMap K F a * X, algebraMap K F a * Y⟯ →
        w ∈ K⟮algebraMap K F a * X, algebraMap K F a * Y⟯ := by
      intro w hw
      have h2 := mul_mem (IntermediateField.algebraMap_mem _ a⁻¹) hw
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at h2
    intro z hz
    rcases hz with rfl | hz
    · exact key _ (subset_adjoin _ _ (by simp))
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact key _ (subset_adjoin _ _ (by simp))
  · simp only [W, map_zero, zero_mul, add_zero, Derivation.leibniz, Derivation.map_algebraMap,
      hD, smul_eq_mul]
    ring

theorem transfer_theta_data_of_j_eq {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (hj : W.j = W'.j)
    (D : Derivation K F F) (x y : F) (h : WeierstrassDifferentialModel W D x y) :
    ∃ (κ : K) (x' y' : F), κ ≠ 0 ∧ WeierstrassDifferentialModel W' (κ • D) x' y' := by
  obtain ⟨C, rfl⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W W' hj
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hinv : ((C.u⁻¹ : Kˣ) : K) = (C.u : K)⁻¹ := Units.val_inv_eq_inv_val _
  obtain ⟨x', hx⟩ : ∃ x' : F, x = algebraMap K F ((C.u : K) ^ 2) * x' + algebraMap K F C.r :=
    ⟨(x - algebraMap K F C.r) / algebraMap K F ((C.u : K) ^ 2), by
      have := (_root_.map_ne_zero (algebraMap K F)).2 (pow_ne_zero 2 hu)
      field_simp
      ring⟩
  obtain ⟨y', hy⟩ : ∃ y' : F, y = algebraMap K F ((C.u : K) ^ 3) * y' +
      algebraMap K F ((C.u : K) ^ 2 * C.s) * x' + algebraMap K F C.t :=
    ⟨(y - algebraMap K F ((C.u : K) ^ 2 * C.s) * x' - algebraMap K F C.t) /
      algebraMap K F ((C.u : K) ^ 3), by
      have := (_root_.map_ne_zero (algebraMap K F)).2 (pow_ne_zero 3 hu)
      field_simp
      ring⟩
  have hCoeff2 : D x = algebraMap K F ((C.u : K) ^ 2) * D x' := by
    rw [hx, D.map_add, D.map_algebraMap, add_zero, D.leibniz, D.map_algebraMap, smul_zero,
      add_zero, smul_eq_mul]
  refine ⟨(C.u : K)⁻¹, x', y', inv_ne_zero hu, ⟨?_, ?_, ?_, ?_⟩⟩
  · have h1 := h.eq
    rw [hx, hy] at h1
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, hinv, map_mul, map_pow, map_inv₀, map_add, map_sub,
      map_ofNat] at h1 ⊢
    field_simp
    linear_combination h1
  · intro halg
    apply h.free
    rw [hx]
    exact ((isAlgebraic_algebraMap _).mul halg).add (isAlgebraic_algebraMap _)
  · rw [eq_top_iff, ← h.gen, IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · rw [hx]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_pair_left K x' y')) (IntermediateField.algebraMap_mem _ _)
    · rw [hy]
      exact add_mem (add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_pair_right K x' y')) (mul_mem
          (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_pair_left K x' y')))
        (IntermediateField.algebraMap_mem _ _)
  · have h2 := h.field
    rw [hCoeff2, hx, hy] at h2
    rw [Derivation.smul_apply, Algebra.smul_def]
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃, hinv,
      map_mul, map_pow, map_inv₀, map_add, map_ofNat] at h2 ⊢
    field_simp
    linear_combination h2

end imported_model_of_transfer_hypothesis

theorem imported_model_of_transfer_hypothesis : WeierstrassModelTransferImplication := by
  intro hA
  unfold NormalizedWeierstrassModelTransfer PadicModelTransfer
  intro p _ k L _ _ _ _ e f t y hp3 hsq hdeg hD
  have hDegBound : (f.map e).natDegree = 3 := by rw [natDegree_map]; exact hdeg
  have hSqrtNonneg : Squarefree (f.map e) :=
    PerfectField.separable_iff_squarefree.1 ((PerfectField.separable_iff_squarefree.2 hsq).map)
  obtain ⟨F, _, _, X, Y, hF⟩ := ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.exists_cubic_function_field (PadicAlgCl p) (f.map e) hDegBound
  obtain ⟨j, hjc, hjAux, hyAux5⟩ := ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.exists_quadratic_field_embedding e f t y X Y hD hF
  obtain ⟨E, hLimit, hAdjoin5⟩ := ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.exists_quadratic_field_derivation f t y hD
  obtain ⟨D_one_pos, hDerivX4, hDerivY⟩ := ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.exists_quadratic_field_derivation (f.map e) X Y hF
  have hcomm : ∀ g, D_one_pos (j g) = j (E g) := by
    refine ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.derivations_commute_of_generators e j hjc t y hD.2.1 E D_one_pos ?_ ?_
    · rw [hjAux, hDerivX4, hLimit, map_mul, map_ofNat, hyAux5]
    · rw [hyAux5, hDerivY, hAdjoin5, ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.map_aeval_eq_aeval_map4 e j hjc, hjAux, derivative_map]
  obtain ⟨W, x1, one_le_y, hW, hOn⟩ :=
    ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.exists_theta_data_of_squarefree_cubic (f.map e) hSqrtNonneg hDegBound X Y hF D_one_pos hDerivX4
  obtain ⟨α, hT, hα⟩ := hA p W.j hp3
  have hPow27 : α ^ 3 - 27 ≠ 0 := by
    intro h0
    have h3 : α ^ 3 = 27 := sub_eq_zero.1 h0
    rw [h0, mul_zero, h3] at hα
    norm_num at hα
  have hW' : (ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.normalizedWeierstrassCurve α).IsElliptic :=
    ⟨by rw [ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.special_curve_discriminant]; exact hPow27.isUnit⟩
  have hJ3 : W.j = (ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.normalizedWeierstrassCurve α).j := by
    apply mul_right_cancel₀ hPow27
    rw [hα, ← ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.special_curve_discriminant, ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.j_mul_discriminant_eq_c4_cube,
      ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.special_curve_c4]
    ring
  obtain ⟨κ, x, y', hκ, hAlgebraicCondition⟩ :=
    ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.transfer_theta_data_of_j_eq W (ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.normalizedWeierstrassCurve α) hJ3 D_one_pos x1 one_le_y hOn
  refine ⟨F, inferInstance, inferInstance, κ • D_one_pos, j, κ, E,
    ⟨α, x, y', hT, ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.special_curve_data_of_theta_data hAlgebraicCondition⟩, hjc, hκ, ?_, ?_⟩
  · intro g
    rw [Derivation.smul_apply, hcomm, Algebra.smul_def]
  · intro O hO
    have hLogD := ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.constants_independent_over_image e f t y X Y hD hF j hjc hjAux hyAux5
    obtain ⟨V, hVK, hMemIff10⟩ := ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.exists_valuation_extension_of_ne_one e j hjc O
      (ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.sum_constants_mul_small_ne_one e j hjc hLogD O hO.1)
    obtain ⟨g, hg⟩ := ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.exists_not_mem_of_point hO hD.1
    have hNonzero : V ≠ ⊤ := by
      intro hV
      apply hg
      rw [← hMemIff10, hV]
      exact ValuationSubring.mem_top _
    obtain ⟨π, hPiNeZero, hPiValue, hPowEq11⟩ :=
      ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.exists_uniformizer (f.map e) X Y hF V hVK hNonzero
    obtain ⟨u, hu, huV⟩ := ArithmeticCore.PadicCubicGrowth.imported_model_of_transfer_hypothesis.exists_place_of_uniformizer V hVK π hPiNeZero hPiValue hPowEq11
    exact ⟨u, hu, fun g => (huV (j g)).trans (hMemIff10 g)⟩

end ArithmeticCore.PadicCubicGrowth
