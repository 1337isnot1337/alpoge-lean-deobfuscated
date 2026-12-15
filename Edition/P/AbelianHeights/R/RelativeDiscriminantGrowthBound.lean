/- Reading edition
Bounds the relative discriminant growth of a number field extension linearly in the height
of cone coordinates, using the tower formula, different-ideal norm bounds and root size
estimates.
-/

module
public import P.AbelianHeights.N.NumberFieldGeneratorHeightHypotheses
public import P.AbelianHeights.B.BoundedPrimitiveElementCombinations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module

private lemma log_discr_tower_formula (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] :
    Real.log |(discr L' : ℝ)| = finrank L L' * Real.log |(discr L : ℝ)| +
      Real.log (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ) := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L) L' (𝓞 L')
  have h1 : |(discr L' : ℝ)| = ((discr L').natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h2 : |(discr L : ℝ)| = ((discr L).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hD : ((discr L).natAbs : ℝ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero L)
  have hA : (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ) ≠ 0 := by
    intro h0
    have hNormZero : Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) = 0 := by exact_mod_cast h0
    have : (discr L').natAbs = 0 := by rw [h, hNormZero, zero_mul]
    exact discr_ne_zero L' (Int.natAbs_eq_zero.mp this)
  rw [h1, h2, h, Nat.cast_mul, Nat.cast_pow, Real.log_mul hA (pow_ne_zero _ hD), Real.log_pow]
  ring

private lemma different_norm_le_norm_derivative (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : 𝓞 L')
    (hx : IntermediateField.adjoin L {(x : L')} = ⊤) :
    (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ) ≤
      |Algebra.norm ℚ (Polynomial.aeval (x : L')
        (Polynomial.derivative (minpoly L (x : L'))))| := by
  have hxIntegral2 : IsIntegral (𝓞 L) x := IsIntegralClosure.isIntegral (𝓞 L) L' x
  have hxL : IsIntegral L (x : L') := Algebra.IsIntegral.isIntegral _
  have hadj : Algebra.adjoin L {algebraMap (𝓞 L') L' x} = ⊤ := by
    have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxL.isAlgebraic
    rw [hx, IntermediateField.top_toSubalgebra] at this
    exact this.symm
  set e : 𝓞 L' := Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 L) x)) with he
  have hmem : e ∈ differentIdeal (𝓞 L) (𝓞 L') :=
    aeval_derivative_mem_differentIdeal (𝓞 L) L L' x hadj
  have hcoe : (e : L') = Polynomial.aeval (x : L')
      (Polynomial.derivative (minpoly L (x : L'))) := by
    have : (x : L') = algebraMap (𝓞 L') L' x := rfl
    rw [this, minpoly.isIntegrallyClosed_eq_field_fractions L L' hxIntegral2, Polynomial.derivative_map,
      Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  have heNeZero : (e : L') ≠ 0 := by
    rw [hcoe]
    exact (Algebra.IsSeparable.isSeparable L (x : L')).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have he0 : e ≠ 0 := fun h0 => heNeZero (by rw [h0]; rfl)
  have hle : Ideal.span {e} ≤ differentIdeal (𝓞 L) (𝓞 L') :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton] at hdvd
  have hnz : (Algebra.norm ℤ e).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr ((Algebra.norm_ne_zero_iff).mpr he0)
  have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdvd
  have hnorm : ((Algebra.norm ℤ e : ℤ) : ℚ) = Algebra.norm ℚ (e : L') :=
    Algebra.coe_norm_int e
  calc (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ)
        ≤ ((Algebra.norm ℤ e).natAbs : ℝ) := by exact_mod_cast hle'
    _ = |((Algebra.norm ℚ (e : L') : ℚ) : ℝ)| := by
        rw [← hnorm, Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl
    _ = _ := by rw [hcoe]; push_cast; rfl

private lemma norm_discr_powerBasis_le {L L' : Type} [Field L] [Field L'] [Algebra L L']
    [FiniteDimensional L L'] [CharZero L] (pb : PowerBasis L L') (σ : L →+* ℂ) {B : ℝ}
    (hB1 : 1 ≤ B)
    (hB : ∀ τ : L' →+* ℂ, τ.comp (algebraMap L L') = σ → ‖τ pb.gen‖ ≤ B) :
    ‖σ (Algebra.discr L pb.basis)‖ ≤ (2 * B) ^ (2 * finrank L L' ^ 2) := by
  classical
  let _ : Algebra L ℂ := σ.toAlgebra
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (L' →ₐ[L] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (L' →ₐ[L] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_powerBasis_eq_prod L ℂ pb e
  have hσ : algebraMap L ℂ = σ := rfl
  rw [hσ] at h
  rw [h, norm_prod]
  have hb : ∀ k, ‖e k pb.gen‖ ≤ B := fun k => hB _ (e k).comp_algebraMap
  have h2B : 1 ≤ 2 * B := by linarith
  have hfac : ∀ i j, ‖(e j pb.gen - e i pb.gen) ^ 2‖ ≤ (2 * B) ^ 2 := by
    intro i j
    rw [norm_pow]
    gcongr
    calc ‖e j pb.gen - e i pb.gen‖ ≤ ‖e j pb.gen‖ + ‖e i pb.gen‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hb j) (hb i)
      _ = 2 * B := by ring
  have hdim : pb.dim = finrank L L' := pb.finrank.symm
  calc ∏ i, ‖∏ j ∈ Finset.Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖
      ≤ ∏ _i : Fin pb.dim, ((2 * B) ^ 2) ^ pb.dim := by
        gcongr with i hi
        rw [norm_prod]
        calc ∏ j ∈ Finset.Ioi i, ‖(e j pb.gen - e i pb.gen) ^ 2‖
            ≤ ∏ _j ∈ Finset.Ioi i, (2 * B) ^ 2 := by
              gcongr with j hj
              exact hfac i j
          _ = ((2 * B) ^ 2) ^ (Finset.Ioi i).card := Finset.prod_const _
          _ ≤ ((2 * B) ^ 2) ^ pb.dim :=
              pow_le_pow_right₀ (one_le_pow₀ h2B)
                (by simpa using Finset.card_le_univ (Finset.Ioi i))
    _ = (2 * B) ^ (2 * finrank L L' ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, hdim]
        ring_nf

private lemma log_norm_derivative_minpoly_le (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L') (hx : IntermediateField.adjoin L {x} = ⊤)
    (B : InfinitePlace L → ℝ) (hB1 : ∀ w, 1 ≤ B w)
    (hB : ∀ τ : L' →+* ℂ, ‖τ x‖ ≤ B (InfinitePlace.mk (τ.comp (algebraMap L L')))) :
    Real.log |Algebra.norm ℚ (Polynomial.aeval x (Polynomial.derivative (minpoly L x)))| ≤
      2 * (finrank L L' : ℝ) ^ 2 *
        ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) := by
  classical
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hxi : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  have hadj : Algebra.adjoin L {x} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxi.isAlgebraic, hx]
    rfl
  let pb : PowerBasis L L' := PowerBasis.ofAdjoinEqTop' hxi hadj
  have hgen : pb.gen = x := PowerBasis.ofAdjoinEqTop'_gen hxi hadj
  set a := Polynomial.aeval x (Polynomial.derivative (minpoly L x)) with ha
  set b := Algebra.norm L a with hb
  have hnorm : Algebra.norm ℚ a = Algebra.norm ℚ b := by rw [hb, Algebra.norm_norm]
  have hdisc : Algebra.discr L pb.basis = (-1) ^ (pb.dim * (pb.dim - 1) / 2) * b := by
    rw [Algebra.discr_powerBasis_eq_norm, hgen, pb.finrank]
  have hw : ∀ w : InfinitePlace L, w b ≤ (2 * B w) ^ (2 * finrank L L' ^ 2) := by
    intro w
    have h1 := norm_discr_powerBasis_le pb w.embedding (hB1 w) fun τ hτ => by
      have := hB τ
      rwa [hτ, InfinitePlace.mk_embedding, ← hgen] at this
    rw [hdisc, map_mul, norm_mul, map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow,
      one_mul] at h1
    rwa [← InfinitePlace.norm_embedding_eq]
  have hrhs : 0 ≤ 2 * (finrank L L' : ℝ) ^ 2 *
      ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) := by
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    have := Real.log_nonneg (hB1 w)
    linarith
  rw [hnorm]
  by_cases hbZero4 : b = 0
  · simpa [hbZero4] using hrhs
  have hpos : ∀ w : InfinitePlace L, 0 < w b := fun w => w.pos_iff.mpr hbZero4
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    Real.log_prod fun w _ => pow_ne_zero _ (hpos w).ne', Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Real.log_pow]
  have hB0 : 0 < B w := lt_of_lt_of_le one_pos (hB1 w)
  have hLogWBound : Real.log (w b) ≤ 2 * (finrank L L' : ℝ) ^ 2 * (1 + Real.log (B w)) := by
    calc Real.log (w b) ≤ Real.log ((2 * B w) ^ (2 * finrank L L' ^ 2)) :=
          Real.log_le_log (hpos w) (hw w)
      _ = 2 * (finrank L L' : ℝ) ^ 2 * (Real.log 2 + Real.log (B w)) := by
          rw [Real.log_pow, Real.log_mul two_ne_zero hB0.ne']
          push_cast
          ring
      _ ≤ 2 * (finrank L L' : ℝ) ^ 2 * (1 + Real.log (B w)) := by
          have := Real.log_two_lt_d9
          gcongr
          linarith
  calc (w.mult : ℝ) * Real.log (w b)
        ≤ w.mult * (2 * (finrank L L' : ℝ) ^ 2 * (1 + Real.log (B w))) :=
        mul_le_mul_of_nonneg_left hLogWBound (Nat.cast_nonneg _)
    _ = 2 * (finrank L L' : ℝ) ^ 2 * ((w.mult : ℝ) * (1 + Real.log (B w))) := by ring

private lemma aeval_weighted_homogeneous_scale4 {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {w : σ → ℕ} {H : MvPolynomial σ R} {m : ℕ} (hH : H.IsWeightedHomogeneous w m) (c : A)
    (x : σ → A) : aeval (fun i => c ^ w i * x i) H = c ^ m * aeval x H := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : (∑ i ∈ d.support, w i * d i) = m := by
    have := hH (mem_support_iff.mp hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

private lemma cone_relations_scale (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (h : ∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0)
    (s : L) :
    ∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates (fun a => s * t a)
      (fun j => algebraMap L L' s ^ 𝒞.wt j * y j)) G = 0 := by
  classical
  intro G hG
  have hCombineSmul : 𝒞.combineConeCoordinates (fun a => s * t a) (fun j => algebraMap L L' s ^ 𝒞.wt j * y j) =
      fun i => algebraMap L L' s ^ (Sum.elim (fun _ => 1) 𝒞.wt i) * 𝒞.combineConeCoordinates t y i := by
    funext i
    cases i <;> simp [Cone.combineConeCoordinates]
  rw [hCombineSmul, ← sum_weightedHomogeneousComponent (Sum.elim (fun _ => 1) 𝒞.wt) G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_weighted_homogeneous_scale4 (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    h _ (𝒞.blockOfSubmodules G hG m), mul_zero]

private lemma norm_root_le_coeff_sum {p : Polynomial ℂ} (hp : p.Monic) {a : ℂ}
    (ha : p.IsRoot a) : ‖a‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hp.ne_zero ha
  have hsup : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
      ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊)
      (fun _ _ => bot_le) hi
  have h2 : ‖a‖₊ < ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ + 1 := by
    refine lt_of_lt_of_le h ?_
    rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
    gcongr
  have h3 := NNReal.coe_lt_coe.mpr h2
  push_cast at h3
  linarith

private lemma norm_aeval_le_sum_abs_coeff_mul_pow {ι : Type} (c : MvPolynomial ι ℤ) (v : ι → ℂ) {M : ℝ}
    (hM : 1 ≤ M) (hWitness : ∀ a, ‖v a‖ ≤ M) :
    ‖aeval v c‖ ≤ (∑ d ∈ c.support, |(c.coeff d : ℝ)|) * M ^ c.totalDegree := by
  classical
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul]
  have h1 : ‖algebraMap ℤ ℂ (c.coeff d)‖ = |(c.coeff d : ℝ)| := by
    rw [eq_intCast, Complex.norm_intCast]
  have h2 : ‖∏ i ∈ d.support, v i ^ d i‖ ≤ M ^ c.totalDegree := by
    rw [norm_prod]
    calc ∏ i ∈ d.support, ‖v i ^ d i‖ ≤ ∏ i ∈ d.support, M ^ d i := by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hWitness i) _
      _ = M ^ (d.sum fun _ k => k) := by rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
      _ ≤ M ^ c.totalDegree := pow_le_pow_right₀ hM (le_totalDegree hd)
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

private lemma exists_scaled_eta_integral_and_norm_bound (𝒞 : Cone) : ∃ (K : ℝ) (E : ℕ), 1 ≤ K ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (s : L),
      (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) → (∀ a, IsIntegral ℤ (s * t a)) → ∀ j,
        IsIntegral ℤ (algebraMap L L' s ^ 𝒞.wt j * y j) ∧
        ∀ τ : L' →+* ℂ, ‖τ (algebraMap L L' s ^ 𝒞.wt j * y j)‖ ≤
          K * max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ E := by
  classical
  choose q hqm hIntegral74 using 𝒞.integral
  let A : 𝒞.η → ℝ := fun j => ∑ i ∈ Finset.range (q j).natDegree,
    ∑ d ∈ ((q j).coeff i).support, |(((q j).coeff i).coeff d : ℝ)|
  let degSum : 𝒞.η → ℕ := fun j =>
    ∑ i ∈ Finset.range (q j).natDegree, ((q j).coeff i).totalDegree
  have hA : ∀ j, 0 ≤ A j := fun j =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ j, A j, ∑ j, degSum j,
    by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hA j], ?_⟩
  intro L L' _ _ _ _ _ t y s h hint j
  have hStep := cone_relations_scale 𝒞 t y h s _ (hIntegral74 j)
  set P := 𝒞.combineConeCoordinates (fun a => s * t a) (fun j => algebraMap L L' s ^ 𝒞.wt j * y j) with hP
  set z := algebraMap L L' s ^ 𝒞.wt j * y j with hz
  set φ : MvPolynomial 𝒞.θ ℤ →+* L' := (aeval P).toRingHom.comp (rename Sum.inl).toRingHom
    with hφ
  have hEvalZero : ((q j).map φ).eval z = 0 := by
    have h1 := Polynomial.hom_eval₂ (q j) (rename Sum.inl).toRingHom (aeval P).toRingHom
      (X (Sum.inr j))
    have h2 :
        (aeval P : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →ₐ[ℤ] L').toRingHom (X (Sum.inr j)) = z := by
      simp [P, Cone.combineConeCoordinates, z]
    rw [h2] at h1
    rw [Polynomial.eval_map, ← h1]
    exact hStep
  have hIntegral2 : ∀ a, IsIntegral ℤ (algebraMap L L' (s * t a)) := fun a =>
    IsIntegral.algebraMap (B := L') (hint a)
  let u : 𝒞.θ → 𝓞 L' := fun a => ⟨algebraMap L L' (s * t a), hIntegral2 a⟩
  have hcomp : (algebraMap (𝓞 L') L').comp
      (aeval u : MvPolynomial 𝒞.θ ℤ →ₐ[ℤ] 𝓞 L').toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [φ]
    · intro a
      change algebraMap (𝓞 L') L' (aeval u (X a)) = φ (X a)
      rw [aeval_X]
      have : φ (X a) = algebraMap L L' (s * t a) := by simp [φ, P, Cone.combineConeCoordinates]
      rw [this]
      rfl
  have hint' : IsIntegral (𝓞 L') z := by
    refine ⟨(q j).map (aeval u : MvPolynomial 𝒞.θ ℤ →ₐ[ℤ] 𝓞 L').toRingHom,
      (hqm j).map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map, hEvalZero]
  refine ⟨isIntegral_trans z hint', fun τ => ?_⟩
  have hM1 : 1 ≤ max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) := le_max_left _ _
  have hNormBound : ∀ a, ‖(fun a => τ (algebraMap L L' (s * t a))) a‖ ≤
      max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) := fun a =>
    le_max_of_le_right (le_ciSup (Finite.bddAbove_range
      (fun a => ‖τ (algebraMap L L' (s * t a))‖)) a)
  have hCompEq : τ.comp φ = (aeval fun a => τ (algebraMap L L' (s * t a))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [φ]
    · intro a; simp [φ, P, Cone.combineConeCoordinates]
  have hMonic : ((q j).map (τ.comp φ)).Monic := (hqm j).map _
  have hr : ((q j).map (τ.comp φ)).IsRoot (τ z) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom,
      hEvalZero, map_zero]
  have hc := norm_root_le_coeff_sum hMonic hr
  rw [(hqm j).natDegree_map] at hc
  have hsum : ∑ i ∈ Finset.range (q j).natDegree, ‖((q j).map (τ.comp φ)).coeff i‖ ≤
      A j * max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ (∑ j, degSum j) := by
    simp only [A]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Polynomial.coeff_map, hCompEq]
    refine (norm_aeval_le_sum_abs_coeff_mul_pow _ _ hM1 hNormBound).trans ?_
    have hTotDegLe : ((q j).coeff i).totalDegree ≤ ∑ j, degSum j :=
      (Finset.single_le_sum (f := fun i => ((q j).coeff i).totalDegree)
        (fun _ _ => Nat.zero_le _) hi).trans
        (Finset.single_le_sum (f := degSum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hTotDegLe)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hSingleLe : A j ≤ ∑ j, A j := Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ j)
  have hOneLePow : 1 ≤ max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ (∑ j, degSum j) :=
    one_le_pow₀ hM1
  have hMulLe2 := mul_le_mul_of_nonneg_right hSingleLe (zero_le_one.trans hOneLePow)
  rw [add_mul, one_mul]
  linarith

private lemma exists_integral_denominator_log_le_height (L : Type) [Field L] [NumberField L] (α : L) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : L) * α) ∧ Real.log d ≤ logHeight₁ α := by
  obtain ⟨n, hn, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ α
  refine ⟨n, Nat.pos_of_ne_zero hn, hint, ?_⟩
  rw [logHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hle

private lemma infinitePlace_natCast4 {L : Type} [Field L] (w : InfinitePlace L) (n : ℕ) :
    w (n : L) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private lemma exists_integral_scaling_height (L : Type) [Field L] [NumberField L] {ι : Type} [Fintype ι]
    (t : ι → L) : ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
      ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log (max 1 (⨆ a, w (s * t a))) ≤
        (finrank ℚ L * Fintype.card ι + 1) * logHeight t := by
  have hNonneg : (0 : ℝ) ≤ finrank ℚ L * Fintype.card ι + 1 := by positivity
  by_cases ht : t = 0
  · refine ⟨1, one_ne_zero, fun a => by simp [ht, isIntegral_zero], ?_⟩
    have h0 : ∀ w : InfinitePlace L, Real.log (max 1 (⨆ a, w (1 * t a))) = 0 := by
      intro w
      simp [ht]
    simp only [h0, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg hNonneg (logHeight_nonneg t)
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a, t a ≠ 0 := Function.ne_iff.mp ht
  set v : ι → L := (t a₀)⁻¹ • t with hWitness
  have hva : ∀ a, v a = (t a₀)⁻¹ * t a := fun a => rfl
  have hvA0 : v a₀ = 1 := by rw [hva, inv_mul_cancel₀ ha₀]
  have hvNeZero : v ≠ 0 := fun h => by simpa [hvA0] using congrFun h a₀
  have hHeightEq : logHeight v = logHeight t := logHeight_smul_eq_logHeight t (inv_ne_zero ha₀)
  choose d hFactorPos7 hIntegral39 hCardMulBound using fun a => exists_integral_denominator_log_le_height L (v a)
  set D : ℕ := ∏ a, d a with hD
  have hDPos : 0 < D := Finset.prod_pos fun a _ => hFactorPos7 a
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDPos
  refine ⟨(D : L) * (t a₀)⁻¹, mul_ne_zero (by exact_mod_cast hDPos.ne') (inv_ne_zero ha₀),
    ?_, ?_⟩
  · intro a
    have h : (D : L) * (t a₀)⁻¹ * t a =
        ((∏ b ∈ Finset.univ.erase a, d b : ℕ) : L) * ((d a : L) * v a) := by
      rw [hD, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), hva]
      push_cast
      ring
    rw [h]
    exact (isIntegral_natCast _).mul (hIntegral39 a)
  have hS1 : ∀ w : InfinitePlace L, 1 ≤ ⨆ a, w (v a) := fun w => by
    have := le_ciSup (Finite.bddAbove_range fun a => w (v a)) a₀
    simpa [hvA0] using this
  have hLogPlace : ∀ w : InfinitePlace L,
      Real.log (max 1 (⨆ a, w ((D : L) * (t a₀)⁻¹ * t a))) =
        Real.log D + Real.log (⨆ a, w (v a)) := by
    intro w
    have h1 : (⨆ a, w ((D : L) * (t a₀)⁻¹ * t a)) = (D : ℝ) * ⨆ a, w (v a) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      congr 1
      funext a
      rw [mul_assoc, map_mul, infinitePlace_natCast4, hva]
    rw [h1, max_eq_right (one_le_mul_of_one_le_of_one_le hD1 (hS1 w)),
      Real.log_mul (by positivity) (by linarith [hS1 w])]
  simp_rw [hLogPlace, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hSumMult : ∑ w : InfinitePlace L, (w.mult : ℝ) = finrank ℚ L := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [hSumMult]
  have hSumLogLe :
      ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log (⨆ a, w (v a)) ≤ logHeight v := by
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hvNeZero]
    have hF : 1 ≤ ∏ᶠ u : FinitePlace L, ⨆ a, u (v a) := by
      refine one_le_finprod fun u => ?_
      have := le_ciSup (Finite.bddAbove_range fun a => u (v a)) a₀
      simpa [hvA0] using this
    have hP : 0 < ∏ w : InfinitePlace L, (⨆ a, w (v a)) ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (by linarith [hS1 w]) _
    rw [Real.log_mul hP.ne' (by linarith), Real.log_prod (fun w _ => (pow_pos (by linarith [hS1 w])
      _).ne')]
    simp_rw [Real.log_pow]
    linarith [Real.log_nonneg hF]
  have hden : Real.log D ≤ Fintype.card ι * logHeight v := by
    rw [hD, Nat.cast_prod, Real.log_prod (fun a _ => by exact_mod_cast (hFactorPos7 a).ne')]
    have hle : ∀ a, Real.log (d a) ≤ logHeight v := by
      intro a
      refine (hCardMulBound a).trans ?_
      rw [logHeight₁_eq_logHeight]
      have hcomp : ![v a, 1] = v ∘ ![a, a₀] := by
        funext i
        fin_cases i <;> simp [hvA0]
      rw [hcomp]
      exact logHeight_comp_le _ _
    calc ∑ a, Real.log (d a) ≤ ∑ _a : ι, logHeight v := Finset.sum_le_sum fun a _ => hle a
      _ = Fintype.card ι * logHeight v := by simp
  have hm : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  rw [← hHeightEq]
  nlinarith [logHeight_nonneg v]

theorem discriminant_growth_bound : discrGrowthBound := by
  intro 𝒞 d
  obtain ⟨K, E, hK1, hBound⟩ := exists_scaled_eta_integral_and_norm_bound 𝒞
  obtain ⟨N, hN⟩ := uniform_primitive_combination d
  set A : ℝ := 1 + Fintype.card 𝒞.η * N * K with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (Fintype.card 𝒞.η : ℝ) * N * K := by positivity
    linarith
  have hLogANonneg : 0 ≤ Real.log A := Real.log_nonneg hA1
  refine ⟨2 * (d : ℝ) ^ 2 * ((1 + Real.log A) + E * (d * Fintype.card 𝒞.θ + 1)), ?_⟩
  intro L L' _ _ _ _ _ hd t y hy hI
  have hfin : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hmul : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have hm1 : 1 ≤ finrank ℚ L := Module.finrank_pos
  have hr1 : 1 ≤ finrank L L' := Module.finrank_pos
  have hrd : finrank L L' ≤ d := by nlinarith
  have hFinrankLe : finrank ℚ L ≤ d := by nlinarith
  obtain ⟨s, hs0, hsint, hsum⟩ := exists_integral_scaling_height L t
  set z : 𝒞.η → L' := fun j => algebraMap L L' s ^ 𝒞.wt j * y j with hz
  have hzint : ∀ j, IsIntegral ℤ (z j) := fun j => (hBound L L' t y s hI hsint j).1
  have hzb : ∀ j, ∀ τ : L' →+* ℂ, ‖τ (z j)‖ ≤
      K * max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ E := fun j =>
    (hBound L L' t y s hI hsint j).2
  have hAdjoinTop : IntermediateField.adjoin L (Set.range z) = ⊤ := by
    rw [eq_top_iff, ← hy, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hs' : algebraMap L L' s ≠ 0 := (map_ne_zero _).2 hs0
    have : y j = algebraMap L L' (s⁻¹ ^ 𝒞.wt j) * z j := by
      simp only [hz, map_pow, map_inv₀]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs', one_pow, one_mul]
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  obtain ⟨c, hcBound, hcx⟩ := hN L L' hrd 𝒞.η z hAdjoinTop
  set x : L' := ∑ j, (c j : L') * z j with hx
  have hxIntegral : IsIntegral ℤ x := IsIntegral.sum _ fun j _ => by
    have h := (isIntegral_algebraMap (R := ℤ) (A := L') (x := ((c j : ℕ) : ℤ))).mul (hzint j)
    simpa using h
  set B : InfinitePlace L → ℝ := fun w => A * max 1 (⨆ a, w (s * t a)) ^ E with hB
  have hB1 : ∀ w, 1 ≤ B w := fun w => by
    have : 1 ≤ max 1 (⨆ a, w (s * t a)) ^ E := one_le_pow₀ (le_max_left _ _)
    nlinarith
  have hxB : ∀ τ : L' →+* ℂ,
      ‖τ x‖ ≤ B (InfinitePlace.mk (τ.comp (algebraMap L L'))) := by
    intro τ
    set bigBound := max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ E
    have hOneLeBig : 1 ≤ bigBound := one_le_pow₀ (le_max_left _ _)
    have hBPlace : B (InfinitePlace.mk (τ.comp (algebraMap L L'))) = A * bigBound := by
      simp only [hB, InfinitePlace.apply, RingHom.comp_apply, bigBound]
    rw [hBPlace]
    calc ‖τ x‖ ≤ ∑ j, ‖τ ((c j : L') * z j)‖ := by
          rw [hx, map_sum]; exact norm_sum_le _ _
      _ ≤ ∑ _j : 𝒞.η, (N * (K * bigBound)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
          exact mul_le_mul (by exact_mod_cast hcBound j) (hzb j τ) (norm_nonneg _)
            (Nat.cast_nonneg _)
      _ = Fintype.card 𝒞.η * N * K * bigBound := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ A * bigBound := by
          rw [hA]; nlinarith [show (0 : ℝ) ≤ Fintype.card 𝒞.η * N * K by positivity]
  have hD := log_discr_tower_formula L L'
  have hdiff := different_norm_le_norm_derivative L L' ⟨x, hxIntegral⟩ hcx
  rw [Rat.cast_abs] at hdiff
  have hnorm := log_norm_derivative_minpoly_le L L' x hcx B hB1 hxB
  have hpos : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) := by
    have : differentIdeal (𝓞 L) (𝓞 L') ≠ ⊥ := differentIdeal_ne_bot
    exact_mod_cast Nat.pos_of_ne_zero (fun h => this (Ideal.absNorm_eq_zero_iff.1 h))
  have hLogNormDiff : Real.log (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ) ≤
      2 * (finrank L L' : ℝ) ^ 2 *
        ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) :=
    (Real.log_le_log hpos hdiff).trans hnorm
  have hSumLe : ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) ≤
      finrank ℚ L * (1 + Real.log A) +
        E * ((finrank ℚ L * Fintype.card 𝒞.θ + 1) * logHeight t) := by
    have hsplit : ∀ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) =
        (w.mult : ℝ) * (1 + Real.log A) +
          E * ((w.mult : ℝ) * Real.log (max 1 (⨆ a, w (s * t a)))) := by
      intro w
      have h1 : (0 : ℝ) < max 1 (⨆ a, w (s * t a)) := lt_of_lt_of_le one_pos (le_max_left _ _)
      simp only [hB]
      rw [Real.log_mul (by linarith) (pow_pos h1 E).ne', Real.log_pow]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hm : ∑ w : InfinitePlace L, (w.mult : ℝ) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [hm]
    have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    nlinarith
  have hh : 0 ≤ logHeight t := logHeight_nonneg t
  have hRelDegLe : (finrank L L' : ℝ) ≤ d := by exact_mod_cast hrd
  have hDegLe : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hFinrankLe
  have hr0 : (0 : ℝ) ≤ finrank L L' := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hθ : (0 : ℝ) ≤ Fintype.card 𝒞.θ := Nat.cast_nonneg _
  have hSqLe : (finrank L L' : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hRelDegLe 2
  have key : finrank ℚ L * (1 + Real.log A) + E * ((finrank ℚ L * Fintype.card 𝒞.θ + 1) *
      logHeight t) ≤ ((1 + Real.log A) + E * (d * Fintype.card 𝒞.θ + 1)) *
        (logHeight t + finrank ℚ L) := by
    have h1 : (finrank ℚ L * Fintype.card 𝒞.θ + 1) * logHeight t ≤
        (d * Fintype.card 𝒞.θ + 1) * logHeight t := by
      apply mul_le_mul_of_nonneg_right _ hh
      nlinarith
    have h2 : 0 ≤ (1 + Real.log A) * logHeight t := by positivity
    have h3 : 0 ≤ E * (d * Fintype.card 𝒞.θ + 1) * (finrank ℚ L : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hE]
  have hS0 : 0 ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _)
      (by have := Real.log_nonneg (hB1 w); linarith)
  have hK0 : 0 ≤ ((1 + Real.log A) + E * (d * Fintype.card 𝒞.θ + 1)) := by positivity
  calc Real.log |(discr L' : ℝ)|
      = finrank L L' * Real.log |(discr L : ℝ)| +
          Real.log (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ) := hD
    _ ≤ finrank L L' * Real.log |(discr L : ℝ)| +
          2 * (finrank L L' : ℝ) ^ 2 *
            ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) := by
        linarith
    _ ≤ finrank L L' * Real.log |(discr L : ℝ)| + 2 * (d : ℝ) ^ 2 *
          (((1 + Real.log A) + E * (d * Fintype.card 𝒞.θ + 1)) *
            (logHeight t + finrank ℚ L)) := by
        have := mul_le_mul hSqLe (hSumLe.trans key) hS0 (by positivity)
        nlinarith
    _ = finrank L L' * Real.log |(discr L : ℝ)| +
          2 * (d : ℝ) ^ 2 * ((1 + Real.log A) + E * (d * Fintype.card 𝒞.θ + 1)) *
            (logHeight t + finrank ℚ L) := by ring

end ArithmeticCore.AbelianHeights2
