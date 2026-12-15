/- Reading edition
Shows that multiplicative and logarithmic heights scale by the degree under field
extension, and lifts field automorphisms fixing the base to Galois actions to prove the
plane model reduction.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace plane_model_reduction_proof

open Height Finset

theorem prod_infinitePlace_eq_prod_embeddings2 {K : Type} [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, g w ^ w.mult = ∏ φ : K →+* ℂ, g (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => g (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem card_extending_embeddings_eq_finrank {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (ψ : L →+* ℂ) :
    Nat.card {φ : F →+* ℂ // φ.comp (algebraMap L F) = ψ} = finrank L F := by
  let _ : Algebra L ℂ := ψ.toAlgebra
  rw [← AlgHom.card L F ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { toRingHom := φ.1, commutes' := fun a => RingHom.congr_fun φ.2 a }
      invFun := fun f => ⟨f.toRingHom, by ext a; exact f.commutes a⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

theorem prod_comap_pow_mult_eq_pow_finrank2 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (f : InfinitePlace L → ℝ) :
    ∏ w : InfinitePlace F, f (w.comap (algebraMap L F)) ^ w.mult =
      (∏ v : InfinitePlace L, f v ^ v.mult) ^ finrank L F := by
  classical
  rw [prod_infinitePlace_eq_prod_embeddings2 (fun w => f (w.comap (algebraMap L F))), prod_infinitePlace_eq_prod_embeddings2 f, ← Finset.prod_pow]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : F →+* ℂ => φ.comp (algebraMap L F))
    (fun φ => f (InfinitePlace.mk (φ.comp (algebraMap L F))))]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f (InfinitePlace.mk ψ))
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  rw [← card_extending_embeddings_eq_finrank (F := F) ψ, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem mulHeight_algebraMap_integers {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Finite ι] (y : ι → 𝓞 L) (hy : y ≠ 0) :
    mulHeight (fun i => algebraMap L F (y i)) = mulHeight (fun i => (y i : L)) ^ finrank L F := by
  classical
  set y' : ι → 𝓞 F := fun i => algebraMap (𝓞 L) (𝓞 F) (y i) with hy'
  have hc : ∀ i, ((y' i : 𝓞 F) : F) = algebraMap L F (y i) := fun i => rfl
  have hyL : (fun i => (y i : L)) ≠ 0 := by
    intro h; apply hy; funext i; exact RingOfIntegers.coe_injective (by simpa using congrFun h i)
  have hYMapNeZero : (fun i => algebraMap L F (y i)) ≠ 0 := by
    intro h; apply hyL; funext i; exact (algebraMap L F).injective (by simpa using congrFun h i)
  have hYPrimeNeZero : y' ≠ 0 := by
    intro h; apply hYMapNeZero; funext i; rw [← hc i, congrFun h i]; simp
  have h1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have h2 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hYPrimeNeZero
  have hSpanMapEq : Ideal.span (Set.range y') =
      Ideal.map (algebraMap (𝓞 L) (𝓞 F)) (Ideal.span (Set.range y)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [hSpanMapEq, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 F) F] at h2
  rw [NumberField.mulHeight_eq hYMapNeZero, NumberField.mulHeight_eq hyL]
  have hinf := prod_comap_pow_mult_eq_pow_finrank2 (F := F) (fun v : InfinitePlace L => ⨆ i, v (y i : L))
  simp only [InfinitePlace.comap_apply] at hinf
  rw [hinf]
  set N : ℝ := (Ideal.absNorm (Ideal.span (Set.range y)) : ℝ)
  have hN : N ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1
  have e1 : ∏ᶠ (v : FinitePlace L), ⨆ i, v (y i : L) = N⁻¹ := eq_inv_of_mul_eq_one_right h1
  have e2 : ∏ᶠ (v : FinitePlace F), ⨆ i, v (algebraMap L F (y i)) = (N ^ finrank L F)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    push_cast at h2; simpa [hc, N] using h2
  rw [e1, e2, mul_pow, inv_pow]

theorem mulHeight_algebraMap_eq_pow4 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    mulHeight (fun i => algebraMap L F (x i)) = mulHeight x ^ finrank L F := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [mulHeight_zero]
  have hint : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : L) * x i) := fun i => by
    obtain ⟨n, hn, -, h⟩ := NumberField.exists_nat_le_mulHeight₁ (x i); exact ⟨n, hn, h⟩
  choose n hn hni using hint
  set M : ℕ := ∏ i, n i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have hMulIntegral : ∀ i, IsIntegral ℤ ((M : L) * x i) := fun i => by
    have : (M : L) * x i = ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : L) * ((n i : L) * x i) := by
      rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [this]; exact IsIntegral.mul (isIntegral_natCast _) (hni i)
  let y : ι → 𝓞 L := fun i => ⟨(M : L) * x i, hMulIntegral i⟩
  have hy : y ≠ 0 := by
    intro h; apply hx; funext i
    have h3 : (M : L) * x i = 0 := by
      have := congrArg (fun t : 𝓞 L => (t : L)) (congrFun h i)
      exact this.trans (by simp)
    exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast hM)
  have eL : (fun i => (y i : L)) = (M : L) • x := by funext i; rfl
  have hYMapEqSmul : (fun i => algebraMap L F (y i)) = (M : F) • fun i => algebraMap L F (x i) := by
    funext i
    show algebraMap L F ((M : L) * x i) = (M : F) * algebraMap L F (x i)
    rw [map_mul, map_natCast]
  have h := mulHeight_algebraMap_integers (F := F) y hy
  rw [eL, hYMapEqSmul, mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM),
    mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM)] at h
  exact h

theorem logHeight_algebraMap_eq_finrank_mul2 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    logHeight (fun i => algebraMap L F (x i)) = finrank L F * logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_algebraMap_eq_pow4, Real.log_pow]

theorem log_height_option_le_sum_log_height {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (b : ι → F) : logHeight (fun o : Option ι => o.elim 1 b) ≤ ∑ i, logHeight₁ (b i) := by
  classical
  have h0 : ∀ i, (![b i, 1] : Fin 2 → F) ≠ 0 := fun i h => by simpa using congrFun h 1
  have hProdHeight := logHeight_fun_prod_eq (x := fun i => (![b i, 1] : Fin 2 → F)) h0
  simp only [← logHeight₁_eq_logHeight] at hProdHeight
  rw [← hProdHeight]
  let f : Option ι → ι → Fin 2 := fun o a => o.elim 1 fun i => if a = i then 0 else 1
  have hf : (fun o : Option ι => o.elim 1 b) =
      (fun I : ι → Fin 2 => ∏ a, (![b a, 1] : Fin 2 → F) (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, f, Option.elim_some]
      rw [Finset.prod_eq_single i]
      · simp
      · intro a _ ha; simp [ha]
      · simp
  rw [hf]
  exact logHeight_comp_le _ _

end plane_model_reduction_proof

namespace plane_model_reduction_proof

open Height Finset

def pull {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C) (hι : Function.Injective ι)
    (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) : A →+* B where
  toFun a := (h a).choose
  map_one' := hι (by rw [← (h 1).choose_spec, map_one, map_one])
  map_mul' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a * b), map_mul ι, hs a, hs b, map_mul f])
  map_zero' := hι (by rw [← (h 0).choose_spec, map_zero, map_zero])
  map_add' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a + b), map_add ι, hs a, hs b, map_add f])

theorem pull_apply_eq {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C)
    (hι : Function.Injective ι) (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) (a : A) :
    ι (pull ι hι f h a) = f a := (h a).choose_spec.symm

theorem finrank_mul_height_le_sum_log_height {F : Type} [Field F] [NumberField F] [Algebra F Qbar] {ι : Type} [Fintype ι]
    (b : ι → F) :
    (finrank ℚ F : ℝ) * Coordinates4.absoluteLogHeight2 (fun o : Option ι => o.elim 1 fun i => algebraMap F Qbar (b i))
      ≤ ∑ i, logHeight₁ (b i) := by
  classical
  set x : Option ι → Qbar := fun o => o.elim 1 fun i => algebraMap F Qbar (b i) with hxDef
  let φ : F →ₐ[ℚ] Qbar := (algebraMap F Qbar).toRatAlgHom
  have hle : Coordinates4.coordinateField x ≤ φ.fieldRange := by
    rw [Coordinates4.coordinateField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, AlgHom.mem_fieldRange]
    cases o with
    | none => exact ⟨1, map_one φ⟩
    | some i => exact ⟨b i, rfl⟩
  have hpre : ∀ l : Coordinates4.coordinateField x, ∃ a : F, algebraMap (Coordinates4.coordinateField x) Qbar l =
      algebraMap F Qbar a := fun l => by
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.mp (hle l.2)
    exact ⟨a, ha.symm⟩
  let e : Coordinates4.coordinateField x →+* F :=
    pull (algebraMap F Qbar) (algebraMap F Qbar).injective (algebraMap (Coordinates4.coordinateField x) Qbar) hpre
  let _ : Algebra (Coordinates4.coordinateField x) F := e.toAlgebra
  have : IsScalarTower ℚ (Coordinates4.coordinateField x) F := IsScalarTower.of_algebraMap_eq fun r =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ F)
      ((algebraMap (Coordinates4.coordinateField x) F).comp (algebraMap ℚ (Coordinates4.coordinateField x)))) r
  let adjoinElem : Option ι → Coordinates4.coordinateField x := fun o =>
    ⟨x o, IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩⟩
  have hxL : (fun o => algebraMap (Coordinates4.coordinateField x) F (adjoinElem o)) =
      fun o : Option ι => o.elim 1 b := by
    funext o
    apply (algebraMap F Qbar).injective
    rw [show algebraMap (Coordinates4.coordinateField x) F (adjoinElem o) = e (adjoinElem o) from rfl, pull_apply_eq]
    cases o with
    | none => simp [adjoinElem, x]
    | some i => rfl
  have hKeyBound := logHeight_algebraMap_eq_finrank_mul2 (F := F) adjoinElem
  rw [hxL] at hKeyBound
  have hH : Coordinates4.absoluteLogHeight2 x = logHeight adjoinElem / (finrank ℚ (Coordinates4.coordinateField x) : ℝ) := rfl
  have hrank := Module.finrank_mul_finrank ℚ (Coordinates4.coordinateField x) F
  have hpos : (0 : ℝ) < finrank ℚ (Coordinates4.coordinateField x) := by exact_mod_cast Module.finrank_pos
  calc (finrank ℚ F : ℝ) * Coordinates4.absoluteLogHeight2 x
      = finrank (Coordinates4.coordinateField x) F * logHeight adjoinElem := by
        rw [hH, ← hrank]; push_cast; field_simp
    _ = logHeight (fun o : Option ι => o.elim 1 b) := hKeyBound.symm
    _ ≤ ∑ i, logHeight₁ (b i) := log_height_option_le_sum_log_height b

theorem exists_algebra_map_eq_of_endomorphism {K : Type} [Field K] [Algebra Qbar K] (j : K →+* K) (c : Qbar) :
    ∃ c', j (algebraMap Qbar K c) = algebraMap Qbar K c' := by
  obtain ⟨p, hp0, hpc⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)
  set q : Polynomial Qbar := p.map (Int.castRingHom Qbar)
  have hqNeZero : q ≠ 0 := by
    simpa [q] using (Polynomial.map_ne_zero_iff (Int.castRingHom Qbar).injective_int).mpr hp0
  have hqEvalZero : (q.map (algebraMap Qbar K)).eval (j (algebraMap Qbar K c)) = 0 := by
    rw [Polynomial.map_map, Polynomial.eval_map]
    have : (algebraMap Qbar K).comp (Int.castRingHom Qbar) = j.comp (Int.castRingHom K) :=
      RingHom.ext_int _ _
    rw [this, ← Polynomial.hom_eval₂]
    have h2 : Polynomial.eval₂ (Int.castRingHom K) (algebraMap Qbar K c) p =
        algebraMap Qbar K (Polynomial.eval₂ (Int.castRingHom Qbar) c p) := by
      rw [Polynomial.hom_eval₂]; congr 1; exact RingHom.ext_int _ _
    rw [h2]
    have h3 : Polynomial.eval₂ (Int.castRingHom Qbar) c p = 0 := by
      rw [Polynomial.aeval_def] at hpc
      rwa [show algebraMap ℤ Qbar = Int.castRingHom Qbar from RingHom.ext_int _ _] at hpc
    rw [h3, map_zero, map_zero]
  have hmem : j (algebraMap Qbar K c) ∈ (q.map (algebraMap Qbar K)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hqNeZero)]; exact hqEvalZero
  rw [(IsAlgClosed.splits q).roots_map (algebraMap Qbar K), Multiset.mem_map] at hmem
  obtain ⟨c', -, hc'⟩ := hmem
  exact ⟨c', hc'.symm⟩

theorem exists_galois_lift_of_fixes_base {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F Qbar]
    [Algebra K₀ K] [Algebra Qbar K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F Qbar K]
    (ρ : (Qbar ≃ₐ[F] Qbar) →* (K ≃+* K))
    (hEquivariant14 : ∀ γ c, ρ γ (algebraMap Qbar K c) = algebraMap Qbar K (γ c))
    (hFixBase3 : ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a)
    (hadj : IntermediateField.adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤)
    (j : K ≃+* K) (hj : ∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) :
    ∃ γ : Qbar ≃ₐ[F] Qbar, ∀ y, j y = ρ γ y := by
  have hi : Function.Injective (algebraMap Qbar K) := (algebraMap Qbar K).injective
  let g := pull (algebraMap Qbar K) hi ((j : K →+* K).comp (algebraMap Qbar K))
    (exists_algebra_map_eq_of_endomorphism (j : K →+* K))
  let g' := pull (algebraMap Qbar K) hi ((j.symm : K →+* K).comp (algebraMap Qbar K))
    (exists_algebra_map_eq_of_endomorphism (j.symm : K →+* K))
  have hg : ∀ c, algebraMap Qbar K (g c) = j (algebraMap Qbar K c) := fun c =>
    pull_apply_eq _ hi _ _ c
  have hg' : ∀ c, algebraMap Qbar K (g' c) = j.symm (algebraMap Qbar K c) := fun c =>
    pull_apply_eq _ hi _ _ c
  have h1 : g.comp g' = RingHom.id Qbar := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.apply_symm_apply]
  have h2 : g'.comp g = RingHom.id Qbar := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.symm_apply_apply]
  let γ : Qbar ≃ₐ[F] Qbar := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom g g' h1 h2) fun a => by
    apply hi
    show algebraMap Qbar K (g _) = _
    rw [hg, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K₀ K, hj]
  refine ⟨γ, fun y => ?_⟩
  have hle : Subfield.closure (Set.range (algebraMap Qbar K) ∪ Set.range (algebraMap K₀ K)) ≤
      RingHom.eqLocusField (j : K →+* K) ((ρ γ : K ≃+* K) : K →+* K) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · show j (algebraMap Qbar K c) = ρ γ (algebraMap Qbar K c)
      rw [hEquivariant14, ← hg]; rfl
    · show j (algebraMap K₀ K a) = ρ γ (algebraMap K₀ K a)
      rw [hj, hFixBase3]
  rw [← IntermediateField.adjoin_toSubfield, hadj, IntermediateField.top_toSubfield] at hle
  exact hle (Subfield.mem_top y)

end plane_model_reduction_proof

theorem plane_model_reduction_proof : PlaneModelReduction3 := by
  intro hSetup F K₀ _ _ _ _ hBaseExt K _ _ _ _ _ _ _ _ X d hadj hx hD n z G hP
  obtain ⟨⟨ρ, hEquivariant14, hFixBase3⟩, hfix, -⟩ := hSetup F K₀ hBaseExt K X d hadj hx hD
  obtain ⟨hPointData2, hGNonneg, hGZero, hMonicRelation⟩ := hP
  have hinj : Function.Injective (algebraMap F Qbar) := (algebraMap F Qbar).injective
  have hsupp : (G.map (algebraMap F Qbar)).support = G.support :=
    MvPolynomial.support_map_of_injective G hinj
  have hImageProp : SmoothCurveData.IsBoundedPlanePresentation n (fun i => algebraMap K₀ K (z i))
      (G.map (algebraMap F Qbar)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      have ha : a ∈ IntermediateField.adjoin F (Set.range z) := hPointData2 ▸ IntermediateField.mem_top
      let φ := IsScalarTower.toAlgHom F K₀ K
      have h1 : φ a ∈ (IntermediateField.adjoin F (Set.range z)).map φ := ⟨a, ha, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at h1
      have hle : IntermediateField.adjoin F (Set.range (φ ∘ z)) ≤
          (IntermediateField.adjoin Qbar
            (Set.range fun i => algebraMap K₀ K (z i))).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin Qbar _ hy
      exact hle h1
    · intro h
      exact hGNonneg (MvPolynomial.map_injective _ hinj (by rw [h, map_zero]))
    · rw [MvPolynomial.aeval_map_algebraMap]
      show MvPolynomial.aeval (algebraMap K₀ K ∘ z) G = 0
      rw [MvPolynomial.aeval_algebraMap_apply, hGZero, map_zero]
    · unfold MvPolynomial.totalDegree
      rw [hsupp]
      exact hMonicRelation
  let C : GaloisEquivariantPlaneModel F K n :=
    { ρ := ρ
      z := fun i => algebraMap K₀ K (z i)
      G := G.map (algebraMap F Qbar)
      hFixed66 := hEquivariant14
      fix := fun γ i => hFixBase3 γ (z i)
      coeff_bounds2 := hImageProp
      rat := fun m => ⟨G.coeff m, (MvPolynomial.coeff_map _ _ _).symm⟩ }
  have hH : C.H = Coordinates4.absoluteLogHeight2 (fun o : Option (G.map (algebraMap F Qbar)).support =>
      o.elim 1 fun m => algebraMap F Qbar (G.coeff m)) := by
    show ht _ = _
    unfold ht
    congr 1
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [hH]
    refine (plane_model_reduction_proof.finrank_mul_height_le_sum_log_height (fun m : (G.map (algebraMap F Qbar)).support => G.coeff m)).trans
      (le_of_eq ?_)
    rw [Finset.sum_coe_sort (G.map (algebraMap F Qbar)).support
      (fun m => Height.logHeight₁ (G.coeff m)),
      hsupp]
    rfl
  · rw [hH]
    unfold Coordinates4.absoluteLogHeight2
    exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  · intro y
    constructor
    · intro hy
      refine hfix y fun j hj => ?_
      obtain ⟨γ, hγ⟩ := plane_model_reduction_proof.exists_galois_lift_of_fixes_base ρ hEquivariant14 hFixBase3 hadj j hj
      rw [hγ]
      exact hy γ fun a => γ.commutes a
    · rintro ⟨a, rfl⟩ γ _
      exact hFixBase3 γ a
  · intro E _ _ y hy γ hγ
    have hle : Subfield.closure (Set.range (algebraMap K₀ K) ∪
        Set.range fun a : E => algebraMap Qbar K (up a)) ≤
        RingHom.eqLocusField ((ρ γ : K ≃+* K) : K →+* K) (RingHom.id K) := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact hFixBase3 γ a
      · show ρ γ (algebraMap Qbar K (up a)) = algebraMap Qbar K (up a)
        rw [hEquivariant14, hγ]
    exact hle hy

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
