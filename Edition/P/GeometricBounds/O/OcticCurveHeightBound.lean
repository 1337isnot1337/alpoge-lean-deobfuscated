/- Reading edition
Combines order and leading coefficient lemmas for Laurent series, scaling of pluriform
differentials and divisorial bounds to prove a height bound for points on the octic family
of curves.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace OcticHeightBound

theorem derivative_const_add_single_one {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, algebraMap_eq_single_zero]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def restrictDerivationToInt {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (valueMap5 : Derivation F L M) : Derivation ℤ L M where
  toFun := valueMap5
  map_add' := valueMap5.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (valueMap5 x)
    exact (map_zsmul valueMap5 n x).trans h1.symm
  map_one_eq_zero' := valueMap5.map_one_eq_zero
  leibniz' := valueMap5.leibniz

theorem restrict_derivation_to_int_apply {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (valueMap5 : Derivation F L M) (f : L) :
    restrictDerivationToInt valueMap5 f = valueMap5 f := rfl

theorem order_coeff_mul_of_order_zero {F : Type} [Field F] {Y W : F⸨X⸩} {b c : F} (hY : Y.order = 0)
    (hb : Y.coeff 0 = b) (hbNe17 : b ≠ 0) (hW : W.order = 0) (hc : W.coeff 0 = c) (hc0 : c ≠ 0) :
    (Y * W).order = 0 ∧ (Y * W).coeff 0 = b * c := by
  have hYNe10 : Y ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hb; exact hbNe17 hb.symm
  have hWNe4 : W ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hc; exact hc0 hc.symm
  refine ⟨by rw [HahnSeries.order_mul hYNe10 hWNe4, hY, hW, add_zero], ?_⟩
  have := HahnSeries.coeff_mul_order_add_order Y W
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hY, hW, add_zero] at this
  rw [this, hb, hc]

theorem coeff_zero_const_div {F : Type} [Field F] (c : F) {Z : F⸨X⸩} {z : F} (hDataZ : Z.order = 0)
    (hz : Z.coeff 0 = z) (hzNe21 : z ≠ 0) : (algebraMap F F⸨X⸩ c / Z).coeff 0 = c / z := by
  have hZNe : Z ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hz; exact hzNe21 hz.symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hC : algebraMap F F⸨X⸩ c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have hDivMul : algebraMap F F⸨X⸩ c / Z * Z = algebraMap F F⸨X⸩ c := div_mul_cancel₀ _ hZNe
  have hDivNe : algebraMap F F⸨X⸩ c / Z ≠ 0 := div_ne_zero hC hZNe
  have hOrderZero : (algebraMap F F⸨X⸩ c / Z).order = 0 := by
    have h1 := HahnSeries.order_mul hDivNe hZNe
    rw [hDivMul, hDataZ, add_zero, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h1
    rw [LaurentSeries.algebraMap_apply]
    exact h1.symm
  have h2 := HahnSeries.coeff_mul_order_add_order (algebraMap F F⸨X⸩ c / Z) Z
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hOrderZero, hDataZ, hz, add_zero, hDivMul] at h2
  have h3 : (algebraMap F F⸨X⸩ c).coeff 0 = c := by simp [LaurentSeries.algebraMap_apply]
  rw [h3] at h2
  rw [eq_div_iff hzNe21, ← h2]

theorem isPluriform_const_mul {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {θ : F⸨X⸩} (c : F)
    (h : IsPluriform2 1 A θ) : IsPluriform2 1 A (algebraMap F F⸨X⸩ c * θ) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      h.1 n hn, smul_zero]
  · have := Submodule.smul_mem _ (algebraMap F A c) h.2
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem finite_place_int_cast_le_one9 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (z : ℤ) :
    v (z : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v]
  have := FinitePlace.norm_le_one F v.maximalIdeal (z : 𝓞 F)
  simpa using this

theorem exists_common_inverse_sq_scale {m1 secondMass : ℝ≥0∞} (h1 : m1 < ⊤) (h2 : secondMass < ⊤) :
    ∃ s : ℕ, 0 < s ∧ 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m1) ≤ 1 ∧
      16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * secondMass) ≤ 1 := by
  have t : ∀ m : ℝ≥0∞, m < ⊤ → ∀ᶠ s : ℕ in atTop, 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m) ≤ 1 := by
    intro m hm
    have h0 : Tendsto (fun s : ℕ => ((s ^ 2 : ℕ) : ℝ≥0∞)⁻¹) atTop (nhds 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h3 : Tendsto (fun s : ℕ => 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m)) atTop (nhds 0) := by
      have := ENNReal.Tendsto.const_mul (a := 16) (ENNReal.Tendsto.mul_const h0 (Or.inr hm.ne))
        (Or.inr ENNReal.ofNat_ne_top)
      simp only [zero_mul, mul_zero] at this
      refine this.congr fun s => ?_
      simp [Nat.cast_pow, ENNReal.inv_pow]
    exact (h3.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  obtain ⟨s, ⟨hs1, hsBound10⟩, hs0⟩ := (((t m1 h1).and (t secondMass h2)).and (eventually_gt_atTop 0)).exists
  exact ⟨s, hs0, hs1, hsBound10⟩

theorem isPluriform_of_divisorial_bounds {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (loc : IsPluriformOfLocalDifferentials) (g : ℕ) (j : K →ₐ[F] F⸨X⸩) (hgen : HasRiemannRochGenus F K g)
    (ht : ∃ t, (j t).order = 1) (valueMap5 : Derivation F F⸨X⸩ F⸨X⸩)
    (hD0 : ∀ f, valueMap5 f = LaurentSeries.derivative F f) (s : Set K) (f x : K) (hx : valueMap5 (j x) = 1)
    (h : ∀ (M : Type) [AddCommGroup M] [Module K M] (D : Derivation ℤ K M)
      (O : ValuationSubring K), IsGeneratedLocalDifferential O D s (f • D x)) :
    IsPluriform2 1 (regularOff2 j) (j f) := by
  let _ : Algebra K F⸨X⸩ := (j : K →+* F⸨X⸩).toAlgebra
  let D : Derivation ℤ K F⸨X⸩ :=
    { toFun := fun u => valueMap5 (j u)
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun n u => by
        simp only [RingHom.id_apply]
        rw [map_zsmul j n u, map_zsmul valueMap5 n (j u)]
      map_one_eq_zero' := by
        show valueMap5 (j 1) = 0
        rw [map_one]
        exact valueMap5.map_one_eq_zero
      leibniz' := fun a b => by
        show valueMap5 (j (a * b)) = a • valueMap5 (j b) + b • valueMap5 (j a)
        rw [map_mul, valueMap5.leibniz]
        rfl }
  have hD : ∀ u, D u = valueMap5 (j u) := fun u => rfl
  refine loc F K g j hgen ht (j f) fun O _ => ?_
  have hm := h F⸨X⸩ D O
  have e : f • D x = j f := by
    rw [hD, hx, Algebra.smul_def, mul_one]
    rfl
  rw [IsGeneratedLocalDifferential, e] at hm
  refine AddSubgroup.closure_mono ?_ hm
  rintro m ⟨a, ha, u, hu, -, rfl⟩
  refine ⟨a, ha, u, hu, ?_⟩
  rw [Algebra.smul_def, hD, hD0]
  rfl

theorem map_aeval_int18 {A B : Type} [Ring A] [Ring B] (f : A →+* B) (x : A) (p : ℤ[X]) :
    f (aeval x p) = aeval (f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

end OcticHeightBound

theorem octic_height_bound_holds : OcticHeightReduction := by
  intro hSetup loc eventually_forall_of_choice hLawExist law two jacobian_valuation_bound_of_inputs homogeneousBound initialBound3 n r α β B hn hFH
  obtain ⟨N, hN, hNSpec⟩ := initialBound3 n hn
  obtain ⟨R, hR, hRSpec⟩ := homogeneousBound n hn
  obtain ⟨N', hN', hsep⟩ := jacobian_valuation_bound_of_inputs n hn
  have hSepC := (hsep ℂ (by exact_mod_cast hN')).2
  rw [Polynomial.map_mul] at hSepC
  have hSepLeft := hSepC.of_mul_left
  have hDegThree : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)).natDegree = 3 := by
    have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)) = X ^ 3 - C 2 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      rw [← map_ofNat C 2]
    rw [this, Polynomial.natDegree_X_pow_sub_C]
  have hm1 := law.2 _ hSepLeft hDegThree.ge
  have hLaw := law.2 _ hSepC (by
    rw [Polynomial.natDegree_mul hSepLeft.ne_zero hSepC.of_mul_right.ne_zero]
    omega)
  obtain ⟨s, hs0, hs1, hsBound10⟩ := OcticHeightBound.exists_common_inverse_sq_scale hm1 hLaw
  set M : ℤ := N * (small (n + 1) : ℤ) with hMDef
  have hM : M ≠ 0 := mul_ne_zero hN (by exact_mod_cast (Nat.factorial_pos _).ne')
  refine ⟨|α| * r * Real.log |(M : ℝ)| + B + r * Real.log R + r * Real.log s, ?_⟩
  intro F _ _ a b c hr hb hc hab hac
  obtain ⟨K, _, _, x, y, w, j, hy2, hFrameDecomp, hyAux, hValAux, hEmbeddingAux3, hgen, hReductionBound⟩ :=
    hNSpec F a b c hb hc hab hac
  obtain ⟨S, hS, hS0, hS1⟩ := hSetup.input_bound F M hM
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, hyAux.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, hNorm⟩ := hSetup.scheme_geometric_inputs F K (n + 1) j (Nat.succ_pos n) hgen ht
  have hGoodPlaces : ∀ v ∉ S, HasSmoothIntegralModel (n + 1) (regularOff2 j) v.1 := by
    intro v hvNotS
    have h1 := hS v hvNotS
    have hN1 := OcticHeightBound.finite_place_int_cast_le_one9 v N
    have hs1 := OcticHeightBound.finite_place_int_cast_le_one9 v (small (n + 1) : ℤ)
    rw [hMDef, Int.cast_mul, map_mul] at h1
    have hvNNonneg : 0 ≤ v N := apply_nonneg _ _
    have hs0 : 0 ≤ v ((small (n + 1) : ℤ) : F) := apply_nonneg _ _
    have e1 : v (N : F) = 1 := by nlinarith
    have e2 : v ((small (n + 1) : ℤ) : F) = 1 := by nlinarith
    exact hNorm v (by exact_mod_cast e2) (hReductionBound v e1)
  have hle := hFH F F hr (regularOff2 j) S hpc hGoodPlaces 1 one_pos
  simp only [Module.finrank_self, Nat.cast_one, one_mul] at hle
  obtain ⟨valueMap5, hD0⟩ := hSetup.leibniz F
  have hValOne : valueMap5 (j x) = 1 := by rw [hD0, hyAux.1, OcticHeightBound.derivative_const_add_single_one]
  have hyw := OcticHeightBound.order_coeff_mul_of_order_zero hyAux.2.1 hyAux.2.2.1 hyAux.2.2.2 hValAux.2.1 hValAux.2.2.1 hValAux.2.2.2
  have hYNe10 : j y ≠ 0 := by
    intro h0
    have := hyAux.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have hWNe4 : j w ≠ 0 := by
    intro h0
    have := hValAux.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hc this.symm
  have hCurve : j y ^ 2 = j x ^ 3 - 2 := by rw [← map_pow, hy2, map_sub, map_pow, map_ofNat]
  have hywAux : y * w ≠ 0 := by
    intro h0
    apply mul_ne_zero hYNe10 hWNe4
    rw [← map_mul, h0, map_zero]
  have hjMem : ∀ f : K, j f ∈ Subfield.closure (regularOff2 j : Set F⸨X⸩) := by
    intro f
    obtain ⟨e, he0, he, hef⟩ := (hSetup.order_nonpos_and_gap_encard_eq F K (n + 1) j hgen ht).2.2 f
    have h1 : j e ∈ regularOff2 j := Algebra.subset_adjoin ⟨e, he, rfl⟩
    have h2 : j (e * f) ∈ regularOff2 j := Algebra.subset_adjoin ⟨e * f, hef, rfl⟩
    have hjeNe : j e ≠ 0 := (_root_.map_ne_zero j).mpr he0
    have : j f = j (e * f) / j e := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have hClosureLe : Subfield.closure {j x, j y, j w} ≤ Subfield.closure (regularOff2 j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hjMem x, hjMem y, hjMem w]
  set θ := j ((R : K) / (y * w)) with hθ
  set θ' := j ((R : K) / y) with hThetaDef4
  have hThetaEq : θ = (R : F⸨X⸩) / (j y * j w) := by rw [hθ, map_div₀, map_natCast, map_mul]
  have hThetaPrimeEq : θ' = (R : F⸨X⸩) / j y := by rw [hThetaDef4, map_div₀, map_natCast]
  have hThetaCoeff : θ.coeff 0 = R / (b * c) := by
    rw [hThetaEq, ← map_natCast (algebraMap F F⸨X⸩) R]
    exact OcticHeightBound.coeff_zero_const_div _ hyw.1 hyw.2 (mul_ne_zero hb hc)
  have hThetaPrimeCoeff : θ'.coeff 0 = R * c / (b * c) := by
    rw [hThetaPrimeEq, ← map_natCast (algebraMap F F⸨X⸩) R,
      OcticHeightBound.coeff_zero_const_div _ hyAux.2.1 hyAux.2.2.1 hyAux.2.2.2]
    field_simp
  have hThetaPluriform : IsPluriform2 1 (regularOff2 j) θ :=
    OcticHeightBound.isPluriform_of_divisorial_bounds loc (n + 1) j hgen ht valueMap5 hD0 {x, y, w} _ x hValOne
      fun M _ _ D O => (hRSpec K M D O x y w hywAux hy2 hFrameDecomp).2
  have hThetaPrimePluriform : IsPluriform2 1 (regularOff2 j) θ' :=
    OcticHeightBound.isPluriform_of_divisorial_bounds loc (n + 1) j hgen ht valueMap5 hD0 {x, y, w} _ x hValOne
      fun M _ _ D O => (hRSpec K M D O x y w hywAux hy2 hFrameDecomp).1
  have hint : ∀ v : FinitePlace F, IsIntegralForm2 1 (regularOff2 j) θ v.1 ∧
      IsIntegralForm2 1 (regularOff2 j) θ' v.1 := by
    intro v
    have hs' := fun O => hRSpec F⸨X⸩ F⸨X⸩ (OcticHeightBound.restrictDerivationToInt valueMap5) O (j x) (j y) (j w)
      (mul_ne_zero hYNe10 hWNe4) hCurve (by
        rw [← map_pow, hFrameDecomp]
        exact OcticHeightBound.map_aeval_int18 (j : K →+* F⸨X⸩) x (shiftedPowerAddOne n))
    refine ⟨fun O _ => ?_, fun O _ => ?_⟩
    · obtain ⟨u, hu, huProp2⟩ := eventually_forall_of_choice F⸨X⸩ (OcticHeightBound.restrictDerivationToInt valueMap5) O _ _ (hs' O).2
      refine ⟨u, hClosureLe hu, ?_⟩
      rw [OcticHeightBound.restrict_derivation_to_int_apply, OcticHeightBound.restrict_derivation_to_int_apply, hValOne, smul_eq_mul, mul_one,
        hD0] at huProp2
      rw [pow_one, hThetaEq]
      exact huProp2
    · obtain ⟨u, hu, huProp2⟩ := eventually_forall_of_choice F⸨X⸩ (OcticHeightBound.restrictDerivationToInt valueMap5) O _ _ (hs' O).1
      refine ⟨u, hClosureLe hu, ?_⟩
      rw [OcticHeightBound.restrict_derivation_to_int_apply, OcticHeightBound.restrict_derivation_to_int_apply, hValOne, smul_eq_mul, mul_one,
        hD0] at huProp2
      rw [pow_one, hThetaPrimeEq]
      exact huProp2
  set k : F := (s : F)⁻¹ with hk
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0.ne'
  have hRNeF : (R : F) ≠ 0 := by exact_mod_cast hR
  have hRNe : (R : F⸨X⸩) ≠ 0 := by
    rw [← map_natCast (algebraMap F F⸨X⸩)]
    exact (_root_.map_ne_zero _).2 hRNeF
  have hyCurve : y ^ 2 = aeval x ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F)) := by
    rw [hy2, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_sub, map_pow,
      Polynomial.aeval_X, map_ofNat]
  have hywCurve : (y * w) ^ 2 = aeval x (((X ^ 3 - 2) * shiftedPowerAddOne n : ℤ[X]).map (Int.castRingHom F)) := by
    rw [mul_pow, hy2, hFrameDecomp, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_mul, map_sub,
      map_pow, Polynomial.aeval_X, map_ofNat]
  have hFrame : IsLocalExpansionAt j x (y * w) a (b * c) :=
    ⟨hyAux.1, by rw [map_mul]; exact hyw.1, by rw [map_mul]; exact hyw.2, mul_ne_zero hb hc⟩
  have hj1 : j (aeval x (C k) / y) = algebraMap F F⸨X⸩ (k / R) * θ' := by
    rw [hThetaPrimeEq, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast]
    field_simp
  have hj2 : j (aeval x (C k) / (y * w)) = algebraMap F F⸨X⸩ (k / R) * θ := by
    rw [hThetaEq, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast, map_mul]
    field_simp
  have hCoeffDivY : (j (aeval x (C k) / y)).coeff 0 = k / b := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes]
    exact OcticHeightBound.coeff_zero_const_div k hyAux.2.1 hyAux.2.2.1 hb
  have hCoeffDivYw : (j (aeval x (C k) / (y * w))).coeff 0 = k / (b * c) := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_mul]
    exact OcticHeightBound.coeff_zero_const_div k hyw.1 hyw.2 (mul_ne_zero hb hc)
  let η : InfinitePlace F → F⸨X⸩ := fun v =>
    if 1 ≤ v c then j (aeval x (C k) / y) else j (aeval x (C k) / (y * w))
  have hη : ∀ v, IsPluriform2 1 (regularOff2 j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → HasUnitMass2 1 (regularOff2 j) (η v) σ := by
    intro v
    by_cases hvNotS : 1 ≤ v c
    · simp only [η, hvNotS, ↓reduceIte]
      refine ⟨by rw [hj1]; exact OcticHeightBound.isPluriform_const_mul _ hThetaPrimePluriform,
        by rw [hCoeffDivY]; exact div_ne_zero (inv_ne_zero hsF) hb, fun σ _ => ?_⟩
      refine hLawExist F K (n + 1) _ (C k) x y a b j σ hgen hyAux hyCurve ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have hNorm19 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [hEmbeddingAux3, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', hNorm19]
      convert hs1 using 2
      norm_num
    · simp only [η, hvNotS, ↓reduceIte]
      refine ⟨by rw [hj2]; exact OcticHeightBound.isPluriform_const_mul _ hThetaPluriform,
        by rw [hCoeffDivYw]; exact div_ne_zero (inv_ne_zero hsF) (mul_ne_zero hb hc), fun σ _ => ?_⟩
      refine hLawExist F K (n + 1) _ (C k) x (y * w) a (b * c) j σ hgen hFrame hywCurve ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have hNorm19 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [hEmbeddingAux3, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', hNorm19, Polynomial.map_mul]
      convert hsBound10 using 2
      norm_num
  have key := two F (regularOff2 j) η θ θ' (b * c) c R _ (mul_ne_zero hb hc) hR hη hThetaPluriform hThetaPrimePluriform
    hThetaCoeff hThetaPrimeCoeff (fun v => ⟨fun _ => (hint v).1, (hint v).2⟩) hle
  have hsPos : (0 : ℝ) < s := by exact_mod_cast hs0
  have hLogEq : ∀ v : InfinitePlace F,
      Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c) = -Real.log s := by
    intro v
    have hvs : v (s : F) = s := InfinitePlace.map_natCast v s
    have hvc : 0 < v c := InfinitePlace.pos_iff.2 hc
    by_cases hvNotS : 1 ≤ v c
    · simp only [η, hvNotS, ↓reduceIte]
      rw [hCoeffDivY, Real.posLog_eq_log (by rw [abs_of_pos hvc]; exact hvNotS)]
      have : k / b * (b * c) = k * c := by field_simp
      rw [this, map_mul, hk, map_inv₀, hvs, Real.log_mul (inv_ne_zero hsPos.ne') hvc.ne',
        Real.log_inv]
      ring
    · simp only [η, hvNotS, ↓reduceIte]
      rw [hCoeffDivYw, (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_pos hvc]; exact (not_le.1 hvNotS).le)]
      have : k / (b * c) * (b * c) = k := by field_simp
      rw [this, hk, map_inv₀, hvs, Real.log_inv]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) *
      (Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c)) = -(finrank ℚ F * Real.log s) := by
    simp_rw [hLogEq]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  rw [hsum] at key
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have hLogRNonneg : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have hls : 0 ≤ Real.log s := Real.log_natCast_nonneg s
  have hLogMNonneg : 0 ≤ Real.log |(M : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM
  have h1 : α * primeSum2 (S : Set (FinitePlace F)) ≤ |α| * r * Real.log |(M : ℝ)| := by
    calc α * primeSum2 (S : Set (FinitePlace F))
        ≤ |α| * primeSum2 (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ |α| * (r * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hLogMNonneg) (abs_nonneg α)
      _ = |α| * r * Real.log |(M : ℝ)| := by ring
  have h2 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd hLogRNonneg
  have h3 : (finrank ℚ F : ℝ) * Real.log s ≤ r * Real.log s := mul_le_mul_of_nonneg_right hd hls
  linarith

end ArithmeticCore.MilnorWood2.Algebra3
