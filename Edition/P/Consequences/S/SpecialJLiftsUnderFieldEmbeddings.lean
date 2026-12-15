/- Reading edition
Establishes compatibility of Laurent series, torsion points, adapted lifts, and quotient
j-expansions with field embeddings and constructs subfield lifts from coefficient
membership.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve
open scoped Classical

section Maps

variable {K L : Type} [Field K] [Field L]

private noncomputable def mapLaurentSeries (f : K →+* L) : LaurentSeries K →+* LaurentSeries L where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

private theorem map_laurent_series_coeff (f : K →+* L) (x : LaurentSeries K) (n : ℤ) :
    (mapLaurentSeries f x).coeff n = f (x.coeff n) := rfl

private theorem map_laurent_series_injective (f : K →+* L) : Function.Injective (mapLaurentSeries f) := by
  intro x y h
  ext n
  have h' := congrArg (fun z : LaurentSeries L ↦ z.coeff n) h
  simp only [map_laurent_series_coeff] at h'
  exact f.injective h'

private theorem map_laurent_series_of_power_series (f : K →+* L) (x : K⟦X⟧) :
    mapLaurentSeries f (HahnSeries.ofPowerSeries ℤ K x) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f x) := by
  ext n
  rw [map_laurent_series_coeff]
  rcases lt_or_ge n 0 with hn | hn
  · simp [PowerSeries.coeff_coe, hn]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]

private theorem map_laurent_series_single_one (f : K →+* L) :
    mapLaurentSeries f (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  ext n
  rw [map_laurent_series_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem map_laurent_series_aeval (f : K →+* L) (s : LaurentSeries K) (P : Polynomial K) :
    mapLaurentSeries f (Polynomial.aeval s P) = Polynomial.aeval (mapLaurentSeries f s) (P.map f) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, HahnSeries.algebraMap_apply',
    map_laurent_series_of_power_series]
  congr 1
  simp

private theorem familyCurve_map3 {A B : Type} [CommRing A] [CommRing B] (F : A →+* B) (j₀ : ℤ)
    (t : A) : (specialJFamily j₀ t).map F = specialJFamily j₀ (F t) := by
  unfold specialJFamily
  split_ifs <;> ext <;>
    simp only [neg_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_mul, neg_inj] <;>
    rw [map_ofNat]

private theorem map_special_j_laurent_curve (f : K →+* L) (j₀ : ℤ) :
    (specialJLaurentCurve K j₀).map (mapLaurentSeries f) = specialJLaurentCurve L j₀ := by
  change (specialJFamily j₀ _).map _ = specialJFamily j₀ _
  rw [familyCurve_map3, map_laurent_series_single_one]

private theorem derivative_map3 (f : K →+* L) (ψ : K⟦X⟧) :
    derivative (PowerSeries.map f ψ) = PowerSeries.map f (derivative ψ) := by
  ext n
  simp [coeff_derivative, PowerSeries.coeff_map]

end Maps

section Points

variable {A B : Type} [Field A] [Field B]

private noncomputable def pointMapHom (F : A →+* B) (W : WeierstrassCurve A) :
    W.toAffine.Point →+ (W.map F).toAffine.Point :=
  letI : Algebra A B := F.toAlgebra
  Affine.Point.map (W' := W) (S := A) (Algebra.ofId A B)

private theorem map_affine_point_some (F : A →+* B) (W : WeierstrassCurve A) {x y : A}
    (h : W.toAffine.Nonsingular x y) (h' : (W.map F).toAffine.Nonsingular (F x) (F y)) :
    pointMapHom F W (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := rfl

private theorem pointMapHom_injective (F : A →+* B) (W : WeierstrassCurve A) :
    Function.Injective (pointMapHom F W) := by
  let _ : Algebra A B := F.toAlgebra
  exact Affine.Point.map_injective (W' := W) (S := A) (Algebra.ofId A B)

private theorem xRep_pointMapHom (F : A →+* B) (W : WeierstrassCurve A) (P : W.toAffine.Point)
    (i : Fin 2) : (pointMapHom F W P).xRep i = F (P.xRep i) := by
  rcases P with _ | ⟨x, y, h⟩
  · change (pointMapHom F W 0).xRep i = F ((0 : W.toAffine.Point).xRep i)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases i <;> simp
  · rw [map_affine_point_some F W h ((Affine.map_nonsingular _ F.injective x y).mpr h),
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    fin_cases i <;> simp

private noncomputable def mapAffinePointTo2 (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst hW
  exact pointMapHom F W

private theorem map_affine_point_to_some2 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') {x y : A} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (F x) (F y)) :
    mapAffinePointTo2 F hW (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := by
  subst hW
  rfl

private theorem map_affine_point_to_injective2 (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : Function.Injective (mapAffinePointTo2 F hW) := by
  subst hW
  exact pointMapHom_injective F W

private theorem map_affine_point_to_xRep (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (P : W.toAffine.Point) (i : Fin 2) :
    (mapAffinePointTo2 F hW P).xRep i = F (P.xRep i) := by
  subst hW
  exact xRep_pointMapHom F W P i

private theorem map_j_invariant (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') : F (jInv2 W) = jInv2 W' := by
  subst hW
  simp only [jInv2, map_div₀, map_pow, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

private theorem map_quotient_j (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (p : ℕ) (P : W.toAffine.Point) :
    F (torsionInvariant W p P) = torsionInvariant W' p (mapAffinePointTo2 F hW P) := by
  subst hW
  have hk : ∀ k : ℕ, k • mapAffinePointTo2 F rfl P = mapAffinePointTo2 F rfl (k • P) :=
    fun k ↦ (map_nsmul _ k P).symm
  simp only [torsionInvariant, normalizedTorsionProduct, importedTwoCubic, hk, map_affine_point_to_xRep, WeierstrassCurve.map_c₄,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_Δ, map_div₀, map_mul, map_pow, map_sum, map_prod, map_add, map_ofNat]

end Points

section Transfer

variable {K L : Type} [Field K] [Field L]

private theorem special_j_prime_norm_data_map_iff (f : K →+* L) (p : ℕ) (j₀ a b l : ℤ) (θ : K) :
    SpecialJPrimeNormData p j₀ a b l (f θ) ↔ SpecialJPrimeNormData p j₀ a b l θ := by
  have h₁ : f θ ^ 2 + 1 = f (θ ^ 2 + 1) := by simp
  have h₂ : f θ ^ 2 + f θ + 1 = f (θ ^ 2 + θ + 1) := by simp
  simp only [SpecialJPrimeNormData, h₁, h₂, map_eq_zero_iff f f.injective]

private theorem special_j_automorphism_x_map (f : K →+* L) (j₀ : ℤ) (θ x : K) :
    specialJAutomorphismX j₀ (f θ) (f x) = f (specialJAutomorphismX j₀ θ x) := by
  unfold specialJAutomorphismX
  split_ifs <;> simp

private def SatisfiesLiftEquation {R : Type} [CommRing R] (φ x y : R⟦X⟧) : Prop :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
    derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem lift_equation_map_iff (f : K →+* L) (φ x y : K⟦X⟧) :
    SatisfiesLiftEquation (PowerSeries.map f φ) (PowerSeries.map f x) (PowerSeries.map f y) ↔
      SatisfiesLiftEquation φ x y := by
  refine Iff.trans ?_ (PowerSeries.map_injective f f.injective).eq_iff
  simp only [SatisfiesLiftEquation, map_mul, map_sub, map_add, map_pow, map_ofNat, derivative_map3]

private theorem is_adapted_lift_map_iff (f : K →+* L) (j u : K) (φ : K⟦X⟧) :
    IsNormalizedSchwarzianSolution (f j) (f u) (PowerSeries.map f φ) ↔ IsNormalizedSchwarzianSolution j u φ := by
  have hx : PowerSeries.map f (C j + X) = C (f j) + X := by simp
  have hy : PowerSeries.map f (C j + φ) = C (f j) + PowerSeries.map f φ := by simp
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply] at h₀
      exact (map_eq_zero_iff f f.injective).mp h₀
    · rw [PowerSeries.coeff_map] at h₁
      exact f.injective h₁
    · rintro x y rfl rfl
      exact (lift_equation_map_iff f φ _ _).mp (h₂ _ _ hx hy)
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply, h₀, map_zero]
    · rw [PowerSeries.coeff_map, h₁]
    · rintro x y rfl rfl
      have h := (lift_equation_map_iff f φ (C j + X) (C j + φ)).mpr (h₂ _ _ rfl rfl)
      rwa [hx, hy] at h

private noncomputable abbrev mapSpecialJPoint (f : K →+* L) (j₀ : ℤ) :
    (specialJLaurentCurve K j₀).toAffine.Point →+ (specialJLaurentCurve L j₀).toAffine.Point :=
  mapAffinePointTo2 (mapLaurentSeries f) (map_special_j_laurent_curve f j₀)

private theorem map_quotient_j_truncation_error (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (φ : K⟦X⟧) (μ : ℕ) :
    mapLaurentSeries f (torsionInvariant (specialJLaurentCurve K j₀) p T - j₀ -
        Polynomial.aeval (jInv2 (specialJLaurentCurve K j₀) - j₀) (trunc μ φ)) =
      torsionInvariant (specialJLaurentCurve L j₀) p (mapSpecialJPoint f j₀ T) - j₀ -
        Polynomial.aeval (jInv2 (specialJLaurentCurve L j₀) - j₀) (trunc μ (PowerSeries.map f φ)) := by
  rw [map_sub, map_sub, map_intCast, map_quotient_j, map_laurent_series_aeval, map_sub, map_intCast,
    map_j_invariant (mapLaurentSeries f) (map_special_j_laurent_curve f j₀), trunc_map]

private theorem map_j_difference_pow_mul_series (f : K →+* L) (j₀ : ℤ) (g : K⟦X⟧) (μ : ℕ) :
    mapLaurentSeries f ((jInv2 (specialJLaurentCurve K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g) =
      (jInv2 (specialJLaurentCurve L j₀) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f g) := by
  rw [map_mul, map_pow, map_sub, map_intCast, map_j_invariant (mapLaurentSeries f) (map_special_j_laurent_curve f j₀),
    map_laurent_series_of_power_series]

private theorem quotient_j_expansion_map (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (φ : K⟦X⟧) (h : isTorsionInvariantExpansion p j₀ T φ) :
    isTorsionInvariantExpansion p j₀ (mapSpecialJPoint f j₀ T) (PowerSeries.map f φ) := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, h.1, map_zero]
  · obtain ⟨g, hg⟩ := h.2 μ
    exact ⟨PowerSeries.map f g, by rw [← map_quotient_j_truncation_error, ← map_j_difference_pow_mul_series, hg]⟩

private theorem map_special_j_point_smul_xRep (f : K →+* L) (j₀ : ℤ)
    (T : (specialJLaurentCurve K j₀).toAffine.Point) (k : ℕ) :
    (k • mapSpecialJPoint f j₀ T).xRep 0 = mapLaurentSeries f ((k • T).xRep 0) := by
  rw [← map_nsmul, map_affine_point_to_xRep]

end Transfer


section Descent

variable {K L : Type} [Field K] [Field L]

private theorem constantCoeff_map_series (f : K →+* L) (z : K⟦X⟧) :
    constantCoeff (PowerSeries.map f z) = f (constantCoeff z) := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply]

private theorem exists_laurent_series_over_subfield (K₀ : Subfield K) (x : LaurentSeries K)
    (hx : ∀ n, x.coeff n ∈ K₀) : ∃ z : LaurentSeries K₀, mapLaurentSeries K₀.subtype z = x :=
  ⟨{ coeff := fun n ↦ ⟨x.coeff n, hx n⟩
     isPWO_support' := x.isPWO_support.mono fun _ hn h ↦ hn (Subtype.ext h) }, by ext; rfl⟩

private theorem exists_power_series_over_subfield (K₀ : Subfield K) (x : K⟦X⟧) (hx : ∀ n, coeff n x ∈ K₀) :
    ∃ z : K₀⟦X⟧, PowerSeries.map K₀.subtype z = x :=
  ⟨PowerSeries.mk fun n ↦ ⟨coeff n x, hx n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

end Descent

theorem special_j_lift_of_embedding : AdaptedLiftFromEmbedding := by
  intro hEmbedding hC K _ _ p j₀ a b l θ T x₁ xL φ hp hFifth hAlong hT hx₁ hxMul hc hSumBound
  rcases T with _ | ⟨x, y, hxy⟩
  · exact absurd (hT.symm.trans addOrderOf_zero) hp.ne_one
  choose g hg using hSumBound.2
  obtain ⟨K₀, hθ, hx, hy, hPointMem9, hSeriesMem, hPhiAux5, hgm, hK₀⟩ : ∃ K₀ : Subfield K, θ ∈ K₀ ∧
      (∀ n, x.coeff n ∈ K₀) ∧ (∀ n, y.coeff n ∈ K₀) ∧ (∀ n, coeff n x₁ ∈ K₀) ∧
      (∀ n, coeff n xL ∈ K₀) ∧ (∀ n, coeff n φ ∈ K₀) ∧ (∀ μ n, coeff n (g μ) ∈ K₀) ∧
      Countable K₀ := by
    let S : Set K := insert θ (Set.range x.coeff ∪ Set.range y.coeff ∪ Set.range (coeff · x₁) ∪
      Set.range (coeff · xL) ∪ Set.range (coeff · φ) ∪
      Set.range fun q : ℕ × ℕ ↦ coeff q.2 (g q.1))
    have hS : S.Countable :=
      ((((((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).insert θ
    refine ⟨Subfield.closure S, Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]),
      fun μ n ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨(μ, n), rfl⟩)), ?_⟩
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hS) le_rfl)
  have : CharZero K₀ := K₀.subtype.charZero
  obtain ⟨e⟩ := hEmbedding K₀
  obtain ⟨thetaZero, rfl⟩ : ∃ thetaZero : K₀, K₀.subtype thetaZero = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨x₀, rfl⟩ := exists_laurent_series_over_subfield K₀ x hx
  obtain ⟨y₀, rfl⟩ := exists_laurent_series_over_subfield K₀ y hy
  obtain ⟨xSeries, rfl⟩ := exists_power_series_over_subfield K₀ x₁ hPointMem9
  obtain ⟨mulXSeries, rfl⟩ := exists_power_series_over_subfield K₀ xL hSeriesMem
  obtain ⟨φ₀, rfl⟩ := exists_power_series_over_subfield K₀ φ hPhiAux5
  choose g₀ hg₀ using fun μ ↦ exists_power_series_over_subfield K₀ (g μ) (hgm μ)
  have h₀ : (specialJLaurentCurve K₀ j₀).toAffine.Nonsingular x₀ y₀ := by
    refine (Affine.map_nonsingular _ (map_laurent_series_injective K₀.subtype) x₀ y₀).mp ?_
    have hxy' := hxy
    rw [← map_special_j_laurent_curve K₀.subtype j₀] at hxy'
    exact hxy'
  set T₀ : (specialJLaurentCurve K₀ j₀).toAffine.Point := Affine.Point.some x₀ y₀ h₀
  have hTLeSq : mapSpecialJPoint K₀.subtype j₀ T₀ = Affine.Point.some _ _ hxy :=
    map_affine_point_to_some2 _ _ h₀ hxy
  rw [← hTLeSq] at hT hx₁ hxMul hg
  have hT₀ : addOrderOf T₀ = p :=
    (addOrderOf_injective _ (map_affine_point_to_injective2 _ _) T₀).symm.trans hT
  have hxRepSeries : T₀.xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ xSeries := map_laurent_series_injective K₀.subtype
    (by rw [map_laurent_series_of_power_series, ← hx₁, map_affine_point_to_xRep])
  have hMulXRepSeries : (l • T₀).xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ mulXSeries :=
    map_laurent_series_injective K₀.subtype (by rw [map_laurent_series_of_power_series, ← hxMul, map_special_j_point_smul_xRep])
  have hc₀ : constantCoeff mulXSeries = specialJAutomorphismX j₀ thetaZero (constantCoeff xSeries) := by
    apply K₀.subtype.injective
    rw [← special_j_automorphism_x_map, ← constantCoeff_map_series, ← constantCoeff_map_series]
    exact hc
  have hAlongSubfield : SpecialJPrimeNormData p j₀ a b l thetaZero := (special_j_prime_norm_data_map_iff K₀.subtype p j₀ a b l thetaZero).mp hAlong
  have hSeriesSubfield : isTorsionInvariantExpansion p j₀ T₀ φ₀ := by
    refine ⟨K₀.subtype.injective ?_, fun μ ↦ ⟨g₀ μ, map_laurent_series_injective K₀.subtype ?_⟩⟩
    · rw [map_zero, ← constantCoeff_map_series]
      exact hSumBound.1
    · rw [map_quotient_j_truncation_error, map_j_difference_pow_mul_series, hg₀]
      exact hg μ
  have hCSpec2 := hC p j₀ a b l (e thetaZero) (mapSpecialJPoint e j₀ T₀) (PowerSeries.map e xSeries)
    (PowerSeries.map e mulXSeries) (PowerSeries.map e φ₀) hp hFifth
    ((special_j_prime_norm_data_map_iff e p j₀ a b l thetaZero).mpr hAlongSubfield)
    ((addOrderOf_injective _ (map_affine_point_to_injective2 _ _) T₀).trans hT₀)
    (by rw [map_affine_point_to_xRep, hxRepSeries, map_laurent_series_of_power_series])
    (by rw [map_special_j_point_smul_xRep, hMulXRepSeries, map_laurent_series_of_power_series])
    (by rw [constantCoeff_map_series, constantCoeff_map_series, hc₀, special_j_automorphism_x_map])
    (quotient_j_expansion_map e p j₀ T₀ φ₀ hSeriesSubfield)
  rw [PowerSeries.coeff_map, ← map_intCast e j₀] at hCSpec2
  rw [PowerSeries.coeff_map, ← map_intCast K₀.subtype j₀]
  exact (is_adapted_lift_map_iff K₀.subtype _ _ _).mpr ((is_adapted_lift_map_iff e _ _ _).mp hCSpec2)

end ArithmeticResults
