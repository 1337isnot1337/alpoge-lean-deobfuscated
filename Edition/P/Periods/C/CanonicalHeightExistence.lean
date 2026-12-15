/- Reading edition
Combines uniformization, laws, height rules, and limit properties to show every chart
point has a canonical height, establishing the canonical height interface.
-/

import P.Periods.I.ImportedChartHeights

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module CategoryTheory AlgebraicGeometry ArithmeticThetaSystem Filter MonObj
open NumberFieldHeights4 (Ground2 AbelianVariety2)
open NumberFieldHeights4.AbelianVariety2

namespace CanonicalHeightExists

variable {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {m : ℕ}

private def toEnumerationCharts2 (c : A.importedCharts m) : importedCharts A.toEnumerationVariety.toAbelianVarietyData.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def toAdditivePoint2 (P : A.rationalPoints2) : CoordinateFamily A.toEnumerationVariety.toAbelianVarietyData (RingHom.id K) := Additive.ofMul P

private theorem exists_normalized_uniformization2 (A : AbelianVariety2 K) : ∃ (ε : AlgNumbers →+* ℂ) (U : _) (t : Fin (dim A.toEnumerationVariety.toAbelianVarietyData) → _)
    (u : _ →+ CoordinateFamily _ (ε.comp (algebraMap K AlgNumbers))), IsNormalizedExponential (X := A.toEnumerationVariety.toAbelianVarietyData) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (AlgNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((NumberFieldHeights4.cmFieldPropertiesProof.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K AlgNumbers))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem le_abs_of_mul_le {x c d : ℝ} (hd : 1 ≤ d) (h : x * d ≤ c) : x ≤ |c| := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (abs_nonneg c)
  · nlinarith [le_abs_self c]

private theorem nsmul3 (un : PackedMaskCompatible) (rules : FixedHeightRules) {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}
    {Y : ArithmeticThetaSystem g k Γ} {a : V (Fin g)} (fixed : Y.IsGaloisFixed a) (j : ℕ) : Y.IsGaloisFixed (j • a) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_smul]
    intro σ
    have := (un _ _ _ Y σ).2.1 0 0 (by simp)
    have e : withTensor (0 : RatCharSpace (Fin g)) = 0 := by ext <;> simp [withTensor]
    rwa [e] at this
  · exact ((rules _ _ _ Y a 0 fixed).2 j (j • a) hj.ne' (by simp)).1

theorem exists_canonical_height (un : PackedMaskCompatible) (field : NormalTorsionKernel) (free : NormalizedHeightIndependent) (compare : HeightComparison3)
    (rules : FixedHeightRules) (lift : ThetaUniformizationExists) (law : LawExists) (galoisStable : QuarticFormLawMatch) (point : PointThetaCorrespondence)
    (limit : CanonicalHeightLimitExists) (X : A.importedCharts m) (P : A.rationalPoints2) : ∃ q, X.HasCanonicalHeight2 P q := by
  obtain ⟨ε, U, t, u, hu⟩ := exists_normalized_uniformization2 A
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (toEnumerationCharts2 X) U t u hu
  obtain ⟨Y, hY⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨bound2, ne, -⟩ := galoisStable K _ ε m _ U t u hu k Z Y hY
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z Y (toAdditivePoint2 P) hY
  have index := stabilizer_index_le_finrank (K := K) (e := ε)
  have hFixed := nsmul3 un rules fixed
  have key (j : ℕ) : ∃ w : (Fin 4 → Fin m) → K, LatticeDescription (ε.comp (algebraMap K AlgNumbers)) w (Z.fourFormProduct · (j • a)) ∧
      X.heightBound16 (P ^ j) + X.heightBound16 (P ^ j)⁻¹ = logHeight w / (2 * finrank ℚ K) := by
    obtain ⟨x, hx⟩ := exists_rational_coords X (P ^ j)
    obtain ⟨x', hx'⟩ := exists_rational_coords X (P ^ j)⁻¹
    obtain ⟨w, hw, e⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    refine ⟨w, hw, ?_⟩
    rw [normalizedHeight_eq_logHeight_div X hx, normalizedHeight_eq_logHeight_div X hx', e]
    field_simp
  choose w hw hHtBound using key
  obtain ⟨fieldData, uniform_bound_of_parameter_composition, hField⟩ := field _ _ _ Y 4 (by norm_num) ⟨2, rfl⟩
  obtain ⟨L, _, _, i, -, hL⟩ := hField _ index.1 le_rfl
  choose y hy using fun j : ℕ => hL (j • a) (hFixed j)
  obtain ⟨ℓ, hℓ⟩ := limit _ 4 Y.Ω (((4 : ℕ) : ℝ) • a) L i y Y.siegelProof (by norm_num) dvd_rfl fun j => by
    convert hy j using 1
    funext b
    simp only [scaledThetaCoordinate]
    rw [smul_comm]
  obtain ⟨L₁, _, _, i₁, c₁, h₁⟩ := compare _ _ _ Y 2 4 _ _ Z.fourFormProduct (scaledThetaCoordinate 4 Y.Ω) index.1 bound2 fieldData ne
  obtain ⟨L₂, _, _, i₂, c₂, h₂⟩ := compare _ _ _ Y 4 2 _ _ (scaledThetaCoordinate 4 Y.Ω) Z.fourFormProduct index.1 fieldData bound2 uniform_bound_of_parameter_composition
  have d₁ : (1 : ℝ) ≤ finrank ℚ L₁ := Nat.one_le_cast.2 finrank_pos
  have d₂ : (1 : ℝ) ≤ finrank ℚ L₂ := Nat.one_le_cast.2 finrank_pos
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j,
      D j = 16 * (logHeight (w j) / finrank ℚ K) - 4 * (logHeight (y j) / finrank ℚ L) := ⟨_, fun _ => rfl⟩
  have bound (j : ℕ) : |D j| ≤ |c₁| + |c₂| := by
    obtain ⟨x₁, y₁, hx₁, hy₁, le₁⟩ := h₁ _ (hFixed j)
    obtain ⟨x₂, y₂, hx₂, hy₂, le₂⟩ := h₂ _ (hFixed j)
    have e₁ := (div_eq_iff (by positivity)).1 (free _ L₁ K i₁ _ _ x₁ (w j) hx₁ (hw j))
    have e₂ := (div_eq_iff (by positivity)).1 (free _ L₁ L i₁ i _ y₁ (y j) hy₁ (hy j))
    have e₃ := (div_eq_iff (by positivity)).1 (free _ L₂ L i₂ i _ x₂ (y j) hx₂ (hy j))
    have e₄ := (div_eq_iff (by positivity)).1 (free _ L₂ K i₂ _ _ y₂ (w j) hy₂ (hw j))
    rw [e₁, e₂] at le₁
    rw [e₃, e₄] at le₂
    push_cast at le₁ le₂
    have a₁ := le_abs_of_mul_le d₁ (x := - D j) (c := c₁) (by rw [hD]; linarith)
    have a₂ := le_abs_of_mul_le d₂ (x := D j) (c := c₂) (by rw [hD]; linarith)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg c₁, abs_nonneg c₂]
  have t₁ : Tendsto (fun j : ℕ => logHeight (y j) / (j : ℝ) ^ 2 / (16 * finrank ℚ L)) atTop
      (nhds (ℓ / (16 * finrank ℚ L))) :=
    hℓ.div_const _
  have t₂ : Tendsto (fun j : ℕ => D j / (64 * (j : ℝ) ^ 2)) atTop (nhds 0) := by
    have sq : Tendsto (fun j : ℕ => 64 * (j : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun j => ?_) ((tendsto_const_nhds (x := |c₁| + |c₂|)).div_atTop sq)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * (j : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (bound j) (by positivity)
  refine ⟨_, (t₁.add t₂).congr fun j => ?_⟩
  rw [hHtBound j, hD]
  ring

end CanonicalHeightExists

theorem cmFieldPropertiesProof : PackedMaskCompatible → NormalTorsionKernel → NormalizedHeightIndependent → HeightComparison3 → FixedHeightRules → ThetaUniformizationExists → LawExists → QuarticFormLawMatch →
    PointThetaCorrespondence → CanonicalHeightLimitExists → NumberFieldHeights4.CanonicalHeightExists :=
  fun un field free compare rules lift law galoisStable point limit =>
    ⟨fun _ _ A => ⟨CanonicalHeightExists.exists_finite_affine_chart_cover A, fun P => ⟨CanonicalHeightExists.differential_span_subset P, fun _ X =>
      ⟨CanonicalHeightExists.exists_rational_coords X P, fun _ hy => CanonicalHeightExists.normalizedHeight_eq_logHeight_div X hy,
        CanonicalHeightExists.exists_canonical_height un field free compare rules lift law galoisStable point limit X P⟩⟩⟩,
      CanonicalHeightExists.exists_dense_point⟩

end PeriodLatticeRealization.ConcreteEstimates
