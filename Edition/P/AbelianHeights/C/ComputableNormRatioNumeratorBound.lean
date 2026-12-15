/- Reading edition
Combines finite and archimedean log height estimates with S-part valuations to bound below
the S-part of a norm ratio numerator, using a primitive recursive constant in the size
parameters.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds
public import P.AbelianHeights.D.DifferentMinpolyHeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module AuxiliaryPointData

open ArithmeticCore.AbelianHeights2.SPartHeights

private lemma finsum_places_over_eq_sum {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (f : FinitePlace K → ℝ) :
    ∑ᶠ (w : FinitePlace K) (_ : w ∈ finitePlacesAbove K S), f w =
      ∑ w ∈ (finite_places_over_finite (K := K) hS).toFinset, f w :=
  finsum_mem_eq_finite_toFinset_sum f (finite_places_over_finite hS)

private lemma finitePlaceLogSum_eq_neg_height {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l : K} {x : ι → K} (hl : l ≠ 0)
    (hprim : ∀ q ∈ S, isPrimitiveAbove q (fun i => l * x i)) :
    finitePlaceLogSum S l = -finiteLogHeightOver S x := by
  have key : ∀ w ∈ (finite_places_over_finite (K := K) hS).toFinset,
      Real.log (w l) = -Real.log (⨆ i, w (x i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := sup_eq_one_at_place_over (hprim q hq) w hqw
    simp only [map_mul] at h1
    rw [← Real.mul_iSup_of_nonneg (apply_nonneg w l)] at h1
    have hpos : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h2 : (⨆ i, w (x i)) = (w l)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2, Real.log_inv, neg_neg]
  unfold finitePlaceLogSum finiteLogHeightOver
  rw [finsum_places_over_eq_sum hS, finsum_places_over_eq_sum hS, Finset.sum_congr rfl key,
    Finset.sum_neg_distrib]

private lemma finitePlaceLogSum_of_primitive_power {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l G : K} {W : ι → K} (hl : l ≠ 0)
    (hG : G ≠ 0) (k : ℕ) (hprim : ∀ q ∈ S, isPrimitiveAbove q (fun i => l ^ k * W i / G)) :
    finitePlaceLogSum S G = k * finitePlaceLogSum S l + finiteLogHeightOver S W := by
  have key : ∀ w ∈ (finite_places_over_finite (K := K) hS).toFinset,
      Real.log (w G) = k * Real.log (w l) + Real.log (⨆ i, w (W i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := sup_eq_one_at_place_over (hprim q hq) w hqw
    have hGPos15 : 0 < w G := FinitePlace.pos_iff.mpr hG
    have hwPos : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h3 : ∀ i, w (l ^ k * W i / G) = (w l ^ k * (w G)⁻¹) * w (W i) := by
      intro i
      rw [map_div₀, map_mul, map_pow]
      ring
    simp only [h3] at h1
    rw [← Real.mul_iSup_of_nonneg (by positivity)] at h1
    have h4 : (⨆ i, w (W i)) = w G / w l ^ k := by
      field_simp at h1 ⊢
      linarith
    rw [h4, Real.log_div hGPos15.ne' (by positivity), Real.log_pow]
    ring
  unfold finitePlaceLogSum finiteLogHeightOver
  rw [finsum_places_over_eq_sum hS, finsum_places_over_eq_sum hS, finsum_places_over_eq_sum hS,
    Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.mul_sum]

private lemma archimedeanLogHeight_le {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {G : K}
    {W : ι → K} {B : ℝ} (hG : G ≠ 0) (hb : ∀ v : InfinitePlace K, ∀ i, v (W i / G) ≤ Real.exp B)
    (hpos : ∀ v : InfinitePlace K, ∃ i, 0 < v (W i)) :
    archimedeanLogHeight W ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v G) + B * finrank ℚ K := by
  have key : ∀ v : InfinitePlace K,
      (v.mult : ℝ) * Real.log (⨆ i, v (W i)) ≤ (v.mult : ℝ) * Real.log (v G) + v.mult * B := by
    intro v
    obtain ⟨i₀, hi₀⟩ := hpos v
    have hGPos15 : 0 < v G := v.pos_iff.mpr hG
    have hbdd : BddAbove (Set.range fun i => v (W i)) := (Set.finite_range _).bddAbove
    have hsup : 0 < ⨆ i, v (W i) := lt_of_lt_of_le hi₀ (le_ciSup hbdd i₀)
    have hle : (⨆ i, v (W i)) ≤ v G * Real.exp B := by
      have : Nonempty ι := ⟨i₀⟩
      refine ciSup_le fun i => ?_
      have := hb v i
      rw [map_div₀, div_le_iff₀ hGPos15] at this
      linarith
    have := Real.log_le_log hsup hle
    rw [Real.log_mul hGPos15.ne' (Real.exp_pos B).ne', Real.log_exp] at this
    have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
    nlinarith
  unfold archimedeanLogHeight
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (W i))
      ≤ ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v G) + v.mult * B) :=
        Finset.sum_le_sum fun v _ => key v
    _ = _ := by
      have hSumMult3 : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hSumMult3]
      ring

private lemma neg_bound_le_archimedeanLogHeight {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι]
    {x : ι → K} {B : ℝ} (affine_height_le_projection_add_const : ∀ v : InfinitePlace K, ∃ i, Real.exp (-B) ≤ v (x i)) :
    -B * finrank ℚ K ≤ archimedeanLogHeight x := by
  have key : ∀ v : InfinitePlace K, (v.mult : ℝ) * -B ≤ (v.mult : ℝ) * Real.log (⨆ i, v (x i)) := by
    intro v
    obtain ⟨i₀, hi₀⟩ := affine_height_le_projection_add_const v
    have hbdd : BddAbove (Set.range fun i => v (x i)) := (Set.finite_range _).bddAbove
    have h1 : Real.exp (-B) ≤ ⨆ i, v (x i) := hi₀.trans (le_ciSup hbdd i₀)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  unfold archimedeanLogHeight
  have hSumMult3 : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc -B * finrank ℚ K = ∑ v : InfinitePlace K, (v.mult : ℝ) * -B := by
        rw [← Finset.sum_mul, hSumMult3]
        ring
    _ ≤ _ := Finset.sum_le_sum fun v _ => key v

private lemma sPartLog_monomial_ratio {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {A A' P Q P' Q' R : ℚ}
    (hA : A ≠ 0) (hA' : A' ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hP' : P' ≠ 0) (hQ' : Q' ≠ 0)
    (hR : R ≠ 0) (a' k m₁ m₂ : ℕ) :
    sPartLog S (A ^ a' * (P * Q) ^ k * R ^ m₁ / (A' ^ a' * (P' * Q') ^ k * R ^ m₂)) =
      a' * sPartLog S A + k * (sPartLog S P + sPartLog S Q) + m₁ * sPartLog S R -
        (a' * sPartLog S A' + k * (sPartLog S P' + sPartLog S Q') + m₂ * sPartLog S R) := by
  have hPQ := mul_ne_zero hP hQ
  have hPQ' := mul_ne_zero hP' hQ'
  rw [s_part_log_div hS (by positivity) (by positivity), s_part_log_mul hS (by positivity) (by positivity),
    s_part_log_mul hS (by positivity) (by positivity), s_part_log_mul hS (by positivity) (by positivity),
    s_part_log_mul hS (by positivity) (by positivity), s_part_log_pow hS hA, s_part_log_pow hS hA',
    s_part_log_pow hS hPQ, s_part_log_pow hS hPQ', s_part_log_pow hS hR, s_part_log_pow hS hR, s_part_log_mul hS hP hQ,
    s_part_log_mul hS hP' hQ']

private lemma linear_estimate_assembly
    {a a' g e k m B ℓ d d₀ d' r ln hW hT δ FrobeniusProjectiveFiltration ProjectiveVarieties2 sizeTerm LatticeExpr BoxAuxIndex remainderTerm3 errorTerm7 stepBound2 X : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hg : 0 ≤ g) (he : 0 ≤ e) (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ)
    (hd₀ : 0 < d₀) (hr : 1 ≤ r) (hdr : d' = d₀ * r) (hTopDegLe : d' ≤ d) (hBaseDegLe : d₀ ≤ d) (hrd : r ≤ d)
    (hX : X = a' * ln + g * a * (FrobeniusProjectiveFiltration + ProjectiveVarieties2) + (m - (a * (e - g * k) + 1)) * -(-remainderTerm3) -
      (a' * errorTerm7 + g * a * (stepBound2 + -(k * -remainderTerm3 + LatticeExpr)) + m * -(-remainderTerm3)))
    (hSC : -d₀ * B * d' ≤ FrobeniusProjectiveFiltration) (hSizeLe24 : sizeTerm ≤ ProjectiveVarieties2 + B * d') (hWDecomp : hW = sizeTerm + LatticeExpr)
    (hTDecomp : r * hT = BoxAuxIndex + remainderTerm3) (hAx : -B * d' ≤ BoxAuxIndex) (hErrLe6 : errorTerm7 ≤ ℓ)
    (hBoundLe12 : stepBound2 ≤ r * (δ + 2 * ℓ)) :
    a' * ln + a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) -
      ((g * d * (d + 1) + e * d + d) * B + (2 * g * d + 1) * ℓ) * (a + a' + 1) ≤ X := by
  have hd' : 0 < d' := by
    rw [hdr]
    exact mul_pos hd₀ (by linarith)
  have hdNonneg : 0 ≤ d := by linarith
  have hd0Nonneg : 0 ≤ d₀ := hd₀.le
  have hr0 : 0 ≤ r := by linarith
  have hdPrimeNonneg : 0 ≤ d' := hd'.le
  have hga : 0 ≤ g * a := by positivity
  have hae : 0 ≤ a * e + 1 := by positivity
  have hMulLe := mul_le_mul_of_nonneg_left hSC hga
  have hMulBound : g * a * (hW - B * d') ≤ g * a * (ProjectiveVarieties2 + LatticeExpr) := mul_le_mul_of_nonneg_left (by linarith) hga
  have hScaledLe : (a * e + 1) * remainderTerm3 ≤ (a * e + 1) * (r * hT + B * d') :=
    mul_le_mul_of_nonneg_left (by linarith) hae
  have hMulLe3 := mul_le_mul_of_nonneg_left hErrLe6 ha'
  have hMulLe2 := mul_le_mul_of_nonneg_left hBoundLe12 hga
  have hL : a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) =
      a * g * hW - a * e * r * hT - a * g * r * δ - r * hT := by
    rw [hdr]
    field_simp
  have hMulDLe : g * a * (d₀ * B * d') ≤ g * a * (d * B * d) := by gcongr
  have hMulBLe : g * a * (B * d') ≤ g * a * (B * d) := by gcongr
  have hScaledBLe : (a * e + 1) * (B * d') ≤ (a * e + 1) * (B * d) := by gcongr
  have hMulRLe : g * a * (r * (2 * ℓ)) ≤ g * a * (d * (2 * ℓ)) := by gcongr
  have hNonneg : 0 ≤ g * d * (d + 1) * B * (a' + 1) := by positivity
  have N2 : 0 ≤ e * d * B * (a' + 1) := by positivity
  have hDBNonneg : 0 ≤ d * B * (a + a') := by positivity
  have hGDNonneg : 0 ≤ 2 * g * d * ℓ * (a' + 1) := by positivity
  have hLNonneg : 0 ≤ ℓ * (a + 1) := by positivity
  rw [hX]
  linarith [hMulLe, hMulBound, hScaledLe, hMulLe3, hMulLe2, hMulDLe, hMulBLe, hScaledBLe, hMulRLe, hNonneg, N2, hDBNonneg, hGDNonneg, hLNonneg, hL]

private theorem normRatio_numerator_lower_bound (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ)
    (α : 𝒞.A) (a a' : ℕ)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (D liftData4 : AuxiliaryPointData 𝒞 L L') (n denomNat : ℤ) (S : Finset ℕ)
    (hConeData2 : 𝒞.isAdmissibleChartPoint d K a₀ α t y) (hD : D.isValidScaledChart g t y)
    (hArchBounds : D.hasArchimedeanBounds C₀ t y) (hS : ∀ q ∈ S, q.Prime) (hout : D.GoodOutsidePrimes S n t y)
    (hn : 0 < n) (hValidChart : liftData4.isValidScaledChart g t y) (hprim : liftData4.hasLocalBoundsOn S c₀ t y) (hnS : 0 < denomNat)
    (hValEq14 : ∀ q ∈ S, padicValInt q denomNat ≤ padicValNat q c₀) :
    (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
        (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L') - e * normalizedLogHeight3 t -
        g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * normalizedLogHeight3 t -
        (((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |C₀| +
          ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1)) * (a + a' + 1) ≤
      Real.log (primeSetPart S (chartNormRatio D liftData4 n denomNat g e a a').num) := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨hFirst, -, -, -, hSecond, ⟨f₀, hf₀⟩, -⟩ := hConeData2
  obtain ⟨-, hDegD, hDs, hDEq, -⟩ := hD
  obtain ⟨-, hDegG, hSumAux, hSLeG, -⟩ := hValidChart
  obtain ⟨-, -, -, hCoeffG, hCoeff, hDerivExpansion, -⟩ := hArchBounds
  obtain ⟨hSetSpec, -, hProdPrimitive⟩ := hprim
  have hB : 0 ≤ |C₀| := abs_nonneg C₀
  have hExpNegLe : Real.exp (-|C₀|) ≤ Real.exp (-C₀) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self C₀))
  have hExpLeAbs : Real.exp C₀ ≤ Real.exp |C₀| := Real.exp_le_exp.mpr (le_abs_self C₀)
  have hℓ : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hd₀ : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hr1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have hFinrankOne : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hdr : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have hTopDegLe : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hFirst
  have hBaseDegLe : (finrank ℚ L : ℝ) ≤ d := by nlinarith
  have hrd : (finrank L L' : ℝ) ≤ d := by nlinarith
  have hSumMult3 : (∑ v : InfinitePlace L', (v.mult : ℝ)) = finrank ℚ L' := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hDerivNe :
      algebraMap L L' (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt))) ≠ 0 :=
    (map_ne_zero _).mpr (aeval_derivative_minpoly_ne_zero2 _)
  have hDerivNe2 :
      algebraMap L L' (Polynomial.aeval liftData4.primElt (Polynomial.derivative (minpoly ℚ liftData4.primElt))) ≠ 0 :=
    (map_ne_zero _).mpr (aeval_derivative_minpoly_ne_zero2 _)
  have hRatioNe : algebraMap L L' (liftData4.s / D.s) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero hSumAux hDs)
  have hSumInl : ∀ (E : AuxiliaryPointData 𝒞 L L') (i : 𝒞.θ),
      E.trivialAbelianVariety t y (Sum.inl i) = algebraMap L L' (E.s * t i) := fun _ _ => rfl
  have hW : ∀ (E : AuxiliaryPointData 𝒞 L L') (f : 𝒞.Φ), aeval (E.trivialAbelianVariety t y) (𝒞.W f) =
      algebraMap L L' E.s ^ 𝒞.k₁ * aeval (𝒞.combineConeCoordinates t y) (𝒞.W f) :=
    fun E f => aeval_scaled_eq_pow_mul 𝒞 E.s t y f
  have hsS : algebraMap L L' liftData4.s = algebraMap L L' (liftData4.s / D.s) * algebraMap L L' D.s := by
    rw [← map_mul, div_mul_cancel₀ _ hDs]
  have hxS : (fun i => liftData4.trivialAbelianVariety t y (Sum.inl i)) =
      fun i => algebraMap L L' (liftData4.s / D.s) * D.trivialAbelianVariety t y (Sum.inl i) := by
    funext i
    rw [hSumInl, hSumInl, map_mul, map_mul, hsS, mul_assoc]
  have hOmegaEq : liftData4.omega t y = fun f =>
      algebraMap L L' (liftData4.s / D.s) ^ 𝒞.k₁ * aeval (D.trivialAbelianVariety t y) (𝒞.W f) / liftData4.G := by
    funext f
    simp only [AuxiliaryPointData.omega]
    rw [hW, hW, hsS, mul_pow, mul_assoc]
  have hLogSumRatio : finitePlaceLogSum S (algebraMap L L' (liftData4.s / D.s)) =
      -finiteLogHeightOver S (fun i => D.trivialAbelianVariety t y (Sum.inl i)) :=
    finitePlaceLogSum_eq_neg_height hS hRatioNe fun q hq => by
      have := (hProdPrimitive q hq).1
      rw [hxS] at this
      exact this
  have hLogSumG : finitePlaceLogSum S liftData4.G = 𝒞.k₁ * finitePlaceLogSum S (algebraMap L L' (liftData4.s / D.s)) +
      finiteLogHeightOver S (fun f => aeval (D.trivialAbelianVariety t y) (𝒞.W f)) :=
    finitePlaceLogSum_of_primitive_power hS hRatioNe hSLeG 𝒞.k₁ fun q hq => by
      have := (hProdPrimitive q hq).2.2.2
      rw [hOmegaEq] at this
      exact this
  have hExistsPrime : ∀ w : FinitePlace L', w ∉ finitePlacesAbove L' S →
      ∃ q, q.Prime ∧ q ∉ S ∧ (q : 𝓞 L') ∈ w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := exists_prime_mem_maximal_ideal w
    exact ⟨q, hq, fun hQSpec36 => hw ⟨q, hQSpec36, hqw⟩, hqw⟩
  have hDerivPlace : ∀ w : FinitePlace L', w ∉ finitePlacesAbove L' S →
      w (algebraMap L L' (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt)))) = 1 := by
    intro w hw
    obtain ⟨q, hq, hQSpec36, hqw⟩ := hExistsPrime w hw
    exact (finite_place_eq_one_iff_valuation_eq_one2 w _).mpr ((hout.2 q hq hQSpec36).1 w.maximalIdeal hqw).1
  have hGPlace : ∀ w : FinitePlace L', w ∉ finitePlacesAbove L' S → w D.G = 1 := by
    intro w hw
    obtain ⟨q, hq, hQSpec36, hqw⟩ := hExistsPrime w hw
    exact (finite_place_eq_one_iff_valuation_eq_one2 w _).mpr ((hout.2 q hq hQSpec36).1 w.maximalIdeal hqw).2
  have hSupInl : ∀ w : FinitePlace L', w ∉ finitePlacesAbove L' S →
      ⨆ i, w (D.trivialAbelianVariety t y (Sum.inl i)) = 1 := by
    intro w hw
    obtain ⟨q, hq, hQSpec36, hqw⟩ := hExistsPrime w hw
    exact sup_eq_one_at_place_over (hout.2 q hq hQSpec36).2.1 w hqw
  have hSupW : ∀ w : FinitePlace L', w ∉ finitePlacesAbove L' S →
      ⨆ f, w (aeval (D.trivialAbelianVariety t y) (𝒞.W f)) = 1 := by
    intro w hw
    obtain ⟨q, hq, hQSpec36, hqw⟩ := hExistsPrime w hw
    exact sup_eq_one_at_place_over (hout.2 q hq hQSpec36).2.2.2 w hqw
  have hInlNe : (fun i => D.trivialAbelianVariety t y (Sum.inl i)) ≠ 0 := by
    intro h
    have := congrFun h a₀
    simp [hSumInl, hDs, hSecond] at this
  have hWNe : (fun f => aeval (D.trivialAbelianVariety t y) (𝒞.W f)) ≠ 0 := by
    intro h
    have := congrFun h f₀
    simp [hW, hDs, hf₀] at this
  have hhx : logHeight (fun i => D.trivialAbelianVariety t y (Sum.inl i)) = finrank L L' * logHeight t := by
    simp only [hSumInl]
    exact log_height_scale_base_change hDs t
  have hLogHeightEq : logHeight (fun f => aeval (D.trivialAbelianVariety t y) (𝒞.W f)) =
      logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) := by
    have : (fun f => aeval (D.trivialAbelianVariety t y) (𝒞.W f)) =
        (algebraMap L L' D.s ^ 𝒞.k₁) • (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) := by
      funext f
      rw [hW]
      rfl
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ ((map_ne_zero _).mpr hDs))]
  have hTDecomp := log_height_split_places hS hInlNe hSupInl
  have hWDecomp := log_height_split_places hS hWNe hSupW
  have hPlaceNorm : ∀ (v : InfinitePlace L') (z : L'), v z = ‖v.embedding z‖ :=
    fun v z => (InfinitePlace.norm_embedding_eq v z).symm
  have hLowerBound : -|C₀| * finrank ℚ L' ≤ archimedeanLogHeight (fun i => D.trivialAbelianVariety t y (Sum.inl i)) :=
    neg_bound_le_archimedeanLogHeight fun v => by
      obtain ⟨i, hi⟩ := (hCoeff v.embedding).1
      exact ⟨i, by rw [hPlaceNorm]; exact hExpNegLe.trans hi⟩
  have hUpperBound : archimedeanLogHeight (fun f => aeval (D.trivialAbelianVariety t y) (𝒞.W f)) ≤
      ∑ v : InfinitePlace L', (v.mult : ℝ) * Real.log (v D.G) + |C₀| * finrank ℚ L' := by
    refine archimedeanLogHeight_le hDEq (fun v f => ?_) (fun v => ?_)
    · rw [hPlaceNorm]
      exact ((hDerivExpansion v.embedding).2 f).trans hExpLeAbs
    · obtain ⟨f, hf⟩ := (hDerivExpansion v.embedding).1
      refine ⟨f, ?_⟩
      have h1 : 0 < v (D.omega t y f) := by
        rw [hPlaceNorm]
        exact lt_of_lt_of_le (Real.exp_pos _) hf
      simp only [AuxiliaryPointData.omega, map_div₀] at h1
      by_contra hle
      have h0 : v (aeval (D.trivialAbelianVariety t y) (𝒞.W f)) = 0 :=
        le_antisymm (not_lt.mp hle) (apply_nonneg _ _)
      rw [h0, zero_div] at h1
      exact lt_irrefl _ h1
  have hDistLower : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-|C₀|) ≤ ‖φ D.primElt - ψ D.primElt‖ :=
    fun φ ψ h => hExpNegLe.trans (hCoeffG φ ψ h)
  have hSumLower : -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' ≤ ∑ v : InfinitePlace L', (v.mult : ℝ) *
      Real.log (v (algebraMap L L'
        (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt))))) := by
    calc -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' =
          ∑ v : InfinitePlace L', (v.mult : ℝ) * (-(finrank ℚ L : ℝ) * |C₀|) := by
          rw [← Finset.sum_mul, hSumMult3]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (log_place_deriv_minpoly_lower hB hDegD hDistLower v) (Nat.cast_nonneg _)
  have hLogNorm := s_part_log_norm_eq_neg hS hDerivNe
  rw [finite_log_sum_eq_neg_infinite hS hDerivNe hDerivPlace, neg_neg] at hLogNorm
  have hLogNormD := s_part_log_norm_eq_neg hS hDEq
  rw [finite_log_sum_eq_neg_infinite hS hDEq hGPlace, neg_neg] at hLogNormD
  have hAux := s_part_log_norm_deriv_minpoly_le (L' := L') hS hDegG hSetSpec
  have hLogNormS := s_part_log_norm_eq_neg hS hSLeG
  have hLogNormAux := s_part_log_norm_eq_neg hS hRatioNe
  have hon := s_part_log_eq_log_of_supported hS hn hout.1
  have hPlaceBound := s_part_log_le_log_succ hS hnS hValEq14
  have hRatioBound := sPartLog_monomial_ratio hS (A := (n : ℚ)) (A' := (denomNat : ℚ)) (by exact_mod_cast hn.ne')
    (by exact_mod_cast hnS.ne') (Algebra.norm_ne_zero_iff.mpr hDerivNe)
    (Algebra.norm_ne_zero_iff.mpr hDEq) (Algebra.norm_ne_zero_iff.mpr hDerivNe2)
    (Algebra.norm_ne_zero_iff.mpr hSLeG) (Algebra.norm_ne_zero_iff.mpr hRatioNe) a' (g * a)
    (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat (normExponent2 (𝒞 := 𝒞) g e a).toNat
  have hX : chartNormRatio D liftData4 n denomNat g e a a' = (n : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt)))) *
      Algebra.norm ℚ D.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (liftData4.s / D.s)) ^
      (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat / ((denomNat : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval liftData4.primElt (Polynomial.derivative (minpoly ℚ liftData4.primElt)))) *
      Algebra.norm ℚ liftData4.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (liftData4.s / D.s)) ^
      (normExponent2 (𝒞 := 𝒞) g e a).toNat) := by
    simp only [chartNormRatio, AuxiliaryPointData.derivativeScaleNormPower, map_mul]
  rw [← hX] at hRatioBound
  have hNe : chartNormRatio D liftData4 n denomNat g e a a' ≠ 0 := by
    rw [hX]
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hDerivNe
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hDEq
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hDerivNe2
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hSLeG
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hRatioNe
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (denomNat : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
    positivity
  have hu := s_part_log_le_log_num hS hNe
  have hm : (((-(normExponent2 (𝒞 := 𝒞) g e a)).toNat : ℕ) : ℝ) =
      (((normExponent2 (𝒞 := 𝒞) g e a).toNat : ℕ) : ℝ) - (a * ((e : ℝ) - g * 𝒞.k₁) + 1) := by
    generalize hw : normExponent2 (𝒞 := 𝒞) g e a = w
    have hwEq : (w : ℝ) = a * ((e : ℝ) - g * 𝒞.k₁) + 1 := by
      rw [← hw, normExponent2]
      push_cast
      ring
    have h := Int.toNat_sub_toNat_neg (-w)
    rw [neg_neg] at h
    have h' : (((-w).toNat : ℕ) : ℝ) - ((w.toNat : ℕ) : ℝ) = -(w : ℝ) := by exact_mod_cast h
    linarith
  rw [hm, Nat.cast_mul, hon, hLogNormS, hLogSumG, hLogNormAux, hLogSumRatio, hLogNorm, hLogNormD] at hRatioBound
  refine le_trans ?_ hu
  push_cast
  exact linear_estimate_assembly (Nat.cast_nonneg a) (Nat.cast_nonneg a') (Nat.cast_nonneg g)
    (Nat.cast_nonneg e) hB hℓ hd₀ hr1 hdr hTopDegLe hBaseDegLe hrd hRatioBound hSumLower hUpperBound (hLogHeightEq.symm.trans hWDecomp)
    (hhx.symm.trans hTDecomp) hLowerBound hPlaceBound hAux


def numeratorConstant (N c₀ : ℕ) : ℕ := (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

theorem primrec_numeratorConstant : Primrec₂ numeratorConstant := by
  have hN : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hNN : Primrec fun x : ℕ × ℕ => x.1 * x.1 := Primrec.nat_mul.comp hN hN
  have h1 : Primrec fun x : ℕ × ℕ => x.1 * x.1 * (x.1 + 1) :=
    Primrec.nat_mul.comp hNN (Primrec.nat_add.comp hN (Primrec.const 1))
  have h2 : Primrec fun x : ℕ × ℕ => (x.1 * x.1 * (x.1 + 1) + x.1 * x.1 + x.1) * x.1 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp h1 hNN) hN) hN
  have h3 : Primrec fun x : ℕ × ℕ => (2 * x.1 * x.1 + 1) * x.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) hN) (Primrec.const 1)) hc
  exact Primrec.nat_add.comp h2 h3

private lemma error_le_numeratorConstant {N g e d C₀ c₀ : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hC₀ : C₀ ≤ N) :
    ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |(C₀ : ℝ)| +
        ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1) ≤ numeratorConstant N c₀ := by
  have hLogLe : Real.log ((c₀ : ℝ) + 1) ≤ c₀ := by
    have := Real.log_le_sub_one_of_pos (x := (c₀ : ℝ) + 1) (by positivity)
    linarith
  have hLogNonneg : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hA : g * d * (d + 1) + e * d + d ≤ N * N * (N + 1) + N * N + N := by gcongr
  have hB : 2 * g * d + 1 ≤ 2 * N * N + 1 := by gcongr
  have hA' : ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) ≤ ((N * N * (N + 1) + N * N + N : ℕ) : ℝ) := by
    exact_mod_cast hA
  have hB' : ((2 * g * d + 1 : ℕ) : ℝ) ≤ ((2 * N * N + 1 : ℕ) : ℝ) := by exact_mod_cast hB
  have hC' : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  rw [abs_of_nonneg (Nat.cast_nonneg C₀)]
  unfold numeratorConstant
  push_cast at hA' hB' ⊢
  have h1 := mul_le_mul hA' hC' (Nat.cast_nonneg _) (by positivity)
  have h2 := mul_le_mul hB' hLogLe hLogNonneg (by positivity)
  linarith

theorem computable_numerator_bound : ComputableNormRatioPrimeBound := by
  refine ⟨numeratorConstant, primrec_numeratorConstant.to_comp, ?_⟩
  intro 𝒞 N g e d K C₀ c₀ a₀ α _ hg he hd _ hC₀ a a' _ L L' _ _ _ _ _ t y D liftData4 n denomNat S hConeData2 hD
    hArchBounds hS hout hn hValidChart hprim hnS hValEq14
  refine le_trans ?_ (normRatio_numerator_lower_bound 𝒞 g e d K C₀ c₀ a₀ α a a' L L' t y D liftData4 n denomNat S hConeData2
    hD hArchBounds hS hout hn hValidChart hprim hnS hValEq14)
  have hle := error_le_numeratorConstant (c₀ := c₀) hg he hd hC₀
  have hpos : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have := mul_le_mul_of_nonneg_right hle hpos
  linarith

end ArithmeticCore.AbelianHeights2
