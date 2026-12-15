/- Reading edition
Establishes monotonicity of arithmetic, specialization, point selection and counting
estimates under larger growth functions and combines the supplied reductions for curves.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueAssembly

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

private theorem ht_nonneg4 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_nonneg7 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg4 _

private theorem degree_le_mono {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (hg : g ≤ g') (h : DegreeLe2 P g) :
    DegreeLe2 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private theorem degree_compatible_mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g g' : ℕ}
    {H H' : ℝ} {f : K} (hg : g ≤ g') (hH : H ≤ H') (h : DegreeCompatible F t y g H f) : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hHeightA4, hEntryLe, hBound, he⟩ := h
  exact ⟨A, B, hB, degree_le_mono hg hA, hHeightA4.trans hg, fun i j => (hEntryLe i j).trans hH,
    fun j => (hBound j).trans hH, he⟩

private theorem function_arithmetic_bounds_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : FunctionArithmeticAndValueBounds G) : FunctionArithmeticAndValueBounds G' := by
  intro F K _ _ _ _ P t y D g H hM hD hP0 hH
  have H0 : 0 ≤ H := (height_nonneg7 P).trans hH
  have hGLe23 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨h1, h2⟩ := hP F K P t y D g H hM hD hP0 hH
  refine ⟨h1.trans (by exact_mod_cast h g), fun a b ha hb => ?_⟩
  obtain ⟨r1, r2, hRThird⟩ := h2 a b ha hb
  refine ⟨fun f hf => degree_compatible_mono (h g) ?_ (r1 f hf), fun ha0 => ?_, fun hBZero => ?_⟩
  · exact mul_le_mul_of_nonneg_right hGLe23 (by linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((r2 ha0).trans (by exact_mod_cast h g))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      exact mul_le_mul_of_nonneg_right hGLe23
        (by have := ht_nonneg4 (residueValue O t); have := ht_nonneg4 (residueValue O y); linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((hRThird hBZero).trans (by exact_mod_cast h g))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    exact mul_le_mul_of_nonneg_right hGLe23 (by have := ht_nonneg4 (residueValue O a); linarith)

private theorem plane_point_and_genus_bounds_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : PointCountAndGenusBound G) :
    PointCountAndGenusBound G' := by
  intro k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h1, h2⟩ := hP k K P t y n hC hM hD
  refine ⟨fun hp => (h1 hp).trans ?_, h2.trans (h n)⟩
  gcongr
  exact_mod_cast h n

private theorem is_locally_bounded_mono {F : Type} [Field F] {w : AbsoluteValue F ℝ} {N N' : ℕ} {x : F} {B B' : ℝ} (hN : N ≤ N')
    (hB : B ≤ B') (hB0 : 0 ≤ B) (h : IsLocallyBounded w N x B) : IsLocallyBounded w N' x B' := by
  refine ⟨h.1.trans ?_, fun hw => (h.2 hw).trans hB⟩
  exact mul_le_mul (by exact_mod_cast hN) hB hB0 (Nat.cast_nonneg _)

private theorem local_auxiliary_bounds_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : LocalAuxiliaryFunctionBounds G) : LocalAuxiliaryFunctionBounds G' := by
  intro F K _ _ _ _ 𝓑 P y g H hS
  have H0 : 0 ≤ H := (height_nonneg7 P).trans hS.height_le
  have hGLe23 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨Ξ, S, hcard, hFiltrationRelation, hSc, hSProp⟩ := hP F K 𝓑 P y g H hS
  refine ⟨Ξ, S, hcard.trans (h g), fun u hu => ⟨(hFiltrationRelation u hu).1, degree_compatible_mono (h g)
    (mul_le_mul_of_nonneg_right hGLe23 (by linarith)) (hFiltrationRelation u hu).2⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans (mul_le_mul_of_nonneg_right hGLe23 (by linarith))⟩, ?_⟩
  intro O H' hPl hWitness w
  obtain ⟨ha, hb⟩ := hSProp O H' hPl hWitness w
  refine ⟨fun ν hν hc => ?_, hb⟩
  obtain ⟨u, hu, hu'⟩ := ha ν hν hc
  refine ⟨u, hu, fun a => is_locally_bounded_mono (h g) ?_ ?_ (hu' a)⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν (h g)) (AbsoluteValue.nonneg _ _)
  · exact mul_nonneg (pow_nonneg (by linarith) _) (AbsoluteValue.nonneg _ _)

private theorem element_height_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem model_height_nonneg {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => element_height_nonneg _

private theorem degree_compatible_mono2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (hr : DegreeCompatible F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hHeightA4, hAEntry, hBc, he⟩ := hr
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hHeightA4.trans hg,
    fun i j => (hAEntry i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem specialized_common_zero_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : SpecializedFormsCommonZero G) : SpecializedFormsCommonZero G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v hWitness
  exact hP F K 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v fun e he D h1 h2 => hWitness e he D h1 (h2.trans (h _))

private theorem specialized_coeff_height_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : SpecializedFormCoefficientHeight G) :
    SpecializedFormCoefficientHeight G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE e he D β
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, model_height_nonneg P₀]
  exact (hP F K 𝓑 P₀ y g H q P z hS hPl hN hE e he D β).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hH)

private theorem substituted_form_restrictions_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : SubstitutedFormRestrictions G) :
    SubstitutedFormRestrictions G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, model_height_nonneg P₀]
  obtain ⟨Γ, hc, hR, hV⟩ := hP F K 𝓑 P₀ y g H q P z hS hPl hN hE
  refine ⟨Γ, hc.trans (h g), fun f hf => degree_compatible_mono2 (hR f hf) (h g)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) hH), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  exact S.mono _ _ _ _ _ le_rfl (h _) (hV M x k D L S hM hx ((h _).trans hD) hL hT e he β)

private theorem scalar_height_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem polynomial_height_nonneg2 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => scalar_height_nonneg _

private theorem point_selection_error_bound_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : PointSelectionWithErrorBound G) : PointSelectionWithErrorBound G' := by
  intro N Q err hErr F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T hM hD hIndexWeightEq hH hq hcard hCardAux h𝒰 hS hg'
    hQ hT
  obtain ⟨x, z, hx, hz, hu, hFiltrationRelation⟩ := hP N Q err hErr F K P₀ t y D g g' H A M φ P q Φ 𝒰 S T hM hD hIndexWeightEq hH hq hcard
    hCardAux h𝒰 hS ((h g).trans hg') hQ (lt_of_le_of_lt (by exact_mod_cast h (g + N g')) hT)
  refine ⟨x, z, hx, hz, hu, fun Ξ hXi hXiProp => ?_⟩
  have hS' := hFiltrationRelation Ξ hXi hXiProp
  have hX : 0 ≤ 1 + H + ∑ i, (ht (residueValue (x i) t) + ht (residueValue (x i) y)) := by
    have h0 : 0 ≤ H := (polynomial_height_nonneg2 P₀).trans hH
    have : 0 ≤ ∑ i, (ht (residueValue (x i) t) + ht (residueValue (x i) y)) :=
      Finset.sum_nonneg fun i _ => add_nonneg (scalar_height_nonneg _) (scalar_height_nonneg _)
    linarith
  have hle : (G g : ℝ) * (1 + H + ∑ i, (ht (residueValue (x i) t) + ht (residueValue (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) ≤
      (G' g : ℝ) * (1 + H + ∑ i, (ht (residueValue (x i) t) + ht (residueValue (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) := by
    gcongr
    exact_mod_cast h g
  exact fun a b ha hb hw => (hS' a b ha hb hw).trans hle

private theorem bounded_model_from_ratios_mono {G G' : ℕ → ℕ} (hpos : ∀ b, 0 < G b) (h : ∀ b, G b ≤ G' b)
    (hP : BoundedModelFromRatios G) : BoundedModelFromRatios G' := by
  intro F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hC hS ho hM hPl hE hLeft hMid hRight
  obtain ⟨P', t', y', hm, hd, hh⟩ := hP F K 𝓑 y H B q M P j o a₀ a₁ x z hC hS ho hM hPl hE hLeft hMid hRight
  refine ⟨P', t', y', hm, hd, ?_⟩
  by_cases hB : 0 ≤ 1 + B
  · exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hB)
  · exfalso
    have h0 := polynomial_height_nonneg2 P'
    have hg : (0 : ℝ) < G (genus2 F K) := by exact_mod_cast hpos _
    have : (G (genus2 F K) : ℝ) * (1 + B) < 0 := mul_neg_of_pos_of_neg hg (by linarith)
    linarith

private theorem model_and_point_descent_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : NumberFieldDescentModel G) :
    NumberFieldDescentModel G' := by
  intro F₀ F K _ _ _ _ _ _ _ P t y g hC hD hM
  obtain ⟨K₀, hKZero, hEmbed, t₀, y₀, B, h1, h2, h3, hB, h5, hFinal⟩ := hP F₀ F K P t y g hC hD hM
  exact ⟨K₀, hKZero, hEmbed, t₀, y₀, B, h1, h2, h3, hB.trans (by exact_mod_cast h g), h5, hFinal⟩

private theorem log_abs_discr_nonneg7 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs] using h2

private theorem bounds_mono_of_le_of_error_le {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (hN : ∀ g, N g ≤ N' g) (hErrMono3 : ∀ g d L, 0 ≤ L → err g d L ≤ err' g d L) (hP : DenseRelativeHeightBound N Q err) :
    DenseRelativeHeightBound N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hcard hB F _ _ hQ z T hV hD
  have hD' : HasDenseRange (N g) T := fun H hH hIndexWeightEq => hD H hH (hIndexWeightEq.trans (hN g))
  obtain ⟨p, hp, hs⟩ := hP g Z σ ν ρ hcard hB F hQ z T hV hD'
  refine ⟨p, hp, fun a b ha hb => (hs a b ha hb).trans ?_⟩
  have := hErrMono3 g (finrank ℚ F) _ (log_abs_discr_nonneg7 F)
  linarith

private theorem bounds_mono_of_pointwise_le {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : UnrestrictedDenseHeightBound G) : UnrestrictedDenseHeightBound G' := by
  refine bounds_mono_of_le_of_error_le h (fun g d L hL => ?_) hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)

private theorem bounds_mono_of_le {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : BoundedDegreeDenseHeightBound G) :
    BoundedDegreeDenseHeightBound G' := by
  refine bounds_mono_of_le_of_error_le h (fun g d L _ => ?_) hP
  have : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  linarith

private theorem discr_and_height_count_bounds_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : DiscriminantAndHeightCountBound G) :
    DiscriminantAndHeightCountBound G' := by
  intro F _ _
  obtain ⟨h1, h2⟩ := hP F
  refine ⟨fun T H hT hH hx => (h1 T H hT hH hx).trans ?_, fun H => (h2 H).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)
  · exact_mod_cast h _

private theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this
  linarith [Real.log_nonneg h]

private theorem conditional_model_bounds_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : BoundedModelOfManyPoints G) :
    BoundedModelOfManyPoints G' := by
  intro F _ _ K _ _ hC hg hLt
  obtain ⟨P, t, y, hM, hD, hH⟩ := hP F K hC hg (lt_of_le_of_lt (by exact_mod_cast h _) hLt)
  refine ⟨P, t, y, hM, ⟨hD.1.trans (h _), fun i => (hD.2 i).trans (h _)⟩, hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (one_add_log_abs_discr_nonneg F)

private theorem uniform_count_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : UniformPointCountBound G) :
    UniformPointCountBound G' := by
  intro F _ _ K _ _ hC hg
  exact (hP F K hC hg).trans (by exact_mod_cast h _)

private theorem indexed_model_bound_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : UniformAffineZeroCountBound G) :
    UniformAffineZeroCountBound G' := by
  intro n F _ _ K _ _ P t y h1 h2 h3 h4 h5
  exact (hP n F K P t y h1 h2 h3 h4 h5).trans (by exact_mod_cast h _)

public theorem assemble_curve_reductions : QuantitativeIntegralAndThueAssembly := by
  intro hB3 hBoundMonotone hVLoc hGAux2 hKr hExtension hF hGAux hModel hUpperEstimate hPowLe hRE hFAux hSE hDetermined hUnique5 hChartInv hChartAux6 hFE hBE hBN hTLe hGEstimate hMapMem
    hAB hPolyRestrExtOf hGStep5 hGAuxIter hJumpStep2 hStepD hReductionOf hFunIter hJumpJump hFirstLevelOf hFactsOfLift hPointCountOf hDescentOf hBoundOfLift hNF hSquareIter2 hSpecialization14 hHC hSecondLevelOf hSAux3 hNM hJumpIter2 hKW hUS hOutside4 hFinalStep13 G G' hIndexJ
  obtain ⟨hG, hGProp⟩ := hIndexJ
  have hPolyRestrExt : PolynomialRestrictionExtension := hPolyRestrExtOf hGAux2
  have hGDerived : HankelDetRestrictionBound := hGStep5 hGAux2
  have hCompatSpec : CompatibleSpecializationExistence := hStepD hVLoc
  have hBoundedModel : Constructions3 modelDegreeBound := hReductionOf hSE hFAux
  obtain ⟨-, -, hGZpow, hBFourth, -, -, -, hLiftPow2, hDistBound, hIterLift2, -⟩ := hB3 G hG
  obtain ⟨-, -, hJumpZpow, -, -, -, -, -, hJumpDist, hJumpIterLift, -⟩ := hB3 (jump2 G) hGZpow
  obtain ⟨-, -, -, hJJFourth, -, -, -, hJJLiftPow, hJJDist, -, -⟩ := hB3 (jump2 (jump2 G)) hJumpZpow
  have hLift01 : Lift G G^[99 ^ 1] := by
    have h := hLiftPow2 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have LieDomainTransportByIsomorphism : Lift G^[99 ^ 1] G^[99 ^ 2] := hLiftPow2 1 2 (by norm_num)
  have hLift23 : Lift G^[99 ^ 2] G^[99 ^ 3] := hLiftPow2 2 3 (by norm_num)
  have hIterMono : ∀ b, G^[99 ^ 1] b ≤ G^[99 ^ 2] b := fun b => hBFourth _ _ b b (by norm_num) le_rfl
  have hIter1LeJump : ∀ b, G^[99 ^ 1] b ≤ jump2 G b := fun b => hDistBound 1 (by norm_num) b
  have hIter2LeJump : ∀ b, G^[99 ^ 2] b ≤ jump2 G b := fun b => hDistBound 2 (by norm_num) b
  have hIter3LeJump : ∀ b, G^[99 ^ 3] b ≤ jump2 G b := fun b => hDistBound 3 (by norm_num) b
  have hLeJump : ∀ b, G b ≤ jump2 G b := fun b => by
    have h := hDistBound 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have hIterLiftJump : IteratedLift 1 G (jump2 G) := by
    have h := hIterLift2 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have hIterLiftJJ : IteratedLift 1 (jump2 G) (jump2 (jump2 G)) := by
    have h := hJumpIterLift 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have hJumpLeJJ : ∀ b, jump2 G b ≤ jump2 (jump2 G) b := fun b => by
    have h := hJumpDist 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have hJJLift01 : Lift (jump2 (jump2 G)) (jump2 (jump2 G))^[99 ^ 1] := by
    have h := hJJLiftPow 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have hJJLift12 : Lift (jump2 (jump2 G))^[99 ^ 1] (jump2 (jump2 G))^[99 ^ 2] := hJJLiftPow 1 2 (by norm_num)
  have hJJLift23 : Lift (jump2 (jump2 G))^[99 ^ 2] (jump2 (jump2 G))^[99 ^ 3] := hJJLiftPow 2 3 (by norm_num)
  have hJJLeIter1 : ∀ b, jump2 (jump2 G) b ≤ (jump2 (jump2 G))^[99 ^ 1] b := fun b => by
    have h := hJJFourth 1 (99 ^ 1) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have hJJLeIter2 : ∀ b, jump2 (jump2 G) b ≤ (jump2 (jump2 G))^[99 ^ 2] b := fun b => by
    have h := hJJFourth 1 (99 ^ 2) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have hJumpThree : jump2^[3] G = jump2 (jump2 (jump2 G)) := rfl
  have hJJJLe : ∀ b, jump2 (jump2 (jump2 G)) b ≤ G' b := fun b => by
    have h := (hIterLift2 3 2).2 b
    rw [hJumpThree] at h
    exact h.trans (hGProp b)
  have hJJIter2LeG : ∀ b, (jump2 (jump2 G))^[99 ^ 2] b ≤ G' b := fun b => (hJJDist 2 (by norm_num) b).trans (hJJJLe b)
  have hJJIter3LeG : ∀ b, (jump2 (jump2 G))^[99 ^ 3] b ≤ G' b := fun b => (hJJDist 3 (by norm_num) b).trans (hJJJLe b)
  have hFunArith1 : FunctionArithmeticAndValueBounds G^[99 ^ 1] := hFunIter hVLoc G _ hLift01
  have hPade1 : SimultaneousPadeBound G^[99 ^ 1] := hGAuxIter hGAux2 G _ hLift01
  have hAlgSeries1 : AlgebraicPowerSeriesProperties G^[99 ^ 1] := hBoundOfLift G _ hLift01
  have hFacts1 : DiscriminantAndHeightCountBound G^[99 ^ 1] := hFactsOfLift G _ hLift01
  have hPointCount1 : PointCountAndGenusBound G^[99 ^ 1] := hPointCountOf hPowLe G _ hLift01
  have hDescent1 : NumberFieldDescentModel G^[99 ^ 1] := hDescentOf hVLoc hGAux hModel hUpperEstimate G _ hLift01
  have hBoundedModel1 : BoundedModelFromRatios G^[99 ^ 1] := hNM hVLoc hFAux hBoundedModel G _ hLift01
  have hLocalAux2_2 : LocalAuxiliaryFunctionBounds G^[99 ^ 2] := hFirstLevelOf hVLoc hFAux _ _ LieDomainTransportByIsomorphism hFunArith1
  have FiniteConstructions : NormalizedDualDerivativeHeightBound G^[99 ^ 2] := hSquareIter2 hVLoc _ _ LieDomainTransportByIsomorphism hFunArith1
  have hCommonZero2 : SpecializedFormsCommonZero G^[99 ^ 2] := hNF hKr hAB hFAux hTLe hVLoc _ _ LieDomainTransportByIsomorphism hFunArith1 hAlgSeries1
  have hSubstRestr2 : SubstitutedFormRestrictions G^[99 ^ 2] :=
    hHC hDetermined hUnique5 hCompatSpec hChartInv hChartAux6 hFE hBE hBN hTLe hGAux2 hPolyRestrExt hGDerived _ _ LieDomainTransportByIsomorphism hFunArith1 hPade1
  have hPointSel2 : PointSelectionWithErrorBound G^[99 ^ 2] := hSecondLevelOf hVLoc hCompatSpec hBoundMonotone _ _ LieDomainTransportByIsomorphism hFunArith1
  have BoundedSubspaceCount : FunctionArithmeticAndValueBounds G^[99 ^ 2] := function_arithmetic_bounds_mono hIterMono hFunArith1
  have hCoeffHeight3_2 : SpecializedFormCoefficientHeight G^[99 ^ 3] := hSpecialization14 hVLoc _ _ hLift23 BoundedSubspaceCount FiniteConstructions
  have hWeightedPowJump : WeightedCoordinatePowerBound (jump2 G) := hJumpStep2 hB3 hGAux2 hPolyRestrExt G _ hIterLiftJump
  have hFunArithJump : FunctionArithmeticAndValueBounds (jump2 G) := function_arithmetic_bounds_mono hIter1LeJump hFunArith1
  have hLocalAuxJump : LocalAuxiliaryFunctionBounds (jump2 G) := local_auxiliary_bounds_mono hIter2LeJump hLocalAux2_2
  have hCommonZeroJump : SpecializedFormsCommonZero (jump2 G) := specialized_common_zero_mono hIter2LeJump hCommonZero2
  have hCoeffHeightJump : SpecializedFormCoefficientHeight (jump2 G) := specialized_coeff_height_mono hIter3LeJump hCoeffHeight3_2
  have hSubstRestrJump : SubstitutedFormRestrictions (jump2 G) := substituted_form_restrictions_mono hIter2LeJump hSubstRestr2
  have hRatioHeightJJ : AuxiliaryRatioHeightBounds (jump2 (jump2 G)) :=
    hSAux3 hB3 hVLoc hDetermined hCompatSpec hTLe hFAux hGEstimate hMapMem hGAux2 hPolyRestrExt hBoundMonotone _ _ hIterLiftJJ hFunArithJump hLocalAuxJump hCommonZeroJump hCoeffHeightJump hSubstRestrJump hWeightedPowJump
  have hSizedBasisJJ : SizedBasisExistence (jump2 (jump2 G)) := hJumpJump hB3 hRE hPowLe hFAux _ _ hIterLiftJJ hFunArithJump
  have hFunArithJJ : FunctionArithmeticAndValueBounds (jump2 (jump2 G)) := function_arithmetic_bounds_mono hJumpLeJJ hFunArithJump
  have hLocalAuxJJ : LocalAuxiliaryFunctionBounds (jump2 (jump2 G)) := local_auxiliary_bounds_mono hJumpLeJJ hLocalAuxJump
  have hPointSelJJ : PointSelectionWithErrorBound (jump2 (jump2 G)) := point_selection_error_bound_mono (fun b => (hIter2LeJump b).trans (hJumpLeJJ b)) hPointSel2
  have hIterPos : ∀ b, 0 < G^[99 ^ 1] b := fun b => by
    have h1 : G b ≤ G^[99 ^ 1] b := by
      have h := hBFourth 1 (99 ^ 1) b b (by norm_num) le_rfl
      rwa [Function.iterate_one] at h
    exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hG.2 b)) h1
  have hBoundedModelJJ : BoundedModelFromRatios (jump2 (jump2 G)) :=
    bounded_model_from_ratios_mono hIterPos (fun b => (hIter1LeJump b).trans (hJumpLeJJ b)) hBoundedModel1
  have combinedParameterBound : SmallModelAndPointExistence (jump2 (jump2 G))^[99 ^ 1] := hKW hVLoc hFAux hDetermined _ _ hJJLift01 hFunArithJJ hSizedBasisJJ hPointSelJJ hRatioHeightJJ hBoundedModelJJ
  have hJumpTwoIter : LargeHeightPointCountBound (jump2 (jump2 G))^[99 ^ 1] := hJumpIter2 hVLoc hFAux _ _ hJJLift01 hFunArithJJ hSizedBasisJJ hLocalAuxJJ hPointSelJJ
  have hLeJJIter1 : ∀ b, G b ≤ (jump2 (jump2 G))^[99 ^ 1] b := fun b =>
    ((hLeJump b).trans (hJumpLeJJ b)).trans (hJJLeIter1 b)
  have hIter1LeJJIter1 : ∀ b, G^[99 ^ 1] b ≤ (jump2 (jump2 G))^[99 ^ 1] b := fun b =>
    ((hIter1LeJump b).trans (hJumpLeJJ b)).trans (hJJLeIter1 b)
  constructor
  · intro hInput
    have US := hUS hExtension _ _ hJJLift12 hJumpTwoIter combinedParameterBound (bounds_mono_of_pointwise_le hLeJJIter1 hInput)
    exact conditional_model_bounds_mono hJJIter2LeG US
  · intro hFibreEst
    have hCountStep := hOutside4 hVLoc hExtension hF _ _ hJJLift12 (discr_and_height_count_bounds_mono hIter1LeJJIter1 hFacts1) (model_and_point_descent_mono hIter1LeJJIter1 hDescent1) hJumpTwoIter combinedParameterBound
      (bounds_mono_of_le hLeJJIter1 hFibreEst)
    have hIter1LeJJIter2 : ∀ b, G^[99 ^ 1] b ≤ (jump2 (jump2 G))^[99 ^ 2] b := fun b =>
      ((hIter1LeJump b).trans (hJumpLeJJ b)).trans (hJJLeIter2 b)
    have hResult := hFinalStep13 _ _ hJJLift23 (plane_point_and_genus_bounds_mono hIter1LeJJIter2 hPointCount1) hCountStep
    exact ⟨uniform_count_mono hJJIter2LeG hCountStep, indexed_model_bound_mono hJJIter3LeG hResult⟩

end ArithmeticResults.Curves2
