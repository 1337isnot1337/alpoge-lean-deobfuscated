/- Reading edition
Combines local place contributions, norm power clearing of denominators, and multiplier
counting estimates to prove that the Faltings-type height is bounded by the form ideal
height bound.
-/

module
public import P.AbelianHeights.P.PlaceOrderArithmetic
public import P.AbelianHeights.C.ChartsFromTranscendenceBases
public import P.AbelianHeights.T.TranscendenceBasisAfterBaseChange
public import P.AbelianHeights.C.CompositumWithCompatiblePlaces
public import P.AbelianHeights.M.MultiplierIdealCounts
public import P.AbelianHeights.P.PlacesAboveAndNormSplitting
public import P.AbelianHeights.T.TopFormLatticeFactor

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

namespace faltingsComparisonAssembly

theorem scaled_ratio_le {n z P Q E size2 : ℝ} (hE : 0 < E) (hQ : 0 < Q) (hP : 0 ≤ P) (hlg : 0 ≤ size2)
    (h : E * n ≤ -z) : n * P / Q * size2 ≤ -(z * P / (E * Q)) * size2 := by
  have e1 : n * P / Q = (E * n) * P / (E * Q) := by
    field_simp
  rw [e1, show -(z * P / (E * Q)) = (-z) * P / (E * Q) by ring]
  gcongr

theorem coe_finset_sum_ereal3 {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem form_ne_zero_of_conductor_ideal {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ω : ⋀[K]^g Ω[K⁄L]} {I : FractionalIdeal (𝓞 L)⁰ L} (hI : (I : Set L) = smoothMultipliers2 L (𝓞 L) ω) :
    ω ≠ 0 := by
  rintro rfl
  have huniv : ∀ b : L, b ∈ I := by
    intro b
    have hb : b ∈ (I : Set L) := by
      rw [hI]
      intro O _ _
      rw [smul_zero]
      exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
    exact hb
  obtain ⟨a, ha, hint⟩ := I.isFractional
  have ha0 : algebraMap (𝓞 L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (nonZeroDivisors.ne_zero ha)
  apply RingOfIntegers.not_isField L
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {r} hr => ?_⟩
  have hr0 : algebraMap (𝓞 L) L r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hr
  obtain ⟨t, ht⟩ := hint ((algebraMap (𝓞 L) L (a * r))⁻¹) (huniv _)
  refine ⟨t, IsFractionRing.injective (𝓞 L) L ?_⟩
  rw [map_mul, ht, Algebra.smul_def, map_mul, map_one]
  field_simp

theorem localContribution_le_logNorms {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : ImportedTopFormModel L K g) {L₁ K₁ L₄ Omega2 : Type} [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁]
    [Algebra L₁ K₁] [Algebra K K₁] [Field L₄] [NumberField L₄] [Field Omega2] [Algebra L L₄] [Algebra L₁ L₄]
    [Algebra L₄ Omega2] [Algebra K Omega2] [Algebra K₁ Omega2] [Algebra L₁ Omega2] [IsScalarTower L L₁ L₄]
    [IsScalarTower L₁ L₄ Omega2] [IsScalarTower L₁ K₁ Omega2] [IsScalarTower K K₁ Omega2]
    (hLogLattice : LogLatticeFormFactor) (hValEq14 : ExistsConstantAssociate)
    (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (I : FractionalIdeal (𝓞 L₁)⁰ L₁) (O₁ : Subalgebra (𝓞 L₁) K₁) (targetRing : Subalgebra (𝓞 L₄) Omega2) (T : Fin g → K₁)
    (hw₁ : IsAbovePlace2 w w₁) (hw₄ : IsAbovePlace2 w₁ w₄) (hT : IsSmoothFrameAbove w₁ O₁ T)
    (hT₄ : IsSmoothFrameAbove w₄ targetRing (algebraMap K₁ Omega2 ∘ T)) (hsub : ∀ x ∈ O₁, algebraMap K₁ Omega2 x ∈ targetRing)
    (hMultIdeal : ∀ c : L₁, c ≠ 0 → RegularOn2 L₁ O₁ (algebraMap L₁ K₁ c • m.formIn2 L₁ K₁) →
      FractionalIdeal.count L₁ w₁ I ≤ placeOrder2 w₁ c)
    (hNonzero : m.formIn2 L₄ Omega2 ≠ 0) :
    ∀ t ∈ m.logNormSet2 w w₄ (toValuationSubring2 targetRing hT₄.smooth.1), localNormContribution w w₁ I ≤ t := by
  classical
  choose A hA using fun j : Fin g =>
    exists_kaehler_expansion (L := L₁) (O₁ : Set K₁) hT.smooth.1 T hT.span (algebraMap K K₁ (m.coord j : K))
  have hFormEq : m.formIn2 L₁ K₁ = (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti K₁ g (fun i => KaehlerDifferential.D L₁ K₁ (T i)) := by
    unfold ImportedTopFormModel.formIn2
    simp_rw [hA]
    rw [iMulti_linear_combination_eq_det_smul, smul_smul]
  have hCoordDeriv : ∀ j, KaehlerDifferential.D L₄ Omega2 (algebraMap K Omega2 (m.coord j : K)) =
      ∑ i, algebraMap K₁ Omega2 (A j i) • KaehlerDifferential.D L₄ Omega2 (algebraMap K₁ Omega2 (T i)) := by
    intro j
    rw [IsScalarTower.algebraMap_apply K K₁ Omega2]
    exact D_relation_base_change T _ (A j) (hA j)
  have hFormScale : m.formIn2 L₄ Omega2 = algebraMap K₁ Omega2 (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti Omega2 g (fun i => KaehlerDifferential.D L₄ Omega2 ((algebraMap K₁ Omega2 ∘ T) i)) := by
    unfold ImportedTopFormModel.formIn2
    simp_rw [hCoordDeriv]
    rw [iMulti_linear_combination_eq_det_smul, smul_smul, IsScalarTower.algebraMap_apply K K₁ Omega2 (m.coeff : K), map_mul,
      RingHom.map_det]
    rfl
  set h₁ := algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det with hOneDef
  set W := exteriorPower.ιMulti Omega2 g (fun i => KaehlerDifferential.D L₄ Omega2 ((algebraMap K₁ Omega2 ∘ T) i))
  have hW : W ≠ 0 := fun h => hNonzero (by rw [hFormScale, h, smul_zero])
  have hh₁ : algebraMap K₁ Omega2 h₁ ≠ 0 := fun h => hNonzero (by rw [hFormScale, h, zero_smul])
  have hOneBound2 : h₁ ≠ 0 := fun h => hh₁ (by rw [h, map_zero])
  rintro t ⟨c, hc0, hcSpec5, rfl⟩
  have hValuation5 := hValEq14 L₄ Omega2 w₄ targetRing hT₄.smooth hT₄.above
  obtain ⟨a, ha, heq⟩ := hLogLattice L₄ Omega2 g (toValuationSubring2 targetRing hT₄.smooth.1) (algebraMap K₁ Omega2 ∘ T) hT₄.span
    (fun y hy => by
      obtain ⟨c', hc', h1, h2⟩ := hValuation5 y hy
      exact ⟨c', (map_ne_zero _).2 hc', h1, h2⟩) (algebraMap L₄ Omega2 c) _ hcSpec5
  have hψ : algebraMap K₁ Omega2 h₁ = algebraMap L₄ Omega2 c * a := by
    have h0 : (algebraMap K₁ Omega2 h₁ - algebraMap L₄ Omega2 c * a) • W = 0 := by
      rw [sub_smul, mul_smul, ← heq, ← hFormScale, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hW)
  obtain ⟨c₀, hc₀, hSignBit, hSignBound⟩ := hValEq14 L₁ K₁ w₁ O₁ hT.smooth hT.above h₁ hOneBound2
  have hreg : RegularOn2 L₁ O₁ (algebraMap L₁ K₁ c₀⁻¹ • m.formIn2 L₁ K₁) := by
    refine ⟨1, fun _ => h₁ / algebraMap L₁ K₁ c₀, fun _ => T, fun _ => ⟨hSignBit, hT.mem⟩, ?_⟩
    rw [hFormEq, smul_smul, Fin.sum_univ_one, map_inv₀, div_eq_mul_inv, mul_comm]
  have hMain := hMultIdeal c₀⁻¹ (inv_ne_zero hc₀) hreg
  rw [placeOrder_inv] at hMain
  have hC0Ne : algebraMap L₁ L₄ c₀ ≠ 0 := (map_ne_zero _).2 hc₀
  have hmem : algebraMap L₄ Omega2 (algebraMap L₁ L₄ c₀ / c) ∈ targetRing := by
    have h2 := mul_mem (hsub _ hSignBound) ha
    convert h2 using 1
    have hCNe : algebraMap L₄ Omega2 c ≠ 0 := (map_ne_zero _).2 hc0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hψ
      exact hh₁ hψ
    rw [map_div₀, ← IsScalarTower.algebraMap_apply L₁ L₄ Omega2, IsScalarTower.algebraMap_apply L₁ K₁ Omega2,
      map_div₀ (algebraMap K₁ Omega2), hψ]
    field_simp
  have hAbove := (hT₄.above _).1 hmem
  rw [valuation_le_one_iff_order_nonneg4 _ (div_ne_zero hC0Ne hc0), div_eq_mul_inv, placeOrder_mul _ hC0Ne (inv_ne_zero hc0),
    placeOrder_inv] at hAbove
  obtain ⟨e, he, hmul⟩ := exists_ramification_index2 hw₄
  rw [hmul c₀ hc₀] at hAbove
  have hNormNe9 := absNorm_cast_ne_zero w
  have hP := placeOrder_absNorm_pos w
  have hQ : 0 < placeOrder2 w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) :=
    (valuation_lt_one_iff_order_pos2 _ ((map_ne_zero _).2 hNormNe9)).1 ((hw₁ _).2 ((valuation_lt_one_iff_order_pos2 w hNormNe9).2 hP))
  have hLogNormNonneg : 0 ≤ Real.log (Ideal.absNorm w.asIdeal) := by
    have hn : Ideal.absNorm w.asIdeal ≠ 0 := fun h => hNormNe9 (by simp [h])
    exact Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
  have hz : e * FractionalIdeal.count L₁ w₁ I ≤ -placeOrder2 w₄ c := by nlinarith
  have hCountLe : (e : ℝ) * FractionalIdeal.count L₁ w₁ I ≤ -(placeOrder2 w₄ c : ℝ) := by exact_mod_cast hz
  unfold localNormContribution normalizedLogAbs2
  rw [IsScalarTower.algebraMap_apply L L₁ L₄, hmul _ ((map_ne_zero _).2 hNormNe9)]
  rw [Int.cast_mul]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hQR : (0 : ℝ) < placeOrder2 w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) := by exact_mod_cast hQ
  have hPR : (0 : ℝ) < placeOrder2 w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast hP
  exact scaled_ratio_le heR hQR hPR.le hLogNormNonneg hCountLe


theorem exists_norm_power_mul_mem {L : Type} [Field L] [NumberField L] {L₄ Omega2 : Type} [Field L₄]
    [NumberField L₄] [Field Omega2] [Algebra L L₄] [Algebra L₄ Omega2]
    (hValEq14 : ExistsConstantAssociate) (w : HeightOneSpectrum (𝓞 L)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (targetRing : Subalgebra (𝓞 L₄) Omega2) (hw₄ : IsAbovePlace2 w w₄) (hInput34 : IsSmoothPlace2 L₄ targetRing)
    (hMemIff26 : ∀ c : L₄, algebraMap L₄ Omega2 c ∈ targetRing ↔ w₄.valuation L₄ c ≤ 1) :
    ∀ x : Omega2, ∃ k : ℕ, algebraMap L₄ Omega2 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x ∈ targetRing := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨c, hc, hxc, -⟩ := hValEq14 L₄ Omega2 w₄ targetRing hInput34 hMemIff26 x hx
  obtain ⟨e, he, hmul⟩ := exists_ramification_index2 hw₄
  have hNormNe9 := absNorm_cast_ne_zero w
  have hNormNe : algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ≠ 0 := (map_ne_zero _).2 hNormNe9
  have hpo : 0 < placeOrder2 w₄ (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L)) := by
    rw [hmul _ hNormNe9]
    exact mul_pos he (placeOrder_absNorm_pos w)
  refine ⟨(-placeOrder2 w₄ c).toNat, ?_⟩
  set k := (-placeOrder2 w₄ c).toNat
  have hc' : algebraMap L₄ Omega2 c ≠ 0 := (map_ne_zero _).2 hc
  have key : algebraMap L₄ Omega2 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x =
      algebraMap L₄ Omega2 (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ^ k * c) * (x / algebraMap L₄ Omega2 c) := by
    rw [map_pow, map_mul]
    field_simp
  rw [key]
  refine mul_mem ?_ hxc
  rw [hMemIff26, valuation_le_one_iff_order_nonneg4 _ (mul_ne_zero (pow_ne_zero _ hNormNe) hc),
    placeOrder_mul _ (pow_ne_zero _ hNormNe) hc, ← zpow_natCast, placeOrder_zpow]
  have hk : -placeOrder2 w₄ c ≤ (k : ℤ) := Int.self_le_toNat _
  nlinarith

theorem faltings_le_formBound_of_parts (hTargetRing : chartBaseChangeStable) (hres : LogNormBoundDescendsInTower) (hNegOne2 : LocalLogNormBoundViaExtension)
    (hch : ExistsChartFromTranscBasis) (hValEq14 : ExistsConstantAssociate) (hsum : FinLogNormSumBound) (hnorm : AbsNormSplitsOverPlaces)
    (hcomp : TranscBasisAfterCompositum) (hCompositum2 : CommonCompositumWithPlaces) (hMultIdeal : MultiplierIdealCountBound) (hLogLattice : LogLatticeFormFactor) :
    faltingsHeightLeFormBound := by
  intro g L K _ _ _ _ m H halg hreg hstab
  obtain ⟨L₁, _, _, a, hStab⟩ := hstab
  letI : Algebra L L₁ := a.toAlgebra
  obtain ⟨K₁, _, _, _, hK₁, hComp⟩ := hcomp L K L₁ g (fun j => (m.coord j : K)) halg m.isTranscendenceBasis
  obtain ⟨I, hI0, hIdealCond, hIdealAux⟩ := hStab L₁ K₁ (RingHom.id L₁) hK₁
  obtain ⟨selectionMatrix, hSelect, hfin, hle⟩ := hnorm L L₁ I hI0
  have hloc : ∀ w, ((localNormContribution w (selectionMatrix w) I : ℝ) : EReal) ≤ m.finLogNorm2 w := by
    intro w
    apply hNegOne2 g L K m w
    intro L₃ _ _ _ K₃ _ _ _ _ _ _ w₃ hinj hadj hw₃
    obtain ⟨L₄, Omega2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w₄, hFour, hThreeLtFour, hCastC, hc1⟩ :=
      hCompositum2 L K L₁ K₁ L₃ K₃ w (selectionMatrix w) w₃ halg hK₁ hinj hadj (hSelect w) hw₃
    obtain ⟨O₁, hFormAux, hSpec, hBounded⟩ := hMultIdeal L₁ K₁ g (m.formIn2 L₁ K₁) I hI0 hIdealCond (selectionMatrix w)
    obtain ⟨T, hT⟩ := hch L₁ K₁ g (selectionMatrix w) O₁ _ hComp hFormAux hSpec
    obtain ⟨targetRing, hT₄, hsub⟩ := hTargetRing L₁ K₁ g (selectionMatrix w) O₁ T hT L₄ Omega2 w₄ hc1 hFour
    have hCompositum : IsCompositum2 ((algebraMap L₁ L₄).comp a) (algebraMap L K) (algebraMap L₄ Omega2) (algebraMap K Omega2) := by
      rwa [show (algebraMap L₁ L₄).comp a = algebraMap L L₄ from (IsScalarTower.algebraMap_eq L L₁ L₄).symm]
    obtain ⟨hEvalBase2, -, hEvalCompat, -⟩ := hStab L₄ Omega2 (algebraMap L₁ L₄) hCompositum
    have hNonzero := form_ne_zero_of_conductor_ideal hEvalCompat
    obtain ⟨hRes, hResidue5⟩ := hres g L K m w _ L₃ L₄ K₃ Omega2 w₃ w₄ (toValuationSubring2 targetRing hT₄.smooth.1) hThreeLtFour hT₄.above
      (localContribution_le_logNorms m hLogLattice hValEq14 w (selectionMatrix w) w₄ I O₁ targetRing T (hSelect w) hFour hT hT₄ hsub hBounded hNonzero)
    refine ⟨_, hRes, ?_, hResidue5⟩
    have hw₄ : IsAbovePlace2 w w₄ := fun c => by rw [IsScalarTower.algebraMap_apply L L₃ L₄, hThreeLtFour, hw₃]
    intro x
    obtain ⟨k, hk⟩ := exists_norm_power_mul_mem hValEq14 w w₄ targetRing hw₄ hT₄.smooth hT₄.above (algebraMap K₃ Omega2 x)
    refine ⟨k, ?_⟩
    rw [ValuationSubring.mem_comap, map_mul, IsScalarTower.algebraMap_apply L L₃ K₃,
      ← IsScalarTower.algebraMap_apply L₃ K₃ Omega2, IsScalarTower.algebraMap_apply L₃ L₄ Omega2,
      ← IsScalarTower.algebraMap_apply L L₃ L₄]
    exact hk
  have hS := hsum g L K m _ hfin hloc
  have hLogNormEq : ∀ s, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) =
      ((Real.log (m.archSqNorm2 s).toReal / 2 : ℝ) : EReal) := by
    intro s
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
    congr 1
    ring
  have hLogNormSum : ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) =
      ((∑ s : L →+* ℂ, Real.log (m.archSqNorm2 s).toReal / 2 : ℝ) : EReal) := by
    simp_rw [hLogNormEq]
    exact (coe_finset_sum_ereal3 _ _).symm
  unfold ImportedTopFormModel.relFaltingsHeight2
  rw [hLogNormSum]
  set A := ∑ s : L →+* ℂ, Real.log (m.archSqNorm2 s).toReal / 2
  set S := ∑ᶠ w, localNormContribution w (selectionMatrix w) I
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd₁ : (0 : ℝ) < finrank ℚ L₁ := by exact_mod_cast Module.finrank_pos
  have hNegSumLe : -(S + A) ≤ finrank ℚ L * H := by
    have h2 := mul_le_mul_of_nonneg_left hIdealAux hd.le
    have e1 : (finrank ℚ L : ℝ) * -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L₁ + A / finrank ℚ L) =
        -((finrank ℚ L : ℝ) / finrank ℚ L₁ * Real.log (FractionalIdeal.absNorm I)) - A := by
      field_simp
      ring
    linarith
  calc -(m.finLogNormSum2 + (A : EReal)) ≤ -((S : EReal) + A) := EReal.neg_le_neg_iff.2 (add_le_add_left hS _)
    _ = ((-(S + A) : ℝ) : EReal) := by rw [EReal.coe_neg, EReal.coe_add]
    _ ≤ _ := EReal.coe_le_coe_iff.2 hNegSumLe

end faltingsComparisonAssembly

open faltingsComparisonAssembly in
public theorem faltings_comparison : faltingsComparisonAssembly := fun hTargetRing hres hNegOne2 =>
  faltings_le_formBound_of_parts hTargetRing hres hNegOne2 exists_chart_of_transcendence_basis exists_constant_associate finsum_le_finLogNormSum absNorm_splits_over_places
    transc_basis_after_compositum common_compositum_with_places multiplier_count_le_order log_lattice_form_factor

end ArithmeticCore.AbelianHeights2.Neron2
