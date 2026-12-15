/- Reading edition
Proves transitivity of lying above for places, integrality closure in valuation rings,
generation by theta ratios and a factorial divisibility, then derives scaled charts at
every place from a compositum embedding result.
-/

module
public import P.AbelianHeights.R.RelativeAlgebraicClosureCompositum
public import P.AbelianHeights.P.PlacesUnderFiniteExtensions
public import P.AbelianHeights.C.CompositumEmbeddingExtension

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Nat

namespace scaledChartsAtEachPlace

theorem valuation_algebraMap_le_one_iff {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlace2 w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [← not_lt, ← not_lt, (w'.valuation L').one_lt_val_iff ((map_ne_zero _).2 hc),
    (w.valuation L).one_lt_val_iff hc, ← map_inv₀]
  exact not_congr (h c⁻¹)

theorem isAbovePlace_trans {L L₂ L₃ : Type} [Field L] [NumberField L] [Field L₂] [NumberField L₂]
    [Field L₃] [NumberField L₃] (f : L →+* L₂) (f' : L₂ →+* L₃) {w : HeightOneSpectrum (𝓞 L)}
    {w₂ : HeightOneSpectrum (𝓞 L₂)} {w₃ : HeightOneSpectrum (𝓞 L₃)}
    (h : @IsAbovePlace2 L L₂ _ _ _ _ f.toAlgebra w w₂)
    (h' : @IsAbovePlace2 L₂ L₃ _ _ _ _ f'.toAlgebra w₂ w₃) :
    @IsAbovePlace2 L L₃ _ _ _ _ (f'.comp f).toAlgebra w w₃ :=
  fun c => (h' (f c)).trans (h c)

theorem mem_of_isIntegral_over_adjoin_subset {K : Type} [Field K] (V : Subring K) (hV : ∀ x : K, x ∈ V ∨ x⁻¹ ∈ V)
    {S : Set K} (hS : S ⊆ V) {y : K} (hy : IsIntegral (Algebra.adjoin ℤ S) y) : y ∈ V := by
  let V' : ValuationSubring K := { V with mem_or_inv_mem' := hV }
  have hle : (Algebra.adjoin ℤ S).toSubring ≤ V'.toSubring := fun s hs =>
    Algebra.adjoin_le (S := subalgebraOfSubring V) hS hs
  obtain ⟨p, hp, hpy⟩ := hy
  have hyV : IsIntegral V' y :=
    ⟨p.map (Subring.inclusion hle), hp.map _, by rw [Polynomial.eval₂_map]; exact hpy⟩
  obtain ⟨v, hWitness⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyV
  exact hWitness ▸ v.2

variable {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)

theorem adjoin_thetaRatio_eq_top2 :
    IntermediateField.adjoin L (Set.range (thetaRatio2 hM ρ)) = ⊤ := by
  apply IntermediateField.lift_injective (thetaFunctionField hM ρ)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem normalized_coord_self_eq_one (hρ : ρ (X (zeroCharacteristic hM)) ≠ 0) :
    thetaRatio2 hM ρ (zeroCharacteristic hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem prime_power_dvd_factorial_pow {l δ : ℕ} (hl : l.Prime) (hδ : l ≤ δ) (g : ℕ) :
    (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ δ ! ^ (6 * g) := by
  haveI := Fact.mk hl
  have hWitness : 1 ≤ padicValNat l δ ! :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero δ) (Nat.dvd_factorial hl.pos hδ)
  have h₁ : (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ l ^ (padicValNat l δ ! * (6 * g)) := by
    rw [← pow_mul]
    exact pow_dvd_pow l (by nlinarith)
  have h₂ : l ^ (padicValNat l δ ! * (6 * g)) ∣ δ ! ^ (6 * g) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd pow_padicValNat_dvd _
  exact h₁.trans h₂

end scaledChartsAtEachPlace

open scaledChartsAtEachPlace in
theorem scaled_charts_at_each_place_of_ext (hFinite34 : CompositumEmbeddingExtension) : scaledChartsAtEachPlace := by
  have hAux := rel_alg_closed_after_base_change
  have hCP := place_compatible_embedding_exists
  intro hStepInput hUp hAdmissible hEulerBounds g M hM L _ _ F _ _ ρ δ hρ hHomRel halg ⟨x, hx⟩ w
  obtain ⟨L₂, _, _, _, K₂, _, _, _, _, _, _, w₂, a, hw₂, htop, ha, hx₀, hind, hint⟩ :=
    hStepInput L (thetaFunctionField hM ρ) g (ThetaCharacteristic g M) (thetaRatio2 hM ρ) (zeroCharacteristic hM) x w
      (adjoin_thetaRatio_eq_top2 hM ρ) (normalized_coord_self_eq_one hM ρ hρ) hx
  obtain ⟨hfin, hle⟩ := hHomRel L₂ K₂ a htop hind
  have : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  have hsq : (algebraMap L₂ K₂).comp (algebraMap L L₂) =
      (algebraMap (thetaFunctionField hM ρ) K₂).comp (algebraMap L (thetaFunctionField hM ρ)) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hreg := hAux L (thetaFunctionField hM ρ) L₂ K₂ (algebraMap _ K₂) halg hsq htop
  obtain ⟨l, hl, hlSpec⟩ := exists_prime_mem_place w₂
  obtain ⟨r, hr0, hr, hD⟩ : ∃ r : ℕ, r ≠ 0 ∧ r ^ g ∣ δ ! ^ (6 * g) ∧ ¬forallCompositumAbove K₂ w₂
      (fun L₃ K₃ _ _ _ _ _ w₃ => ¬∃ (u₀ : Fin g → L₃) (O : Subalgebra (𝓞 L₃) K₃),
        (∀ i, w₃.valuation L₃ (u₀ i) ≤ 1) ∧ IsSmoothFrameAbove w₃ O fun i =>
          (algebraMap K₂ K₃ (linearThetaCombination hM ρ (a i.succ) / linearThetaCombination hM ρ (a 0)) -
            algebraMap L₃ K₃ (u₀ i)) / (r : K₃)) := by
    rcases lt_or_ge δ l with hδ | hδ
    · exact ⟨1, one_ne_zero, by simp, hAdmissible L₂ K₂ g δ l w₂ _ hl hlSpec hδ hreg hind hfin hle⟩
    · exact ⟨_, pow_ne_zero _ hl.ne_zero, prime_power_dvd_factorial_pow hl hδ g,
        hEulerBounds L₂ K₂ g δ l w₂ _ hl hlSpec trivial hreg hind hfin hle⟩
  by_contra hgoal
  apply hD
  intro L₃ K₃ _ _ _ _ _ _ w₃ hcomp hAlgebraic hP
  obtain ⟨u₀, O, huZero, hO⟩ := hP
  apply hgoal
  letI : Algebra L L₃ := ((algebraMap L₂ L₃).comp (algebraMap L L₂)).toAlgebra
  have hw₃ : IsAbovePlace2 w w₃ := isAbovePlace_trans (algebraMap L L₂) (algebraMap L₂ L₃) hw₂ hAlgebraic
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := hCP L L₃ w w₃ hw₃
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L' K' _ _ _ _ _ b hbComp j hj w' hw'
  have hjEq : j = b.comp a₁ := RingHom.ext fun t =>
    (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hbComp.1) t)
  subst hjEq
  obtain ⟨β, hβ, hBetaSpec⟩ := hL₁ L' b w' hw'
  have : FiniteDimensional L L₃ := Module.Finite.of_restrictScalars_finite ℚ L L₃
  have hpq : (algebraMap L₃ K₃).comp (algebraMap L L₃) =
      ((algebraMap K₂ K₃).comp (algebraMap (thetaFunctionField hM ρ) K₂)).comp
        (algebraMap L (thetaFunctionField hM ρ)) := by
    ext t
    have h1 := RingHom.congr_fun hcomp.1 (algebraMap L L₂ t)
    have h2 := RingHom.congr_fun hsq t
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    show algebraMap L₃ K₃ (algebraMap L₂ L₃ (algebraMap L L₂ t)) = _
    rw [← h1, h2]
  have hT₀ : ∀ e : L₂, algebraMap L₂ K₂ e ∈ (Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (thetaFunctionField hM ρ) K₂)))).comap
        (algebraMap K₂ K₃) := fun e => by
    rw [Subfield.mem_comap, ← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
    exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
  have hgen : IntermediateField.adjoin L₂ (Set.range (algebraMap (thetaFunctionField hM ρ) K₂)) ≤
      Subfield.toIntermediateField _ hT₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨θ, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨θ, rfl⟩)
  have hClosure : Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (thetaFunctionField hM ρ) K₂))) = ⊤ := by
    rw [eq_top_iff, ← hcomp.2.2, Subfield.closure_le]
    rintro _ (⟨t, rfl⟩ | ⟨y, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨t, rfl⟩)
    · exact hgen (by rw [htop]; trivial)
  obtain ⟨κ, hKappaCast, hParamBound, hKappaCont⟩ := hFinite34 L (thetaFunctionField hM ρ) L₃ K₃ L' K' (algebraMap L₃ K₃)
    ((algebraMap K₂ K₃).comp (algebraMap _ K₂)) (b.comp a₁) (algebraMap L' K') (algebraMap _ K') β
    halg hpq hClosure hbComp hβ
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₃ L')
  letI : Algebra L₃ L' := β.toAlgebra
  letI : Algebra K₃ K' := κ.toAlgebra
  obtain ⟨O', hOAux, hOSpec⟩ := hUp L₃ K₃ g w₃ O _ hO L' K' w' hKappaCont hBetaSpec
  have hImageEq : ∀ j, (linearThetaCombination hM ρ (fun c => β (algebraMap L₂ L₃ (a j c))) : K') =
      κ (algebraMap K₂ K₃ (linearThetaCombination hM ρ (a j))) := by
    intro j
    simp only [linearThetaCombination, map_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    · have h1 := RingHom.congr_fun hParamBound (algebraMap L₂ L₃ (a j c))
      have h2 := RingHom.congr_fun hcomp.1 (a j c)
      simp only [RingHom.comp_apply] at h1 h2
      rw [h2, h1]
    · exact (RingHom.congr_fun hKappaCast (thetaRatio2 hM ρ c)).symm
  have : CharZero K₃ := charZero_of_injective_algebraMap (algebraMap L₃ K₃).injective
  have hV : ∀ y : K₂, y ∈ O.toSubring.comap (algebraMap K₂ K₃) ∨
      y⁻¹ ∈ O.toSubring.comap (algebraMap K₂ K₃) := fun y => by
    simp only [Subring.mem_comap, map_inv₀]
    exact hO.smooth.1 _
  have hSetEq : {t | ∃ e : L₂, w₂.valuation L₂ e ≤ 1 ∧ t = algebraMap L₂ K₂ e} ∪
      Set.range (fun j : Fin g => linearThetaCombination hM ρ (a j.succ) / linearThetaCombination hM ρ (a 0)) ⊆
        O.toSubring.comap (algebraMap K₂ K₃) := by
    rintro _ (⟨e, he, rfl⟩ | ⟨i, rfl⟩)
    · show algebraMap K₂ K₃ (algebraMap L₂ K₂ e) ∈ O
      rw [← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
      exact (hO.above _).2 ((valuation_algebraMap_le_one_iff hAlgebraic e).2 he)
    · show algebraMap K₂ K₃ (linearThetaCombination hM ρ (a i.succ) / linearThetaCombination hM ρ (a 0)) ∈ O
      have hr' : (r : K₃) ≠ 0 := Nat.cast_ne_zero.2 hr0
      rw [show algebraMap K₂ K₃ (linearThetaCombination hM ρ (a i.succ) / linearThetaCombination hM ρ (a 0)) =
        (r : K₃) * ((algebraMap K₂ K₃ (linearThetaCombination hM ρ (a i.succ) / linearThetaCombination hM ρ (a 0)) -
          algebraMap L₃ K₃ (u₀ i)) / r) + algebraMap L₃ K₃ (u₀ i) by field_simp; ring]
      exact O.add_mem (O.mul_mem (natCast_mem O r) (hO.mem i)) ((hO.above _).2 (huZero i))
  have hMapDiv : ∀ c, algebraMap K₂ K₃ (algebraMap (thetaFunctionField hM ρ) K₂ (thetaRatio2 hM ρ c) /
      linearThetaCombination hM ρ (a 0)) ∈ O := fun c => mem_of_isIntegral_over_adjoin_subset _ hV hSetEq (hint c)
  refine ⟨fun j c => β (algebraMap L₂ L₃ (a j c)), fun i => β (u₀ i), r, O', hr,
    fun j c => (valuation_algebraMap_le_one_iff hBetaSpec _).2 ((valuation_algebraMap_le_one_iff hAlgebraic _).2 (ha j c)), ?_, ?_, ?_⟩
  · rw [hImageEq]
    exact (map_ne_zero κ).2 ((map_ne_zero _).2 hx₀)
  · intro c
    rw [← (RingHom.congr_fun hKappaCast (thetaRatio2 hM ρ c) :), hImageEq]
    show κ _ / κ _ ∈ O'
    rw [← map_div₀]
    refine hOSpec _ ?_
    rw [RingHom.comp_apply, ← map_div₀]
    exact hMapDiv c
  · convert hOAux using 1
    funext i
    have hAlgebraMapBeta : algebraMap L' K' (β (u₀ i)) = κ (algebraMap L₃ K₃ (u₀ i)) :=
      (RingHom.congr_fun hParamBound (u₀ i)).symm
    simp only [Function.comp_apply, hImageEq]
    rw [hAlgebraMapBeta]
    show _ = κ _
    rw [map_div₀ κ, map_sub κ, map_div₀ (algebraMap K₂ K₃), map_div₀ κ, map_natCast]

public theorem scaled_charts_at_each_place_holds : scaledChartsAtEachPlace :=
  scaled_charts_at_each_place_of_ext scaledChartsAtEachPlace.compositum_embedding_extension_holds

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound
