/- Reading edition
Bounds a weighted sum of logarithmic place norms by m·h + [F:ℚ]·log c, using local norm
estimates at infinite and finite places. Then assembles the resulting marked height
inequality.
-/

import P.Curves.B.BoundedDegreeParameterFramework
import P.Curves.C.CanonicalHeightFromPairHeight
import P.Curves.P.ProductFormulaPluriforms

noncomputable section
namespace ArithmeticCore.SmoothCurveData.ShiftChainCondition
open MilnorWood2 Module NumberField StepBounds.LocalGermData SmoothCurveData.MainAssembly height_identity_proof
open LaurentSeries (derivative)
open scoped LaurentSeries

private theorem sum_log_place_norms_le {F : Type} [Field F] [NumberField F] {g n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h c : ℝ} (hh : MarkedHeightLe2 g χ h) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hinf : ∀ (E : Type) [Field E] [Algebra F E] (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E),
      IsPointedSmoothFormDisk g χ (InfinitePlace.mk σ).1 ι μ →
        ‖σ (μ ^ m * algebraMap F E (a (InfinitePlace.mk (σ.comp (algebraMap F E)))))‖ ≤ c)
    (hfin : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : FinitePlace F) (w : FinitePlace E)
      (ι : A →ₐ[F] E⸨X⸩) (μ : E), (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsPointedSmoothFormDisk g χ w.1 ι μ →
        w (μ ^ m * algebraMap F E (a' v)) ≤ 1)
    (hFiniteSupport5 : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤
      m * h + finrank ℚ F * Real.log c := by
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hMuNu, hsum⟩ := hh
  obtain ⟨hSumFormula, r, hr, hProdFormula⟩ := Approximation3.place_comap_properties F E
  have hI : ∀ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤ w.mult * (Real.log c - m * Real.log (w (μ w))) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨ι, hι⟩ := hμ w
    have hσ : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) = w.comap (algebraMap F E) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    have hdisc : IsPointedSmoothFormDisk g χ (InfinitePlace.mk w.embedding).1 ι (μ w) := by rwa [InfinitePlace.mk_embedding]
    have hb := hinf E w.embedding ι (μ w) hdisc
    rw [hσ, map_mul, map_pow, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at hb
    have h1 : 0 < w (μ w) := InfinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a (w.comap (algebraMap F E)))) :=
      InfinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha _))
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow] at hl
    rw [InfinitePlace.comap_apply]
    linarith
  have hF : ∀ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤ -(m * Real.log (w (ν w))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb := hfin E (r w) w ι (ν w) (fun x => hr w x) hι
    have h1 : 0 < w (ν w) := FinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a' (r w))) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha' _))
    have hb' : w (ν w) ^ m * w (algebraMap F E (a' (r w))) ≤ 1 := by
      simpa only [show ∀ x : E, w x = w.1 x from fun _ => rfl, map_mul, map_pow] using hb
    have hl := Real.log_le_log (by positivity) hb'
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_one] at hl
    linarith
  obtain ⟨hfinite, hfeq⟩ := hProdFormula a' hFiniteSupport5
  have hsupp : ∀ {ι : Type} (f : ι → ℝ) (s : Set ι), s.Finite → (∀ i ∉ s, f i = 0) →
      Function.HasFiniteSupport f := fun f s hs hf =>
    hs.subset (Function.support_subset_iff'.2 hf)
  have hFinLe : ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤
      -(m * ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) := by
    rw [mul_finsum, ← finsum_neg_distrib]
    refine finsum_le_finsum (hsupp _ _ hfinite fun w hw => ?_) (hsupp _ _ hMuNu fun w hw => ?_) hF
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
  have hInfEq : ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤
      Real.log c * finrank ℚ E - m * ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) := by
    refine (Finset.sum_le_sum fun w _ => hI w).trans_eq ?_
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hLogSum := hSumFormula fun v => Real.log (v (a v))
  have hFinrankMul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
  have hMBound : (m : ℝ) * -(∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ m * (finrank F E * h) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
  rw [hFinrankMul] at hInfEq
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

theorem marked_height_inequality : CopyFamilyHypotheses → LaurentExpansionBaseChange → IntegralFormIffLogarithmic → PolarFormIffRegularAway → TwistedFormCoefficientBound → PositiveGenusSectionBound := by
  intro hK hE hKAux hEAux hTowerAux g n hg m M N hm
  have hG := hK.toBaseIngredients
  obtain ⟨c, -, hc⟩ := hTowerAux g m M N hg
  refine ⟨Real.log c, fun F₀ F _ _ _ _ _ P σ h hgen hh => ?_⟩
  obtain ⟨j₀, hj⟩ := (hG.hSectionAux3 F₀ P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.divisor_ideal_exists F₀ P j₀ hj
  have := StepBounds.Divisor2.finite_quotient_from_cells hG.cells F₀ _ _ I hA h0
  obtain ⟨i, j, L, χ, -, hχ, hk⟩ := exists_lift_with_split_evaluations hG hE σ hj hI
  have hGenProp : Approximation3.IsGenusGapAlgebra g (regularOff2 j) := by
    rw [L.ring, ← hgen]
    exact (pointed_differential_steps.cellBound hG.cells Approximation3.place_comap_properties F₀ F _ 0 _ Fin.elim0 hA.2).1
  have taggedTensor := marked_height_le_of_divisor_height_le Approximation3.place_comap_properties L.ring hA.2.1 hk (hh.2 j₀ I (hgen ▸ hg) hj hI)
  rw [hgen] at taggedTensor
  have pred_forall_finite : FinitePlacePolarCoeffBound := pointed_differential_steps.pullEstimate (Approximation3.plane_model_from_cells Genus2.LaurentFiltrations.gradedFamily) Approximation3.nonarch_bounded_series_ring
    pointed_differential_steps.denominator2 pointed_differential_steps.clear
  rw [σ.divisor]
  have hWordsF : IsFunctionField2 F σ.C.field := (hG.words' F σ.C).1
  obtain ⟨-, e, hEquivSpec⟩ := hG.hKernelInput F σ.C
  have he : ∀ x, (e x).1.toSubring = localRing2 x := fun x => (hEquivSpec x).1
  have hPx := hG.pointAbove F σ.C σ.x j L.above
  let Q : Fin n → ValuationSubring σ.C.field := fun i => (e (σ.y i).centre2).1
  have hPc : ∀ i, Over F (Q i) ∧ ∀ f (c : regularOff2 j), j f = c.1 →
      (Q i).valuation (f - algebraMap F σ.C.field (χ i c)) < 1 := fun i =>
    ⟨(e (σ.y i).centre2).2, fun f c hf => valuation_lt_one_of_vanishesAt e he _ (hχ i f c hf)⟩
  have hCentre := mem_pluriforms_iff e he (fun i => (σ.y i).centre2) m
  intro t s a s' a' ht hs hs' hfin
  have hPxT := (hPx.1 t).1 ht
  obtain ⟨hw0, hw, hwc, hc0⟩ := derivative_pow_order_one (F := F) hPxT m
  have hTranscT : Transcendental F t := by
    intro halg
    obtain ⟨b, rfl⟩ := hWordsF.2 t halg
    have := hGenProp.1 _ ((regularOff2 j).algebraMap_mem b)
    rw [AlgHom.commutes] at hPxT
    omega
  have hPolyMem2 := hEAux F σ.C.field hWordsF j t m ⟨t, hPxT⟩ hTranscT hm n χ Q hPc
  have hLogBound35 := hKAux F σ.C.field hWordsF j t m ⟨t, hPxT⟩ hTranscT hm
  have key : ∀ (g : σ.C.field) (b : F), VanishesAt2 σ.x.centre2 (g - algebraMap F _ b) →
      (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
    intro g b hg2
    obtain ⟨h1, h2⟩ := (hPx.2 g b).1 hg2
    rw [(coeff_mul_of_order_nonneg_of_order_zero hw0 hw h1).2, hwc, h2]
  have hle := sum_log_place_norms_le (m := m) (c := c) taggedTensor (fun v => a v * (j t).coeff 1 ^ m) (fun v => a' v * (j t).coeff 1 ^ m)
    (fun v => mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc0)) (fun v => mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc0))
    (fun E _ _ ρ ι μ hd => by
      rw [← key _ _ (hs _).1.2.1]
      exact hc F _ hWordsF E j n χ ρ ι μ _ t hPxT hGenProp hd ((hPolyMem2 _).2 ⟨_, rfl, (hCentre _).1 (hs _).1.1⟩) ((hs _).2 _ rfl))
    (fun E _ _ _ v w ι μ hvw hd => by
      rw [← key _ _ (hs' v).1.2.1]
      exact pred_forall_finite F E g n m _ χ v.1 w ι μ _ hg hm hGenProp hvw hd ((hPolyMem2 _).2 ⟨_, rfl, (hCentre _).1 (hs' v).1.1⟩)
        ((hLogBound35 v.1 (s' v)).2 (hs' v).2))
    ((finite_support_mul_pow_iff hc0 m a').2 hfin)
  rw [sum_log_places_mul_pow_eq hc0 m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle
  refine hle.trans_eq ?_
  rw [← Module.finrank_mul_finrank ℚ F₀ F, Nat.cast_mul]
  ring

end ArithmeticCore.SmoothCurveData.ShiftChainCondition
