/- Reading edition
Unfolds sums of integrals over a fundamental domain of the unit lattice in logarithmic
space into integrals over the whole space indexed by cone elements, for nonnegative, real,
and complex unit-invariant integrands.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions
import P.Analytic.F.FundamentalConeUnitDecomposition
import P.Analytic.U.UnitLatticeFundamentalDomainUnfolding

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

private lemma countable_numberField : Countable K :=
  (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable

private lemma measurePreserving_logSpace_translate {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (v : logSpace K) :
    MeasurePreserving (fun p : X × logSpace K => (p.1, p.2 + v)) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right volume v)

private lemma tsum_unit_translates_lintegral_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X × logSpace K → ENNReal) (hG : AEMeasurable G (μ.prod volume)) :
    ∑' ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ unitLatticeFundamentalDomain K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) =
      ((torsionOrder K : ℕ) : ENNReal) * ∫⁻ p, G p ∂(μ.prod volume) := by
  have hAeEq : G =ᵐ[μ.prod volume] hG.mk G := hG.ae_eq_mk
  have h1 : ∀ ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ unitLatticeFundamentalDomain K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) =
      ∫⁻ p in Set.univ ×ˢ unitLatticeFundamentalDomain K,
        hG.mk G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) := by
    intro ε
    apply lintegral_congr_ae
    exact ae_restrict_of_ae
      ((measurePreserving_logSpace_translate μ (logEmbedding K (Additive.ofMul ε))).quasiMeasurePreserving.ae_eq_comp hAeEq)
  rw [tsum_congr h1, lintegral_congr_ae hAeEq]
  exact tsum_lintegral_fundamentalDomain_translate μ (hG.mk G) hG.measurable_mk

private lemma tsum_lintegral_unfold_aemeasurable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal)
    (hG : ∀ a, AEMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ unitLatticeFundamentalDomain K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫⁻ p, G a p ∂(μ.prod volume) := by
  have hw0 : ((torsionOrder K : ℕ) : ENNReal) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  apply (ENNReal.mul_right_inj hw0 (ENNReal.natCast_ne_top _)).mp
  rw [torsion_mul_tsum_eq_cone_tsum S
    (fun b => ∫⁻ p in Set.univ ×ˢ unitLatticeFundamentalDomain K, G b p ∂(μ.prod volume)), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  have ha : (a : K) ∈ S := a.2.1
  simp only [hinv _ _ ha]
  exact tsum_unit_translates_lintegral_eq μ (G a) (hG a)

theorem tsum_lintegral_fundamentalDomain_eq_cone {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal) (hG : ∀ a, Measurable (G a))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ unitLatticeFundamentalDomain K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, G a p ∂(μ.prod volume) := by
  exact tsum_lintegral_unfold_aemeasurable μ S G (fun a => (hG a).aemeasurable) hinv

private lemma tsum_integral_eq_posPart_sub_negPart {ι Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (H : ι → Y → ℝ) (hH : ∀ i, Integrable (H i) ν)
    (hp : ∑' i, ∫⁻ y, ENNReal.ofReal (H i y) ∂ν ≠ ⊤)
    (hn : ∑' i, ∫⁻ y, ENNReal.ofReal (-H i y) ∂ν ≠ ⊤) :
    ∑' i, ∫ y, H i y ∂ν =
      (∑' i, ∫⁻ y, ENNReal.ofReal (H i y) ∂ν).toReal -
        (∑' i, ∫⁻ y, ENNReal.ofReal (-H i y) ∂ν).toReal := by
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hH _)]
  rw [Summable.tsum_sub (ENNReal.summable_toReal hp) (ENNReal.summable_toReal hn),
    ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top hp (ENNReal.le_tsum i)),
    ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top hn (ENNReal.le_tsum i))]

private lemma ofReal_le_enorm2 (x : ℝ) : ENNReal.ofReal x ≤ ‖x‖ₑ := by
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self x)

private lemma tsum_integral_fundamentalDomain_eq_cone_real {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (H : K → X × logSpace K → ℝ)
    (hH : ∀ a, AEStronglyMeasurable (H a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      H ((ε : K) * a) p = H a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)))
    (hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖H a p‖ₑ ∂(μ.prod volume) ≠ ⊤) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ p in Set.univ ×ˢ unitLatticeFundamentalDomain K, H b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, H a p ∂(μ.prod volume) := by
  have hnorm := tsum_lintegral_unfold_aemeasurable μ S (fun a p => ‖H a p‖ₑ) (fun a => (hH a).enorm)
    (by intro ε a ha p; simp only [hinv ε a ha p])
  have hpos := tsum_lintegral_unfold_aemeasurable μ S (fun a p => ENNReal.ofReal (H a p))
    (fun a => (hH a).aemeasurable.ennreal_ofReal) (by intro ε a ha p; simp only [hinv ε a ha p])
  have hneg := tsum_lintegral_unfold_aemeasurable μ S (fun a p => ENNReal.ofReal (-H a p))
    (fun a => (hH a).aemeasurable.neg.ennreal_ofReal) (by intro ε a ha p; simp only [hinv ε a ha p])
  beta_reduce at hnorm hpos hneg
  have hFinite := ne_top_of_le_ne_top hfin
    (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p => ofReal_le_enorm2 (H a p))
  have hFiniteAux := ne_top_of_le_ne_top hfin
    (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p =>
      (ofReal_le_enorm2 (-H a p)).trans_eq (enorm_neg _))
  have hFin2 := hfin
  rw [← hnorm] at hFin2
  have hPosAux := hFinite
  rw [← hpos] at hPosAux
  have hnB := hFiniteAux
  rw [← hneg] at hnB
  rw [tsum_integral_eq_posPart_sub_negPart ((μ.prod volume).restrict (Set.univ ×ˢ unitLatticeFundamentalDomain K))
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} => H b) (fun b => ⟨(hH b).restrict,
      lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hFin2 (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} =>
        ∫⁻ p in Set.univ ×ˢ unitLatticeFundamentalDomain K, ‖H b p‖ₑ ∂(μ.prod volume)) b))⟩) hPosAux hnB,
    tsum_integral_eq_posPart_sub_negPart (μ.prod volume) (fun a : {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} => H a) (fun a => ⟨hH a,
      lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hfin (ENNReal.le_tsum (f := fun a : {x : K //
        x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} =>
        ∫⁻ p, ‖H a p‖ₑ ∂(μ.prod volume)) a))⟩) hFinite hFiniteAux,
    hpos, hneg]

theorem integral_tsum_fundamentalDomain_eq_cone {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ℂ)
    (hG : ∀ a, AEStronglyMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)))
    (hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, ‖G a p‖ₑ ∂(μ.prod volume) ≠ ⊤) :
    Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ ∫ p, G a p ∂(μ.prod volume)) ∧
    ∫ p in Set.univ ×ˢ unitLatticeFundamentalDomain K, (∑' b : {b : K // b ∈ S ∧ b ≠ 0}, G b p) ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫ p, G a p ∂(μ.prod volume) := by
  have : Countable K := countable_numberField
  have hnorm := tsum_lintegral_unfold_aemeasurable μ S (fun a p => ‖G a p‖ₑ) (fun a => (hG a).enorm)
    (by intro ε a ha p; simp only [hinv ε a ha p])
  beta_reduce at hnorm
  have hB := hfin
  rw [← hnorm] at hB
  have hIntegrableG : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      Integrable (G b) ((μ.prod volume).restrict (Set.univ ×ˢ unitLatticeFundamentalDomain K)) := fun b =>
    ⟨(hG b).restrict, lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hB (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} =>
      ∫⁻ p in Set.univ ×ˢ unitLatticeFundamentalDomain K, ‖G b p‖ₑ ∂(μ.prod volume)) b))⟩
  have hConePointSpec : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      Integrable (G a) (μ.prod volume) := fun a =>
    ⟨hG a, lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hfin (ENNReal.le_tsum (f := fun a : {x : K //
      x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} =>
      ∫⁻ p, ‖G a p‖ₑ ∂(μ.prod volume)) a))⟩
  have hSummable5 : Summable (fun a : {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ ∫ p, G a p ∂(μ.prod volume)) :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun a => by
      simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (G a)
  have hSummable : Summable (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦
      ∫ p in Set.univ ×ˢ unitLatticeFundamentalDomain K, G b p ∂(μ.prod volume)) :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hB) fun b => by
      simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (G b)
  refine ⟨hSummable5, ?_⟩
  rw [integral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) p => G b p) (fun b => (hG b).restrict) hB]
  have hIntegralLemma2 : ∀ {Y : Type _} [MeasurableSpace Y] (ν : Measure Y) (f : Y → ℂ), Integrable f ν →
      (∫ y, f y ∂ν).re = ∫ y, (f y).re ∂ν := fun ν f hf => (integral_re hf).symm
  have hIntegralLemma : ∀ {Y : Type _} [MeasurableSpace Y] (ν : Measure Y) (f : Y → ℂ), Integrable f ν →
      (∫ y, f y ∂ν).im = ∫ y, (f y).im ∂ν := fun ν f hf => (integral_im hf).symm
  apply Complex.ext
  · rw [Complex.re_tsum hSummable, Complex.re_tsum hSummable5, tsum_congr fun b => hIntegralLemma2 _ _ (hIntegrableG b),
      tsum_congr fun a => hIntegralLemma2 _ _ (hConePointSpec a)]
    exact tsum_integral_fundamentalDomain_eq_cone_real μ S (fun a p => (G a p).re)
      (fun a => Complex.continuous_re.comp_aestronglyMeasurable (hG a))
      (by intro ε a ha p; simp only [hinv ε a ha p])
      (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p =>
        enorm_le_iff_norm_le.2 (Complex.abs_re_le_norm _)))
  · rw [Complex.im_tsum hSummable, Complex.im_tsum hSummable5, tsum_congr fun b => hIntegralLemma _ _ (hIntegrableG b),
      tsum_congr fun a => hIntegralLemma _ _ (hConePointSpec a)]
    exact tsum_integral_fundamentalDomain_eq_cone_real μ S (fun a p => (G a p).im)
      (fun a => Complex.continuous_im.comp_aestronglyMeasurable (hG a))
      (by intro ε a ha p; simp only [hinv ε a ha p])
      (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p =>
        enorm_le_iff_norm_le.2 (Complex.abs_im_le_norm _)))

end HeckeAnalysis

end Deduction2
