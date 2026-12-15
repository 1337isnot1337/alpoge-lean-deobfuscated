/- Reading edition
Relates bounded nodal models with zero defect to good reduction, shows only finitely many
finite places of a number field have bad reduction, and assembles the reduction index
support statement.
-/

import P.SurfaceInequalities.S.SmoothnessSpreadsOutFromGenericFiber
import P.SurfaceInequalities.S.SchemeLogChartInputs
import P.SurfaceInequalities.L.LocalReductionWeightsAndDegreeBound

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.IsAdmissible8

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurveData

theorem good_reduction_of_weight_zero {F : Type} [Field F] (C : SmoothCurveData F) (O : ValuationSubring F) [IsNoetherianRing O]
    (h : HasBoundedNodalModel C O 0) : C.HasGoodReduction2 O := by
  obtain ⟨𝒳, _, t, i, hp, -, hb, -, hn⟩ := h
  have : LocallyOfFinitePresentation t := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  refine ⟨𝒳, t, i, Scheme.Hom.smoothLocus_eq_top_iff.1 (eq_top_iff.2 fun y _ => by_contra fun c => ?_), hp, hb⟩
  have h0 := hn (𝒳.residueField y) (𝒳.fromSpecResidueField y ≫ t)
  rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem] at h0
  refine h0 (𝒳.fromSpecResidueField y) ⟨rfl, fun d => c ?_⟩
  have e := 𝒳.fromSpecResidueField_apply y (IsLocalRing.closedPoint _)
  exact e ▸ (Scheme.Hom.mem_smoothLocus.2 d)

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F)

theorem valuation_subring_ne_top3 (l : HeightOneSpectrum (𝓞 F)) : (l.valuation F).valuationSubring ≠ ⊤ := fun h => by
  obtain ⟨π, hπ⟩ := l.valuation_exists_uniformizer F
  have : l.valuation F π⁻¹ ≤ 1 := (h ▸ ValuationSubring.mem_top _ : π⁻¹ ∈ (l.valuation F).valuationSubring)
  rw [map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
  omega

theorem finite_bad_reduction_places (b : CurveArithmeticPrerequisites) : {l : HeightOneSpectrum (𝓞 F) |
    ¬C.HasGoodReduction2 (l.valuation F).valuationSubring}.Finite := by
  have hK := (b.words' F C).1
  obtain ⟨φ, hφ, -⟩ := id hK.1
  have hPhiNe : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
  have tr : ∀ ψ ∈ ({φ, φ⁻¹} : Set C.field), Transcendental F ψ := by
    rintro _ (rfl | rfl)
    exacts [hφ, fun h => hφ (IsAlgebraic.inv_iff.1 h)]
  have fin := (b.hExtension12 F C.field hK.1).1
  choose c hc h using fun ψ : ({φ, φ⁻¹} : Set C.field) =>
    have := fin _ (tr ψ ψ.2)
    have := (b.hHeightAux18 F C.field hK.1 _ (b.hGeneratorData2 F C.field hK.1 ψ (tr ψ ψ.2)).1.1).1
    exists_formally_smooth_closure_localizations (𝓞 F) F (tr ψ ψ.2)
  refine (Set.finite_iUnion fun ψ => Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.2 (hc ψ))).subset
    fun l hl => by_contra fun n => hl ?_
  rw [← l.valuationSubringAtPrime_eq_valuationSubring]
  set O := l.valuationSubringAtPrime F
  have : IsScalarTower (𝓞 F) O C.field := .of_algebraMap_eq fun _ => rfl
  have := IsLocalization.isNoetherianRing l.asIdeal.primeCompl O inferInstance
  obtain ⟨G⟩ := b.hGlobalMatrixApproximationBound O C.field φ hPhiNe
  obtain ⟨hp, hs⟩ := b.hGlobalInput4 O C.field φ G hPhiNe
  obtain ⟨G', i', hb⟩ := b.hLocalBound19 F C.field O φ G hPhiNe
  obtain ⟨C', e, he, ⟨f⟩, -⟩ := b.hGroupInput F C.field φ G' hK hφ
  obtain ⟨e', hIso⟩ := (b.hEquivInput F C C').2 ⟨f.symm⟩
  refine ⟨G.X, G.t, e'.hom ≫ e.hom ≫ i', hs fun ψ hψ => ?_, hp fun ψ hψ => ?_, ?_⟩
  · have := fin _ (tr ψ hψ)
    exact ⟨h ⟨ψ, hψ⟩ O l.asIdeal.primeCompl fun m => n (Set.mem_iUnion.2 ⟨⟨ψ, hψ⟩, Ideal.dvd_span_singleton.2 m⟩),
      finite_presentation_closure O F (tr ψ hψ)⟩
  · have := fin _ (tr ψ hψ)
    exact finite_pairs O F (tr ψ hψ)
  · have sq : IsPullback (e'.hom ≫ e.hom) C.hom G'.t (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, hIso]⟩
    simpa using sq.paste_horiz hb

theorem weight_eq_top_or_exists_witness (l : HeightOneSpectrum (𝓞 F)) :
    nodeSupport2 C l = ⊤ ∨ ∃ ν, HasBoundedNodalModel C (l.valuation F).valuationSubring ν ∧ nodeSupport2 C l = ν := by
  classical
  by_cases h : ∃ ν, HasBoundedNodalModel C (l.valuation F).valuationSubring ν
  · exact Or.inr ⟨_, Nat.find_spec h, le_antisymm (iInf₂_le _ (Nat.find_spec h))
      (le_iInf₂ fun ν hν => Nat.cast_le.2 (Nat.find_min' h hν))⟩
  · exact Or.inl (iInf₂_eq_top.2 fun ν hν => absurd ⟨ν, hν⟩ h)

theorem reduction_index_support_vanishing (b : CurveArithmeticPrerequisites) (d : Scheme.NumberFieldValuationRingProperties) (n : Scheme.GoodReductionHasModel) : ReductionIndexSupportAndVanishing := fun F _ _ C => by
  have h : ∀ l, nodeSupport2 C l = 0 ↔ C.HasGoodReduction2 (l.valuation F).valuationSubring := fun l => by
    refine ⟨fun h => ?_, fun h => le_antisymm (iInf₂_le 0 (n F C _ (valuation_subring_ne_top3 l) h)) bot_le⟩
    have := (d F _ (valuation_subring_ne_top3 l)).1
    obtain e | ⟨ν, hν, e⟩ := weight_eq_top_or_exists_witness C l
    · exact absurd (h.symm.trans e) ENat.zero_ne_top
    · obtain rfl : ν = 0 := Nat.cast_eq_zero.1 (e.symm.trans h)
      exact good_reduction_of_weight_zero C _ hν
  exact ⟨(finite_bad_reduction_places C b).subset fun l hl c => hl ((h l).2 c), h⟩

theorem exact (f : ReductionIndexSupportAndVanishing) (h : DegreeDifferenceLocalWeightBound) : IsAdmissibleZeta := fun g d ε hg hε => by
  obtain ⟨A, hA⟩ := h g d 2 ε hg le_rfl hε
  refine ⟨A, fun F _ _ C hd e => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  have c : ∀ l, (nodeSupport2 C l = ⊤ ∧ cappedLocalBound C l = 2 * g - 2) ∨ ∃ ν, HasBoundedNodalModel C (l.valuation F).valuationSubring ν ∧
      nodeSupport2 C l = ν ∧ cappedLocalBound C l = min (2 * g - 2) (3 * ν) := fun l =>
    (weight_eq_top_or_exists_witness C l).imp (fun t => ⟨t, by rw [cappedLocalBound, t, e, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]⟩)
      fun ⟨ν, h1, h2⟩ => ⟨ν, h1, h2, by
        rw [cappedLocalBound, h2, e, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat]⟩
  have h1 := hA F C f1.toFinset (cappedLocalBound C) hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ => by
    obtain ⟨-, t⟩ | ⟨ν, hν, -, t⟩ := c l
    · exact Or.inl t.ge
    · exact (le_total (2 * g - 2) (3 * ν)).imp (fun _ => by omega) fun _ => ⟨ν, hν, by omega⟩
  rw [finsum_eq_sum_of_support_subset (s := f1.toFinset) _ fun l hl => by
    simpa using fun z : nodeSupport2 C l = 0 => left_ne_zero_of_mul hl (by simp [cappedLocalBound, z]), Finset.mul_sum]
  have h2 : ∑ l ∈ f1.toFinset, (cappedLocalBound C l + ε) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (1 + ε) * (cappedLocalBound C l * Real.log (Ideal.absNorm l.asIdeal)) := Finset.sum_le_sum fun l hl => by
    have h3 : (1 : ℝ) ≤ cappedLocalBound C l := by
      obtain ⟨-, t⟩ | ⟨ν, -, s, t⟩ := c l
      · exact Nat.one_le_cast.2 (by omega)
      · have : ν ≠ 0 := fun z => f1.mem_toFinset.1 hl (by rw [s, z, Nat.cast_zero])
        exact Nat.one_le_cast.2 (by omega)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.log_natCast_nonneg _)
  push_cast at h1
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.IsAdmissible8
