/- Reading edition
Shows local weight data force membership of generator entries in scaled spans, and proves
the plain facts statement and the large defect reduction from shared hypotheses.
-/

import P.SurfaceInequalities.G.GapMonotonicityScaling
import P.SurfaceInequalities.V.VanishingWeightsSpanMembership
import P.SurfaceInequalities.L.LargeDefectBoundedness

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem LocalSpanValuationCondition.sub2 {Ω F W : Type} [Field Ω] [Field F] [Algebra Ω F] [AddCommGroup W] [Module F W] {ρ r N : ℕ} {t : Ω}
    {E : Ext Ω F ρ r} {b : Valuation Ω ℝ≥0} {d d' : Finset (GeneratorDatum Ω F ρ)} {V : ValuationSubring F}
    (hF : LocalSpanValuationCondition t E N b d d' V) (T : SubFamily F ρ →ₗ[F] W) {U : Submodule V W}
    (h : ∀ s, V.valuation s ≤ supScalarValuation d V → ∀ e : Fin ρ → Ω, s • T (up F e) ∈ U) {i : GeneratorDatum Ω F ρ} (hi : i ∈ d') :
    T i.g ∈ U := by
  obtain ⟨u, x, z, m, p, l, -, -, hu, -, -, -, hl⟩ := hF
  obtain ⟨y, hy, y', hy', e⟩ := Submodule.mem_sup.1 (hl.sub _ (Finset.mem_image_of_mem GeneratorDatum.g hi))
  rw [← e, map_add]
  refine U.add_mem (map_mem_of_scaled_images T ?_ hy) (map_mem_of_scaled_images T ?_ hy')
  · rintro _ rfl
    exact h u hu.le p
  · rintro _ ⟨e, -, rfl⟩
    rw [mul_comm, mul_smul]
    exact smul_mem_of_mem_integer hl.mem7 (h u hu.le e)

open LocalDropAssembly.Bounded2 in
theorem large_defect_reduction2 : BoundednessReduction := by
  intro o L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ b₁ n N d d' e e' hd he
  have hG := fun i (hi : i ∈ e') => o.projectiveIndex.extendByZero8 Ω F (SubFamily F ρ) (auxiliaryImage d') i.g fun V hV =>
    (he.span5 V fun a _ => hV a).sub2 LinearMap.id (fun s hs => hd.fill.2.le hd.adm hV
      (hs.trans_eq (eq_of_cube_eq V ((he.adm.sec V hV).1.trans (hd.adm.sec V hV).1.symm)))) hi
  choose! A hA using hG
  refine ⟨e'.biUnion A, fun b c c' hc hcMem hA' i hi V hV => ?_⟩
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h := hA i hi V _ (hV (c' / c) (by rwa [map_div₀, div_le_one₀ hbc])) fun a ha => by
    rw [← map_mul]
    refine hV _ ?_
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ hbc]
    exact hA' a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  rw [algebraMap_smul] at h
  have h2 := smul_mem_local_span_image_scale c h
  rwa [smul_smul, mul_div_cancel₀ _ hc] at h2

open LocalDropAssembly.CofiniteExtensionDataOfOnePoint in
theorem plain_facts_proof : CofiniteExtensionDataOfInputs := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n N d d' hN hF
  have hBase : MeanValueAxioms L t := o.k.hMoment3 hB
  have hd : d.Nonempty := hF.adm.base.1.imp fun _ h => h.1
  have span5 := fun V (hV : ∀ a, algebraMap Ω F a ∈ V) => hF.span5 V fun a _ => hV a
  have hA := cofinite_reduction_finset_forall hBase d fun i hi => cofinite_reduction_finset_forall hBase Finset.univ fun j _ =>
    cofinite_of_all_valuationSubrings hBase o.projectiveIndex.extendByZero8 _ _ fun V hV => hF.fill.1 V hV i hi (Pi.single j 1)
  have hM := cofinite_reduction_finset_forall hBase d fun i hi => cofinite_reduction_finset_forall hBase d fun i' hi' => cofinite_reduction_finset_forall hBase Finset.univ fun j _ =>
    cofinite_of_all_valuationSubrings hBase o.projectiveIndex.extendByZero8 (productSet2 d) (i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j) fun V hV => by
      rw [mem_span_iff_val_le_sup, prods_sup_valuation_eq V hd, show i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j =
        i'.g.2 * (i.g.1 j - i.g.2 * E.localCorrection2 V j) - i.g.2 * (i'.g.1 j - i'.g.2 * E.localCorrection2 V j) by ring]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul] <;>
        exact mul_le_mul' (Finset.le_sup (f := fun i : GeneratorDatum Ω F ρ => V.valuation i.g.2) ‹_›)
          ((hF.adm.sec V hV).2.2 _ ‹_› j)
  have hL := cofinite_reduction_finset_forall hBase d fun i hi => cofinite_of_all_valuationSubrings hBase o.projectiveIndex.extendByZero8 (pencilGenerators E d) (contractPair E.κ i.g) fun V hV => by
    obtain ⟨u, x, z, m, p, l, hu0, -, hu, -, -, -, hl⟩ := span5 V hV
    obtain ⟨i₀, hi₀, e⟩ := exists_sup_scalar_valuation_eq hF.adm V
    have h0 : i₀.s ≠ 0 := fun h => hu0 (by simpa [e, h] using hu)
    refine scaled_span_le ?_ (hl.log _ (Finset.mem_image_of_mem GeneratorDatum.g hi))
    rintro _ ⟨i', hi', rfl⟩
    refine smul_mem_of_div_mem h0 ?_ (Submodule.subset_span (by rw [pairImage_coe_eq]; exact ⟨i₀, hi₀, i', hi', rfl⟩))
    rw [mul_div_right_comm]
    exact V.mul_mem _ _ ((valuation_le_iff_div_mem5 V h0).1 (hu.trans e).le) hl.mem7
  have hS := cofinite_reduction_finset_forall hBase d' fun i hi => cofinite_reduction_finset_forall hBase Finset.univ fun j _ =>
    cofinite_of_all_valuationSubrings hBase o.projectiveIndex.extendByZero8 (d.image GeneratorDatum.s) (i.g.1 j) fun V hV =>
      (span5 V hV).sub2 (LinearMap.proj j ∘ₗ LinearMap.fst F _ _) (fun s hs e => by
        rw [smul_eq_mul, mul_comm]
        exact smul_mem_of_mem_integer (hV (e j)) ((mem_span_iff_val_le_sup V _ _).2 (by rwa [Finset.sup_image]))) hi
  have h0 : ∀ i ∈ d', i.g.2 = 0 := fun i hi =>
    (span5 ⊤ fun _ => trivial).sub2 (LinearMap.snd F _ _) (U := ⊥) (fun s _ e => by simp [up]) hi
  refine cofinite_mono (hBase.both _ _ (o.comparison8 L Ω F t hB hg ρ r E η ξ hE n d hF.adm)
    (hBase.both _ _ hA (hBase.both _ _ hM (hBase.both _ _ hL hS)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl, hWitness⟩
  have lE : ∃ c : L, ∀ v ∈ coefficientLattice b.1 d, b.1 (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 :=
    ⟨0, fun v hWitness => by simpa using hκ v hWitness⟩
  refine ⟨⟨hF.adm, hF.fill, fun V hV => ?_, lE⟩, hF.adm, fun V hV => vanishingWeights_of_memberships hV hd hball (hs V hV).1 (hs V hV).2.1
    (hs V hV).2.2 (fun i hi j => ha i hi j (by simp) V hV) fun i hi i' hi' j => hm i hi i' hi' j (by simp) V hV,
    fun V hV i hi => pairImage_coe_eq E d ▸ hl i hi V hV, lE⟩
  obtain ⟨hsVal, hsg, hc⟩ := hs V hV
  obtain ⟨m, hmMem, hvu⟩ := exists_sup_scalar_valuation_eq hF.adm V
  obtain ⟨m', hmd, hSupEq⟩ : ∃ i ∈ d, supSecondValuation d V = V.valuation i.g.2 := Finset.exists_mem_eq_sup d hd _
  have hu : m.s ≠ 0 := fun h => hsVal (by simp [hvu, h])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by simp [hSupEq, h])
  have one : ∀ v : Fin ρ → F, (∀ j, v j / m.s ∈ V) → ((v, 0) : SubFamily F ρ) ∈ scaledSpan V (m.s * 1) (up F '' coefficientLattice b.1 d) :=
    mem_of_smul_basis_mem (Ω := Ω) hu fun j => by
      rw [mul_one, hball]
      exact smul_mem_scaled_span _ (Set.mem_image_of_mem _ fun i => by by_cases h : i = j <;> simp [h])
  refine ⟨m.s, 1, 0, 1, 0, m'.g.2⁻¹ • m'.g, hu, one_ne_zero, hvu.symm, by rw [one_mul, ← hvu, hc], by simp [hball],
    ⟨0, m.e, Finset.mem_image_of_mem _ hmMem, by simp⟩, V.one_mem, by simp [hN.ne'], by simp, by simp [hσ],
    fun g hg => ?_, fun g hg => ?_, by simp [up_zero, ← rhoLinear_apply], fun g hg => ?_, by simp [up_zero]⟩ <;>
    obtain ⟨i, hi, rfl⟩ := GrowthFunctionBoundedEnlargement.exists_of_mem_tensors hg
  · refine scaled_span_mono (Set.subset_insert _ _) ?_
    convert one (fun j => (m'.g.2 * i.g.1 j - i.g.2 * m'.g.1 j) / m'.g.2) fun j => ?_ using 1
    · ext <;> simp [hσ]
      field_simp
    · have := (mem_span_iff_val_le_sup V _ _).1 (hm i hi m' hmd j (by simp) V hV)
      rw [prods_sup_valuation_eq V hd, hvu, hSupEq, ← map_mul] at this
      rw [div_div]
      exact (valuation_le_iff_div_mem5 V (mul_ne_zero hσ hu)).1 this
  · refine Submodule.span_le.2 ?_ (hl i hi V hV)
    rw [pairImage_coe_eq, mul_one]
    rintro _ ⟨i', hi', i'', hi'', rfl⟩
    exact smul_mem_toFamily_of_div hu ((valuation_le_iff_div_mem5 V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi')) ⟨i'', hi'', rfl⟩
  · refine Submodule.mem_sup_right ?_
    convert one i.g.1 fun j => (valuation_le_iff_div_mem5 V hu).1 ?_ using 1
    · exact Prod.ext rfl (h0 i hi)
    · have := (mem_span_iff_val_le_sup V _ _).1 (hWitness i hi j (by simp) V hV)
      rwa [Finset.sup_image, show d.sup (V.valuation ∘ GeneratorDatum.s) = _ from hvu] at this

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
