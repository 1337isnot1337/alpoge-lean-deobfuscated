/- Reading edition
Combines a chart cover, integrality of valuation rings and regularity data to prove that a
regular top form becomes integral after a suitable compositum base change.
-/

module
public import P.AbelianHeights.T.TopFormIntegralityAfterBaseChange
public import P.AbelianHeights.R.RegularityUnderNumberFieldBaseChange
public import Mathlib.FieldTheory.AlgebraicClosure

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.RegularFormAtPlaces
open NumberField Neron2 Dual RegularBaseChange

public theorem form_integral_after_base_change : FormIntegralAfterBaseChange := by
  intro hF L K F _ _ _ _ _ _ a ψ hPsiAux g m O hcov hCovAux
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, hFAux⟩ := hF.dual_reduction_witness L K F a ψ hPsiAux
  obtain ⟨L₁, hL₁, hcSubset, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : IsFiniteTranscendenceBasis2 L (fun j => (m.coord j : K)) := ((hF.dual_points_input L K g).1 m).1
  have hab : (algebraMap L₁ AlgebraicNumbers3).comp a₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨K', _, _, _, hK'⟩ := (hFAux L₁ a₁ (algebraMap L₁ AlgebraicNumbers3) hab).1
  obtain ⟨ψ', hPsiTower, hPsiInj, hrange⟩ := (hFAux L₁ a₁ (algebraMap L₁ AlgebraicNumbers3) hab).2 K' hK'
  have hcMem : c ∈ L₁ := hcSubset (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have hPsiC : ψ' (algebraMap L₁ K' ⟨c, hcMem⟩) = algebraMap AlgebraicNumbers3 F c := by
    rw [← RingHom.comp_apply, hPsiTower.1]; rfl
  have hPsiAlgebraMap : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, hPsiInj]
  have hFieldRange : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S hSFinite2 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap AlgebraicNumbers3 F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, hSFinite2, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ := (O.toLocalSubring.map ψ).exists_le_valuationSubring
  have hPsiMem : ∀ y ∈ O, ψ y ∈ B := fun y hy => by
    have := hB.1 (show ψ y ∈ (O.toLocalSubring.map ψ).toSubring by
      rw [LocalSubring.map_toSubring]; exact ⟨y, hy, rfl⟩)
    exact this
  have hRatMem : ∀ q : AlgebraicNumbers3, algebraMap AlgebraicNumbers3 F q ∈ B := by
    intro q
    letI := a.toAlgebra
    have hq : IsIntegral L q := ((qbar_isAlgebraic_over a).isAlgebraic q).isIntegral
    let φ : L →+* B := (ψ.comp (algebraMap L K)).codRestrict B fun l => hPsiMem _ (hCovAux l)
    have hφ : (algebraMap B F).comp φ = (algebraMap AlgebraicNumbers3 F).comp (algebraMap L AlgebraicNumbers3) := by
      ext l; exact RingHom.congr_fun hPsiAux.1 l
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq φ (algebraMap AlgebraicNumbers3 F) hφ hq)
    rw [← hy]; exact y.2
  let O' : ValuationSubring K' := B.comap ψ'
  have hComapEq5 : O'.comap (algebraMap K K') = O := by
    ext y
    show ψ' (algebraMap K K' y) ∈ B ↔ y ∈ O
    rw [hPsiAlgebraMap]
    exact ⟨fun h => mem_of_map_mem_dominating ψ O B hB h, hPsiMem y⟩
  have hBaseMem7 : ∀ l : L₁, algebraMap L₁ K' l ∈ O' := fun l => by
    show ψ' (algebraMap L₁ K' l) ∈ B
    rw [← RingHom.comp_apply, hPsiTower.1]; exact hRatMem _
  have halg : Algebra.IsAlgebraic K K' := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L₁ K') ∪ Set.range (algebraMap K K')) :=
      hK'.2.2 ▸ Subfield.mem_top z
    rw [← mem_algebraicClosure_iff]
    refine (Subfield.closure_le (t := (algebraicClosure K K').toSubfield)).2 ?_ hz
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · show algebraMap L₁ K' l ∈ algebraicClosure K K'
      rw [mem_algebraicClosure_iff]
      have hAlgebraic : (letI := a.toAlgebra; IsAlgebraic L (l : AlgebraicNumbers3)) := (qbar_isAlgebraic_over a).isAlgebraic _
      obtain ⟨p, hp0, hp⟩ := hAlgebraic
      have h1 : p.eval₂ a₁ l = 0 := (algebraMap L₁ AlgebraicNumbers3).injective (by
        rw [Polynomial.hom_eval₂, hab, map_zero]; exact hp)
      refine ⟨p.map (algebraMap L K), (Polynomial.map_ne_zero_iff (algebraMap L K).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hK'.1, ← Polynomial.hom_eval₂, h1, map_zero]
    · exact (algebraicClosure K K').algebraMap_mem k
  obtain ⟨S, hSFinite2, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (hFieldRange S hSFinite2 z hz)
    exact ⟨y, hSB _ hz, rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S hSFinite2
  choose A' hA' hUpdateNorm using fun j => hpre _ (hmem j).1
  choose f' hf' hDerivEq2 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨L₁, K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a₁, O', ⟨c, hcMem⟩,
    n, A', f', hK', halg, hComapEq5, hBaseMem7, fun h => hc0 (congrArg Subtype.val h), fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((hF.dual_foundation_step L₁ K' AlgebraicNumbers3 F (algebraMap L₁ AlgebraicNumbers3) ψ' g (n + 1)
    (Fin.cons (algebraMap L₁ K' ⟨c, hcMem⟩ * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') hPsiTower.1).2 (qbar_isAlgebraic_over _)
    ⟨_, generic_coords_baseChange hK' hxb⟩ ?_)
  · rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    simp only [tripleForm, neg_smul, neg_neg] at hsum
    rw [ImportedTopFormModel.formIn2, smul_smul]
    exact hsum
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, hPsiC, hPsiAlgebraMap, hUpdateNorm]
    have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
      funext fun j => hPsiAlgebraMap _
    have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (hDerivEq2 j)
    rw [hx']
    simp only [hf'']
    rw [heq]
    simp only [tripleForm, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]

end ArithmeticCore.AbelianHeights2.Semistable2.RegularFormAtPlaces
