/- Reading edition
Shows exterior products of vectors in a subring span lie in the span of exterior products,
then combines three assumed ingredients to establish regularity of the top differential
form.
-/

module
public import P.AbelianHeights.T.TopFormIntegralityAfterBaseChange
public import P.AbelianHeights.R.RegularityUnderNumberFieldBaseChange
public import P.AbelianHeights.F.FormIntegralityBaseChangeProof
public import P.AbelianHeights.I.IntegralElementsInCompositumClosure
public import P.AbelianHeights.V.ValuationRingsAsIntegralFractions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.RegularFormAtPlaces
open NumberField Neron2 Dual

namespace ForGenericSequence

variable {K' : Type} [Field K'] {M : Type} [AddCommGroup M] [Module K' M]

theorem iotaMulti_mem_span_of_coords_mem_span {g : ℕ} (S : Subring K')
    (hM : ∀ (s : S) (x : M), s • x = (s : K') • x) (hE : ∀ (s : S) (e : ⋀[K']^g M), s • e = (s : K') • e)
    (V : Set M) (v : Fin g → M) (hWitness : ∀ i, v i ∈ Submodule.span S V) :
    exteriorPower.ιMulti K' g v ∈
      Submodule.span S (Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) := by
  classical
  choose n c u hcu using fun i => Submodule.mem_span_set'.mp (hWitness i)
  have hv' : v = fun i => ∑ t, ((c i t : S) : K') • ((u i t : V) : M) := by
    funext i
    rw [← hcu i]
    simp only [hM]
  rw [hv']
  have hsum := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_sum
    (fun i t => ((c i t : S) : K') • ((u i t : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hSmulUniv := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_smul_univ
    (fun i => ((c i (r i) : S) : K')) (fun i => ((u i (r i) : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at hSmulUniv
  rw [hSmulUniv]
  have hmem : (∏ i, ((c i (r i) : S) : K')) ∈ S := prod_mem fun i _ => (c i (r i)).2
  rw [show (∏ i, ((c i (r i) : S) : K')) = ((⟨_, hmem⟩ : S) : K') from rfl, ← hE]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : S) (Submodule.subset_span (Set.mem_range_self
    (f := fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) fun i => u i (r i)))

end ForGenericSequence

open ForGenericSequence in
theorem regular_top_form_of_components (hD : FormIntegralAfterBaseChange) (hI : IntegralInCompositumClosure) (hQ : ValuationRingFractionOfIntegral) :
    RegularOnSmoothSubalgebra := by
  classical
  intro hF L K F _ _ _ _ _ _ a ψ hPsiSpec g m valSub hcov hO hc
  let O : ValuationSubring K := { valSub.toSubring with mem_or_inv_mem' := hO.1 }
  obtain ⟨L', K', _, _, _, _, _, b, O', c, n, A, f, hK, halg, hcomap, hL', hc0, hmem, heq⟩ :=
    hD hF L K F a ψ hPsiSpec g m O hcov hc
  set ι := algebraMap K K'
  have hMemVal (y : K) : ι y ∈ O' ↔ y ∈ valSub := by
    rw [← ValuationSubring.mem_comap, hcomap]
    rfl
  set R := Subring.closure (ι '' O ∪ Set.range (algebraMap L' K')) with hR
  have hSubringLe2 : R ≤ O'.toSubring := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact (hMemVal y).mpr hy
    · rintro _ ⟨l, rfl⟩
      exact hL' l
  set x : Fin g → K := fun j => (m.coord j : K) with hx
  have hxb : IsFiniteTranscendenceBasis2 L x := ((hF.dual_points_input L K g).1 m).1
  have hIndep : IsFiniteTranscendenceBasis2 L' (ι ∘ x) := RegularBaseChange.generic_coords_baseChange hK hxb
  obtain ⟨hrep, -, -⟩ := (hF.dual_foundation L K g x).2.2 hxb
  choose J hIndexJ using fun o : Fin g → K => (hrep (tripleForm L 1 o)).exists
  obtain ⟨hBasis, -, -⟩ := (hF.dual_foundation L' K' g (ι ∘ x)).2.2 hIndep
  set wedgeElt := exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (ι (x j)) with hOmegaAux8
  have hPointNe3 : wedgeElt ≠ 0 := by
    have := ((hF.dual_foundation L' K' g (ι ∘ x)).2.1).mp hIndep.1
    simpa [tripleForm, hOmegaAux8] using this
  have hJ' (o : Fin g → K) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (ι (o i))) = ι (J o) • wedgeElt := by
    have h0 : ∑ j, tripleForm L (![1, -J o] j) (![o, x] j) = 0 := by
      rw [Fin.sum_univ_two]
      show tripleForm L 1 o + tripleForm L (-J o) x = 0
      rw [hIndexJ o]
      simp only [tripleForm, neg_smul, add_neg_cancel]
    have h1 := (hF.dual_foundation_step L K L' K' b ι g 2 ![1, -J o] ![o, x] hK.1).1 h0
    rw [Fin.sum_univ_two] at h1
    change tripleForm L' (ι 1) (ι ∘ o) + tripleForm L' (ι (-J o)) (ι ∘ x) = 0 at h1
    simp only [tripleForm, map_one, one_smul, map_neg, neg_smul, Function.comp_apply, add_neg_eq_zero] at h1
    exact h1
  let S := O'.toSubring
  set V : Set (Ω[K'⁄L']) := (fun y => KaehlerDifferential.D L' K' (ι y)) '' O
  have hDzMem (z : K') (hz : z ∈ R) : KaehlerDifferential.D L' K' z ∈ Submodule.span S V := by
    rw [hR] at hz
    induction hz using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨y, hy, rfl⟩ | ⟨l, rfl⟩
      · exact Submodule.subset_span ⟨y, hy, rfl⟩
      · rw [Derivation.map_algebraMap]
        exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | one => rw [Derivation.map_one_eq_zero]; exact Submodule.zero_mem _
    | add z₁ z₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | neg z _ h => rw [map_neg]; exact Submodule.neg_mem _ h
    | mul z₁ z₂ hz₁ hz₂ h₁ h₂ =>
      rw [Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨z₁, hSubringLe2 (hR ▸ hz₁)⟩ : S) h₂)
        (Submodule.smul_mem _ (⟨z₂, hSubringLe2 (hR ▸ hz₂)⟩ : S) h₁)
  have hDyMem (y : K') (hy : y ∈ O') : KaehlerDifferential.D L' K' y ∈ Submodule.span S V := by
    obtain ⟨r, s, hr, hs, hs0, hsi, hQuot⟩ := hQ K K' O O' halg hcomap y hy
    have hlb := (KaehlerDifferential.D L' K').leibniz y s
    rw [hQuot] at hlb
    have hy' : KaehlerDifferential.D L' K' y =
        s⁻¹ • (KaehlerDifferential.D L' K' r - y • KaehlerDifferential.D L' K' s) := by
      rw [hlb, add_sub_cancel_left, inv_smul_smul₀ hs0]
    rw [hy']
    exact Submodule.smul_mem _ (⟨s⁻¹, hsi⟩ : S) (Submodule.sub_mem _ (hDzMem r (hI L K L' K' b O hK hc r hr))
      (Submodule.smul_mem _ (⟨y, hy⟩ : S) (hDzMem s (hI L K L' K' b O hK hc s hs))))
  set wedgeSet : Set (⋀[K']^g Ω[K'⁄L']) :=
    Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : Ω[K'⁄L'])
  have hWedgeMem (j : Fin n) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) ∈ Submodule.span S wedgeSet :=
    iotaMulti_mem_span_of_coords_mem_span S (fun _ _ => rfl) (fun _ _ => rfl) V _ fun i => hDyMem _ ((hmem j).2 i)
  let goodElt : K' → Prop := fun z => z = 0 ∨ ∃ o : Fin g → K, (∀ i, o i ∈ valSub) ∧ J o ≠ 0 ∧ z * (ι (J o))⁻¹ ∈ O'
  have hSpanForm (e) (he : e ∈ Submodule.span S wedgeSet) : ∃ z, e = z • wedgeElt ∧ goodElt z := by
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨u, rfl⟩ := he
      choose o ho hDiffEq8 using fun i => (u i).2
      have hu : (fun i => ((u i : V) : Ω[K'⁄L'])) = fun i => KaehlerDifferential.D L' K' (ι (o i)) :=
        funext fun i => (hDiffEq8 i).symm
      refine ⟨ι (J o), ?_, ?_⟩
      · show exteriorPower.ιMulti K' g (fun i => ((u i : V) : Ω[K'⁄L'])) = _
        rw [hu, hJ']
      by_cases h0 : J o = 0
      · left
        rw [h0, map_zero]
      · right
        refine ⟨o, ho, h0, ?_⟩
        rw [mul_inv_cancel₀ ((map_ne_zero ι).mpr h0)]
        exact O'.one_mem
    | zero => exact ⟨0, (zero_smul _ _).symm, Or.inl rfl⟩
    | add e₁ e₂ _ _ h₁ h₂ =>
      obtain ⟨z₁, rfl, g₁⟩ := h₁
      obtain ⟨z₂, rfl, g₂⟩ := h₂
      refine ⟨z₁ + z₂, (add_smul _ _ _).symm, ?_⟩
      rcases g₁ with rfl | ⟨o₁, ho₁, hJ₁, hz₁⟩
      · simpa using g₂
      rcases g₂ with rfl | ⟨o₂, ho₂, hJNeZero5, hz₂⟩
      · rw [add_zero]
        exact Or.inr ⟨o₁, ho₁, hJ₁, hz₁⟩
      right
      have hJNe : ι (J o₁) ≠ 0 := (map_ne_zero ι).mpr hJ₁
      have hMapJRightNe : ι (J o₂) ≠ 0 := (map_ne_zero ι).mpr hJNeZero5
      rcases O.mem_or_inv_mem (J o₂ / J o₁) with h | h
      · refine ⟨o₁, ho₁, hJ₁, ?_⟩
        have hq : ι (J o₂ / J o₁) ∈ O' := (hMemVal _).mpr h
        have he : (z₁ + z₂) * (ι (J o₁))⁻¹ = z₁ * (ι (J o₁))⁻¹ + z₂ * (ι (J o₂))⁻¹ * ι (J o₂ / J o₁) := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem hz₁ (mul_mem hz₂ hq)
      · refine ⟨o₂, ho₂, hJNeZero5, ?_⟩
        have hq : ι (J o₁ / J o₂) ∈ O' := (hMemVal _).mpr (by rw [inv_div] at h; exact h)
        have he : (z₁ + z₂) * (ι (J o₂))⁻¹ = z₁ * (ι (J o₁))⁻¹ * ι (J o₁ / J o₂) + z₂ * (ι (J o₂))⁻¹ := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem (mul_mem hz₁ hq) hz₂
    | smul s e _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      refine ⟨(s : K') * z, ?_, ?_⟩
      · show (s : K') • (z • wedgeElt) = _
        rw [smul_smul]
      rcases hz with rfl | ⟨o, ho, hOrderOne, hzEq⟩
      · left
        rw [mul_zero]
      · right
        refine ⟨o, ho, hOrderOne, ?_⟩
        rw [mul_assoc]
        exact mul_mem s.2 hzEq
  have hSumMem : (∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)) ∈
      Submodule.span S wedgeSet :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨A j, (hmem j).1⟩ : S) (hWedgeMem j)
  obtain ⟨z, hz, hzGood⟩ := hSpanForm _ hSumMem
  rw [← heq] at hz
  have hφ : algebraMap L' K' c * ι (m.coeff : K) = z := by
    apply smul_left_injective K' hPointNe3
    simp only
    rw [← hz, ImportedTopFormModel.formIn2, smul_smul]
  have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).mpr hc0
  have hzNe : z ≠ 0 := by
    rw [← hφ]
    exact mul_ne_zero hc' ((map_ne_zero _).mpr (by exact_mod_cast m.coeff_ne_zero))
  obtain ⟨o, ho, hOrderOne, hzEq⟩ := hzGood.resolve_left hzNe
  have hMapJNe : ι (J o) ≠ 0 := (map_ne_zero ι).mpr hOrderOne
  have hq : (m.coeff : K) / J o ∈ valSub := by
    rw [← hMemVal, map_div₀]
    have he : ι (m.coeff : K) / ι (J o) = algebraMap L' K' c⁻¹ * (z * (ι (J o))⁻¹) := by
      rw [← hφ, map_inv₀]
      field_simp
    rw [he]
    exact mul_mem (hL' _) hzEq
  refine ⟨1, fun _ => (m.coeff : K) / J o, fun _ => o, fun _ => ⟨hq, ho⟩, ?_⟩
  have h1 := hIndexJ o
  simp only [tripleForm, one_smul] at h1
  rw [Fin.sum_univ_one, h1, smul_smul, div_mul_cancel₀ _ hOrderOne, ImportedTopFormModel.formIn2]
  simp [hx]

public theorem regular_top_form_holds : RegularOnSmoothSubalgebra :=
  regular_top_form_of_components form_integral_after_base_change integral_mem_compositum_closure valuation_fraction_of_integral

end ArithmeticCore.AbelianHeights2.Semistable2.RegularFormAtPlaces
