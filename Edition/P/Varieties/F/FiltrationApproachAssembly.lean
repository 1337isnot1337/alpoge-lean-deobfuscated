/- Reading edition
Combines valuative expansions, general type results, primality criteria, eventual
approaches, base change and integral witnesses to prove that filtration data yields
bounded approaches.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Hypersurfaces.E.EventualBoundedFormRepresentations
import P.Varieties.B.BaseFieldDescent

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B
open Filter hiding map

namespace ProjectiveVarieties2.C

theorem filtration_yields_approach : CoreFoundations → IntegralLogTensorExpansion → SectionsImplyGeneralType → PrimeIffPrimeToDegree → EventuallyBoundedApproach → ApproachBaseChangeIff → EventuallyBoundedProjection → IntegralModelWitnesses →
    E.HasEventualBound FiltrationYieldsApproach := by
  rintro o fb hTransfer ii cc hHeightBound bi hBound ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, JacobianMinorLocalGeneration (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, IsPrimeToDegree k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ HasSeparatingSections n d a e G ∧ SupportedWithPowers (rangeWithZero y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have hStep := (o.isSmooth_iff_imported N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ hStep).2 h2
  have fa : IsSmoothCanonical n d 0 0 G := ⟨hG, hStep, 0, (o.recursionAux N d ℂ _ G hG n 0 0 0 hN hStep).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := SmoothHypersurfaces2.Vojta.EventualFormRepresentation.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → rangeWithZero (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O hZeroMem l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, hZeroMem, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := BaseFieldDescent.dropUnit (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := BaseFieldDescent.lift (K := K)
  have f₀ := BaseFieldDescent.weightedColumnBlocks o.hGluingAux _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.periodExport N n d K _ G₀ f₀ (BaseFieldDescent.prob o.field o.gen φ _ (by rwa [BaseFieldDescent.coeffMap_comp, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.areaExport N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := BaseFieldDescent.exists_fin_transcendenceBasis (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.left_supplement_of_base ℂ R₂ (o.areaExport N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, hOneLeIOne, hAlphaLe, hOneLeSecond, hScaledLe⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (hTransfer N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  have c1 := cc _ K p m z τ π top hOneLeIOne hAlphaLe fun O hO => by
    have h := hScaledLe O hO
    rwa [show {u | (∀ i, z i ∈ O) ∧ hasIntegralModel (N - (n + 1)) O G₀ → O.valuation u = 1} =
      {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
        (hBound.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
  have c2 := bi N n d p _ K R₁ _ φ z τ (quarterMin _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) hOneLeSecond
  rw [BaseFieldDescent.coeffMap_comp, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨hFirstK, hSecondK⟩, hPLeK⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, hPLeK, _, (hHeightBound _ K ℂ _ E k p z _).2 ⟨τ, rfl, hFirstK E⟩, hSecondK⟩⟩

end ProjectiveVarieties2.C
