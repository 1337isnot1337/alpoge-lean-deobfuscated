/- Reading edition
Proves that valuation-adapted transcendence bases yield either integrality of the
algebraic closure or a controlled polynomial presentation whose coefficients stay integral
under adapted derivations.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.V.ValuationTranscendenceReduction

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties2.B
theorem local_transcendence_reduction_of_imports : ImportedFoundations → LocalTranscendenceReduction := by
  intro o K Ω _ _ _ _ _ _ p τ E fg hτ hE σ _ _ O u i hu
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  rcases OrbitClosedness.split o.splitInput2 fg hτ hu with h | ⟨q, u₀, w, i₀, a, b⟩
  · exact Or.inl fun z hz => h z ((hE z).1 hz)
  have hEBound := fun z => (hE z).trans (b z)
  obtain ⟨hw, G, al⟩ := OrbitClosedness.residue_transcendence_data E hEBound o.dvr_of_transcendence_center fg a
  obtain ⟨L, _, _, _, _, _, ρ, e, f2, e0, hρ, un, coordWeight, hWeightAux⟩ := OrbitClosedness.exists_unramified_extension o.dvr_of_transcendence_center o.eta fg a
  have : IsGalois K Ω := { }
  have : IsGalois L Ω := IsGalois.tower_top_of_isGalois K L Ω
  have hScalarTower : ∀ s, algebraMap L Ω (algebraMap K L s) = algebraMap K Ω s := fun s => (IsScalarTower.algebraMap_apply K L Ω s).symm
  have hAlgebraic : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀))) (algebraMap K Ω (u₀ j)) := fun j =>
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀)))
  have hL : ∀ z, z ∈ E ↔ IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap L Ω ∘ algebraMap K L ∘ u₀))) z := by
    rw [show algebraMap L Ω ∘ algebraMap K L ∘ u₀ = algebraMap K Ω ∘ u₀ from funext fun j => hScalarTower _]
    exact hEBound
  obtain ⟨V, hV⟩ : ∃ V : Subring E, ∀ a, a ∈ V ↔ algebraMap E Ω a ∈ O ∧ algebraMap E Ω a ∈ (algebraMap L Ω).fieldRange :=
    ⟨(O.toSubring ⊓ (algebraMap L Ω).fieldRange.toSubring).comap (algebraMap E Ω), fun _ => Iff.rfl⟩
  have he : ∀ P, MvPolynomial.eval₂Hom ((E.val : E →+* Ω).comp V.subtype) (algebraMap K Ω ∘ w) P = MvPolynomial.aeval (algebraMap K Ω ∘ w) (MvPolynomial.map V.subtype P) := fun P =>
    (MvPolynomial.eval₂_map V.subtype (algebraMap K Ω ∘ w) (algebraMap E Ω) P).symm
  obtain ⟨θ, χ, c1, c2, hThetaSpec, hChiSpec, hBoundSpec⟩ := OrbitClosedness.exists_unramified_minimal_poly E hL o.galoisInput2 f2 coordWeight (by rwa [Function.update_self]) (fun j => (hEBound _).2 (by
    by_cases z : j = i₀
    · rw [z, Function.update_self]
      refine IsAlgebraic.of_pow e0 ?_
      rw [hρ]
      exact hAlgebraic i₀
    · rw [Function.update_of_ne fun y => z (Sum.inl_injective y), Function.comp_apply, hScalarTower]
      exact hAlgebraic j)) (fun j => by
    rw [Function.update_of_ne Sum.inr_ne_inl, Function.comp_apply, hScalarTower]
    rfl) hw G V hV _ he
  refine Or.inr ⟨q, algebraMap K Ω ∘ w, θ, V, χ, _, rfl, (OrbitClosedness.algebraicIndependent3 hw G).isTranscendenceBasis_iff_isAlgebraic.2 al, fun a => ((hV _).1 a.2).1,
    fun P => ⟨fun l α => ?_, OrbitClosedness.valuation_eval_lt_one2 ((E.val : E →+* Ω).comp V.subtype) hw P⟩, hw, c1, c2, hThetaSpec, hChiSpec, fun s m => ?_, fun D h a => hWeightAux (D.restrictScalars ℤ) h _ ((hV _).1 a.2).2 ((hV _).1 a.2).1⟩
  · have := G (MvPolynomial.map V.subtype P) (fun β => by rw [MvPolynomial.coeff_map]; exact ((hV _).1 (P.coeff β).2).1) ((congrArg O.valuation (he P)).symm.trans_lt l) α
    rw [MvPolynomial.coeff_map] at this
    exact this
  · have := hBoundSpec (algebraMap K L s) (by rwa [hScalarTower])
    rw [hScalarTower] at this
    exact this
end ProjectiveVarieties2.B
