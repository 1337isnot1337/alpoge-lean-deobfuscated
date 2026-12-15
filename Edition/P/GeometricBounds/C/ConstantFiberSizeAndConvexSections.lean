/- Reading edition
Proves constant fiber cardinality over a preconnected base and constructs unique sections
through prescribed points and complete families of sections over convex open sets.
-/

import P.GeometricBounds.F.FiniteCoverLocalSectionsAndContinuity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.ChartLocalizationProof
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

omit [TopologicalSpace X] in
private theorem ncard_eq_natCard_of_bijOn {ι : Type} {τ : ι → X} {F : Set X} (h : BijOn τ univ F) : F.ncard = Nat.card ι := by
  rw [← h.image_eq, h.injOn.ncard_image, ncard_univ]

theorem fiber_ncard_eq_degree (hU : U.IsFiniteCover) (hc : IsPreconnected {ξ : ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0}) {ξ : ComplexVec n}
    (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) : (U.stableLead ξ).ncard = U.indexWeight := by
  have hcont : ContinuousOn (fun ζ => (U.stableLead ζ).ncard) {ζ : ComplexVec n | MvPolynomial.eval ζ U.Δ ≠ 0} := by
    intro ζ hζ
    obtain ⟨r, hr, σ, -, -, hσ⟩ := exists_ball_sections_bijOn_fibers hU hζ
    refine (continuousAt_const.congr (f := fun _ => Nat.card (U.stableLead ζ)) ?_).continuousWithinAt
    filter_upwards [ball_mem_nhds ζ hr] with η hη using (ncard_eq_natCard_of_bijOn (hσ η hη)).symm
  refine le_antisymm (le_ciSup (f := fun ζ => (U.stableLead ζ).ncard) ⟨(U.stableLead ξ).ncard, ?_⟩ ξ) (ciSup_le ?_)
  all_goals
    have key : ∀ ζ, (U.stableLead ζ).ncard ≤ (U.stableLead ξ).ncard := fun ζ => by
      by_cases hζ : MvPolynomial.eval ζ U.Δ = 0
      · have : U.stableLead ζ = ∅ := eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 (by rw [hx.2]; exact hζ)
        simp [this]
      · exact (hc.constant hcont hζ hξ).le
  · rintro _ ⟨ζ, rfl⟩
    exact key ζ
  · exact key

theorem exists_unique_section_on_convex (hU : U.IsFiniteCover) {O : Set (ComplexVec n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.IsLocalSection O σ ∧ σ (U.p x) = x ∧ ∀ σ', U.IsLocalSection O σ' → σ' (U.p x) = x → EqOn σ' σ O := by
  classical
  have := hc.contractibleSpace ⟨_, hp⟩
  have := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, hu⟩ := hU.2.2.1.existsUnique_continuousMap_lifts (A := O)
    ⟨Subtype.val, continuous_subtype_val⟩ (a₀ := ⟨_, hp⟩) (e₀ := ⟨x, hx⟩) rfl fun a => hΔ a a.2
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else x, ⟨hO, ?_, fun ξ hξ => ?_⟩, ?_, fun σ' h' e ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun a => ?_
    simp only [Function.comp_apply, domRestrict_apply, a.2, dite_true]
  · simp only [hξ, dite_true]
    exact ⟨(F _).2, congrFun hF ⟨ξ, hξ⟩⟩
  · simp only [hp, dite_true, hF0]
  · have := hu ⟨fun a => ⟨σ' a, (h'.2.2 a a.2).1⟩, (continuousOn_iff_continuous_domRestrict.1 h'.2.1).subtype_mk _⟩
      ⟨Subtype.ext e, funext fun a => (h'.2.2 a a.2).2⟩
    simp only [hξ, dite_true, ← this]
    rfl

theorem exists_sections_on_convex (hU : U.IsFiniteCover)
    (hd : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.stableLead ξ).ncard = U.indexWeight) {O : Set (ComplexVec n)} (hO : IsOpen O)
    (hc : Convex ℝ O) (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) : ∃ σ : Fin U.indexWeight → ComplexVec n → X,
      (∀ i, U.IsLocalSection O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.stableLead ξ) := by
  obtain ⟨basePoint, hDeltaNe, h₀⟩ : ∃ basePoint, MvPolynomial.eval basePoint U.Δ ≠ 0 ∧ (O.Nonempty → basePoint ∈ O) := by
    rcases O.eq_empty_or_nonempty with rfl | ⟨ξ, hξ⟩
    · obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_of_ne_zero hU.1
      exact ⟨ξ, hξ, fun h => absurd h not_nonempty_empty⟩
    · exact ⟨ξ, hΔ ξ hξ, fun _ => hξ⟩
  have := (hU.2.2.2 basePoint).to_subtype
  let e : Fin U.indexWeight ≃ U.stableLead basePoint := (Finite.equivFinOfCardEq (hd basePoint hDeltaNe)).symm
  rcases O.eq_empty_or_nonempty with rfl | hNonzero
  · exact ⟨fun i _ => e i, fun i => ⟨hO, continuousOn_empty _, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  have hp : ∀ i, U.p (e i) = basePoint := fun i => (e i).2.2
  choose σ hσ hSigma hSigmaBound using fun i => exists_unique_section_on_convex hU hO hc hΔ (e i).2.1 (by rw [hp]; exact h₀ hNonzero)
  simp only [hp] at hSigma hSigmaBound
  refine ⟨σ, hσ, fun ξ hξ => ⟨fun i _ => (hσ i).2.2 ξ hξ, fun i _ j _ hij => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨hx, hq⟩ := (hσ i).2.2 ξ hξ
    obtain ⟨τ, -, -, hτ⟩ := exists_unique_section_on_convex hU hO hc hΔ hx (hq.symm ▸ hξ)
    rw [hq] at hτ
    have h1 := (hτ _ (hσ i) rfl (h₀ hNonzero)).trans (hτ _ (hσ j) hij.symm (h₀ hNonzero)).symm
    rw [hSigma, hSigma] at h1
    exact e.injective (Subtype.ext h1)
  · have hq : U.p x = ξ := hx.2
    obtain ⟨τ, hτ, hTauSpec, -⟩ := exists_unique_section_on_convex hU hO hc hΔ hx.1 (hq.symm ▸ hξ)
    obtain ⟨i, hi⟩ := e.surjective ⟨τ basePoint, hτ.2.2 basePoint (h₀ hNonzero)⟩
    refine ⟨i, mem_univ _, ?_⟩
    rw [hq] at hTauSpec
    exact (hSigmaBound i τ hτ (by rw [hi]) hξ).symm.trans hTauSpec

end ArithmeticCore.MilnorWood2.ChartCover2.ChartLocalizationProof
