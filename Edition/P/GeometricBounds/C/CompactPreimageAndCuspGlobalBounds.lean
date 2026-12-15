/- Reading edition
Proves compactness of cover preimages of compact sets avoiding the branch locus, deduces
uniform bounds for continuous functions over such sets, and upgrades eventual upper bounds
along cusp charts to a global upper bound.
-/

import P.GeometricBounds.C.CuspNeighborhoodTopologyAndCharts

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CurveData3
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X]

theorem is_compact_preimage_avoiding_branch (sh : BranchedDomainBasicProperties) {n : ℕ} {U : BranchedDomain X n} (hU : U.IsFiniteCover) {K : Set (ComplexVec n)}
    (hK : IsCompact K) (hΔ : ∀ ξ ∈ K, MvPolynomial.eval ξ U.Δ ≠ 0) : IsCompact (U.Ω ∩ U.p ⁻¹' K) := by
  have key : ∀ ξ ∈ K, ∃ S ∈ 𝓝 ξ, IsCompact (U.Ω ∩ U.p ⁻¹' (S ∩ K)) := by
    intro ξ hξ
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := exists_ball_sections_bij_on_fibers sh hU (hΔ ξ hξ)
    have hs : closedBall ξ (r / 2) ∩ K ⊆ ball ξ r :=
      inter_subset_left.trans (closedBall_subset_ball (half_lt_self hr))
    refine ⟨closedBall ξ (r / 2), closedBall_mem_nhds ξ (half_pos hr), ?_⟩
    have e : U.Ω ∩ U.p ⁻¹' (closedBall ξ (r / 2) ∩ K) = ⋃ i, σ i '' (closedBall ξ (r / 2) ∩ K) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
      · obtain ⟨i, -, hi⟩ := (hb _ (hs hx.2)).surjOn (show x ∈ U.stableLead (U.p x) from ⟨hx.1, rfl⟩)
        exact mem_iUnion.2 ⟨i, _, hx.2, hi⟩
      · rintro _ ⟨ζ, hζ, rfl⟩
        have h := (hσ i).2.2 ζ (hs hζ)
        exact ⟨h.1, by rwa [mem_preimage, h.2]⟩
    rw [e]
    exact isCompact_iUnion fun i =>
      (hK.inter_left isClosed_closedBall).image_of_continuousOn ((hσ i).2.1.mono hs)
  choose! S hS hc using key
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover S hS
  have e : U.Ω ∩ U.p ⁻¹' K = ⋃ ξ ∈ t, U.Ω ∩ U.p ⁻¹' (S ξ ∩ K) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun ξ _ x hx => ⟨hx.1, hx.2.2⟩)
    obtain ⟨ξ, hξ, h⟩ := mem_iUnion₂.1 (hcov hx.2)
    exact mem_iUnion₂.2 ⟨ξ, hξ, hx.1, h, hx.2⟩
  rw [e]
  exact t.isCompact_biUnion fun ξ hξ => hc ξ (ht ξ hξ)

theorem exists_abs_bound_over_compact (sh : BranchedDomainBasicProperties) {C : BranchedDomain X 1} (hC : C.IsFiniteCover) {K : Set ℂ} (hK : IsCompact K)
    (hΔ : ∀ z ∈ K, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0) {G : X → ℝ} (hG : ContinuousOn G C.Ω) :
    ∃ c, ∀ z ∈ K, ∀ x ∈ C.stableLead (fun _ => z), |G x| ≤ c := by
  have hK' : IsCompact ((fun (z : ℂ) (_ : Fin 1) => z) '' K) := hK.image (continuous_pi fun _ => continuous_id)
  obtain ⟨c, hc⟩ := (is_compact_preimage_avoiding_branch sh hC hK' (forall_mem_image.2 hΔ)).exists_bound_of_continuousOn
    (hG.mono inter_subset_left)
  exact ⟨c, fun z hz x hx => hc x ⟨hx.1, z, hz, hx.2.symm⟩⟩

theorem exists_upper_bound_of_cusp_bounds (sh : BranchedDomainBasicProperties) {C : BranchedDomain X 1} (hC : C.IsFiniteCover) {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} (h : C.HasCuspCharts β e σ r) {G : X → ℝ} (hG : ContinuousOn G C.Ω)
    (hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), G (σ i s) ≤ c) : ∃ c, ∀ x ∈ C.Ω, G x ≤ c := by
  choose c hc using hb
  have hEventually : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∀ i, puncturedRootDisc (e i) ρ ⊆ {s | G (σ i s) ≤ c i}) ∧ ρ ∈ Ioc 0 r :=
    (eventually_all.2 fun i => eventually_punctured_root_disc_subset (h.2.2.1 i).1 (hc i)).and (Ioc_mem_nhdsGT h.1)
  obtain ⟨ρ, hρ, hBallSub, hρr⟩ := hEventually.exists
  obtain ⟨a, ha⟩ := exists_abs_bound_over_compact sh hC (is_compact_compl_cusp_neighborhood C.Δ ρ)
    (fun z hz => eval_ne_zero_outside_cusp_nbhd hBallSub hz) hG
  obtain ⟨b, hb⟩ := Finite.exists_le c
  refine ⟨max a b, fun x hx => ?_⟩
  have hf : x ∈ C.stableLead fun _ => C.p x 0 := ⟨hx, (const_apply_zero_eq _).symm⟩
  by_cases hz : C.p x 0 ∈ boundaryNeighborhood C.Δ ρ
  · obtain ⟨w, hw, rfl⟩ := (bij_on_branch_fiber h hBallSub hρr hz).surjOn hf
    exact le_max_of_le_right ((hρ w.1 hw.1).trans (hb _))
  · exact le_max_of_le_left ((le_abs_self _).trans (ha _ hz x hf))

end ArithmeticCore.MilnorWood2.ChartCover2.CurveData3
