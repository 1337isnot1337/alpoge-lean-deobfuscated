/- Reading edition
Shows matched points stay matched under the group action and builds analytic sections
through closed subsets of matched loci from finitely many local branches.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework
set_option autoImplicit false

namespace PureShimura2.FunctionalTranscendence
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization
open Filter Topology Metric

private lemma matched_invariant_under_group {g : ActionDatum} {m d e : Type} [Fintype m] [Fintype d] [Fintype e] {U : Uniform2 g m}
    {Q : DefiningMatrices d (m ⊕ e)} {w : d → ℂ} {q : StepFiber g e} {γ : SubFamily g} (hγ : γ ∈ U.Γ)
    (hq : MatchedBasic U Q w q) : MatchedBasic U Q w (actFiber γ q) := by
  obtain ⟨hh, hQMem, heq⟩ := hq
  refine ⟨hh, (U.exists_stabilize_of_monotone γ hγ q.1 hQMem).1, ?_⟩
  simpa only [actFiber, (U.exists_stabilize_of_monotone γ hγ q.1 hQMem).2] using heq

theorem analytic_section_through_closed_set : LocalSectionFromInputs := by
  intro hUniformization hBallCover g m d _ _ U Q Z i hISpec hExistsLift hZEq hsurj
  obtain ⟨basePoint, hw0⟩ := (hUniformization d Q.h Q.ne).nonempty
  obtain ⟨r, hr, 𝓑, hFamilySpec, hball, hCoverAux, hcov⟩ := hBallCover g m d Empty U Q basePoint hw0
  have hHalfBallSubset : ball basePoint (r / 2) ⊆ ball basePoint r := ball_subset_ball (half_le_self hr.le)
  have hcb : closedBall basePoint (r / 2) ⊆ ball basePoint r := closedBall_subset_ball (half_lt_self hr)
  set T : Set ((d → ℂ) × (m → ℂ)) := {p | p.2 ∈ Z ∧ p.2 ∘ i = p.1}
  have hT : IsClosed T := by
    refine (hISpec.preimage continuous_snd).inter (isClosed_eq ?_ continuous_fst)
    exact continuous_pi fun k => (continuous_apply (i k)).comp continuous_snd
  have hcont : ∀ b : 𝓑, ContinuousOn (fun w => (w, U.x (b.1.1 w).1)) (closedBall basePoint (r / 2)) := by
    intro b
    have hb := hCoverAux b.1 b.2
    have h1 : ContinuousOn (fun w => U.x (b.1.1 w).1) (ball basePoint r) :=
      U.hAnalytic2.continuousOn.comp hb.1.continuousOn.fst fun w hw => (hb.2.2 w hw).1
    exact continuousOn_id.prodMk (h1.mono hcb)
  set A : 𝓑 → Set (d → ℂ) := fun b =>
    closedBall basePoint (r / 2) ∩ (fun w => (w, U.x (b.1.1 w).1)) ⁻¹' T
  have hA : ∀ b, IsClosed (A b) := fun b =>
    (hcont b).preimage_isClosed_of_isClosed isClosed_closedBall hT
  have hHalfBallCovered : ∀ w ∈ ball basePoint (r / 2), ∃ b : 𝓑, w ∈ A b := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hsurj w (hball w (hHalfBallSubset hw))
    obtain ⟨v, hVSpec, hVLift⟩ := hExistsLift hz
    let q : StepFiber g Empty := (v, fun e => e.elim)
    have hq : MatchedBasic U Q w q := by
      refine ⟨hball w (hHalfBallSubset hw), hVSpec, fun j => ?_⟩
      rcases j with j | e
      · have := hZEq z hz j
        rw [hzw, ← hVLift] at this
        exact this
      · exact e.elim
    obtain ⟨γ, hγ, b, hb, hmem⟩ := hcov w (hHalfBallSubset hw) q hq
    have heq := ((hCoverAux b hb).2.2 w (hHalfBallSubset hw)).2 _ hmem (matched_invariant_under_group hγ hq)
    have hx : U.x (b.1 w).1 = z := by
      rw [← heq]
      exact ((U.exists_stabilize_of_monotone γ hγ v hVSpec).2).trans hVLift
    refine ⟨⟨b, hb⟩, ball_subset_closedBall hw, ?_⟩
    show U.x (b.1 w).1 ∈ Z ∧ U.x (b.1 w).1 ∘ i = w
    rw [hx]
    exact ⟨hz, hzw⟩
  obtain ⟨baseIndex, -⟩ := hHalfBallCovered basePoint (mem_ball_self (half_pos hr))
  have := hFamilySpec.to_subtype
  set f : 𝓑 → Set (d → ℂ) := fun b => A b ∪ (ball basePoint (r / 2))ᶜ
  have hf : ∀ b, IsClosed (f b) := fun b => (hA b).union isOpen_ball.isClosed_compl
  have hfU : ⋃ b, f b = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ ball basePoint (r / 2)
    · obtain ⟨b, hb⟩ := hHalfBallCovered w hw
      exact Set.mem_iUnion.2 ⟨b, Or.inl hb⟩
    · exact Set.mem_iUnion.2 ⟨baseIndex, Or.inr hw⟩
  obtain ⟨p, hPMemInteriorUnion, hpU⟩ := (dense_iUnion_interior_of_closed hf hfU).inter_open_nonempty
    (ball basePoint (r / 2)) isOpen_ball ⟨basePoint, mem_ball_self (half_pos hr)⟩
  obtain ⟨b, hpb⟩ := Set.mem_iUnion.1 hpU
  have hV : interior (f b) ∩ ball basePoint (r / 2) ∈ 𝓝 p :=
    (isOpen_interior.inter isOpen_ball).mem_nhds ⟨hpb, hPMemInteriorUnion⟩
  refine ⟨p, b.1.1, (hCoverAux b.1 b.2).1 p (hHalfBallSubset hPMemInteriorUnion), Filter.mem_of_superset hV fun w hw => ?_⟩
  have hWMemA : w ∈ A b := by
    rcases interior_subset hw.1 with h | h
    · exact h
    · exact absurd hw.2 h
  obtain ⟨hXMemZ, hXCompIEq⟩ : U.x (b.1.1 w).1 ∈ Z ∧ U.x (b.1.1 w).1 ∘ i = w := hWMemA.2
  have hwr : w ∈ ball basePoint r := hcb hWMemA.1
  refine ⟨⟨hball w hwr, ((hCoverAux b.1 b.2).2.2 w hwr).1, fun j => ?_⟩, hXMemZ, hXCompIEq⟩
  rcases j with j | e
  · have := hZEq _ hXMemZ j
    rw [hXCompIEq] at this
    exact this
  · exact e.elim

end PureShimura2.FunctionalTranscendence
