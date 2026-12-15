/- Reading edition
Combines germ properties of a cover with a diagonal subsequence principle to establish a
diagonal limit statement for functions on the cover.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

open Metric Filter Topology Set

theorem diagonal_limit_on_cover : DeriveCoverNormalFamily := by
  intro hk hdiag n Y _ _ C F hC hF
  have := hC.t2
  have := hC.second
  have hG := hk.germ n Y C hC
  have hr : ∀ x ∈ C.domain4, ∃ r > 0, ∃ b : ℝ, (∀ᶠ k in atTop,
      DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) r) ∧
      ∀ z ∈ ball (C.p x) r, ‖F k (C.sec x z)‖ ≤ b) ∧
      ∀ ξ ∈ ball (C.p x) r, C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x := by
    intro x hx
    obtain ⟨s, hs, b, hb⟩ := hF x hx
    obtain ⟨t, ht, hBall⟩ := Metric.eventually_nhds_iff_ball.1 (hG.secLocal x hx)
    refine ⟨min s t, lt_min hs ht, b, ?_, ?_⟩
    · filter_upwards [hb] with k hBall8
      exact ⟨hBall8.1.mono (ball_subset_ball (min_le_left _ _)),
        fun z hz => hBall8.2 z (ball_subset_ball (min_le_left _ _) hz)⟩
    · intro ξ hξ
      exact (hBall ξ (ball_subset_ball (min_le_right _ _) hξ)).2.2
  choose! r hr0 b hb hSec using hr
  let W : C.domain4 → Set Y := fun x =>
    interior {y | C.sec (x : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (x : Y)) (r x)}
  have hWOpen : ∀ x, IsOpen (W x) := fun x => isOpen_interior
  have hMemW : ∀ x : C.domain4, (x : Y) ∈ W x := by
    rintro ⟨x, hx⟩
    show x ∈ interior {y | C.sec x (C.p y) = y ∧ C.p y ∈ ball (C.p x) (r x)}
    rw [mem_interior_iff_mem_nhds]
    have h2 : ∀ᶠ y in 𝓝 x, C.p y ∈ ball (C.p x) (r x) :=
      hC.cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr0 x hx)))
    exact (hC.sec x hx).2.and h2
  obtain ⟨T, hTCount, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hWOpen
  have hcov : ∀ y ∈ C.domain4, ∃ x ∈ T,
      C.sec (x : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (x : Y)) (r x) := by
    intro y hy
    have hyU : y ∈ ⋃ x ∈ T, W x := by
      rw [hTU]; exact mem_iUnion.2 ⟨⟨y, hy⟩, hMemW ⟨y, hy⟩⟩
    obtain ⟨x, hxMem25, hyx⟩ := mem_iUnion₂.1 hyU
    have hy' : y ∈ {y' | C.sec (x : Y) (C.p y') = y' ∧ C.p y' ∈ ball (C.p (x : Y)) (r x)} :=
      interior_subset hyx
    exact ⟨x, hxMem25, hy'⟩
  rcases C.domain4.eq_empty_or_nonempty with hE | ⟨y0, hy0⟩
  · refine ⟨0, id, strictMono_id, fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hE] at hx
  obtain ⟨x0, hx0Mem2, -⟩ := hcov y0 hy0
  obtain ⟨e, he⟩ := hTCount.exists_eq_range ⟨x0, hx0Mem2⟩
  let P : ℕ → (ℕ → ℕ) → Prop := fun i ν => ∃ g : Hyperbolic2.ComplexVec n → ℂ,
    DifferentiableOn ℂ g (ball (C.p (e i : Y)) (r (e i))) ∧ ∀ ξ ∈ ball (C.p (e i : Y)) (r (e i)),
      Tendsto (fun k => F (ν k) (C.sec (e i : Y) ξ)) atTop (𝓝 (g ξ))
  have hSubseq : ∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ) := by
    intro i ν hν
    have hci : (e i : Y) ∈ C.domain4 := (e i).2
    obtain ⟨g, σ, hσ, hgd, hgt⟩ := ((hk.holomorphic_criterion n _ isOpen_ball).2
      (fun k => F (ν k) ∘ C.sec (e i : Y)) (by
        intro y hy
        refine ⟨r (e i) - dist y (C.p (e i : Y)), sub_pos.2 hy, b (e i), ?_⟩
        have hsub : ball y (r (e i) - dist y (C.p (e i : Y))) ⊆ ball (C.p (e i : Y)) (r (e i)) :=
          ball_subset_ball' (by linarith)
        filter_upwards [hν.tendsto_atTop.eventually (hb (e i) hci)] with k hBall8
        exact ⟨hBall8.1.mono hsub, fun z hz => hBall8.2 z (hsub hz)⟩))
    exact ⟨σ, hσ, g, hgd, fun ξ hξ => hgt.tendsto_at hξ⟩
  have hTailStable : ∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ →
      P i ν' := by
    rintro i ν ν' ρ ⟨g, hgd, hgt⟩ hρ hEventEq
    refine ⟨g, hgd, fun ξ hξ => ((hgt ξ hξ).comp hρ).congr' ?_⟩
    filter_upwards [hEventEq] with k hBall8
    show F (ν (ρ k)) _ = F (ν' k) _
    rw [hBall8]; rfl
  obtain ⟨ν, hν, hP⟩ := hdiag P hSubseq hTailStable
  have hP' : ∀ i, ∃ g : Hyperbolic2.ComplexVec n → ℂ,
      DifferentiableOn ℂ g (ball (C.p (e i : Y)) (r (e i))) ∧ ∀ ξ ∈ ball (C.p (e i : Y)) (r (e i)),
        Tendsto (fun k => F (ν k) (C.sec (e i : Y) ξ)) atTop (𝓝 (g ξ)) := hP
  choose g hgd hgt using hP'
  have hcov' : ∀ y ∈ C.domain4, ∃ i,
      C.sec (e i : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (e i : Y)) (r (e i)) := by
    intro y hy
    obtain ⟨x, hxMem25, h1, h2⟩ := hcov y hy
    rw [he] at hxMem25
    obtain ⟨i, rfl⟩ := hxMem25
    exact ⟨i, h1, h2⟩
  refine ⟨fun y => limUnder atTop (fun k => F (ν k) y), ν, hν, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, h1, h2⟩ := hcov' x hx
    have hs := hSec (e i : Y) (e i).2 (C.p x) h2
    rw [h1] at hs
    have hd : DifferentiableAt ℂ (g i) (C.p x) :=
      (hgd i).differentiableAt (isOpen_ball.mem_nhds h2)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hs, isOpen_ball.mem_nhds h2] with ξ hξ hXiAux2
    show limUnder atTop (fun k => F (ν k) (C.sec x ξ)) = g i ξ
    rw [hξ]
    exact (hgt i ξ hXiAux2).limUnder_eq
  · intro y hy
    obtain ⟨i, h1, h2⟩ := hcov' y hy
    have hTendsto := hgt i (C.p y) h2
    rw [h1] at hTendsto
    exact tendsto_nhds_limUnder ⟨_, hTendsto⟩

end ArithmeticCore.MilnorWood2.TensorValuationExtension
