/- Reading edition
Shows that for a family of path lifts through a covering map over an open parameter set,
continuity of starting points implies continuity of endpoint lifts.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

open Set Topology unitInterval

namespace ArithmeticCore.MilnorWood2.OrderedLevels

theorem lift_endpoint_continuous : CoveringLiftEndpointContinuity := by
  intro P X Z _ _ _ π W τ hπ hW hTau hAux h0
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨hw0, hw1, hpre, -⟩ := hAux p₀
  have hFiberOpen : IsOpen {l : ℂ | (p₀, l) ∈ W} :=
    hW.preimage (continuous_const.prodMk continuous_id)
  have hFiberPathConn : IsPathConnected {l : ℂ | (p₀, l) ∈ W} :=
    hFiberOpen.isConnected_iff_isPathConnected.1 ⟨⟨0, hw0⟩, hpre⟩
  obtain ⟨γ, hγ⟩ := hFiberPathConn.joinedIn 0 hw0 1 hw1
  obtain ⟨u, v, hu, -, hTubeOpen, hSubV, huv⟩ := generalized_tube_lemma (s := {p₀}) isCompact_singleton
    (isCompact_range γ.continuous) hW (by
      rintro ⟨p, l⟩ ⟨hp, t, rfl⟩
      obtain rfl : p = p₀ := hp
      exact hγ t)
  have hmem : ∀ a : u, ∀ t : I, ((a : P), γ t) ∈ W := fun a t =>
    huv ⟨a.2, hSubV (mem_range_self t)⟩
  have hg : Continuous fun ta : I × u => ((ta.2 : P), γ ta.1) :=
    (continuous_subtype_val.comp continuous_snd).prodMk (γ.continuous.comp continuous_fst)
  let H : C(I × u, X) := ⟨fun ta => π (τ ((ta.2 : P), γ ta.1)),
    hTau.comp_continuous hg fun ta => hmem ta.2 ta.1⟩
  let f : C(u, Z) := ⟨fun a => τ ((a : P), 0), h0.comp continuous_subtype_val⟩
  have hHZeroEq : ∀ a, H (0, a) = π (f a) := fun a => by
    simp [H, f, γ.source]
  have hlift : (fun ta : I × u => τ ((ta.2 : P), γ ta.1)) = hπ.liftHomotopy H f hHZeroEq := by
    refine (hπ.eq_liftHomotopy_iff hHZeroEq _).2 ⟨fun a => ?_, rfl, fun a => by simp [f, γ.source]⟩
    exact (hAux a).2.2.2.comp_continuous γ.continuous fun t => hmem a t
  have hcont : Continuous fun a : u => τ ((a : P), 1) := by
    have := (hπ.liftHomotopy H f hHZeroEq).continuous.comp (continuous_const.prodMk continuous_id :
      Continuous fun a : u => ((1 : I), a))
    rw [← hlift] at this
    convert this using 1
    funext a
    simp [γ.target]
  exact (continuousOn_iff_continuous_domRestrict.2 hcont).continuousAt (hu.mem_nhds (hTubeOpen rfl))

end ArithmeticCore.MilnorWood2.OrderedLevels
