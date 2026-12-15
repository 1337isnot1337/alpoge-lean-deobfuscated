/- Reading edition
Combines assumed per-genus level bounds into a single bound by multiplying the chosen
constants, under foundational theta inputs.
-/

module

public import P.AbelianHeights.S.ScaledThetaTopologyHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem combined_level_bound_assembly : thetaDescentFromTopology := by
  intro hSetup hB hC g
  obtain ⟨levelB, hMb, hb⟩ := hB g
  obtain ⟨levelC, hLevelCPos, hc⟩ := hC g
  refine ⟨levelB * levelC, Nat.mul_pos hMb hLevelCPos, fun M hM hProductDvdM τ z₀ hτ hz ε hε => ?_⟩
  obtain ⟨K, hK, hKs, O, hO, hNeighborhoodSpec⟩ :=
    hb M hM (dvd_trans (Dvd.intro _ rfl) hProductDvdM) τ z₀ hτ hz
  have hcc := hc M hM (dvd_trans (Dvd.intro_left _ rfl) hProductDvdM) τ z₀ hτ hz
  let W : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) :=
    {p | ∀ᶠ q in nhds p, sourceSiegel q.1 →
      ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), sourceSiegel τ'' ∧
        scaledThetaConstantsAndValues M τ'' z' s' r' = scaledThetaConstantsAndValues M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
        ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε}
  have hWOpen : IsOpen W := isOpen_setOfPred_eventually_nhds
  have hImageCompact : IsCompact ((fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W)) :=
    (hK.diff hWOpen).image_of_continuousOn ((hSetup g M).mono fun p hp => hKs p hp.1)
  have hp0 : thetaConstantsAndValues M τ z₀ ∉ (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W) := by
    rintro ⟨p, ⟨hPMem8, hpW⟩, hfp⟩
    exact hpW (hcc p (hKs p hPMem8) hfp ε hε)
  refine ⟨O ∩ _, Filter.inter_mem hO (hImageCompact.isClosed.isOpen_compl.mem_nhds hp0), ?_⟩
  rintro τ' z s r hτ' ⟨hPointMem, hxW⟩
  obtain ⟨p, hPMem8, hfp⟩ := hNeighborhoodSpec τ' z s r hτ' hPointMem
  have hpW : p ∈ W := by
    by_contra h
    exact hxW ⟨p, ⟨hPMem8, h⟩, hfp⟩
  obtain ⟨τ'', z', s', r', h₁, h₂, h₃⟩ := Filter.Eventually.self_of_nhds hpW (hKs p hPMem8)
  exact ⟨τ'', z', s', r', h₁, h₂.trans hfp, h₃⟩

end ArithmeticCore.AbelianHeights2
