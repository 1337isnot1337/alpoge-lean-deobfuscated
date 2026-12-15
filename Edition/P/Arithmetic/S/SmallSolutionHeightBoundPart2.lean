/- Reading edition
Combines the stated hypotheses to produce a small extension field element generating
solutions whose heights are controlled in terms of the system parameters and input
heights.
-/

import P.Arithmetic.S.ScaledLevelEstimateComponentsPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open StatementData (ht)
open Fintype (card)

theorem small_solution_height_bound : BoundedCertificateOfAuxiliaryVanishing := by
  intro hS F γ σ ι κ _ _ _ _ _ _ _ s r n M 𝒮 ρ c Y hι hY hW hc
  obtain ⟨E, _, _, _, y, hyMem, hyBound, hy⟩ := hS γ ι κ F M M Y c hι hY hc
  obtain ⟨z, q, t₀, hPos, hw, hz, hq⟩ := hW E (algebraMap F E ∘ c) y hy
  classical
  refine ⟨E, inferInstance, inferInstance, inferInstance, Finset.univ.image y, z, q, t₀, hPos, hw, hyMem,
    Finset.card_image_le.trans (by simpa using hι), ?_, ?_, ?_⟩
  · simpa using hyBound
  · intro b k
    obtain ⟨l, hl⟩ := hz b k
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, hl⟩
  · intro b I l k α
    simpa using hq b I l k α

end ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
