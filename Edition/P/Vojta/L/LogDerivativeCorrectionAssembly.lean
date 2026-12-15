/- Reading edition
Combines the existence of a controlled test family with absolute value estimates and large
prime corrections for logarithmic derivatives.
-/

module
public import P.Vojta.L.LogDerivativeCorrectionStatements

namespace ArithmeticCore.V.AtlasAssembly

public theorem assemble_log_derivative_corrections : LogCorrectionAssembly := by
  intro hS hDataZ hP F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h1 h2 h3 h4 h5 h6 h7 hAuxBound hGrowth hAux2 hEleven h12
  have hs : 𝒢.LogCorrectionHypotheses a a' X L r ξ y I v u := ⟨h1, h2, h3, h4, h5, h6, h7, hAuxBound, hGrowth, hAux2, hEleven, h12⟩
  obtain ⟨N, τ, hb, hu, hl, hPreserved⟩ := hS F 𝒢 a a' X L r ι γ β ξ y I v u hs
  refine ⟨N, τ, hb, hu, hl, fun w C => ?_⟩
  have hz := hDataZ F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl hPreserved w C
  have hp := hP F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl hPreserved w C
  exact ⟨hz.1, fun q hq hn hw hwq => ⟨hz.2 q hq hn hw hwq, hp q hq hn hw hwq⟩⟩

end ArithmeticCore.V.AtlasAssembly
