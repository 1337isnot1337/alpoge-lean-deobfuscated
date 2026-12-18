/- Reading edition
Assembles the logarithmic derivative correction from a controlled test family, the
absolute value correction and the large prime correction. Names left unchanged:
hAuxBound states that the selected values are rational. hGrowth states that the
derivations vanish on the chosen elements. Neither name matches its statement.
-/

module
public import P.Vojta.L.LogDerivativeCorrectionStatements

namespace ArithmeticCore.V.AtlasAssembly

public theorem assemble_log_derivative_corrections : LogCorrectionAssembly := by
  intro hS hLogCorrection hP F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h1 h2 h3 h4 h5 hCardLe h7 hAuxBound hGrowth hLogJacDetNe hEleven h12
  have hs : 𝒢.LogCorrectionHypotheses a a' X L r ξ y I v u := ⟨h1, h2, h3, h4, h5, hCardLe, h7, hAuxBound, hGrowth, hLogJacDetNe, hEleven, h12⟩
  obtain ⟨N, τ, hb, hu, hl, hControls⟩ := hS F 𝒢 a a' X L r ι γ β ξ y I v u hs
  refine ⟨N, τ, hb, hu, hl, fun w C => ?_⟩
  have hz := hLogCorrection F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl hControls w C
  have hp := hP F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl hControls w C
  exact ⟨hz.1, fun q hq hn hw hwq => ⟨hz.2 q hq hn hw hwq, hp q hq hn hw hwq⟩⟩

end ArithmeticCore.V.AtlasAssembly
