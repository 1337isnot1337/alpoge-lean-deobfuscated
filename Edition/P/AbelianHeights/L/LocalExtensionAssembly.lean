/- Reading edition
Assembles earlier local statements about discretely valued subfields, finite extensions
and derivations to prove a further implication between local extension properties, whose
exact content depends on undefined predicates.
-/

module

public import P.AbelianHeights.L.LocalLogNormHeightCriteria
public import P.AbelianHeights.D.DerivationDenominatorReductionChain

noncomputable section

namespace ArithmeticCore.AbelianHeights2

public theorem local_extension_bound :
    HenselizationGivesBound := by
  intro hE hH L' K' _ _ _ _ δ l hl F O hDVR hfin hδ hValNat hValuationCond D hDF hLogLt x hx
  obtain ⟨K₁, _, _, _, _, O₁, D₁, F₁, hLocal, hDBound, hFAux9, hFBound9, hFinSupp, hExtension18, hExtensionAux5, hLogFirst⟩ :=
    hE L' K' F O hDVR hfin D hDF hLogLt
  have hmem : ∀ z : K', algebraMap K' K₁ z ∈ O₁ ↔ z ∈ O := by
    intro z; rw [← hLocal]; exact Iff.rfl
  have hcast : algebraMap K' K₁ (l : K') = (l : K₁) := map_natCast _ _
  have hl₁ : (l : K₁) ∈ O₁ := hcast ▸ (hmem _).2 hValNat
  have hl₁' : (l : K₁)⁻¹ ∉ O₁ := by
    rw [← hcast, ← map_inv₀, hmem]; exact hValuationCond
  have hx₁ : algebraMap K' K₁ x ≠ 0 := (map_ne_zero _).2 hx
  have h := hH L' K₁ δ l hl F₁ O₁ hFAux9 hFBound9 hFinSupp (hExtension18.trans hδ) hl₁ hl₁' D₁ hExtensionAux5 hLogFirst
    (algebraMap K' K₁ x) hx₁
  rwa [hDBound, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at h

end ArithmeticCore.AbelianHeights2
