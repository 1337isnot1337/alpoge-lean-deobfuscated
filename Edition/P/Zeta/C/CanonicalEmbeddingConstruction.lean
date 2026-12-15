/- Reading edition
Extracts generated density from an extension and defines the canonical permuting embedding
through the copy endomorphism.
-/

module
public import P.Zeta.E.EquivariantCopyEndomorphism
public import P.Zeta.I.ImportedHeightTransferSites

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ext_generatedDense (h : Ext L) : IsGeneratedDense h.W := h.dense

def permutingSymmetry (h : Ext L) : ZetaTheory.PermutingSymmetry h where
  φ := copyEmbed (ext_generatedDense h)
  spec := exists_smul_eq_copyEmbed (ext_generatedDense h)

end ZetaTheory.ScalarExtensionEquiv
