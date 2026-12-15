/- Reading edition
Proves the sampling-based rank embedding statement for polynomial maps, assuming a
tensor-power input statement, by working over an algebraically closed field of
characteristic zero.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.M.MinorDeterminantsOfCoordinateFamilies
set_option autoImplicit false

namespace UniformBounds2.ArithmeticFrameBounds

theorem rankEmbeddings_of_tensorPow (scale2 : UniformBounds2.GenericCompositumExists) : UniformBounds2.ProductEmbeddingStructure := by
  intro k Ω R _ _ _ _ _ _ _ _ fg interp r ψ hPsi Λ _ L _ _ _ _ ι hp
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have li := (scale2.2 Ω R fg interp L (Λ × Fin r) ι hp).2.2.2.2.1 _ ψ hPsi.2.1
  have ne := MinorDeterminants.minor_ne_zero_of_linearIndependent (fun z b => ι z (ψ b)) ⟨0, hPsi.1⟩ li
  have hF : ∀ π : Equiv.Perm (Λ × Fin r), (∏ l, MinorDeterminants.selectionMinor (fun z b => ι z (ψ b)) fun a => π (l, a)) /
      (∏ l, MinorDeterminants.selectionMinor (fun z b => ι z (ψ b)) fun a => (l, a)) ∈ (Φ k ψ ι).toSubfield := fun π =>
    IntermediateField.subset_adjoin k _ ⟨π, rfl⟩
  refine ⟨MinorDeterminants.prod_minor_ne_zero ne (fun x => x) Function.injective_id _, fun Λ' _ e => IntermediateField.adjoin_le_iff.2 ?_, fun hAdj e =>
    MinorDeterminants.exists_matrix_mulVec_representation ⟨0, hPsi.1⟩ ne hF hAdj e (⨆ i, (ι (e i)).fieldRange).toSubfield fun i b =>
      le_iSup (fun i => (ι (e i)).fieldRange) i ⟨ψ b, rfl⟩⟩
  rintro _ ⟨π, rfl⟩
  exact MinorDeterminants.sub2 ⟨0, hPsi.1⟩ ne hF e e.injective π

end UniformBounds2.ArithmeticFrameBounds
