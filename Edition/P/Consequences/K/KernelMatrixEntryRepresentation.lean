/- Reading edition
Constructs a matrix representation using multiplication on a fiber and identifies each
kernel matrix entry with the corresponding prescribed coordinate.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Consequences.S.SpecializationPipelineStatements
public import P.Consequences.K.KernelMatricesOnSpecializedFibers

@[expose] public section

noncomputable section

namespace ArithmeticResults.Curves2

open Polynomial Finset

theorem exists_kernel_matrix_with_entries : RelativeKernelMatrixExistence := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  refine ⟨{
    O := KernelMatrixRepresentation.localExpansionAlgebra Y e
    mat := KernelMatrixRepresentation.fiberMulMatrix Y e
    bounded_images_form_sublattice := fun j _ hf => KernelMatrixRepresentation.partial_mem_local_algebra j hf
    matPd := fun j f => KernelMatrixRepresentation.fiber_mul_matrix_partial e j f
    kernelMem := fun p => KernelMatrixRepresentation.kernel_mem_local_algebra e p
    entryMem := fun p a b => KernelMatrixRepresentation.kernel_entry_mem_singleton_field e p a b
    traceEq := fun p => KernelMatrixRepresentation.fiber_kernel_matrix_trace e p }, fun p a b => ?_⟩
  have hmem := KernelMatrixRepresentation.kernel_mem_local_algebra (Y := Y) e p
  simp only [RelativeHeightBounds.matrixValue, hmem, ↓reduceDIte]
  change KernelMatrixRepresentation.fiberMulMatrix Y e (KernelMatrixRepresentation.localKernel Y e p) a b = _
  rw [KernelMatrixRepresentation.fiber_kernel_matrix_eq_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, KernelMatrixRepresentation.fiber_basis_mul_matrix_entry]
  rw [residueKernelEntry, map_div₀, map_sum, map_sub, AlgHom.commutes, div_eq_inv_mul]
  congr 1
  · rw [← map_natCast (algebraMap k P.L)]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_mul, AlgHom.commutes, ← map_natCast (algebraMap k P.L), aeval_algebraMap_apply_eq_algebraMap_eval]

end ArithmeticResults.Curves2
