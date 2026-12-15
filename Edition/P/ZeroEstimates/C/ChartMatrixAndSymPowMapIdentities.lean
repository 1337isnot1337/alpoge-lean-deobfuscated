/- Reading edition
Expresses truncated inverse symmetric-power matrices of unimodular matrices under ring
homomorphisms via adjugate symmetric powers, and identifies finite and infinite chart
matrices as images of explicit integral matrices.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory

theorem truncInvSymPow_map {O K : Type} [CommRing O] [Field K] (φ : O →+* K) {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    LocalModels.truncInvSymPow (g.map φ) q e = (LocalModels.trunc O q e * LocalModels.symPowMatrix g.adjugate e).map φ := by
  have hinv : (LocalModels.symPowMatrix (g.map φ) e)⁻¹ = (LocalModels.symPowMatrix g.adjugate e).map φ := by
    apply Matrix.inv_eq_right_inv
    rw [← LocalModels.map_symPowMatrix, ← Matrix.map_mul, ← LocalModels.symPowMatrix_mul, Matrix.adjugate_mul, hg, one_smul,
      LocalModels.symPowMatrix_one, Matrix.map_one φ φ.map_zero φ.map_one]
  unfold LocalModels.truncInvSymPow
  rw [hinv, Matrix.map_mul]
  congr 1
  ext i j
  simp [LocalModels.trunc, apply_ite φ]

theorem truncInvSymPow_toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    LocalModels.truncInvSymPow (toF (𝔽 := 𝔽) g) q e = toF (LocalModels.trunc O q e * LocalModels.symPowMatrix g.adjugate e) := truncInvSymPow_map (algebraMap O 𝔽) hg q e

theorem unipotent_map_eq_chartMatrix {O K : Type} [CommRing O] [Field K] (φ : O →+* K) (u : O) :
    (!![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map φ = LocalModels.chartMatrix ((φ u : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LocalModels.chartMatrix, OnePoint.elim_some]

theorem chartMatrix_infty_eq_map {K : Type} [Field K] :
    LocalModels.chartMatrix (OnePoint.infty : OnePoint K) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LocalModels.chartMatrix, OnePoint.elim_infty]

end ZeroEstimates.Field
