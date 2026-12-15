/- Reading edition
Defines rational matrices of Galois automorphisms in a basis and proves they are
multiplicative and invertible. They intertwine regular representations and give a
dimension-preserving, lattice-compatible Galois transport of subspaces.
-/

module
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace ZeroEstimates.Field
open AuxiliaryTheory

section OptionEquivalence
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem repr_aut_eq_matrix_mul (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, automorphismMatrix b σ a c * b.repr x c := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq D] in
theorem repr_mul_eq_sum (y z : L) (a : D) : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [Fintype D] in
theorem automorphismMatrix_one : automorphismMatrix b (1 : L ≃ₐ[ℚ] L) = 1 := by
  ext a c
  simp [automorphismMatrix, Matrix.one_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq D] in
theorem automorphismMatrix_mul (σ τ : L ≃ₐ[ℚ] L) : automorphismMatrix b (σ * τ) = automorphismMatrix b σ * automorphismMatrix b τ := by
  ext a c
  rw [Matrix.mul_apply]
  exact repr_aut_eq_matrix_mul b σ (τ (b c)) a

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem kronecker_autMatrix_one : (1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b (1 : L ≃ₐ[ℚ] L) = 1 := by
  rw [automorphismMatrix_one, Matrix.one_kronecker_one]

omit [DecidableEq D] in
theorem kronecker_autMatrix_mul (σ τ : L ≃ₐ[ℚ] L) :
    (1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b (σ * τ) =
      ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b τ) := by
  rw [automorphismMatrix_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem kronecker_autMatrix_mul_inv (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ⁻¹) = 1 := by
  rw [← kronecker_autMatrix_mul, mul_inv_cancel, kronecker_autMatrix_one]

theorem kronecker_autMatrix_inv_mul (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ⁻¹) * ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) = 1 := by
  rw [← kronecker_autMatrix_mul, inv_mul_cancel, kronecker_autMatrix_one]

omit [DecidableEq D] in
theorem kronecker_autMatrix_conj_reg (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ automorphismMatrix b σ) * reg2 b t = reg2 b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [reg2, Matrix.map_apply]
  rw [← repr_aut_eq_matrix_mul, map_mul, repr_mul_eq_sum]
  rfl

omit [Fintype κ] in
theorem map_aut_inv_scalar (σ : L ≃ₐ[ℚ] L) (a : L) :
    (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)).map σ = a • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end OptionEquivalence

section Basics
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem map_kronecker_eq_comap_inv {M : SubmoduleModel.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    X.map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) = X.comap2 ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ⁻¹) :=
  SubmoduleModel.Sub.map_eq_comap_of_inverse (kronecker_autMatrix_mul_inv b σ) (kronecker_autMatrix_inv_mul b σ) X

theorem dim_map_kronecker_autMatrix {M : FiniteRankModel.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    FiniteRankModel.size2 (X.map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ)) = FiniteRankModel.size2 X := by
  have h0 : (⊥ : M.Sub (κ × D)).comap2 ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) = ⊥ := by
    rw [← SubmoduleModel.Sub.map_eq_comap_of_inverse (kronecker_autMatrix_inv_mul b σ) (kronecker_autMatrix_mul_inv b σ), SubmoduleModel.Sub.map_bot2]
  rw [FiniteRankModel.dim_eq_map_add_ker ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) X, h0, inf_bot_eq, FiniteRankModel.dim_bot, add_zero]

end Basics

theorem ScalarExtensionData2.exists_galois_transport {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : DimensionMeasure.W.M.Sub κ) :
    ∃ S', DimensionMeasure.e κ S' = (DimensionMeasure.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) := by
  refine DimensionMeasure.compatMap _ ?_
  intro a
  calc ((DimensionMeasure.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ)).map (reg2 b (a • (1 : Matrix κ κ L)))
      = ((DimensionMeasure.e κ S).map (reg2 b (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)))).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) := by
        rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, kronecker_autMatrix_conj_reg, map_aut_inv_scalar]
    _ ≤ (DimensionMeasure.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphismMatrix b σ) := SubmoduleModel.Sub.map_mono2 _ (DimensionMeasure.hAdmissible34 S _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem galoisTransport_one (S : h.W.M.Sub κ) : h.galoisAct3 1 κ S = S :=
  h.e_inj κ (by rw [h.galoisActSpec, kronecker_autMatrix_one, SubmoduleModel.Sub.map_one2])

theorem galoisTransport_mul (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.galoisAct3 (σ * τ) κ S = h.galoisAct3 σ κ (h.galoisAct3 τ κ S) :=
  h.e_inj κ (by simp only [h.galoisActSpec, kronecker_autMatrix_mul, SubmoduleModel.Sub.map_map2])

theorem galoisTransport_sup (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.galoisAct3 σ κ (S ⊔ S') = h.galoisAct3 σ κ S ⊔ h.galoisAct3 σ κ S' :=
  h.e_inj κ (by simp only [h.galoisActSpec, map_sup, SubmoduleModel.Sub.map_sup2])

theorem galoisTransport_inf (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.galoisAct3 σ κ (S ⊓ S') = h.galoisAct3 σ κ S ⊓ h.galoisAct3 σ κ S' :=
  h.e_inj κ (by simp only [h.galoisActSpec, map_inf, map_kronecker_eq_comap_inv, SubmoduleModel.Sub.comap_inf2])

theorem galoisTransport_mono (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.galoisAct3 σ κ S ≤ h.galoisAct3 σ κ S' := by
  have hsup := h.galoisTransport_sup σ S S'
  rw [sup_eq_right.mpr hS] at hsup
  exact sup_eq_right.mp hsup.symm

theorem dim_galoisTransport (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : FiniteRankModel.size2 (h.galoisAct3 σ κ S) = FiniteRankModel.size2 S := by
  have hD : (Fintype.card h.D : ℝ) ≠ 0 := by
    have := h.b.index_nonempty
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hD
  rw [← h.eqMap, ← h.eqMap, h.galoisActSpec, dim_map_kronecker_autMatrix]

theorem galoisTransport_comm_act (σ : L ≃ₐ[ℚ] L) (g : finiteRenamingGroup CoordSlot) (S : h.W.M.Sub κ) :
    h.galoisAct3 σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.galoisAct3 σ κ S) :=
  h.e_inj κ (by simp only [h.galoisActSpec, h.naturality2, SubmoduleModel.Hom.mapComm])

end Ext

end ZeroEstimates.Field
