/- Reading edition
Expresses the arithmetic action of the double lowering matrix through scalar regular
representations and automorphism matrices. Scalar actions preserve subspaces, and
trace-dual images lie below the supremum of Galois-twisted intersections.
-/

module
public import P.ZeroEstimates.T.TraceDualMatrixInversion
public import P.AuxiliaryBounds.G.GaloisActionOnFiltrations
public import P.Auxiliary.G.GradedFamilyClosureAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace ZeroEstimates.Field.TraceDualSubmodules
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace DoubleLowering

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {W : Type} [AddCommGroup W] [Module ℚ W]

theorem arithmeticAction_reg_scalar (b : Module.Basis D ℚ L) (a : L) (z : Unit × D → W) (p : Unit × D) :
    act2 W (reg2 b (a • (1 : Matrix Unit Unit L))) z p = ∑ i : D, b.repr (a * b i) p.2 • z ((), i) := by
  rw [arithmeticAction_apply, Fintype.sum_prod_type]
  simp [reg2]

theorem arithmeticAction_doubleLower (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (p : Unit × D) (σ : L ≃ₐ[ℚ] L) :
    act2 W (doubleLowerThreshold b) x (p, σ) = ∑ i : D, ∑ c : D, b.repr (σ (b c) * b i) p.2 • x (((), i), ((), c)) := by
  rw [arithmeticAction_apply, Fintype.sum_prod_type]
  simp [doubleLowerThreshold, Fintype.sum_prod_type]

theorem repr_aut_compose (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (z : L) (p : D) :
    ∑ q : D, b.repr (σ (b q)) p * b.repr z q = b.repr (σ z) p := by
  symm
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_rat_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem doubleLower_eq_sum_scalar (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => act2 W (doubleLowerThreshold b) x (r, σ)) =
      ∑ c : D, act2 W (reg2 b (σ (b c) • (1 : Matrix Unit Unit L))) (fun i => x (i, ((), c))) := by
  funext p
  rw [arithmeticAction_doubleLower, Finset.sum_apply]
  simp only [arithmeticAction_reg_scalar]
  exact Finset.sum_comm

theorem doubleLower_eq_automorphism_action (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => act2 W (doubleLowerThreshold b) x (r, σ)) =
      act2 W ((1 : Matrix Unit Unit ℚ) ⊗ₖ automorphismMatrix b σ)
        (∑ i : D, act2 W (reg2 b (σ.symm (b i) • (1 : Matrix Unit Unit L))) (fun k => x (((), i), k))) := by
  funext ⟨⟨⟩, p⟩
  rw [arithmeticAction_doubleLower, arithmeticAction_apply, Fintype.sum_prod_type]
  simp only [Fintype.univ_punit, Finset.sum_singleton, Finset.sum_apply, arithmeticAction_reg_scalar,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, automorphismMatrix, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul, repr_aut_compose, map_mul, AlgEquiv.apply_symm_apply, mul_comm]

end DoubleLowering

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

namespace DoubleLowering

theorem map_smul_one_le2 (S : h.W.M.Sub Unit) (a : L) : S.map (a • (1 : Matrix Unit Unit L)) ≤ S := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro v hVmem
  obtain ⟨u, hu, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hVmem
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
  exact S.1.smul_mem a hu

theorem scalar_action_mem_subspace (S : h.W.M.Sub Unit) (a : L) {z} (hz : z ∈ (h.e Unit S).1) :
    act2 _ (reg2 h.b (a • (1 : Matrix Unit Unit L))) z ∈ (h.e Unit S).1 := by
  have hle : (h.e Unit S).map (reg2 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
    rw [← h.e_map]
    exact OrderHomClass.mono (h.e Unit) (map_smul_one_le2 h S a)
  exact SubmoduleModel.Sub.le_iff_pointwise.1 hle (SubmoduleModel.Sub.mem_map2.2 ⟨z, hz, rfl⟩)

end DoubleLowering

theorem traceDual_map_le_iSup (S T : h.W.M.Sub Unit) :
    ((h.e Unit S).vectorTimesRow (h.e Unit T)).map (doubleLowerThreshold h.b) ≤
      SubmoduleModel.Sub.stack fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galoisAct3 σ Unit T) := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  obtain ⟨hcol, hRow⟩ := SubmoduleModel.Sub.mem_rowColumnProduct.1 hx
  refine SubmoduleModel.Sub.mem_pi2.2 fun σ => ?_
  rw [map_inf, SubmoduleModel.Sub.val_inf, h.galoisActSpec]
  refine ⟨?_, ?_⟩
  · rw [DoubleLowering.doubleLower_eq_sum_scalar]
    exact Submodule.sum_mem _ fun c _ => DoubleLowering.scalar_action_mem_subspace h S _ (hcol ((), c))
  · rw [DoubleLowering.doubleLower_eq_automorphism_action]
    exact SubmoduleModel.Sub.mem_map2.2
      ⟨_, Submodule.sum_mem _ fun i _ => DoubleLowering.scalar_action_mem_subspace h T _ (hRow ((), i)), rfl⟩

end ZeroEstimates.Field.TraceDualSubmodules
