/- Reading edition
Uses trace-dual basis identities to compute multiplication coordinates and establish
submodule inclusions for regular scalar actions and maps involving Galois conjugates.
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

namespace ScalarStableEmbedding

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

theorem repr_eq_trace_mul_trace_dual (b : Module.Basis D ℚ L) (z : L) (i : D) :
    b.repr z i = Algebra.trace ℚ L (z * traceDualBasis2 b i) := by
  have h1 : (traceDualBasis2 b).traceDual = b := Module.Basis.traceDual_traceDual (b := b)
  have h2 := Module.Basis.traceDual_repr_apply (b := traceDualBasis2 b) z i
  rw [h1] at h2
  rw [h2, Algebra.traceForm_apply]

theorem sum_repr_mul_basis_eq_repr_mul (b : Module.Basis D ℚ L) (x y : L) (i : D) :
    ∑ p, b.repr (x * b p) i * b.repr y p = b.repr (x * y) i := by
  have e := congrArg (fun z => b.repr (x * z) i) (b.sum_repr y)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at e
  rw [← e]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem repr_aut_trace_dual_mul_aut_basis (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (c q i : D) :
    b.repr (σ (traceDualBasis2 b c) * σ (b q)) i = b.repr (σ.symm (traceDualBasis2 b i) * b q) c := by
  rw [repr_eq_trace_mul_trace_dual, repr_eq_trace_mul_trace_dual]
  have : σ (traceDualBasis2 b c) * σ (b q) * traceDualBasis2 b i = σ (traceDualBasis2 b c * b q * σ.symm (traceDualBasis2 b i)) := by
    simp [map_mul]
  rw [this, Algebra.trace_eq_of_algEquiv]
  congr 1
  ring

end ScalarStableEmbedding

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem ScalarStableEmbedding.map_reg_scalar_le (S : h.W.M.Sub Unit) (a : L) :
    (h.e Unit S).map (reg2 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
  rw [← h.e_map]
  apply OrderHomClass.mono (h.e Unit)
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hx
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
  exact S.1.smul_mem a hy

theorem map_galois_intersections_le (S T : h.W.M.Sub Unit) :
    (SubmoduleModel.Sub.stack fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galoisAct3 σ Unit T)).map (traceDualMatrix h.b) ≤
      (h.e Unit S).vectorTimesRow (h.e Unit T) := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, h.e Unit (S ⊓ h.galoisAct3 σ Unit T) =
      h.e Unit S ⊓ (h.e Unit T).map ((1 : Matrix Unit Unit ℚ) ⊗ₖ automorphismMatrix h.b σ) := fun σ => by
    rw [map_inf, h.galoisActSpec]
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hx
  rw [SubmoduleModel.Sub.mem_pi2] at hy
  have hSliceMem : ∀ σ : L ≃ₐ[ℚ] L, (fun p => y (p, σ)) ∈ (h.e Unit S).1 := fun σ => by
    have := hy σ; rw [hσ, SubmoduleModel.Sub.val_inf] at this; exact this.1
  have hExistsW : ∀ σ : L ≃ₐ[ℚ] L, ∃ w ∈ (h.e Unit T).1,
      act2 _ ((1 : Matrix Unit Unit ℚ) ⊗ₖ automorphismMatrix h.b σ) w = fun p => y (p, σ) := fun σ => by
    have := hy σ; rw [hσ, SubmoduleModel.Sub.val_inf] at this; exact SubmoduleModel.Sub.mem_map2.1 this.2
  choose w hYBound24 hw using hExistsW
  rw [SubmoduleModel.Sub.mem_rowColumnProduct]
  constructor
  · intro k
    have hk : (fun i => act2 _ (traceDualMatrix h.b) y (i, k)) =
        ∑ σ : L ≃ₐ[ℚ] L, act2 _ (reg2 h.b (σ (traceDualBasis2 h.b k.2) • (1 : Matrix Unit Unit L))) (fun p => y (p, σ)) := by
      funext i
      simp only [arithmeticAction_apply, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨⟨⟩, i⟩ := i
      obtain ⟨⟨⟩, p⟩ := p
      simp [traceDualMatrix, reg2]
    rw [hk]
    exact Submodule.sum_mem _ fun σ _ =>
      ScalarStableEmbedding.map_reg_scalar_le h S _ (SubmoduleModel.Sub.mem_map2.2 ⟨_, hSliceMem σ, rfl⟩)
  · rintro ⟨⟨⟩, i⟩
    have hr : (fun k => act2 _ (traceDualMatrix h.b) y (((), i), k)) =
        ∑ σ : L ≃ₐ[ℚ] L, act2 _ (reg2 h.b (σ.symm (traceDualBasis2 h.b i) • (1 : Matrix Unit Unit L))) (w σ) := by
      funext k
      obtain ⟨⟨⟩, c⟩ := k
      simp only [arithmeticAction_apply, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hyw : ∀ p, y (p, σ) = ∑ q, ((1 : Matrix Unit Unit ℚ) ⊗ₖ automorphismMatrix h.b σ) p q • w σ q := fun p => by
        rw [← congrFun (hw σ) p, arithmeticAction_apply]
      simp_rw [hyw, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      obtain ⟨⟨⟩, q⟩ := q
      rw [Fintype.sum_prod_type]
      simp only [Fintype.univ_unit, Finset.sum_singleton, traceDualMatrix, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, automorphismMatrix, reg2, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [ScalarStableEmbedding.sum_repr_mul_basis_eq_repr_mul, ScalarStableEmbedding.repr_aut_trace_dual_mul_aut_basis]
    rw [hr]
    exact Submodule.sum_mem _ fun σ _ =>
      ScalarStableEmbedding.map_reg_scalar_le h T _ (SubmoduleModel.Sub.mem_map2.2 ⟨_, hYBound24 σ, rfl⟩)

end ZeroEstimates.Field.TraceDualSubmodules
