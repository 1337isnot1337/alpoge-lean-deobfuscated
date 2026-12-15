/- Reading edition
Constructs a matrix from the trace-dual basis and uses trace orthogonality over field
automorphisms to prove it inverts the double lowering matrix on both sides.
-/

module
public import P.ZeroEstimates.F.FieldReductionBasics

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.TraceDualSubmodules
open AuxiliaryTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

def traceDualBasis2 (b : Module.Basis D ℚ L) : Module.Basis D ℚ L :=
  (Algebra.traceForm ℚ L).dualBasis (traceForm_nondegenerate ℚ L) b

def doubleLowerThreshold (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (L ≃ₐ[ℚ] L)) ((Unit × D) × (Unit × D)) ℚ :=
  fun p q => b.repr (p.2 (b q.2.2) * b q.1.2) p.1.2

def traceDualMatrix (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (Unit × D)) ((Unit × D) × (L ≃ₐ[ℚ] L)) ℚ :=
  fun q p => b.repr (p.2 (traceDualBasis2 b q.2.2) * b p.1.2) q.1.2

theorem sum_repr_mul_left_eq_repr_mul (b : Module.Basis D ℚ L) (a z : L) (i : D) :
    ∑ p, b.repr z p * b.repr (a * b p) i = b.repr (a * z) i := by
  conv_rhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem trace_dual_mul_basis2 (b : Module.Basis D ℚ L) (c c' : D) :
    Algebra.trace ℚ L (traceDualBasis2 b c * b c') = if c' = c then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

theorem sum_aut_dual_basis_repr (b : Module.Basis D ℚ L) (c c' i j : D) :
    ∑ σ : L ≃ₐ[ℚ] L, b.repr (σ (traceDualBasis2 b c) * (σ (b c') * b j)) i =
      (if c' = c then 1 else 0) * (if j = i then 1 else 0) := by
  have h : ∑ σ : L ≃ₐ[ℚ] L, σ (traceDualBasis2 b c) * (σ (b c') * b j) =
      algebraMap ℚ L (Algebra.trace ℚ L (traceDualBasis2 b c * b c')) * b j := by
    rw [trace_eq_sum_automorphisms, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, mul_assoc]
  rw [← Finsupp.finset_sum_apply, ← map_sum, h, trace_dual_mul_basis2, ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]

theorem traceDualMatrix_mul_doubleLower (b : Module.Basis D ℚ L) : traceDualMatrix b * doubleLowerThreshold b = 1 := by
  ext ⟨⟨u, i⟩, ⟨u', c⟩⟩ ⟨⟨v, j⟩, ⟨v', c'⟩⟩
  simp only [Matrix.mul_apply, doubleLowerThreshold, traceDualMatrix, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (b.repr (_ * b _) i), sum_repr_mul_left_eq_repr_mul, sum_aut_dual_basis_repr]
  cases u; cases u'; cases v; cases v'
  by_cases hij : j = i <;> by_cases hc : c' = c <;> simp [hij, hc] <;> aesop

open Classical in
theorem doubleLower_mul_traceDualMatrix (b : Module.Basis D ℚ L) : doubleLowerThreshold b * traceDualMatrix b = 1 := by
  have hcard : Fintype.card ((Unit × D) × (L ≃ₐ[ℚ] L)) = Fintype.card ((Unit × D) × (Unit × D)) := by
    simp only [Fintype.card_prod, Fintype.card_unit, one_mul]
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis b]
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ ℚ hcard).mpr (traceDualMatrix_mul_doubleLower b)

end ZeroEstimates.Field.TraceDualSubmodules
