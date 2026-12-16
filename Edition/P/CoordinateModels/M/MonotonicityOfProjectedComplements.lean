/- Reading edition
In dense W, projectedShift W c preserves Le x y when x, y and both shifts are
EquivariantPolarFamily. The proof uses (u,v) ↦ (v,u+v) and stabilizerProj.
-/

module

public import P.CoordinateModels.P.ProductFiltrationOrderCancellation
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
open MetricCone PrimeCoordinates EquivariantIndependence
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def sndAddEquiv (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem equivariantPolarFamily_smul {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (c : ℝ≥0) : EquivariantPolarFamily fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.inFixedPolar E hE).smul c⟩

variable [W.IsDense] {x y : (SampleDomain → Γ) → W.M.F}
theorem stabilizerProj_box_eq_box_projectedShift (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (c : ℝ≥0) (hx' : EquivariantPolarFamily (projectedShift W c x)) (hy' : EquivariantPolarFamily (projectedShift W c y))
    {E E' V V' : SampleDomain → Γ} (h : Uniform2 (pair2 (pair2 E E') (pair2 V V'))) :
    stabilizerProj (pair2 E V) ((x E' ⊞₂ c • partitionValue W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • partitionValue W fun ω => V ω + V' ω)) =
      projectedShift W c x E ⊞₂ projectedShift W c y V := by
  obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 h
  have hF : EquivariantPolarFamily fun E : SampleDomain → Γ => c • partitionValue W E := equivariantPolarFamily_smul partition_equivariant_polar c
  have fix : ∀ {z : (SampleDomain → Γ) → W.M.F} {A A' : SampleDomain → Γ}, Eqv z → Uniform2 (pair2 A A') →
      Invariant2 (pair2 A A') (z A' ⊞₂ c • partitionValue W fun ω => A ω + A' ω) := fun hz hA =>
    ((eqv_product hz hF.eqv).comp (uniform_fibers_equiv (sndAddEquiv Γ).toEquiv)).invariant_of_uniform hA
  have hProjDistSqLe := dist_pair_proj_sq_le_of_indep ind (fst_factors_through_pair E E') (fst_factors_through_pair V V') (fix hx.eqv u) (fix hy.eqv u')
    (inFixedPolar_box_of_nondegenerate hx hF (u.pair_add_function_of_snd id).swap) (projected_shift_eq_of_pair hx.eqv c u ▸ hx'.inFixedPolar E u.uniform_fst)
  rw [← projected_shift_eq_of_pair hx.eqv c u, ← projected_shift_eq_of_pair hy.eqv c u', (fixed_polar_iff_fixed_proj_eq_zero _).1 (hy'.inFixedPolar V u'.uniform_fst), normOf_zero, mul_zero] at hProjDistSqLe
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hProjDistSqLe (sq_nonneg _)))

theorem projectedShift_mono (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (c : ℝ≥0) (hx' : EquivariantPolarFamily (projectedShift W c x)) (hy' : EquivariantPolarFamily (projectedShift W c y))
    (h : Le x y) : Le (projectedShift W c x) (projectedShift W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := exists_uniform_indep (Γ × Γ) hE.1
  have all : Uniform2 (pair2 (pair2 E fun ω => (B ω).1) (pair2 V fun ω => (B ω).2)) :=
    nondegenerate_pair_interchange (uniform_pair_iff.2 ⟨hE, (hB :), ind.symm⟩ : Uniform2 (pair2 (pair2 E V) B))
  have hNestedPairProp : Uniform2 (pair2 (pair2 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (pair2 V fun ω => (B ω).2)) :=
    all.pair_add_function_of_snd id
  have hF : EquivariantPolarFamily fun E : SampleDomain → Γ => c • partitionValue W E := equivariantPolarFamily_smul partition_equivariant_polar c
  rw [← stabilizerProj_box_eq_box_projectedShift hx hy c hx' hy' all, ← stabilizerProj_box_eq_box_projectedShift hx hy c hx' hy' hNestedPairProp, stabilizerProj_add_left]
  have fixed := le_comp_addEquiv (sndAddEquiv Γ) (product_mono hx hF hy.eqv hF.eqv h (partition_element_le_self.smul c)) _ _ all
  exact congrArg (stabilizerProj (pair2 E V)) fixed

end AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
