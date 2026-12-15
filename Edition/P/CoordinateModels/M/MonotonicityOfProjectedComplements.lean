/- Reading edition
Uses an additive change of coordinates and a stabilizer projection identity to show that
taking projected complements preserves order under symmetry assumptions.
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

def changeCoordinates2 (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem symmetric_smul {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (c : ℝ≥0) : EquivariantPolarFamily fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.outputNode E hE).smul c⟩

variable [W.IsDense] {x y : (SampleDomain → Γ) → W.M.F}
theorem projection_add_eq_meet_add_meet (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (c : ℝ≥0) (hx' : EquivariantPolarFamily (meet2 W c x)) (hy' : EquivariantPolarFamily (meet2 W c y))
    {E E' V V' : SampleDomain → Γ} (h : Uniform2 (pair2 (pair2 E E') (pair2 V V'))) :
    stabilizerProj (pair2 E V) ((x E' ⊞₂ c • partitionValue W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • partitionValue W fun ω => V ω + V' ω)) =
      meet2 W c x E ⊞₂ meet2 W c y V := by
  obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 h
  have hF : EquivariantPolarFamily fun E : SampleDomain → Γ => c • partitionValue W E := symmetric_smul partition_equivariant_polar c
  have fix : ∀ {z : (SampleDomain → Γ) → W.M.F} {A A' : SampleDomain → Γ}, Eqv z → Uniform2 (pair2 A A') →
      Invariant2 (pair2 A A') (z A' ⊞₂ c • partitionValue W fun ω => A ω + A' ω) := fun hz hA =>
    ((eqv_product hz hF.eqv).comp (uniform_fibers_equiv (changeCoordinates2 Γ).toEquiv)).perm_apply_eq_of_fixes_torsion hA
  have hPairIndep := dist_pair_proj_sq_le_of_indep ind (fst_factors_through_pair E E') (fst_factors_through_pair V V') (fix hx.eqv u) (fix hy.eqv u')
    (inFixedPolar_box_of_nondegenerate hx hF (u.pair_add_function_of_snd id).swap) (projected_shift_eq_of_pair hx.eqv c u ▸ hx'.outputNode E u.toPaired)
  rw [← projected_shift_eq_of_pair hx.eqv c u, ← projected_shift_eq_of_pair hy.eqv c u', (fixed_polar_iff_fixed_proj_eq_zero _).1 (hy'.outputNode V u'.toPaired), normOf_zero, mul_zero] at hPairIndep
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hPairIndep (sq_nonneg _)))

theorem projectedComplement_mono (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (c : ℝ≥0) (hx' : EquivariantPolarFamily (meet2 W c x)) (hy' : EquivariantPolarFamily (meet2 W c y))
    (h : Le x y) : Le (meet2 W c x) (meet2 W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := exists_nondegenerate_indep (Γ × Γ) hE.1
  have all : Uniform2 (pair2 (pair2 E fun ω => (B ω).1) (pair2 V fun ω => (B ω).2)) :=
    nondegenerate_pair_interchange (nondegenerate_pair_iff.2 ⟨hE, (hB :), ind.symm⟩ : Uniform2 (pair2 (pair2 E V) B))
  have hNestedPairProp : Uniform2 (pair2 (pair2 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (pair2 V fun ω => (B ω).2)) :=
    all.pair_add_function_of_snd id
  have hF : EquivariantPolarFamily fun E : SampleDomain → Γ => c • partitionValue W E := symmetric_smul partition_equivariant_polar c
  rw [← projection_add_eq_meet_add_meet hx hy c hx' hy' all, ← projection_add_eq_meet_add_meet hx hy c hx' hy' hNestedPairProp, stabilizerProj_add_left]
  have fixed := le_comp_addEquiv (changeCoordinates2 Γ) (product_mono hx hF hy.eqv hF.eqv h (partition_element_le_self.smul c)) _ _ all
  exact congrArg (stabilizerProj (pair2 E V)) fixed

end AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
