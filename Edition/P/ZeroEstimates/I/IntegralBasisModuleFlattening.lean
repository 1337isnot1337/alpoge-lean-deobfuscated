/- Reading edition
Equips coordinate tuples over an integral basis with an O-module structure via
left-multiplication matrices and proves that flattening intertwines ring-matrix actions,
integer casts, and scalar multiplication.
-/

module
public import P.ZeroEstimates.R.RegularRepresentationIdempotents

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory

attribute [local instance 2000] Pi.Function.module SubmoduleModel.mod

def BasisCoords {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) : Type := D → W

instance instAddCommGroupFiniteCoords {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) (W : Type) [AddCommGroup W] :
    AddCommGroup (BasisCoords ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

instance instModuleFiniteCoords : Module O (BasisCoords ω W) where
  smul a w := act2 W (Algebra.leftMulMatrix ω a) w
  one_smul w := by
    change act2 W (Algebra.leftMulMatrix ω 1) w = w
    rw [map_one]
    exact arithmeticAction_one_apply w
  mul_smul a b w := by
    change act2 W (Algebra.leftMulMatrix ω (a * b)) w =
      act2 W (Algebra.leftMulMatrix ω a) (act2 W (Algebra.leftMulMatrix ω b) w)
    rw [map_mul]
    exact arithmeticAction_mul_apply _ _ w
  smul_zero a := map_zero (act2 W (Algebra.leftMulMatrix ω a))
  smul_add a w w' := map_add (act2 W (Algebra.leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change act2 W (Algebra.leftMulMatrix ω (a + b)) w =
      act2 W (Algebra.leftMulMatrix ω a) w + act2 W (Algebra.leftMulMatrix ω b) w
    rw [map_add]
    exact arithmeticAction_add_apply _ _ w
  zero_smul w := by
    change act2 W (Algebra.leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact arithmeticAction_zero_apply w

def uncurryLinearEquiv (κ : Type) : (κ → BasisCoords ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d => y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem uncurry_linear_equiv_apply (x : κ → BasisCoords ω W) (k : κ) (d : D) : uncurryLinearEquiv ω W κ x (k, d) = x k d :=
  rfl

theorem flatten_matrix_action (t : Matrix κ' κ O) (x : κ → BasisCoords ω W) :
    uncurryLinearEquiv ω W κ' (act2 (BasisCoords ω W) t x) = act2 W (reg2 ω t) (uncurryLinearEquiv ω W κ x) := by
  funext p
  obtain ⟨k, d⟩ := p
  rw [arithmeticAction_apply, Fintype.sum_prod_type, uncurry_linear_equiv_apply, arithmeticAction_apply]
  change (∑ i, (act2 W (Algebra.leftMulMatrix ω (t k i)) (x i) : D → W)) d = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (arithmeticAction_apply (Algebra.leftMulMatrix ω (t k i)) (x i : D → W) d).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem arithmeticAction_intCast (t : Matrix κ' κ ℤ) (x : κ → BasisCoords ω W) :
    act2 (BasisCoords ω W) (toCoordPolynomial t : Matrix κ' κ O) x = act2 (BasisCoords ω W) t x := by
  funext k
  rw [arithmeticAction_apply, arithmeticAction_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t k i : ℤ) : O) • x i = t k i • x i
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem flatten_smul [DecidableEq κ] (a : O) (x : κ → BasisCoords ω W) :
    uncurryLinearEquiv ω W κ (a • x) = act2 W (reg2 ω (a • (1 : Matrix κ κ O))) (uncurryLinearEquiv ω W κ x) := by
  rw [← flatten_matrix_action, arithmeticAction_smul_apply, arithmeticAction_one_apply]

theorem smul_arithmeticAction_comm (a : O) (t : Matrix κ' κ ℤ) (x : κ → BasisCoords ω W) :
    a • act2 (BasisCoords ω W) t x = act2 (BasisCoords ω W) t (a • x) := by
  rw [← arithmeticAction_intCast, ← arithmeticAction_intCast]
  exact ((act2 (BasisCoords ω W) (toCoordPolynomial t : Matrix κ' κ O)).map_smul a x).symm

end ZeroEstimates.Field
