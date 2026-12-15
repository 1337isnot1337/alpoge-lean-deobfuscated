/- Reading edition
Builds a rational Lie algebra from integer structure constants, identifies a diagonal
Cartan subalgebra and its weights, chooses a simple root basis, and assembles an integral
standard root grading for nondegenerate Killing form.
-/

import Mathlib
import P.PureShimura.C.ChevalleyGroupStructureStatements

set_option autoImplicit false

namespace PureShimura2.FiniteGrowthAlgebra
open Matrix

variable {n : ℕ} (L : LieLattice2 n)

theorem ad_apply3 (R : Type) [CommRing R] (x : Fin n → R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem ad_add2 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  ext k j; simp [ad_apply3, add_mul, Finset.sum_add_distrib]

theorem ad_smul2 (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  ext k j; simp [ad_apply3, Finset.mul_sum, mul_assoc]

theorem ad_self_mulVec (x : Fin n → ℚ) : ad L ℚ x *ᵥ x = 0 := by
  funext k
  have h1 : (ad L ℚ x *ᵥ x) k = ∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    simp only [mulVec, dotProduct, ad_apply3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ j, ∑ i, x i * x j * (L.c i k j : ℚ)) = -∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.alt j i k]; push_cast; ring
  rw [h1, Pi.zero_apply]; linarith

theorem structConst_commutator (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ)) =
      ∑ k, (L.c i k j : ℚ) • (L.c k).map (Int.cast : ℤ → ℚ) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h ⊢
  exact_mod_cast h

theorem ad_commutator (x y : Fin n → ℚ) :
    ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x = ad L ℚ (ad L ℚ x *ᵥ y) := by
  have hx : ad L ℚ x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  have hy : ad L ℚ y = ∑ j, y j • (L.c j).map (Int.cast : ℤ → ℚ) := rfl
  have lhs : ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x =
      ∑ i, ∑ j, (x i * y j) • (((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ))) := by
    rw [hx, hy, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [lhs]
  simp only [structConst_commutator, Finset.smul_sum, smul_smul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ad_apply3, mulVec, dotProduct, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply]; ring

theorem ad_add_mulVec (x y z : Fin n → ℚ) : ad L ℚ (x + y) *ᵥ z = ad L ℚ x *ᵥ z + ad L ℚ y *ᵥ z := by
  rw [ad_add2, add_mulVec]

theorem ad_jacobi_mulVec (x y z : Fin n → ℚ) :
    ad L ℚ x *ᵥ (ad L ℚ y *ᵥ z) = ad L ℚ (ad L ℚ x *ᵥ y) *ᵥ z + ad L ℚ y *ᵥ (ad L ℚ x *ᵥ z) := by
  rw [← ad_commutator, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; abel

def ConstLieAlgebra (_L : LieLattice2 n) : Type := Fin n → ℚ

instance : AddCommGroup (ConstLieAlgebra L) := inferInstanceAs (AddCommGroup (Fin n → ℚ))
instance : Module ℚ (ConstLieAlgebra L) := inferInstanceAs (Module ℚ (Fin n → ℚ))
instance : FiniteDimensional ℚ (ConstLieAlgebra L) := inferInstanceAs (FiniteDimensional ℚ (Fin n → ℚ))

instance : LieRing (ConstLieAlgebra L) where
  __ := (inferInstance : AddCommGroup (ConstLieAlgebra L))
  bracket x y := (ad L ℚ x *ᵥ y : Fin n → ℚ)
  add_lie x y z := ad_add_mulVec L x y z
  lie_add x y z := mulVec_add (ad L ℚ x) (y : Fin n → ℚ) z
  lie_self x := ad_self_mulVec L x
  leibniz_lie x y z := ad_jacobi_mulVec L x y z

instance : LieAlgebra ℚ (ConstLieAlgebra L) where
  lie_smul a x y := mulVec_smul (ad L ℚ x) a (y : Fin n → ℚ)

theorem bracket_eq (x y : ConstLieAlgebra L) : ⁅x, y⁆ = (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) := rfl

end PureShimura2.FiniteGrowthAlgebra

namespace PureShimura2.FiniteGrowthAlgebra
open Matrix

noncomputable section
variable {n : ℕ} (L : LieLattice2 n)

theorem toEnd_apply (x v : ConstLieAlgebra L) :
    LieModule.toEnd ℚ (ConstLieAlgebra L) (ConstLieAlgebra L) x v = (ad L ℚ x *ᵥ (v : Fin n → ℚ) : Fin n → ℚ) := rfl

def stdBasis2 : Module.Basis (Fin n) ℚ (ConstLieAlgebra L) := Pi.basisFun ℚ (Fin n)

theorem stdBasis_apply (j : Fin n) : (stdBasis2 L j : Fin n → ℚ) = Pi.single j 1 :=
  Pi.basisFun_apply ℚ (Fin n) j

theorem stdBasis_repr (v : ConstLieAlgebra L) (i : Fin n) : (stdBasis2 L).repr v i = (v : Fin n → ℚ) i :=
  Pi.basisFun_repr ℚ (Fin n) v i

theorem toMatrix_toEnd (x : ConstLieAlgebra L) :
    LinearMap.toMatrix (stdBasis2 L) (stdBasis2 L) (LieModule.toEnd ℚ (ConstLieAlgebra L) (ConstLieAlgebra L) x) = ad L ℚ x := by
  ext i j
  rw [LinearMap.toMatrix_apply, stdBasis_repr, toEnd_apply, stdBasis_apply]
  simp [mulVec_single]

theorem killingForm_eq_trace (x y : ConstLieAlgebra L) :
    killingForm ℚ (ConstLieAlgebra L) x y = (ad L ℚ x * ad L ℚ y).trace := by
  rw [killingForm, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (stdBasis2 L),
    LinearMap.toMatrix_comp (stdBasis2 L) (stdBasis2 L) (stdBasis2 L), toMatrix_toEnd, toMatrix_toEnd]

theorem ad_single (R : Type) [CommRing R] (j : Fin n) :
    ad L R (Pi.single j 1) = (L.c j).map (Int.cast : ℤ → R) := by
  ext a b
  simp [ad_apply3, Pi.single_apply]

theorem killingMatrix_apply (i j : Fin n) :
    killingMatrix2 L ℚ i j = ((L.c i).map (Int.cast : ℤ → ℚ) * (L.c j).map (Int.cast : ℤ → ℚ)).trace := by
  simp only [killingMatrix2, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem killingForm_stdBasis (x : ConstLieAlgebra L) (j : Fin n) :
    killingForm ℚ (ConstLieAlgebra L) x (stdBasis2 L j) = ((x : Fin n → ℚ) ᵥ* killingMatrix2 L ℚ) j := by
  rw [killingForm_eq_trace]
  have : ad L ℚ (stdBasis2 L j : Fin n → ℚ) = (L.c j).map (Int.cast : ℤ → ℚ) := by
    rw [stdBasis_apply, ad_single]
  rw [this]
  simp only [vecMul, dotProduct, killingMatrix_apply]
  have hx : ad L ℚ x = ∑ i, (x : Fin n → ℚ) i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  rw [hx, Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace_smul]

instance instIsKilling [Fact ((killingMatrix2 L ℚ).det ≠ 0)] : LieAlgebra.IsKilling ℚ (ConstLieAlgebra L) := by
  constructor
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have hWitness : (x : Fin n → ℚ) ᵥ* killingMatrix2 L ℚ = 0 := by
    funext j
    rw [Pi.zero_apply, ← killingForm_stdBasis]
    have h := hx (stdBasis2 L j) (LieSubmodule.mem_top _)
    rwa [LieModule.traceForm_comm] at h
  have h0 : (x : Fin n → ℚ) = 0 := Matrix.eq_zero_of_vecMul_eq_zero (Fact.out) hWitness
  rw [LieSubmodule.mem_bot]
  exact h0

end
end PureShimura2.FiniteGrowthAlgebra

namespace PureShimura2.FiniteGrowthAlgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice2 n) (S : Set (Fin n))

structure IsDiagonalCartanSupport : Prop where
  diag : ∀ i ∈ S, (L.c i).IsDiag
  iff : ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0

def diagWeight (j : Fin n) (x : Fin n → ℚ) : ℚ := ∑ i, x i * (L.c i j j : ℚ)

variable [Fact (IsDiagonalCartanSupport L S)]

theorem offDiag_term_eq_zero {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) (i : Fin n) {j p : Fin n} (hpj : j ≠ p) :
    x i * (L.c i j p : ℚ) = 0 := by
  by_cases hi : i ∈ S
  · rw [((Fact.out : IsDiagonalCartanSupport L S).diag i hi) hpj]; simp
  · rw [hx i hi, zero_mul]

theorem ad_mulVec_of_supported (x v : Fin n → ℚ) (hx : ∀ j ∉ S, x j = 0) :
    ad L ℚ x *ᵥ v = fun j => diagWeight L j x * v j := by
  funext j
  simp only [mulVec, dotProduct, ad_apply3, diagWeight]
  rw [Finset.sum_eq_single j]
  · intro p _ hp
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [offDiag_term_eq_zero L S hx i (Ne.symm hp), zero_mul]
  · simp

theorem diagWeight_eq_zero_of_mem {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {j : Fin n} (hj : j ∈ S) : diagWeight L j x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [((Fact.out : IsDiagonalCartanSupport L S).iff j).1 hj i hi]; simp
  · rw [hx i hi, zero_mul]

theorem diagWeight_single {i : Fin n} (j : Fin n) : diagWeight L j (Pi.single i 1) = L.c i j j := by
  simp [diagWeight, Pi.single_apply]

def cartanSub : LieSubalgebra ℚ (ConstLieAlgebra L) where
  carrier := {x | ∀ j ∉ S, (x : Fin n → ℚ) j = 0}
  add_mem' {x y} hx hy j hj := by
    show (x : Fin n → ℚ) j + (y : Fin n → ℚ) j = 0
    rw [hx j hj, hy j hj, add_zero]
  zero_mem' j _ := rfl
  smul_mem' a x hx j hj := by
    show a * (x : Fin n → ℚ) j = 0
    rw [hx j hj, mul_zero]
  lie_mem' {x y} hx hy j hj := by
    have e := congrFun (ad_mulVec_of_supported L S x y hx) j
    refine e.trans ?_
    show diagWeight L j x * (y : Fin n → ℚ) j = 0
    rw [hy j hj, mul_zero]

theorem mem_cartanSub (x : ConstLieAlgebra L) : x ∈ cartanSub L S ↔ ∀ j ∉ S, (x : Fin n → ℚ) j = 0 := Iff.rfl

theorem stdBasis_mem_cartanSub {i : Fin n} (hi : i ∈ S) : stdBasis2 L i ∈ cartanSub L S := by
  intro j hj
  rw [stdBasis_apply, Pi.single_apply, if_neg (fun h : j = i => hj (by rw [h]; exact hi))]

theorem cartanSub_bracket_eq_zero (x y : ConstLieAlgebra L) (hx : x ∈ cartanSub L S) (hy : y ∈ cartanSub L S) : ⁅x, y⁆ = 0 := by
  show (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) = 0
  funext j
  have e := congrFun (ad_mulVec_of_supported L S x y hx) j
  refine e.trans ?_
  show diagWeight L j x * (y : Fin n → ℚ) j = 0
  by_cases hj : j ∈ S
  · rw [diagWeight_eq_zero_of_mem L S hx hj, zero_mul]
  · rw [hy j hj, mul_zero]

instance cartanSub_isLieAbelian : IsLieAbelian (cartanSub L S) := by
  constructor
  intro x y
  apply Subtype.ext
  exact cartanSub_bracket_eq_zero L S x y x.2 y.2

instance cartanSub_isCartan : (cartanSub L S).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    intro j hj
    have hNonzero : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : IsDiagonalCartanSupport L S).iff j).2 h)
    push_neg at hNonzero
    obtain ⟨i, hi, hc⟩ := hNonzero
    have hm := stdBasis_mem_cartanSub L S hi
    have h1 : ⁅stdBasis2 L i, x⁆ ∈ cartanSub L S := by
      first
        | exact hx _ hm
        | (rw [← lie_skew]; exact neg_mem (hx _ hm))
    have h2 : (ad L ℚ (stdBasis2 L i) *ᵥ (x : Fin n → ℚ)) j = 0 := h1 j hj
    have e := congrFun (ad_mulVec_of_supported L S (stdBasis2 L i) x hm) j
    have h3 : diagWeight L j (stdBasis2 L i) * (x : Fin n → ℚ) j = 0 := e.symm.trans h2
    have e2 : diagWeight L j (stdBasis2 L i) = L.c i j j := by rw [stdBasis_apply]; exact diagWeight_single L j
    rw [e2] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hc)

theorem ext_coord (u v : ConstLieAlgebra L) (h : ∀ k, (u : Fin n → ℚ) k = (v : Fin n → ℚ) k) : u = v := funext h

theorem toEnd_cartan_apply (x : cartanSub L S) (v : ConstLieAlgebra L) (k : Fin n) :
    (LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x v : Fin n → ℚ) k = diagWeight L k (x : ConstLieAlgebra L) * (v : Fin n → ℚ) k :=
  congrFun (ad_mulVec_of_supported L S (x : ConstLieAlgebra L) v x.2) k

theorem toEnd_sub_stdBasis_eq_zero (x : cartanSub L S) (j : Fin n) :
    (LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x - diagWeight L j (x : ConstLieAlgebra L) • 1) (stdBasis2 L j) = 0 := by
  apply ext_coord; intro k
  have e := toEnd_cartan_apply L S x (stdBasis2 L j) k
  have e2 : ((LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x - diagWeight L j (x : ConstLieAlgebra L) • 1) (stdBasis2 L j) : Fin n → ℚ) k =
      (LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x (stdBasis2 L j) : Fin n → ℚ) k -
        diagWeight L j (x : ConstLieAlgebra L) * (stdBasis2 L j : Fin n → ℚ) k := rfl
  rw [e2, e, stdBasis_apply]
  by_cases hk : k = j
  · subst hk; rw [sub_self]; rfl
  · simp [Pi.single_apply, hk]
    rfl

instance cartanSub_triangularizable : LieModule.IsTriangularizable ℚ (cartanSub L S) (ConstLieAlgebra L) := by
  constructor
  intro x
  rw [eq_top_iff]
  intro v _
  rw [← (stdBasis2 L).sum_repr v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (diagWeight L j (x : ConstLieAlgebra L)) ?_
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by rw [pow_one]; exact toEnd_sub_stdBasis_eq_zero L S x j⟩

end
end PureShimura2.FiniteGrowthAlgebra

namespace PureShimura2.FiniteGrowthAlgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice2 n) (S : Set (Fin n)) [Fact (IsDiagonalCartanSupport L S)]

theorem pow_toEnd_sub_apply (x : cartanSub L S) (c : ℚ) (j : Fin n) (k : ℕ) (v : ConstLieAlgebra L) :
    (((LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x - c • 1) ^ k) v : Fin n → ℚ) j =
      (diagWeight L j (x : ConstLieAlgebra L) - c) ^ k * (v : Fin n → ℚ) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have e2 : ((LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x - c • 1)
        (((LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x - c • 1) ^ k) v) : Fin n → ℚ) j =
        (LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x
          (((LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x - c • 1) ^ k) v) : Fin n → ℚ) j -
        c * ((((LieModule.toEnd ℚ (cartanSub L S) (ConstLieAlgebra L) x - c • 1) ^ k) v : ConstLieAlgebra L) : Fin n → ℚ) j := rfl
    rw [e2, toEnd_cartan_apply, ih, pow_succ]
    ring

theorem weight_eq_diagWeight (χ : cartanSub L S → ℚ) (v : ConstLieAlgebra L) (hWitness : v ∈ LieModule.genWeightSpace (ConstLieAlgebra L) χ)
    (j : Fin n) (hj : (v : Fin n → ℚ) j ≠ 0) (x : cartanSub L S) : χ x = diagWeight L j (x : ConstLieAlgebra L) := by
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace _ _ _).1 hWitness x
  have h := pow_toEnd_sub_apply L S x (χ x) j k v
  rw [hk] at h
  have h0 : (diagWeight L j (x : ConstLieAlgebra L) - χ x) ^ k * (v : Fin n → ℚ) j = 0 := h.symm
  by_contra hNonzero
  exact (mul_ne_zero (pow_ne_zero k (sub_ne_zero.2 (Ne.symm hNonzero))) hj) h0

end
end PureShimura2.FiniteGrowthAlgebra

namespace PureShimura2.FiniteGrowthAlgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice2 n) (S : Set (Fin n)) [Fact (IsDiagonalCartanSupport L S)]

theorem stdBasis_mem_genWeightSpace (j : Fin n) :
    stdBasis2 L j ∈ LieModule.genWeightSpace (ConstLieAlgebra L) (fun x : cartanSub L S => diagWeight L j (x : ConstLieAlgebra L)) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  exact ⟨1, by rw [pow_one]; exact toEnd_sub_stdBasis_eq_zero L S x j⟩

theorem stdBasis_ne_zero (j : Fin n) : stdBasis2 L j ≠ 0 := (stdBasis2 L).ne_zero j

def coordWeight6 (j : Fin n) : LieModule.Weight ℚ (cartanSub L S) (ConstLieAlgebra L) :=
  ⟨fun x => diagWeight L j (x : ConstLieAlgebra L), fun h => by
    have := stdBasis_mem_genWeightSpace L S j
    rw [h, LieSubmodule.mem_bot] at this
    exact stdBasis_ne_zero L j this⟩

theorem coordWeight_apply (j : Fin n) (x : cartanSub L S) : coordWeight6 L S j x = diagWeight L j (x : ConstLieAlgebra L) := rfl

theorem coordWeight_isNonZero (j : Fin n) (hj : j ∉ S) : (coordWeight6 L S j).IsNonZero := by
  intro hz
  have hNonzero : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : IsDiagonalCartanSupport L S).iff j).2 h)
  push_neg at hNonzero
  obtain ⟨i, hi, hc⟩ := hNonzero
  have h1 := congrFun hz ⟨stdBasis2 L i, stdBasis_mem_cartanSub L S hi⟩
  have h2 : diagWeight L j (stdBasis2 L i) = 0 := h1
  have e : diagWeight L j (stdBasis2 L i) = L.c i j j := by rw [stdBasis_apply]; exact diagWeight_single L j
  rw [e] at h2
  exact hc (by exact_mod_cast h2)

theorem coordWeight_mem_root (j : Fin n) (hj : j ∉ S) : coordWeight6 L S j ∈ (cartanSub L S).root := by
  simpa [LieSubalgebra.root] using coordWeight_isNonZero L S j hj

theorem exists_coord_of_nonzero_weight (ρ : LieModule.Weight ℚ (cartanSub L S) (ConstLieAlgebra L)) (hρ : ρ.IsNonZero) :
    ∃ j, j ∉ S ∧ ∀ x, ρ x = diagWeight L j (x : ConstLieAlgebra L) := by
  have hex : ∃ v ∈ LieModule.genWeightSpace (ConstLieAlgebra L) ρ, v ≠ 0 := by
    by_contra h
    push_neg at h
    exact LieModule.Weight.genWeightSpace_ne_bot _ ρ ((LieSubmodule.eq_bot_iff _).2 h)
  obtain ⟨v, hWitness, hvSpec⟩ := hex
  have : ∃ j, (v : Fin n → ℚ) j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hvSpec (funext h)
  obtain ⟨j, hj⟩ := this
  have hx := weight_eq_diagWeight L S ρ v hWitness j hj
  refine ⟨j, fun hEq => hρ ?_, hx⟩
  funext x
  rw [hx]
  exact diagWeight_eq_zero_of_mem L S x.2 hEq

theorem eq_of_diagWeight_eq [Fact ((killingMatrix2 L ℚ).det ≠ 0)] (i j : Fin n) (hi : i ∉ S)
    (hij : ∀ x : cartanSub L S, diagWeight L i (x : ConstLieAlgebra L) = diagWeight L j (x : ConstLieAlgebra L)) : i = j := by
  have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one (coordWeight6 L S i) (coordWeight_isNonZero L S i hi)
  have hStdBasisMem : stdBasis2 L i ∈ LieAlgebra.rootSpace (cartanSub L S) (coordWeight6 L S i) := stdBasis_mem_genWeightSpace L S i
  have hRootMem : stdBasis2 L j ∈ LieAlgebra.rootSpace (cartanSub L S) (coordWeight6 L S i) := by
    have := stdBasis_mem_genWeightSpace L S j
    have e : (fun x : cartanSub L S => diagWeight L j (x : ConstLieAlgebra L)) = (coordWeight6 L S i : cartanSub L S → ℚ) :=
      funext fun x => (hij x).symm
    rw [e] at this
    exact this
  have nz : (⟨stdBasis2 L i, hStdBasisMem⟩ : LieAlgebra.rootSpace (cartanSub L S) (coordWeight6 L S i)) ≠ 0 := fun h =>
    stdBasis_ne_zero L i (congrArg (fun w : LieAlgebra.rootSpace (cartanSub L S) (coordWeight6 L S i) => (w : ConstLieAlgebra L)) h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 h1 ⟨stdBasis2 L j, hRootMem⟩
  have h3 : c * (stdBasis2 L i : Fin n → ℚ) j = (stdBasis2 L j : Fin n → ℚ) j :=
    congrArg (fun w : LieAlgebra.rootSpace (cartanSub L S) (coordWeight6 L S i) => ((w : ConstLieAlgebra L) : Fin n → ℚ) j) hc
  rw [stdBasis_apply, stdBasis_apply] at h3
  by_contra hNonzero
  simp [Pi.single_apply, Ne.symm hNonzero] at h3

end
end PureShimura2.FiniteGrowthAlgebra

namespace PureShimura2.FiniteGrowthAlgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice2 n) (S : Set (Fin n)) [Fact (IsDiagonalCartanSupport L S)] [Fact ((killingMatrix2 L ℚ).det ≠ 0)]

abbrev rootSys := LieAlgebra.IsKilling.rootSystem (cartanSub L S)

variable (b : (rootSys L S).Base)

theorem base_roots_linearIndependent : LinearIndependent ℚ (fun i : b.support => (rootSys L S).root i) := b.linearIndepOn_root

theorem toLinear_eq_zero_of_zero_weight (χ : LieModule.Weight ℚ (cartanSub L S) (ConstLieAlgebra L)) (hχ : ¬ χ.IsNonZero) :
    χ.toLinear = 0 :=
  LinearMap.ext fun x => by
    rw [LieModule.Weight.toLinear_apply]
    exact congrFun (not_not.1 hχ) x

theorem base_roots_span_top : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : b.support => (rootSys L S).root i)) := by
  rw [← LieAlgebra.IsKilling.span_weight_eq_top (H := cartanSub L S), Submodule.span_le]
  rintro _ ⟨χ, rfl⟩
  have hClosureInd : ∀ φ ∈ AddSubmonoid.closure ((rootSys L S).root '' ↑b.support),
      φ ∈ Submodule.span ℚ (Set.range (fun i : b.support => (rootSys L S).root i)) := by
    intro φ hφ
    refine (AddSubmonoid.closure_le (S := (Submodule.span ℚ
      (Set.range (fun i : b.support => (rootSys L S).root i))).toAddSubmonoid)).2 ?_ hφ
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  by_cases hχ : χ.IsNonZero
  · have hm : χ ∈ (cartanSub L S).root := by simpa [LieSubalgebra.root] using hχ
    have e : (rootSys L S).root ⟨χ, hm⟩ = χ.toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨χ, hm⟩ with h | h
    · rw [e] at h; exact hClosureInd _ h
    · rw [e] at h
      have := Submodule.neg_mem _ (hClosureInd _ h)
      rwa [neg_neg] at this
  · rw [SetLike.mem_coe, toLinear_eq_zero_of_zero_weight L S χ hχ]
    exact Submodule.zero_mem _

def simpleRootBasis : Module.Basis b.support ℚ (Module.Dual ℚ (cartanSub L S)) :=
  Module.Basis.mk (base_roots_linearIndependent L S b) (base_roots_span_top L S b)

theorem simpleRootBasis_apply (i : b.support) : simpleRootBasis L S b i = (rootSys L S).root i :=
  Module.Basis.mk_apply _ _ _

theorem repr_nat_of_mem_closure (φ : Module.Dual ℚ (cartanSub L S)) (hφ : φ ∈ AddSubmonoid.closure ((rootSys L S).root '' ↑b.support))
    (k : b.support) : ∃ m : ℕ, (simpleRootBasis L S b).repr φ k = m := by
  classical
  induction hφ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [← simpleRootBasis_apply L S b ⟨i, hi⟩, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, Finsupp.add_apply, ha, hc]; push_cast; ring⟩

theorem coordWeight_repr_sign (j : Fin n) :
    (∀ k, ∃ m : ℕ, (simpleRootBasis L S b).repr (coordWeight6 L S j).toLinear k = m) ∨
      (∀ k, ∃ m : ℕ, (simpleRootBasis L S b).repr (coordWeight6 L S j).toLinear k = -m) := by
  by_cases hj : j ∈ S
  · have h0 : (coordWeight6 L S j).toLinear = 0 := LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact diagWeight_eq_zero_of_mem L S x.2 hj
    left
    intro k
    exact ⟨0, by rw [h0]; simp⟩
  · have e : (rootSys L S).root ⟨coordWeight6 L S j, coordWeight_mem_root L S j hj⟩ = (coordWeight6 L S j).toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨coordWeight6 L S j, coordWeight_mem_root L S j hj⟩ with h | h
    · rw [e] at h
      exact Or.inl (repr_nat_of_mem_closure L S b _ h)
    · rw [e] at h
      right
      intro k
      obtain ⟨m, hm⟩ := repr_nat_of_mem_closure L S b _ h k
      refine ⟨m, ?_⟩
      rw [map_neg, Finsupp.neg_apply] at hm
      linarith

end
end PureShimura2.FiniteGrowthAlgebra

namespace PureShimura2.FiniteGrowthAlgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice2 n) (S : Set (Fin n)) [Fact (IsDiagonalCartanSupport L S)]

theorem diag_add_of_structConst_ne_zero {m : Fin n} (hm : m ∈ S) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    L.c m k k = L.c m i i + L.c m j j := by
  have hd := (Fact.out : IsDiagonalCartanSupport L S).diag m hm
  have hj : (L.c m * L.c i - L.c i * L.c m) k j = (∑ p, L.c m p i • L.c p) k j := by rw [L.jac m i]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply] at hj
  simp only [Matrix.smul_apply, smul_eq_mul] at hj
  have e1 : ∑ p, L.c m k p * L.c i p j = L.c m k k * L.c i k j :=
    Finset.sum_eq_single k (fun p _ hp => by rw [hd (Ne.symm hp), zero_mul]) (by simp)
  have e2 : ∑ p, L.c i k p * L.c m p j = L.c i k j * L.c m j j :=
    Finset.sum_eq_single j (fun p _ hp => by rw [hd hp, mul_zero]) (by simp)
  have hSumCollapse : ∑ p, L.c m p i * L.c p k j = L.c m i i * L.c i k j :=
    Finset.sum_eq_single i (fun p _ hp => by rw [hd hp, zero_mul]) (by simp)
  rw [e1, e2, hSumCollapse] at hj
  have h2 : L.c i k j * (L.c m k k - L.c m j j - L.c m i i) = 0 := by linear_combination hj
  have h3 := (mul_eq_zero.1 h2).resolve_left h
  linarith

theorem diagWeight_add_of_structConst {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    diagWeight L k x = diagWeight L i x + diagWeight L j x := by
  simp only [diagWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ S
  · rw [diag_add_of_structConst_ne_zero L S hm h]; push_cast; ring
  · rw [hx m hm]; ring

def cartanEquivCoords [DecidablePred (· ∈ S)] : cartanSub L S ≃ₗ[ℚ] ({i // i ∈ S} → ℚ) where
  toFun h i := ((h : ConstLieAlgebra L) : Fin n → ℚ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0 : Fin n → ℚ), fun j hj => by
    show (if hj : j ∈ S then v ⟨j, hj⟩ else 0) = 0
    rw [dif_neg hj]⟩
  left_inv h := by
    apply Subtype.ext
    apply ext_coord
    intro j
    show (if hj : j ∈ S then ((h : ConstLieAlgebra L) : Fin n → ℚ) j else 0) = ((h : ConstLieAlgebra L) : Fin n → ℚ) j
    split_ifs with hj
    · rfl
    · exact (h.2 j hj).symm
  right_inv v := by
    funext i
    show (if hj : i.1 ∈ S then v ⟨i.1, hj⟩ else 0) = v i
    rw [dif_pos i.2]

theorem finrank_cartanSub [DecidablePred (· ∈ S)] :
    Module.finrank ℚ (cartanSub L S) = (Finset.univ.filter (· ∈ S)).card := by
  rw [(cartanEquivCoords L S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end
end PureShimura2.FiniteGrowthAlgebra

namespace PureShimura2.FiniteGrowthAlgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : LieLattice2 n) (S : Set (Fin n)) [Fact (IsDiagonalCartanSupport L S)] [Fact ((killingMatrix2 L ℚ).det ≠ 0)]
  (b : (rootSys L S).Base)

def baseRank : ℕ := Fintype.card b.support

def baseIndexEquiv : Fin (baseRank L S b) ≃ b.support := (Fintype.equivFin b.support).symm

def intWeight2 (j : Fin n) (k : Fin (baseRank L S b)) : ℤ :=
  ⌊(simpleRootBasis L S b).repr (coordWeight6 L S j).toLinear (baseIndexEquiv L S b k)⌋

theorem intWeight_cast (j : Fin n) (k : Fin (baseRank L S b)) :
    (intWeight2 L S b j k : ℚ) = (simpleRootBasis L S b).repr (coordWeight6 L S j).toLinear (baseIndexEquiv L S b k) := by
  rcases coordWeight_repr_sign L S b j with h | h
  · obtain ⟨m, hm⟩ := h (baseIndexEquiv L S b k)
    rw [intWeight2, hm]
    simp
  · obtain ⟨m, hm⟩ := h (baseIndexEquiv L S b k)
    have e : (-(m : ℚ)) = ((-(m : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [intWeight2, hm, e, Int.floor_intCast]

theorem toLinear_eq_of_intWeight_eq (i j : Fin n) (h : intWeight2 L S b i = intWeight2 L S b j) :
    (coordWeight6 L S i).toLinear = (coordWeight6 L S j).toLinear := by
  apply (simpleRootBasis L S b).repr.injective
  ext k
  obtain ⟨k', rfl⟩ := (baseIndexEquiv L S b).surjective k
  rw [← intWeight_cast, ← intWeight_cast, h]

theorem toLinear_eq_zero_iff (j : Fin n) : (coordWeight6 L S j).toLinear = 0 ↔ j ∈ S := by
  constructor
  · intro h
    refine ((Fact.out : IsDiagonalCartanSupport L S).iff j).2 fun m hm => ?_
    have h1 := LinearMap.congr_fun h ⟨stdBasis2 L m, stdBasis_mem_cartanSub L S hm⟩
    rw [LieModule.Weight.toLinear_apply] at h1
    have h2 : diagWeight L j (stdBasis2 L m) = 0 := h1
    have e : diagWeight L j (stdBasis2 L m) = L.c m j j := by rw [stdBasis_apply]; exact diagWeight_single L j
    rw [e] at h2
    exact_mod_cast h2
  · intro hj
    exact LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact diagWeight_eq_zero_of_mem L S x.2 hj

theorem intWeight_eq_zero_iff (j : Fin n) : intWeight2 L S b j = 0 ↔ j ∈ S := by
  rw [← toLinear_eq_zero_iff L S j]
  constructor
  · intro h
    apply (simpleRootBasis L S b).repr.injective
    ext k
    obtain ⟨k', rfl⟩ := (baseIndexEquiv L S b).surjective k
    rw [← intWeight_cast, h]
    simp
  · intro h
    funext k
    have := intWeight_cast L S b j k
    rw [h, map_zero, Finsupp.zero_apply] at this
    rw [Pi.zero_apply]
    exact_mod_cast this

def rootGradingOfBase : Transfer4.WeightedLieData n (baseRank L S b) where
  L := L
  wt := intWeight2 L S b
  inducedMap i j k h := by
    funext k'
    have e : (coordWeight6 L S k).toLinear = (coordWeight6 L S i).toLinear + (coordWeight6 L S j).toLinear :=
      LinearMap.ext fun x => by
        rw [LinearMap.add_apply, LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply,
          LieModule.Weight.toLinear_apply]
        exact diagWeight_add_of_structConst L S x.2 h
    have := intWeight_cast L S b k k'
    rw [e, map_add, Finsupp.add_apply, ← intWeight_cast, ← intWeight_cast] at this
    rw [Pi.add_apply]
    exact_mod_cast this
  one i j h hNonzero := by
    have hi : i ∉ S := fun hi => hNonzero ((intWeight_eq_zero_iff L S b i).2 hi)
    refine eq_of_diagWeight_eq L S i j hi fun x => ?_
    have := LinearMap.congr_fun (toLinear_eq_of_intWeight_eq L S b i j h) x
    rw [LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply] at this
    exact this
  isCartan i j h := by
    have hi : i ∈ S := (intWeight_eq_zero_iff L S b i).1 h
    have hd := (Fact.out : IsDiagonalCartanSupport L S).diag i hi
    rw [Submodule.mem_span_singleton]
    refine ⟨L.c i j j, ?_⟩
    funext a
    rw [ad_single]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply, Matrix.map_apply, Int.cast_id]
    by_cases ha : a = j
    · subst ha; simp
    · simp [ha, hd ha]

theorem std_rootGradingOfBase (hc : ∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) : Std (rootGradingOfBase L S b) where
  killingMatrix2 := (Fact.out : (killingMatrix2 L ℚ).det ≠ 0)
  ResidueVector i hi := by
    have e : ad (rootGradingOfBase L S b).L ℤ (Pi.single i 1) = L.c i := by
      show ad L ℤ (Pi.single i 1) = L.c i
      rw [ad_single]
      ext a c
      simp
    rw [e]
    rcases hc i with hd | h3
    · have h0 : L.c i = 0 := by
        ext a c
        rw [Matrix.zero_apply]
        by_cases hac : a = c
        · subst hac
          by_contra hNonzero
          apply hi
          have hg := (rootGradingOfBase L S b).inducedMap i a a hNonzero
          funext k
          have := congrFun hg k
          rw [Pi.add_apply] at this
          rw [Pi.zero_apply]
          linarith
        · exact hd hac
      rw [h0]
      simp
    · exact h3
  base := by
    classical
    refine ⟨fun k => ?_, fun i => ?_⟩
    · set ρ := baseIndexEquiv L S b k with hρ
      have hnz : (ρ.1.1).IsNonZero := (Finset.mem_filter.1 ρ.1.2).2
      obtain ⟨j, _, hj⟩ := exists_coord_of_nonzero_weight L S ρ.1.1 hnz
      refine ⟨j, ?_⟩
      have e : (coordWeight6 L S j).toLinear = simpleRootBasis L S b ρ := by
        rw [simpleRootBasis_apply]
        exact LinearMap.ext fun x => by
          rw [LieModule.Weight.toLinear_apply]
          exact (hj x).symm
      funext k'
      have := intWeight_cast L S b j k'
      rw [e, Module.Basis.repr_self, Finsupp.single_apply] at this
      show intWeight2 L S b j k' = (Pi.single k (1 : ℤ) : Fin (baseRank L S b) → ℤ) k'
      rw [Pi.single_apply]
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl] at this
        rw [if_pos rfl]
        exact_mod_cast this
      · rw [if_neg (fun h => hk ((baseIndexEquiv L S b).injective h).symm)] at this
        rw [if_neg hk]
        exact_mod_cast this
    · rcases coordWeight_repr_sign L S b i with h | h
      · left
        intro k
        obtain ⟨m, hm⟩ := h (baseIndexEquiv L S b k)
        have h2 : (intWeight2 L S b i k : ℚ) = m := (intWeight_cast L S b i k).trans hm
        have h3 : (0 : ℚ) ≤ intWeight2 L S b i k := h2 ▸ Nat.cast_nonneg m
        show (0 : ℤ) ≤ intWeight2 L S b i k
        exact_mod_cast h3
      · right
        intro k
        obtain ⟨m, hm⟩ := h (baseIndexEquiv L S b k)
        have h2 : (intWeight2 L S b i k : ℚ) = -m := (intWeight_cast L S b i k).trans hm
        have h3 : (intWeight2 L S b i k : ℚ) ≤ 0 := by rw [h2]; exact neg_nonpos.2 (Nat.cast_nonneg m)
        show intWeight2 L S b i k ≤ (0 : ℤ)
        exact_mod_cast h3
  rank := by
    classical
    have hcard : ∀ (p : Fin n → Prop) [DecidablePred p], (∀ i, p i ↔ i ∈ S) →
        (Finset.univ.filter p).card = baseRank L S b := by
      intro p _ hp
      rw [Finset.filter_congr (q := (· ∈ S)) (fun i _ => hp i), ← finrank_cartanSub L S,
        ← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (simpleRootBasis L S b)]
      rfl
    exact hcard _ (intWeight_eq_zero_iff L S b)

end

theorem exists_std_root_grading : ExistsStdRootGrading := by
  intro n L hS hk hc
  obtain ⟨S, hdiag, hiff⟩ := hS
  haveI : Fact (IsDiagonalCartanSupport L S) := ⟨⟨hdiag, hiff⟩⟩
  haveI : Fact ((killingMatrix2 L ℚ).det ≠ 0) := ⟨hk⟩
  obtain ⟨b⟩ := RootPairing.nonempty_base (rootSys L S)
  exact ⟨baseRank L S b, rootGradingOfBase L S b, rfl, std_rootGradingOfBase L S b hc⟩

end PureShimura2.FiniteGrowthAlgebra
