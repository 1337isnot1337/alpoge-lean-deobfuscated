/- Reading edition
Defines Kronecker tensor powers of matrices and their derivation action, then relates
maximal minors, exponentials, and idempotent factorizations to these tensor constructions.
-/

import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G
open Matrix Complex Filter Topology Metric

section
variable {R : Type} [CommRing R] {κ a b c : Type} [Fintype κ] [DecidableEq κ]
def tau2 (G : κ → Matrix a b R) : Matrix (κ → a) (κ → b) R := of fun I J => ∏ l, G l (I l) (J l)
theorem tau_mul_tau [Fintype b] (G : κ → Matrix a b R) (H : κ → Matrix b c R) : tau2 G * tau2 H = tau2 fun l => G l * H l := by
  ext I J
  simp only [tau2, mul_apply, of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
variable (κ) in
def rho2 (g : Matrix a b R) : Matrix (κ → a) (κ → b) R := tau2 fun _ => g
theorem tensorPow_mul2 [Fintype b] (g : Matrix a b R) (h : Matrix b c R) : rho2 κ (g * h) = rho2 κ g * rho2 κ h := (tau_mul_tau _ _).symm
theorem rho_one [DecidableEq a] : rho2 κ (1 : Matrix a a R) = 1 := by
  ext I J
  simp only [rho2, tau2, of_apply, one_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left,
    Finset.prod_const_one, funext_iff]
omit [DecidableEq κ] in
theorem map_rho2 {S : Type} [CommRing S] (f : R →+* S) (g : Matrix a b R) : (rho2 κ g).map f = rho2 κ (g.map f) := by
  ext I J
  simp only [rho2, tau2, map_apply, of_apply, map_prod]
variable [DecidableEq a]
theorem tensor_update_apply (g x : Matrix a b R) (l : κ) (I J) : tau2 (Function.update (fun _ => g) l x) I J =
    (∏ j ∈ Finset.univ.erase l, g (I j) (J j)) * x (I l) (J l) := by
  rw [tau2, of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), Function.update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
variable (κ) in
def tensorDerivation : Matrix a a R →ₗ[R] Matrix (κ → a) (κ → a) R where
  toFun x := ∑ l, tau2 (Function.update (fun _ => 1) l x)
  map_add' x y := by ext I J; simp only [Matrix.sum_apply, Matrix.add_apply, tensor_update_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    ext I J
    simp only [Matrix.sum_apply, Matrix.smul_apply, tensor_update_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]
theorem tensorDerivation_map {S : Type} [CommRing S] (f : R →+* S) (x : Matrix a a R) : (tensorDerivation κ x).map f = tensorDerivation κ (x.map f) := by
  ext I J
  simp only [tensorDerivation, LinearMap.coe_mk, AddHom.coe_mk, map_apply, Matrix.sum_apply, tensor_update_apply, map_sum, map_mul, map_prod,
    one_apply, apply_ite f, map_one, map_zero]
variable [Fintype a]
theorem tensorDerivation_mul_tensorPow (x g : Matrix a a R) : tensorDerivation κ x * rho2 κ g = ∑ l, tau2 (Function.update (fun _ => g) l (x * g)) := by
  simp only [tensorDerivation, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_mul, rho2, tau_mul_tau]
  refine Finset.sum_congr rfl fun l _ => congrArg tau2 (funext fun j => ?_)
  by_cases h : j = l <;> simp [h]
theorem tensorPow_mul_derivation_comm {x x' g : Matrix a a R} (h : g * x = x' * g) : rho2 κ g * tensorDerivation κ x = tensorDerivation κ x' * rho2 κ g := by
  rw [tensorDerivation_mul_tensorPow, ← h]
  simp only [tensorDerivation, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, rho2, tau_mul_tau]
  refine Finset.sum_congr rfl fun l _ => congrArg tau2 (funext fun j => ?_)
  by_cases h : j = l <;> simp [h]
def minorDet2 (A : Matrix κ b R) (I : κ → b) : R := (A.submatrix id I).det
omit [DecidableEq a] in
theorem minors_vecMul_tensor (A : Matrix κ a R) (G : κ → Matrix a b R) (J : κ → b) :
    (minorDet2 A ᵥ* tau2 G) J = (of fun k l => (A * G l) k (J l)).det := by
  simp only [vecMul, dotProduct, minorDet2, det_apply', tau2, of_apply, submatrix_apply, id, Finset.sum_mul, mul_apply, mul_assoc,
    ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
omit [DecidableEq a] in
theorem minors_vecMul_tensorPow (A : Matrix κ a R) (g : Matrix a b R) : minorDet2 A ᵥ* rho2 κ g = minorDet2 (A * g) := funext fun J => minors_vecMul_tensor A _ J
theorem minors_vecMul_derivation {A : Matrix κ a R} {x : Matrix a a R} {C : Matrix κ κ R} (h : A * x = C * A) :
    minorDet2 A ᵥ* tensorDerivation κ x = C.trace • minorDet2 A := by
  funext J
  have h1 : ∀ l, (minorDet2 A ᵥ* tau2 (Function.update (fun _ => 1) l x)) J =
      (adjugate (A.submatrix id J) * (C * A.submatrix id J)) l l := fun l => by
    rw [minors_vecMul_tensor]
    refine Eq.trans ?_ (congrFun (cramer_eq_adjugate_mulVec (A.submatrix id J) fun k => (C * A) k (J l)) l)
    rw [cramer_apply]
    congr 1
    ext k j
    by_cases hj : j = l <;> simp [hj, updateCol_apply, h]
  simp only [tensorDerivation, LinearMap.coe_mk, AddHom.coe_mk, vecMul_sum, Finset.sum_apply, h1]
  change trace _ = _
  rw [trace_mul_comm, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, mul_comm]
  rfl
end

section
variable {κ a : Type} [Fintype κ] [DecidableEq κ] [Fintype a] [DecidableEq a]
open NormedSpace in
theorem hasDerivAt_exp_smul_entry (x : Matrix a a ℝ) (t : ℝ) (i j : a) :
    HasDerivAt (fun s : ℝ => exp (s • x) i j) ((x * exp (t • x)) i j) t := by
  open scoped Matrix.Norms.Operator in
  exact (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' x t)

theorem vecMul_tensorPow_exp_of_eigen {w : (κ → a) → ℝ} {x : Matrix a a ℝ} {c : ℝ} (h : w ᵥ* tensorDerivation κ x = c • w) :
    w ᵥ* rho2 κ (NormedSpace.exp x) = Real.exp c • w := by
  funext J
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (w ᵥ* rho2 κ (NormedSpace.exp (s • x))) J)
      (c * (w ᵥ* rho2 κ (NormedSpace.exp (t • x))) J) t := fun t => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun I _ => (HasDerivAt.fun_finset_prod (u := Finset.univ)
      fun l _ => hasDerivAt_exp_smul_entry x t (I l) (J l)).const_mul (w I)
    refine this.congr_deriv ?_
    change _ = (c • (w ᵥ* rho2 κ (NormedSpace.exp (t • x)))) J
    rw [← smul_vecMul, ← h, vecMul_vecMul, tensorDerivation_mul_tensorPow]
    simp only [vecMul, dotProduct, Matrix.sum_apply, tensor_update_apply, smul_eq_mul]
  have h2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-c * s) * (w ᵥ* rho2 κ (NormedSpace.exp (s • x))) J) 0 t :=
    fun t => (((hasDerivAt_id t).const_mul (-c)).exp.fun_mul (h1 t)).congr_deriv (by simp only [id]; ring)
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) 1 0
  simp only [mul_one, one_smul, mul_zero, Real.exp_zero, zero_smul, NormedSpace.exp_zero, rho_one, vecMul_one,
    one_mul] at h3
  rw [Pi.smul_apply, ← h3, smul_eq_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem hasDerivAt_bilinear_exp_smul (x : Matrix a a ℝ) (u v : a → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u ⬝ᵥ NormedSpace.exp (s • x) *ᵥ v) (u ⬝ᵥ NormedSpace.exp (t • x) *ᵥ x *ᵥ v) t := by
  rw [mulVec_mulVec, ← (((Commute.refl x).smul_right t).exp_right).eq]
  exact HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ => (hasDerivAt_exp_smul_entry x t i j).mul_const _).const_mul _

theorem exp_mulVec_of_sq_nilpotent {x : Matrix a a ℝ} {v : a → ℝ} (h : x *ᵥ x *ᵥ v = 0) : NormedSpace.exp x *ᵥ v = v + x *ᵥ v := by
  refine dotProduct_eq _ _ fun u => ?_
  have k : ∀ f : ℝ → ℝ, (∀ t, HasDerivAt f 0 t) → ∀ t, f t = f 0 := fun f hf t =>
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) t 0
  have h1 := k _ fun t => (hasDerivAt_bilinear_exp_smul x u (x *ᵥ v) t).congr_deriv (by rw [h, mulVec_zero, dotProduct_zero])
  have h2 := k _ (fun t => ((hasDerivAt_bilinear_exp_smul x u v t).fun_sub ((hasDerivAt_id t).mul_const (u ⬝ᵥ x *ᵥ v))).congr_deriv
    (by rw [h1 t]; simp)) 1
  simp only [one_smul, id, one_mul, zero_smul, NormedSpace.exp_zero, one_mulVec, zero_mul, sub_zero] at h2
  rw [dotProduct_comm _ u, dotProduct_comm _ u, dotProduct_add, ← h2, sub_add_cancel]

theorem exists_integral_left_kernel_basis {ι : Type} (L : ι → Matrix a a ℤ) : ∃ (d : ℕ) (W : Matrix (Fin d) a ℤ), (∀ i, W * L i = 0) ∧
    Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
    ∀ w : a → ℂ, (∀ i, w ᵥ* (L i).map (Int.castRingHom ℂ) = 0) → ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨μ, f, -, hs, hi⟩ := exists_linearIndependent' ℂ
    fun (z : {z : a → ℤ // ∀ i, z ᵥ* L i = 0}) (k : a) => (z.1 k : ℂ)
  have := hi.finite
  let e := (Finite.equivFin μ).symm
  refine ⟨_, of fun k => (f (e k)).1, fun i => Matrix.ext fun k j => congrFun ((f (e k)).2 i) j,
    vecMul_injective_iff.2 (hi.comp e e.injective), fun w hw => ?_⟩
  suffices h : w ∈ LinearMap.range (Matrix.map (of fun k => (f (e k)).1) (Int.castRingHom ℂ)).vecMulLinear from
    h.imp fun _ => Eq.symm
  rw [range_vecMulLinear]
  change w ∈ Submodule.span ℂ (Set.range (((fun (z : {z : a → ℤ // ∀ i, z ᵥ* L i = 0}) (k : a) => (z.1 k : ℂ)) ∘ f) ∘ e))
  rw [e.surjective.range_comp, hs]
  let V := Submodule.span ℤ (Set.range w)
  have : Module.Finite ℤ V := Module.Finite.span_of_finite _ (Set.finite_range w)
  let β := Module.Free.chooseBasis ℤ V
  let w' : a → V := fun k => ⟨w k, Submodule.subset_span ⟨k, rfl⟩⟩
  have h1 : w = ∑ α, (β α : ℂ) • fun k => ((β.repr (w' k) α : ℤ) : ℂ) := funext fun k => by
    have := congrArg V.subtype (β.sum_repr (w' k))
    rw [map_sum] at this
    refine this.symm.trans ?_
    simp [mul_comm]
  rw [h1]
  refine sum_mem fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, fun i => funext fun j => ?_⟩, rfl⟩)
  have h2 : ∑ k, L i k j • w' k = 0 := Subtype.ext (by
    simpa [vecMul, dotProduct, mul_comm, w'] using congrFun (hw i) j)
  simpa [vecMul, dotProduct, mul_comm] using congrArg (fun v => β.repr v α) h2

theorem exists_idempotent_factorization (E : Matrix a a ℂ) (h : E * E = E) : ∃ (N : ℕ) (A : Matrix (Fin N) a ℂ) (B : Matrix a (Fin N) ℂ),
    B * A = E ∧ A * B = 1 ∧ ∀ M, (E * M * E + (1 - E)).det = (A * M * B).det := by
  let β := Module.finBasis ℂ (LinearMap.range E.mulVecLin)
  let π := Pi.basisFun ℂ a
  have h1 : LinearMap.toMatrix β π (Submodule.subtype _) * LinearMap.toMatrix π β E.mulVecLin.rangeRestrict = E := by
    rw [← LinearMap.toMatrix_comp, LinearMap.subtype_comp_codRestrict, LinearMap.toMatrix_eq_toMatrix',
      ← toLin'_apply', LinearMap.toMatrix'_toLin']
  have h2 : LinearMap.toMatrix π β E.mulVecLin.rangeRestrict * LinearMap.toMatrix β π (Submodule.subtype _) = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id β]
    congr 1
    ext1 ⟨_, v, rfl⟩
    exact Subtype.ext (by simp [h])
  refine ⟨_, _, _, h1, h2, fun M => ?_⟩
  generalize LinearMap.toMatrix β π (Submodule.subtype _) = B at h1 h2
  generalize LinearMap.toMatrix π β E.mulVecLin.rangeRestrict = A at h1 h2
  rw [show E * M * E + (1 - E) = 1 + B * ((A * M * B - 1) * A) by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc _ B, Matrix.mul_assoc A, ← Matrix.mul_assoc B A,
      h1, Matrix.mul_assoc]; abel,
    det_one_add_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one, add_sub_cancel]
end

end PureShimura2.EntrywiseAnalyticAt.G
