/- Reading edition
Establishes algebraic identities for reindexed Kronecker products of matrices, including
multiplicativity, traces, integer casts, positive definiteness, commutator formulas and a
bijective power basis decomposition.
-/

import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity.ThetaNormalization2
open Matrix
open scoped Kronecker
section
variable {n d : ℕ} {R : Type} [CommRing R] (A A' : Matrix (Fin n) (Fin n) R) (B B' : Matrix (Fin d) (Fin d) R) (v : (Fin d → R))
abbrev eq (n d : ℕ) : Fin (n * d) ≃ Fin n × Fin d := finProdFinEquiv.symm
def tensor2 : Matrix (Fin (n * d)) (Fin (n * d)) R := (A ⊗ₖ B).submatrix (eq n d) (eq n d)
def tensorColumn : Matrix (Fin (n * d)) (Fin n) R := of fun p j => A (eq n d p).1 j * v (eq n d p).2
def tensorRight2 : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin (n * d)) (Fin (n * d)) R :=
  ⟨⟨(tensor2 · B), fun _ _ => Matrix.ext fun _ _ => add_mul _ _ _⟩, fun _ _ => Matrix.ext fun _ _ => mul_assoc _ _ _⟩
theorem sum_finProdEquiv {M : Type} [AddCommMonoid M] (F : Fin n → Fin d → M) : ∑ p, F (eq n d p).1 (eq n d p).2 = ∑ i, ∑ k, F i k :=
  ((eq n d).sum_comp fun q => F q.1 q.2).trans (Fintype.sum_prod_type _)
theorem tensor_mul_tensor : tensor2 A B * tensor2 A' B' = tensor2 (A * A') (B * B') := by rw [tensor2, tensor2, tensor2, submatrix_mul_equiv, mul_kronecker_mul]
theorem tensor_one_one : tensor2 (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin d) (Fin d) R) = 1 := by rw [tensor2, one_kronecker_one, submatrix_one_equiv]
variable (n d) in
def identityTensorAlgHom : Matrix (Fin d) (Fin d) R →ₐ[R] Matrix (Fin (n * d)) (Fin (n * d)) R := .ofLinearMap ⟨⟨tensor2 1, fun _ _ => Matrix.ext fun _ _ => mul_add _ _ _⟩,
  fun _ _ => Matrix.ext fun _ _ => mul_left_comm _ _ _⟩ tensor_one_one fun a b => ((tensor_mul_tensor 1 1 a b).trans (congrArg (tensor2 · _) (mul_one 1))).symm
theorem sum_smul_tensor (a : (Fin n → R)) (b : (Fin d → R)) (A : Fin n → Matrix (Fin n) (Fin n) R) (B : Fin d → Matrix (Fin d) (Fin d) R) :
    ∑ i, ∑ k, (a i * b k) • tensor2 (A i) (B k) = tensor2 (∑ i, a i • A i) (∑ k, b k • B k) := Matrix.ext fun p q => by
  simp only [tensor2, Matrix.sum_apply, Matrix.smul_apply, submatrix_apply, kroneckerMap_apply, smul_eq_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem tensor_mul_valClosure : tensor2 A B * tensorColumn A' v = tensorColumn (A * A') (B *ᵥ v) := Matrix.ext fun p j =>
  (sum_finProdEquiv fun i k => A (eq n d p).1 i * B (eq n d p).2 k * (A' i j * v k)).trans
    ((Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _).trans (Finset.sum_mul_sum _ _ _ _).symm)
theorem valClosure_mul : tensorColumn A v * A' = tensorColumn (A * A') v := Matrix.ext fun _ _ => by
  simp only [tensorColumn, mul_apply, of_apply, Finset.sum_mul, mul_right_comm]
theorem valClosure_one_mulVec (x : (Fin n → R)) : tensorColumn 1 v *ᵥ x = fun p => x (eq n d p).1 * v (eq n d p).2 := funext fun p => by
  simp [tensorColumn, mulVec, dotProduct, one_apply, mul_comm]
theorem trace_tensor : (tensor2 A B).trace = A.trace * B.trace := (sum_finProdEquiv fun i k => A i i * B k k).trans (Finset.sum_mul_sum _ _ _ _).symm
theorem valClosure_map (u : (Fin d → ℤ)) : (tensorColumn (1 : Matrix (Fin n) (Fin n) ℤ) u).map (Int.cast : ℤ → R) = tensorColumn 1 fun k => (u k : R) := Matrix.ext fun p j =>
  (Int.cast_mul _ _).trans (congrArg (· * _) (congrFun₂ (Matrix.map_one (Int.cast : ℤ → R) Int.cast_zero Int.cast_one) (eq n d p).1 j))
theorem tensor_intCast (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin d) (Fin d) ℤ) : (tensor2 A B).map (Int.cast : ℤ → R) = tensor2 (A.map Int.cast) (B.map Int.cast) :=
  Matrix.ext fun _ _ => Int.cast_mul _ _
theorem neg_tensor_posDef {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin d) (Fin d) ℝ} (a : (-A).PosDef) (b : B.PosDef) : (-tensor2 A B).PosDef :=
  (congrArg PosDef (map_neg (tensorRight2 B) A)).mp ((a.kronecker b).submatrix (eq n d).injective)
theorem one_add_two_tensor_sq (A : Matrix (Fin n) (Fin n) ℝ) : 1 + (2 : ℝ) • tensor2 A (1 : Matrix (Fin d) (Fin d) ℝ) ^ 2 = tensor2 (1 + (2 : ℝ) • A ^ 2) 1 := by
  rw [sq, sq, tensor_mul_tensor, mul_one]
  exact ((map_add (tensorRight2 1) _ _).trans (congrArg₂ (· + ·) tensor_one_one (map_smul (tensorRight2 1) _ _))).symm
theorem sum_valClosure_smul_tensor {c : Fin n → Matrix (Fin n) (Fin n) ℤ} {μ : Fin d → Matrix (Fin d) (Fin d) ℤ} {u : (Fin d → ℤ)} (mulVec_eq_zero_of_det_ne_zero : ∑ k, u k • μ k = 1) (x : (Fin n → R)) :
    ∑ p, (tensorColumn 1 (fun k => (u k : R)) *ᵥ x) p • (tensor2 (c (eq n d p).1) (μ (eq n d p).2)).map (Int.cast : ℤ → R) =
      tensor2 (∑ i, x i • (c i).map (Int.cast : ℤ → R)) 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix mulVec_eq_zero_of_det_ne_zero
  simp only [map_sum, map_zsmul, map_one] at this
  simp only [← Int.cast_smul_eq_zsmul R] at this
  rw [valClosure_one_mulVec, ← this]
  simp only [tensor_intCast]
  exact (sum_finProdEquiv fun i k => (x i * u k) • tensor2 ((c i).map (Int.cast : ℤ → R)) ((μ k).map (Int.cast : ℤ → R))).trans (sum_smul_tensor _ _ _ _)
theorem tensor_struct_commutator {c : Fin n → Matrix (Fin n) (Fin n) ℤ} {μ : Fin d → Matrix (Fin d) (Fin d) ℤ} (jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k)
    (s1 : ∀ k l s, μ k s l = μ l s k) (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s) (i j k l) :
    tensor2 (c i) (μ k) * tensor2 (c j) (μ l) - tensor2 (c j) (μ l) * tensor2 (c i) (μ k) =
      ∑ r, (c i (eq n d r).1 j * μ k (eq n d r).2 l) • tensor2 (c (eq n d r).1) (μ (eq n d r).2) := by
  rw [sum_finProdEquiv fun a b => (c i a j * μ k b l) • tensor2 (c a) (μ b), sum_smul_tensor, ← jac, tensor_mul_tensor, tensor_mul_tensor, s2 l, s2 k]
  simp only [s1 l k]
  exact (map_sub (tensorRight2 _) _ _).symm
theorem tensor_one_commutes_sum {c : Fin n → Matrix (Fin n) (Fin n) ℤ} {μ : Fin d → Matrix (Fin d) (Fin d) ℤ} {w : Matrix (Fin d) (Fin d) ℤ} (hCommute26 : ∀ k, w * μ k = μ k * w) (x : (Fin (n * d) → ℤ)) :
    tensor2 1 w * ∑ p, x p • tensor2 (c (eq n d p).1) (μ (eq n d p).2) = (∑ p, x p • tensor2 (c (eq n d p).1) (μ (eq n d p).2)) * tensor2 1 w := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, tensor_mul_tensor, hCommute26, one_mul, mul_one]
theorem tensor_power_basis_bijective {w : Matrix (Fin d) (Fin d) ℤ} {u : (Fin d → ℤ)} (hPowSingle : ∀ k : Fin d, w ^ (k : ℕ) *ᵥ u = Pi.single k 1) :
    Function.Bijective fun a : Fin d → (Fin n → ℤ) => ∑ k : Fin d, tensor2 1 w ^ (k : ℕ) *ᵥ tensorColumn 1 u *ᵥ a k := by
  have e : ∀ a : Fin d → (Fin n → ℤ), ∑ k : Fin d, tensor2 1 w ^ (k : ℕ) *ᵥ tensorColumn 1 u *ᵥ a k = fun p => a (eq n d p).2 (eq n d p).1 :=
    fun a => funext fun p => by
      have k : ∀ k : ℕ, tensor2 (1 : Matrix (Fin n) (Fin n) ℤ) w ^ k = tensor2 1 (w ^ k) := fun k => (map_pow (identityTensorAlgHom n d) w k).symm
      simp only [Finset.sum_apply, mulVec_mulVec, k, tensor_mul_valClosure, hPowSingle, one_mul]
      simp [valClosure_one_mulVec, Pi.single_apply]
  rw [funext e]
  exact Function.bijective_iff_has_inverse.2 ⟨fun x k i => x ((eq n d).symm (i, k)), fun a => by
    simp only [Equiv.apply_symm_apply], fun x => by simp only [Prod.mk.eta, Equiv.symm_apply_apply]⟩
theorem exists_dual_basis_matrices {m : ℕ} {Ω : Matrix (Fin m) (Fin m) ℤ} {ι : Matrix (Fin m) (Fin n) ℤ}
    (h : Function.Bijective fun a : Fin d → (Fin n → ℤ) => ∑ k : Fin d, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k) (f : ℤ →+* R) :
    ∃ S : Fin d → Matrix (Fin n) (Fin m) R, ∑ k : Fin d, Ω.map f ^ (k : ℕ) * ι.map f * S k = 1 ∧
      ∀ l k : Fin d, S l * (Ω.map f ^ (k : ℕ) * ι.map f) = if l = k then 1 else 0 := by
  choose a ha using fun p => h.2 (Pi.single p 1)
  obtain ⟨S, t1⟩ : ∃ S : Fin d → Matrix (Fin n) (Fin m) ℤ, ∑ k : Fin d, Ω ^ (k : ℕ) * ι * S k = 1 :=
    ⟨fun k => of fun i p => a p k i, Matrix.ext fun q p => by
      have := congrFun (ha p) q
      simp only [Finset.sum_apply, mulVec_mulVec, Pi.single_apply] at this
      rw [Matrix.sum_apply, one_apply]
      exact this⟩
  have t2 : ∀ l k : Fin d, S l * (Ω ^ (k : ℕ) * ι) = if l = k then 1 else 0 := fun l k => mulVec_injective (funext fun x => by
    have := congrFun (h.1 (a₁ := fun l => (S l * (Ω ^ (k : ℕ) * ι)) *ᵥ x) (a₂ := Pi.single k x) (by
      refine Eq.trans ?_ (Finset.sum_eq_single k (fun l _ n => by simp [n]) (by simp)).symm
      rw [Pi.single_eq_same, ← one_mulVec (Ω ^ (k : ℕ) *ᵥ ι *ᵥ x), ← t1, Matrix.sum_mulVec]
      simp only [← mulVec_mulVec])) l
    rw [Pi.single_apply] at this
    split_ifs at this ⊢
    · rwa [one_mulVec]
    · rwa [zero_mulVec])
  have zp : ∀ k : ℕ, (Ω ^ k).map f = Ω.map f ^ k := map_pow f.mapMatrix Ω
  refine ⟨fun k => (S k).map f, ?_, fun l k => ?_⟩
  · have := congrArg f.mapMatrix t1
    rw [map_sum, map_one] at this
    simpa only [RingHom.mapMatrix_apply, Matrix.map_mul, zp] using this
  · rw [← zp, ← Matrix.map_mul, ← Matrix.map_mul, t2]
    split_ifs
    exacts [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
theorem map_comp_single {S : Type} [CommRing S] (f : R →+* S) (i : Fin n) : f ∘ (Pi.single i 1 : (Fin n → R)) = Pi.single i 1 := funext fun k => by
  simp [Pi.single_apply, apply_ite f]
theorem ratio_scalar_descends {M : Type} [AddCommGroup M] [Module R M] (a b : (Fin n → R) →ₗ[R] M) (h : ∀ i, a (Pi.single i 1) = b (Pi.single i 1)) (x) : a x = b x :=
  LinearMap.congr_fun ((Pi.basisFun R (Fin n)).ext fun i => by rw [Pi.basisFun_apply]; exact h i) x
theorem eval_map_intCast2 {F E : Type} [CommRing F] [Ring E] [Algebra F E] (f : Polynomial ℤ) (x : E) :
    Polynomial.aeval x (f.map (Int.castRingHom F)) = f.eval₂ (Int.castRingHom E) x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom E)]
theorem aeval_map_eq_zero2 {m : ℕ} {Ω : Matrix (Fin m) (Fin m) ℤ} {f : Polynomial ℤ} (h : Polynomial.aeval Ω f = 0) :
    Polynomial.aeval (Ω.map (Int.castRingHom R)) (f.map (Int.castRingHom R)) = 0 := by
  rw [eval_map_intCast2, Subsingleton.elim (Int.castRingHom _) ((Int.castRingHom R).mapMatrix.comp (algebraMap ℤ (Matrix (Fin m) (Fin m) ℤ)))]
  exact (Polynomial.hom_eval₂ f _ _ Ω).symm.trans ((congrArg _ h).trans (map_zero _))
end
end PureShimura2.baseMultiplicity.ThetaNormalization2
