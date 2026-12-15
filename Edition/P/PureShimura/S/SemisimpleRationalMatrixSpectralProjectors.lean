/- Reading edition
Studies complex roots of the minimal polynomial of a rational matrix, proving Galois
stability, cardinality bounds, eigenvector existence, and Lagrange-interpolation spectral
projectors when the minimal polynomial is separable.
-/

import P.PureShimura.G.GaloisStableIntegralRootSets

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.H
open Polynomial Finset Matrix Module

abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
variable {n : ℕ} {S S' : Finset ℂ} {A g : M n ℚ} {b : ℂ} {v : Fin n → ℂ}
abbrev matrixCastHom (K : Type) [Field K] [CharZero K] : M n ℚ →ₐ[ℚ] M n K := (Algebra.ofId ℚ K).mapMatrix
theorem mapMatrix_injective {K : Type} [Field K] [CharZero K] : Function.Injective (matrixCastHom K : M n ℚ → _) := Matrix.map_injective (algebraMap ℚ K).injective
theorem aeval_mulVec_eigenvector2 {F K : Type} [CommRing F] [Field K] [Algebra F K] {A : M n K} {v : Fin n → K} {b : K} (e : A *ᵥ v = b • v) (P : F[X]) :
    aeval A P *ᵥ v = aeval b P • v := by
  induction P using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, map_add, add_smul]
  | monomial k a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, e, mulVec_smul, h, map_mul _ _ X, aeval_X, smul_smul, mul_comm]
theorem cast_aeval_mulVec_eigenvector {K : Type} [Field K] [CharZero K] {v : Fin n → K} {b : K} (e : matrixCastHom K A *ᵥ v = b • v) (P : ℚ[X]) :
    matrixCastHom K (aeval A P) *ᵥ v = aeval b P • v := aeval_algHom_apply (matrixCastHom K) A P ▸ aeval_mulVec_eigenvector2 e P
theorem isIntegral_eigenvalue (i : IsIntegral ℤ A) (e : matrixCastHom ℂ A *ᵥ v = b • v) (v0 : v ≠ 0) : IsAlgInt b := by
  obtain ⟨f, hfMonic, h⟩ := map_isIntegral_int (matrixCastHom ℂ) i
  have := aeval_mulVec_eigenvector2 e f
  rw [show aeval (matrixCastHom ℂ A) f = 0 from h, zero_mulVec] at this
  exact ⟨f, hfMonic, (smul_eq_zero.1 this.symm).resolve_right v0⟩
theorem norm_eigenvalue_le_row_sum {B : M n ℂ} {R : ℝ} (h : ∀ i, ∑ j, ‖B i j‖ ≤ R) (hRNonneg3 : 0 ≤ R) (e : B *ᵥ v = b • v) (v0 : v ≠ 0) : ‖b‖ ≤ R := by
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ fun j => B i j * v j).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)))
  rw [sum_mul]
  exact sum_le_sum fun j _ => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _))

def AnnihilatedByRoots (S : Finset ℂ) (A : M n ℚ) : Prop := ∀ P : ℂ[X], (∀ b ∈ S, aeval b P = 0) → aeval (matrixCastHom ℂ A) P = 0
def exists_finite_fiber_values (A : M n ℚ) : Finset ℂ := ((minpoly ℚ A).aroots ℂ).toFinset
theorem minpoly_ne_zero (A : M n ℚ) : minpoly ℚ A ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
theorem mem_minpolyRoots_iff : b ∈ exists_finite_fiber_values A ↔ aeval b (minpoly ℚ A) = 0 := by rw [exists_finite_fiber_values, Multiset.mem_toFinset, mem_aroots, and_iff_right (minpoly_ne_zero A)]
theorem minpolyRoots_galois_stable : HasLocalProductExpansion (exists_finite_fiber_values A) := .of_dist_le2 fun σ b m => mem_minpolyRoots_iff.2
  ((aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom b _).trans (by rw [mem_minpolyRoots_iff.1 m, map_zero]))
theorem exists_eigenvector_of_mem_roots (m : b ∈ exists_finite_fiber_values A) : ∃ v ≠ 0, matrixCastHom ℂ A *ᵥ v = b • v := by
  have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly_dvd_charpoly A) (mem_minpolyRoots_iff.1 m)
  rw [← eval_map_algebraMap, ← charpoly_map, eval_charpoly] at this
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 this
  rw [sub_mulVec, sub_eq_zero] at e
  exact ⟨v, v0, e.symm.trans (by simp)⟩
theorem minpolyRoots_card_le : (exists_finite_fiber_values A).card ≤ n := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans
  ((natDegree_le_of_dvd (minpoly_dvd_charpoly A) (charpoly_monic A).ne_zero).trans_eq (by simp))))
theorem minpolyRoots_card_eq_of_separable (s : (minpoly ℚ A).Separable) : (exists_finite_fiber_values A).card = (minpoly ℚ A).natDegree :=
  (Multiset.toFinset_card_of_nodup (nodup_roots s.map)).trans IsAlgClosed.card_aroots_eq_natDegree
theorem annihilates_of_separable (s : (minpoly ℚ A).Separable) : AnnihilatedByRoots (exists_finite_fiber_values A) A := fun P h => by
  refine aeval_eq_zero_of_dvd_aeval_eq_zero (p := (minpoly ℚ A).map (algebraMap ℚ ℂ)) ?_
    (by rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
  by_cases z : P = 0
  · rw [z]; exact dvd_zero _
  exact (IsAlgClosed.splits _).dvd_of_roots_le_roots (Polynomial.map_ne_zero (minpoly_ne_zero A))
    ((Multiset.le_iff_subset (nodup_roots s.map)).2 fun c hc => (mem_roots z).2 (h c (Multiset.mem_toFinset.2 hc)))
def prob (S : Finset ℂ) (A : M n ℚ) (b : ℂ) : M n ℂ := aeval (matrixCastHom ℂ A) (Lagrange.basis S id b)
theorem projector_mulVec_eigenvector (m : b ∈ S) (e : matrixCastHom ℂ A *ᵥ v = b • v) : prob S A b *ᵥ v = v :=
  (aeval_mulVec_eigenvector2 e _).trans (by rw [coe_aeval_eq_eval, show eval b _ = 1 from Lagrange.eval_basis_self (Set.injOn_id _) m, one_smul])
namespace AnnihilatedByRoots
variable (h : AnnihilatedByRoots S A)
include h
theorem mono (l : S ⊆ S') : AnnihilatedByRoots S' A := fun P e => h P fun b m => e b (l m)
theorem mem_hom_iff_intertwines (e : matrixCastHom ℂ A *ᵥ v = b • v) (v0 : v ≠ 0) : b ∈ S := by
  have := aeval_mulVec_eigenvector2 e (∏ c ∈ S, (X - C c))
  rw [h _ fun c m => (map_prod _ _ _).trans (prod_eq_zero m (by simp)), zero_mulVec, map_prod] at this
  obtain ⟨c, m, e⟩ := prod_eq_zero_iff.1 ((smul_eq_zero.1 this.symm).resolve_right v0)
  rwa [show b = c by simpa [sub_eq_zero] using e]
theorem eq {P Q : ℚ[X]} (e : ∀ b ∈ S, aeval b P = aeval b Q) : aeval A P = aeval A Q := sub_eq_zero.1 (mapMatrix_injective (K := ℂ) (by
  rw [← map_sub, ← aeval_algHom_apply, ← aeval_map_algebraMap ℂ, map_zero]
  exact h _ fun b m => by rw [aeval_map_algebraMap, map_sub, e b m, sub_self]))
theorem norm_charpoly_root_le (b : ℂ) (v : Fin n → ℂ) : matrixCastHom ℂ A *ᵥ prob S A b *ᵥ v = b • prob S A b *ᵥ v := by
  have := h ((X - C b) * Lagrange.basis S id b) fun c m => by
    by_cases e : b = c
    · simp [e]
    · rw [map_mul, coe_aeval_eq_eval, show eval c _ = 0 from Lagrange.eval_basis_of_ne (v := id) e m, mul_zero]
  rw [sub_mul, map_sub, sub_eq_zero, map_mul, aeval_X, ← smul_eq_C_mul, map_smul] at this
  rw [mulVec_mulVec, ← smul_mulVec]; exact congrArg (· *ᵥ v) this
theorem one2 : ∑ b ∈ S, prob S A b = 1 := by
  have := h (∑ b ∈ S, Lagrange.basis S id b - 1) fun c m => by
    rw [Lagrange.sum_basis (Set.injOn_id _) ⟨c, m⟩, sub_self, map_zero]
  rwa [map_sub, map_sum, map_one, sub_eq_zero] at this
theorem ext {W : Type} [AddCommGroup W] [Module ℂ W] {f f' : (Fin n → ℂ) →ₗ[ℂ] W}
    (e : ∀ b ∈ S, ∀ v, matrixCastHom ℂ A *ᵥ v = b • v → f v = f' v) (v : Fin n → ℂ) : f v = f' v := by
  rw [← one_mulVec v, ← h.one2, sum_mulVec, map_sum, map_sum]
  exact sum_congr rfl fun b m => e b m _ (h.norm_charpoly_root_le b v)
theorem den (fx : IsTrivialOn) (st : HasLocalProductExpansion S) {N R k : ℕ} (c : S.card ≤ k) (hPos13 : 0 < N) (iA : ∀ i j, IsAlgInt (N * A i j))
    (hIntegral63 : ∀ b ∈ S, IsAlgInt (N * b) ∧ ‖N * b‖ ≤ R) : ∃ d : ℕ, 0 < d ∧ d ≤ (R + 2) ^ (2 * k * k) ∧ ∀ g : M n ℚ,
      (∀ b ∈ S, ∃ a, IsAlgInt a ∧ ∀ v, matrixCastHom ℂ A *ᵥ v = b • v → matrixCastHom ℂ g *ᵥ v = a • v) → ∀ i j, ∃ z : ℤ, (z : ℚ) = d * g i j := by
  let w : ℂ → ℂ := fun b => ∏ c ∈ S.erase b, (N * b - N * c)
  have hIntegralW : ∀ b ∈ S, IsAlgInt (w b) := fun b m => IsIntegral.prod _ fun c hMem8 => (hIntegral63 b m).1.sub (hIntegral63 c (mem_of_mem_erase hMem8)).1
  obtain ⟨d, d0, hd, id⟩ := nat_norm_of_fixed_integral fx (z := ∏ b ∈ S, w b) (fun σ => st.map_prod2 σ fun b _ => (map_prod _ _ _).trans
      (prod_bijective σ σ.bijective (fun c => by rw [mem_erase, mem_erase, st σ c, σ.injective.ne_iff]) fun c _ => by simp))
    (IsIntegral.prod _ hIntegralW) (prod_ne_zero_iff.2 fun b _ => prod_ne_zero_iff.2 fun c m => sub_ne_zero.2 fun e =>
      ne_of_mem_erase m (mul_left_cancel₀ (Nat.cast_ne_zero.2 hPos13.ne') e).symm)
  refine ⟨d, d0, ?_, fun g hg i j => int_of_integral_rat ?_⟩
  · have hProdBound : ∀ {T : Finset ℂ} {f : ℂ → ℂ} {r : ℝ}, T.card ≤ k → 1 ≤ r → (∀ b ∈ T, ‖f b‖ ≤ r) → ‖∏ b ∈ T, f b‖ ≤ r ^ k :=
      fun c r h => (norm_prod _ _).trans_le ((prod_le_prod₀ (fun _ _ => norm_nonneg _) h).trans
        ((prod_const _).trans_le (pow_le_pow_right₀ r c)))
    have hRNonneg3 : (0 : ℝ) ≤ R := R.cast_nonneg
    have r : (1 : ℝ) ≤ (R + 2) ^ 2 := by nlinarith
    rw [← Nat.cast_le (α := ℝ), hd, pow_mul, pow_mul]; push_cast
    exact hProdBound c (one_le_pow₀ r) fun b m => hProdBound (card_erase_le.trans c) r fun c hMem8 => (norm_sub_le _ _).trans (by
      nlinarith [(hIntegral63 b m).2, (hIntegral63 c (mem_of_mem_erase hMem8)).2])
  · choose! a ia ha using hg
    have e : matrixCastHom ℂ g = ∑ b ∈ S, a b • prob S A b := by
      rw [← mul_one (matrixCastHom ℂ g), ← h.one2, mul_sum]
      exact sum_congr rfl fun b m => Matrix.ext_of_mulVec_single fun i => by
        rw [← mulVec_mulVec, ha b m _ (h.norm_charpoly_root_le b _), smul_mulVec]
    rw [Rat.cast_mul, Rat.cast_natCast, show (g i j : ℂ) = _ from congrFun (congrFun e i) j]
    refine id _ ?_
    rw [Matrix.sum_apply, mul_sum]
    refine IsIntegral.sum _ fun b m => ?_
    have : C (w b) * Lagrange.basis S _root_.id b ∈ ((integralClosure ℤ ℂ).toSubring.matrix (n := Fin n)).comap
        (aeval (matrixCastHom ℂ A) : ℂ[X] →ₐ[ℂ] _).toRingHom := by
      rw [map_prod, Lagrange.basis, ← prod_mul_distrib]
      refine prod_mem fun c hMem8 i j => ?_
      rw [Lagrange.basisDivisor, ← mul_assoc, ← map_mul, ← mul_sub, _root_.id, _root_.id,
        mul_inv_cancel_right₀ (sub_ne_zero.2 (ne_of_mem_erase hMem8).symm), ← smul_eq_C_mul]
      have := (iA i j).sub ((hIntegral63 c (mem_of_mem_erase hMem8)).1.mul (integral_intCast (if i = j then 1 else 0)))
      change IsAlgInt _; convert this using 1
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, mul_sub]
    have := ((IsIntegral.prod _ fun c hMem8 => hIntegralW c (mem_of_mem_erase (a := b) hMem8)).mul (ia b m)).mul (this i j)
    convert this using 1
    rw [← prod_erase_mul _ _ m, ← smul_eq_C_mul]
    simp only [prob, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, Matrix.smul_apply, smul_eq_mul]; ring
end AnnihilatedByRoots

theorem twisted_wronskian_coset_rigidity {Q A' : M n ℝ} (p : Q.PosDef) (e : (matrixCastHom ℝ A)ᵀ * Q = Q * A') (c : Commute (matrixCastHom ℝ A) A') : (minpoly ℚ A).Separable := by
  have z : ∀ B B' : M n ℝ, Bᵀ * Q = Q * B' → B' * B = 0 → B = 0 := fun B B' e z => Matrix.ext_of_mulVec_single fun i =>
    by_contra fun ne => by
      have := p.dotProduct_mulVec_pos (x := B *ᵥ Pi.single i 1) (by rwa [zero_mulVec] at ne)
      rw [star_trivial, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, e, mul_assoc, z] at this
      simp at this
  have ad : ∀ P : ℚ[X], (aeval (matrixCastHom ℝ A) P)ᵀ * Q = Q * aeval A' P := fun P => by
    induction P using Polynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => rw [map_add, map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial k a h =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, transpose_mul, mul_assoc, h, ← mul_assoc, e, mul_comm _ X, map_mul _ X, aeval_X,
        mul_assoc]
  refine PerfectField.separable_iff_squarefree.2 fun f ⟨q, hq⟩ => ?_
  have c' : Commute (aeval (matrixCastHom ℝ A) (f * q)) (aeval A' (f * q)) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aeval_mem_adjoin_singleton ℚ _) (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ _) c.symm).symm
  have hSqZero : aeval (matrixCastHom ℝ A) (f * q) * aeval (matrixCastHom ℝ A) (f * q) = 0 := by
    rw [← map_mul, show f * q * (f * q) = minpoly ℚ A * q by rw [hq]; ring, map_mul, aeval_algHom_apply, minpoly.aeval, map_zero,
      zero_mul]
  have a := ad (f * q)
  have a' := congrArg transpose a
  rw [transpose_mul, transpose_mul, transpose_transpose, show Qᵀ = Q from p.1] at a'
  have := z _ _ a (z _ _ (by rw [transpose_mul, mul_assoc, ← a', ← mul_assoc, a, mul_assoc])
    (by rw [mul_assoc, ← mul_assoc (aeval (matrixCastHom ℝ A) _), c', mul_assoc, hSqZero, mul_zero, mul_zero]))
  rw [aeval_algHom_apply] at this
  have d := minpoly.dvd ℚ A (mapMatrix_injective (this.trans (map_zero _).symm))
  have m0 := minpoly_ne_zero A
  rw [hq, mul_assoc] at d m0
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right (right_ne_zero_of_mul m0)).1 (by rwa [one_mul]))

theorem finrank_le_of_map {U : Submodule ℚ (Fin n → ℚ)} {W : Submodule ℂ (Fin n → ℂ)} (h : ∀ a ∈ U, algebraMap ℚ ℂ ∘ a ∈ W) :
    finrank ℚ U ≤ finrank ℂ W := by
  have := (linearIndependent_algebraMap_comp_iff (S := ℂ)).2 ((finBasis ℚ U).linearIndependent.map' U.subtype U.ker_subtype)
  rw [← Fintype.card_fin (finrank ℚ U), ← finrank_span_eq_card this]
  exact Submodule.finrank_mono (Submodule.span_le.2 (Set.forall_mem_range.2 fun i => h _ (finBasis ℚ U i).2))
theorem cast_mulVec_cast2 (A : M n ℚ) (a : Fin n → ℚ) : matrixCastHom ℂ A *ᵥ (algebraMap ℚ ℂ ∘ a) = algebraMap ℚ ℂ ∘ (A *ᵥ a) :=
  funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) A a i).symm
theorem eigenvalue_of_commute_fix (s : (minpoly ℚ A).Separable) {U : Submodule ℚ (Fin n → ℚ)} (hU : ∀ a ∈ U, A *ᵥ a = a)
    (l : n ≤ (minpoly ℚ A).natDegree - 1 + finrank ℚ U) : (∀ a, A *ᵥ a = a → a ∈ U) ∧ ∀ g, g * A = A * g → (∀ a ∈ U, g *ᵥ a = a) →
      ∀ b ∈ exists_finite_fiber_values A, ∃ a : ℂ, ∀ v, matrixCastHom ℂ A *ᵥ v = b • v → matrixCastHom ℂ g *ᵥ v = a • v := by
  let E : M n ℚ → ℂ → Submodule ℂ (Fin n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (matrixCastHom ℂ g)) (b • LinearMap.id)
  have hMemE : ∀ g b v, v ∈ E g b ↔ matrixCastHom ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have m1 : ∀ g a, g *ᵥ a = a → algebraMap ℚ ℂ ∘ a ∈ E g 1 := fun g a e => (hMemE _ _ _).2 (by rw [cast_mulVec_cast2, e, one_smul])
  have h := (annihilates_of_separable s).mono (insert_erase_subset 1 _)
  have t : ∑ b ∈ insert 1 ((exists_finite_fiber_values A).erase 1), finrank ℂ (E A b) = n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.one2
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.norm_charpoly_root_le b, fun v => projector_mulVec_eigenvector m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ (exists_finite_fiber_values A).erase 1, 1 ≤ finrank ℂ (E A b) := fun b m => by
    obtain ⟨v, v0, e⟩ := exists_eigenvector_of_mem_roots (mem_of_mem_erase m)
    exact finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, mt (congrArg Subtype.val) v0⟩
  have s1 := sum_le_sum r1
  have u1 := finrank_le_of_map fun a m => m1 A a (hU a m)
  have c1 := pred_card_le_card_erase (s := exists_finite_fiber_values A) (a := 1)
  have c2 := card_eq_sum_ones ((exists_finite_fiber_values A).erase 1)
  rw [sum_insert (notMem_erase _ _)] at t
  rw [← minpolyRoots_card_eq_of_separable s] at l
  refine ⟨fun a e => ?_, fun g c hg b m => ?_⟩
  · have := Submodule.eq_of_le_of_finrank_le (S₂ := LinearMap.eqLocus (toLin' A) LinearMap.id) hU ((finrank_le_of_map (m1 A)).trans (by omega))
    rw [this]; exact e
  by_cases b1 : b = 1
  · have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := E A 1) (b := E g 1)) (le_trans (by omega)
      (finrank_le_of_map fun a m => ⟨m1 A a (hU a m), m1 g a (hg a m)⟩))
    exact ⟨1, fun v e => (this.ge (b1 ▸ e)).2⟩
  obtain ⟨u, u0, e⟩ := exists_eigenvector_of_mem_roots m
  have := (finrank_eq_one_iff_of_nonzero' (⟨u, e⟩ : E A b) (mt (congrArg Subtype.val) u0)).1
    ((sum_eq_sum_iff_of_le r1).1 (by omega) b (mem_erase.2 ⟨b1, m⟩)).symm
  obtain ⟨a, ha⟩ := this ⟨matrixCastHom ℂ g *ᵥ u, (hMemE _ _ _).2 (by rw [mulVec_mulVec, ← map_mul, ← c, map_mul, ← mulVec_mulVec, e, mulVec_smul])⟩
  refine ⟨a, fun v ev => ?_⟩
  obtain ⟨r, hr⟩ := this ⟨v, ev⟩
  rw [← show r • u = v from congrArg Subtype.val hr, mulVec_smul, ← show a • u = matrixCastHom ℂ g *ᵥ u from congrArg Subtype.val ha, smul_comm]

end PureShimura2.LatticeModel.H
