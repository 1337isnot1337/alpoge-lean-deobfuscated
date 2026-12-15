/- Reading edition
Develops trace-dual families for subspaces of matrix algebras, deriving projections,
nondegeneracy, central idempotents, inverses of Casimir-type sums, and the Skolem–Noether
style intertwining of algebra endomorphisms fixing the center.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Polynomial
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem exists_fitting_idempotent (x : Matrix ι ι K) : ∃ e ∈ Algebra.adjoin K {x}, e * e = e ∧ x ^ Fintype.card ι * e = 0 ∧
    ∃ y ∈ Algebra.adjoin K {x}, y * x = 1 - e := by
  classical
  obtain ⟨g, h, d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ x.charpoly_monic.ne_zero 0
  have l : rootMultiplicity 0 x.charpoly ≤ Fintype.card ι := by
    rw [← count_roots, ← x.charpoly_natDegree_eq_dim]; exact (Multiset.count_le_card _ _).trans (card_roots' _)
  generalize rootMultiplicity 0 x.charpoly = k at h l
  rw [map_zero, sub_zero] at h d
  obtain ⟨a, b, c⟩ := (irreducible_X.coprime_iff_not_dvd.2 d).pow_left (m := k + 1)
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le l
  have z : ∀ p, aeval x (p * (X ^ k * g)) = 0 := fun p => by rw [← h, map_mul, aeval_self_charpoly, mul_zero]
  refine ⟨aeval x (b * g), aeval_mem_adjoin_singleton _ _, ?_, ?_, aeval x (a * X ^ k), aeval_mem_adjoin_singleton _ _, ?_⟩
  · rw [← map_mul, ← sub_eq_zero, ← map_sub, ← z (-(a * b * X))]; congr 1; linear_combination b * g * c
  · rw [← z (X ^ j * b), ← aeval_X_pow (R := K), ← map_mul, e]; congr 1; ring
  · rw [← map_one (aeval (R := K) x), ← map_sub, ← c, add_sub_cancel_right, pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X]
theorem trace_idempotent_eq_pos_nat_le_finrank {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {f : V →ₗ[K] V} (h : ∀ x, f (f x) = f x)
    (n : f ≠ 0) : ∃ a : ℕ, 0 < a ∧ a ≤ Module.finrank K V ∧ LinearMap.trace K V f = a :=
  ⟨_, Nat.pos_of_ne_zero fun z => n (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z)), Submodule.finrank_le _,
    LinearMap.IsProj.trace ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; exact h x⟩⟩
theorem idempotent_trace_pos_le_card {e : Matrix ι ι K} (h : e * e = e) (n : e ≠ 0) : ∃ a : ℕ, 0 < a ∧ a ≤ Fintype.card ι ∧ e.trace = a := by
  simpa using trace_idempotent_eq_pos_nat_le_finrank (f := Matrix.toLin' e) (fun x => by rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h])
    (mt (map_eq_zero_iff _ Matrix.toLin'.injective).1 n)
theorem eq_of_trace_mul_eq {x y : Matrix ι ι K} (h : ∀ T, (T * x).trace = (T * y).trace) : x = y := by
  ext i j; simpa [trace_single_mul] using h (single j i 1)
theorem commute_of_mem_adjoin {s : Set (Matrix ι ι K)} {x y : Matrix ι ι K} (h : y ∈ Algebra.adjoin K s) (c : ∀ a ∈ s, a * x = x * a) :
    y * x = x * y := (Algebra.commute_of_mem_adjoin_of_forall_mem_commute h fun a m => (c a m).symm).symm

structure IsTraceDualBasisPair (A : Submodule K (Matrix ι ι K)) {κ : Type} [Fintype κ] (b b' : κ → Matrix ι ι K) : Prop where
  m : ∀ j, b j ∈ A ∧ b' j ∈ A
  e : ∀ a ∈ A, ∑ j, (a * b' j).trace • b j = a ∧ ∑ j, (a * b j).trace • b' j = a
theorem dualPair_of_traceProjection {A : Submodule K (Matrix ι ι K)} (π : Matrix ι ι K →ₗ[K] Matrix ι ι K) (h1 : ∀ T, π T ∈ A)
    (h2 : ∀ a ∈ A, π a = a) (h3 : ∀ a ∈ A, ∀ T, (a * π T).trace = (a * T).trace) :
    IsTraceDualBasisPair A (fun p : ι × ι => π (single p.1 p.2 1)) fun p => π (single p.2 p.1 1) := by
  have : ∀ a ∈ A, ∑ p : ι × ι, (a * π (single p.2 p.1 1)).trace • π (single p.1 p.2 1) = a := fun a m => by
    conv_rhs => rw [← h2 a m, matrix_eq_sum_single a]
    simp only [h3 a m, Fintype.sum_prod_type, map_sum, ← map_smul, trace_mul_single, smul_single]; simp
  exact ⟨fun _ => ⟨h1 _, h1 _⟩, fun a m => ⟨this a m, ((Equiv.prodComm ι ι).sum_comp _).trans (this a m)⟩⟩
theorem exists_trace_projection_of_nondegenerate {A : Submodule K (Matrix ι ι K)} (h : ∀ a ∈ A, (∀ c ∈ A, (a * c).trace = 0) → a = 0) :
    ∃ π : Matrix ι ι K →ₗ[K] Matrix ι ι K, (∀ T, π T ∈ A) ∧ (∀ a ∈ A, π a = a) ∧
      ∀ a ∈ A, ∀ T, (a * π T).trace = (a * T).trace := by
  let B : LinearMap.BilinForm K (Matrix ι ι K) := (LinearMap.mul K _).compr₂ (traceLinearMap ι K K)
  have f : Function.Injective (B.restrict A) := (injective_iff_map_eq_zero _).2 fun a z =>
    Subtype.ext (h a a.2 fun c m => LinearMap.congr_fun z ⟨c, m⟩)
  let e := LinearEquiv.ofBijective _ ⟨f, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := A)).symm).1 f⟩
  have k : ∀ T, ∀ a ∈ A, (a * (e.symm (B.compl₂ A.subtype T)).1).trace = (a * T).trace := fun T a m => by
    rw [trace_mul_comm, trace_mul_comm a]
    exact LinearMap.congr_fun (e.apply_symm_apply (B.compl₂ A.subtype T)) ⟨a, m⟩
  exact ⟨A.subtype ∘ₗ e.symm.toLinearMap ∘ₗ B.compl₂ A.subtype, fun T => Subtype.prop _, fun a m =>
    congrArg Subtype.val (e.symm_apply_apply ⟨a, m⟩), fun a m T => k T a m⟩

variable {A : Subalgebra K (Matrix ι ι K)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι K} (d : IsTraceDualBasisPair A.toSubmodule b b')
include d
theorem IsTraceDualBasisPair.m' (j : κ) : b j ∈ A ∧ b' j ∈ A := d.1 j
theorem IsTraceDualBasisPair.e' : ∀ a ∈ A, ∑ j, (a * b' j).trace • b j = a ∧ ∑ j, (a * b j).trace • b' j = a := d.2
theorem IsTraceDualBasisPair.auxNode {a : Matrix ι ι K} (m : a ∈ A) (h : ∀ c ∈ A, (a * c).trace = 0) : a = 0 := by
  rw [← (d.e' a m).1]; simp [h _ (d.m' _).2]
theorem IsTraceDualBasisPair.swapLabel {N : Type} [AddCommGroup N] [Module K N] (φ : Matrix ι ι K →ₗ[K] Matrix ι ι K →ₗ[K] N) {a : Matrix ι ι K}
    (m : a ∈ A) : ∑ j, φ (a * b j) (b' j) = ∑ j, φ (b j) (b' j * a) := by
  have h1 : ∀ j, φ (a * b j) (b' j) = ∑ k, (a * b j * b' k).trace • φ (b k) (b' j) := fun j => by
    conv_lhs => rw [← (d.e' _ (mul_mem m (d.m' j).1)).1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∀ k, φ (b k) (b' k * a) = ∑ j, (a * b j * b' k).trace • φ (b k) (b' j) := fun k => by
    conv_lhs => rw [← (d.e' _ (mul_mem (d.m' k).2 m)).2]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [trace_mul_comm _ (b' k), mul_assoc]
  simp only [h1, h2]; exact Finset.sum_comm
theorem IsTraceDualBasisPair.averaging_intertwines (F : Matrix ι ι K →ₗ[K] Matrix ι ι K) (h : ∀ a ∈ A, ∀ c ∈ A, F (a * c) = F a * F c) {a : Matrix ι ι K}
    (m : a ∈ A) (T : Matrix ι ι K) : F a * ∑ j, F (b j) * T * b' j = (∑ j, F (b j) * T * b' j) * a := by
  simpa [Finset.mul_sum, Finset.sum_mul, h a m _ (d.m' _).1, mul_assoc] using
    d.swapLabel ((LinearMap.mul K _) ∘ₗ LinearMap.mulRight K T ∘ₗ F) m
theorem IsTraceDualBasisPair.lieCenter {a : Matrix ι ι K} (m : a ∈ A) (T : Matrix ι ι K) : a * ∑ j, b j * T * b' j = (∑ j, b j * T * b' j) * a :=
  d.averaging_intertwines LinearMap.id (fun _ _ _ _ => rfl) m T
theorem IsTraceDualBasisPair.traceOrthogonalCenter : ∑ j, b' j * b j = ∑ j, b j * b' j := by
  calc _ = ∑ j, ∑ k, (b' j * b' k).trace • (b k * b j) := Finset.sum_congr rfl fun j _ => by
        conv_lhs => rw [← (d.e' _ (d.m' j).2).1]
        simp only [Finset.sum_mul, smul_mul_assoc]
    _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => by
        conv_rhs => rw [← (d.e' _ (d.m' k).2).1]
        simp only [Finset.mul_sum, mul_smul_comm, trace_mul_comm (b' k)])
theorem IsTraceDualBasisPair.mem_of_commutes_with_centralizer {x : Matrix ι ι K} (h : ∀ y, (∀ a ∈ A, a * y = y * a) → x * y = y * x) : x ∈ A := by
  have ms : ∀ (P Q : Matrix ι ι K) (r s t u : ι), (P * single s t (1 : K) * Q) r u = P r s * Q t u := fun P Q r s t u => by
    simp [mul_apply, single_apply, ite_and]
  have : x = ∑ j, (b' j * x).trace • b j := by
    ext r s
    have k := Finset.sum_congr (s₁ := Finset.univ) rfl fun t _ =>
      congrFun (congrFun (h _ fun a m => d.lieCenter m (single s t 1)) r) t
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc x, mul_assoc _ (b' _) x, Matrix.sum_apply, ms] at k
    conv_lhs => rw [← mul_one x, ← (d.e' 1 (one_mem A)).1]
    simp only [Finset.mul_sum, mul_smul_comm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, one_mul, trace, diag,
      mul_comm (∑ _, _)]
    exact Finset.sum_comm.trans (k.trans Finset.sum_comm)
  rw [this]; exact sum_mem fun j _ => A.smul_mem (d.m' j).1 _
theorem IsTraceDualBasisPair.exists_fitting_idempotent {x : Matrix ι ι K} (m : x ∈ A) (c : ∀ a ∈ A, a * x = x * a) : ∃ e y, (e ∈ A ∧ ∀ a ∈ A, a * e = e * a) ∧
    (y ∈ A ∧ ∀ a ∈ A, a * y = y * a) ∧ y ∈ Algebra.adjoin K {x} ∧ e * e = e ∧ x * e = 0 ∧ y * x = 1 - e := by
  obtain ⟨e, e1, e2, e3, y, heMulY, y2⟩ := PureShimura2.HasPermutationExpansion.exists_fitting_idempotent x
  have k : ∀ y ∈ Algebra.adjoin K {x}, y ∈ A ∧ ∀ a ∈ A, a * y = y * a := fun y h =>
    ⟨Algebra.adjoin_le (Set.singleton_subset_iff.2 m) h, fun a n => (commute_of_mem_adjoin h (by rintro _ rfl; exact (c a n).symm)).symm⟩
  refine ⟨e, y, k e e1, k y heMulY, heMulY, e2, d.auxNode (mul_mem m (k e e1).1) fun a n =>
    (isNilpotent_trace_of_isNilpotent ⟨Fintype.card ι + 1, ?_⟩).eq_zero, y2⟩
  rw [mul_assoc, Commute.mul_pow (c _ (mul_mem (k e e1).1 n)).symm, pow_succ', pow_succ', mul_assoc, mul_assoc e,
    ← mul_assoc _ e, e3, zero_mul, mul_zero]
theorem IsTraceDualBasisPair.height_mul2 : ∑ j, b j * b' j ∈ A ∧ ∀ a ∈ A, a * ∑ j, b j * b' j = (∑ j, b j * b' j) * a :=
  ⟨sum_mem fun j _ => mul_mem (d.m' j).1 (d.m' j).2, fun a m => by simpa only [mul_one] using d.lieCenter m 1⟩
theorem IsTraceDualBasisPair.domainActionMatrix (t : K) : (∃ y ∈ Algebra.adjoin K {∑ j, b j * b' j - t • 1}, y * (∑ j, b j * b' j - t • 1) = 1) ∨
    ∃ a c : ℕ, (0 < a ∧ a ≤ Fintype.card ι ^ 2) ∧ (0 < c ∧ c ≤ Fintype.card ι) ∧ t * c = a := by
  obtain ⟨e, y, e1, -, heMulY, e2, e3, y2⟩ := d.exists_fitting_idempotent (sub_mem d.height_mul2.1 (A.smul_mem (one_mem A) t)) fun a m => by
    rw [mul_sub, sub_mul, d.height_mul2.2 a m, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine (em (e = 0)).imp (fun z => ⟨y, heMulY, by rw [y2, z, sub_zero]⟩) fun n => ?_
  obtain ⟨c, c1, c2, hCSpec⟩ := idempotent_trace_pos_le_card e2 n
  have k : ∀ T, (∑ j, (traceLinearMap ι K K ∘ₗ LinearMap.mulRight K (b' j)).smulRight (e * b j)) T =
      e * ∑ j, (T * b' j).trace • b j := fun T => by simp [Finset.mul_sum]
  obtain ⟨a, a1, a2, a3⟩ := trace_idempotent_eq_pos_nat_le_finrank (f := ∑ j, (traceLinearMap ι K K ∘ₗ LinearMap.mulRight K (b' j)).smulRight (e * b j))
    (fun T => by
      rw [k T, k, (d.e' _ (mul_mem e1.1 (sum_mem fun j _ => A.smul_mem (d.m' j).1 _))).1, ← mul_assoc, e2])
    fun z => n (by rw [← mul_one e, ← (d.e' 1 (one_mem A)).1, ← k, z]; rfl)
  refine ⟨a, c, ⟨a1, by simpa [Module.finrank_matrix, sq] using a2⟩, ⟨c1, c2⟩, ?_⟩
  rw [sub_mul, sub_eq_zero, smul_mul_assoc, one_mul] at e3
  rw [← a3, ← hCSpec, ← smul_eq_mul, ← trace_smul, ← e3, trace_mul_comm, map_sum, Finset.mul_sum, trace_sum]
  simp [LinearMap.trace_smulRight, mul_assoc]
variable [CharZero K]
theorem IsTraceDualBasisPair.exists_central_inv_casimir : ∃ y ∈ A, (∀ a ∈ A, a * y = y * a) ∧ y * ∑ j, b j * b' j = 1 := by
  obtain ⟨y, h, e⟩ | ⟨a, c, h, -, e⟩ := d.domainActionMatrix 0
  · rw [zero_smul, sub_zero] at h e
    exact ⟨y, Algebra.adjoin_le (Set.singleton_subset_iff.2 d.height_mul2.1) h,
      fun a m => (commute_of_mem_adjoin h (by rintro _ rfl; exact (d.height_mul2.2 a m).symm)).symm, e⟩
  · rw [zero_mul] at e; exact absurd e.symm (Nat.cast_ne_zero.2 h.1.ne')
omit [CharZero K] in
theorem IsTraceDualBasisPair.trace_averaged_mul_central (T r : Matrix ι ι K) (c : ∀ a ∈ A, a * r = r * a) :
    ((∑ j, b j * T * b' j) * r).trace = (T * (r * ∑ j, b j * b' j)).trace := by
  rw [← d.traceOrthogonalCenter]
  simp only [Finset.sum_mul, Finset.mul_sum, trace_sum, mul_assoc, c _ (d.m' _).2, trace_mul_comm (b _)]
theorem IsTraceDualBasisPair.eq_zero_of_central_trace_orthogonal {r : Matrix ι ι K} (m : r ∈ A) (c : ∀ a ∈ A, a * r = r * a)
    (h : ∀ s ∈ A, (∀ a ∈ A, a * s = s * a) → (s * r).trace = 0) : r = 0 := by
  obtain ⟨y, heMulY, -, hCubeEq⟩ := d.exists_central_inv_casimir
  refine d.auxNode m fun a n => ?_
  have := h _ (sum_mem fun j _ => mul_mem (mul_mem (d.m' j).1 (mul_mem n heMulY)) (d.m' j).2) fun _ k => d.lieCenter k _
  rwa [d.trace_averaged_mul_central _ _ c, mul_assoc, ← mul_assoc y, c y heMulY, mul_assoc, hCubeEq, mul_one, trace_mul_comm] at this
theorem IsTraceDualBasisPair.exists_unit_intertwining_of_center_fixed (F : Matrix ι ι K →ₗ[K] Matrix ι ι K) (f1 : ∀ a ∈ A, F a ∈ A) (f2 : ∀ a ∈ A, ∀ c ∈ A, F (a * c) = F a * F c)
    (hCombined3 : ∀ r ∈ A, (∀ a ∈ A, a * r = r * a) → F r = r) : ∃ n ∈ A, IsUnit n ∧ ∀ a ∈ A, F a * n = n * a := by
  classical
  obtain ⟨y, heMulY, y2, hCubeEq⟩ := d.exists_central_inv_casimir
  have em : ∀ a ∈ A, ∑ j, b j * a * b' j ∈ A := fun a m => sum_mem fun j _ => mul_mem (mul_mem (d.m' j).1 m) (d.m' j).2
  have hTracePreserved : ∀ a ∈ A, (F a).trace = a.trace := fun a m => by
    have m' := mul_mem m heMulY
    have := d.trace_averaged_mul_central (a * y) 1 fun _ _ => by simp
    rw [mul_one, one_mul, mul_assoc, hCubeEq, mul_one, ← hCombined3 _ (em _ m') fun _ k => d.lieCenter k _] at this
    rw [← this]
    conv_lhs => rw [← mul_one a, ← hCubeEq, ← mul_assoc, ← d.traceOrthogonalCenter, Finset.mul_sum]
    simp only [map_sum, trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, f2 _ (mul_mem m' (d.m' j).2) _ (d.m' j).1, mul_assoc (b j), f2 _ (d.m' j).1 _ (mul_mem m' (d.m' j).2),
      trace_mul_comm]
  obtain ⟨π, p1, p2, hPiSpec⟩ := exists_trace_projection_of_nondegenerate (A := (A ⊓ Subalgebra.centralizer K (A : Set (Matrix ι ι K))).toSubmodule) fun r m h =>
    d.eq_zero_of_central_trace_orthogonal m.1 m.2 fun s a c => (trace_mul_comm _ _).trans (h s ⟨a, c⟩)
  have d' := dualPair_of_traceProjection π p1 p2 hPiSpec
  generalize (fun p : ι × ι => π (single p.1 p.2 1)) = ρ, (fun p : ι × ι => π (single p.2 p.1 1)) = ρ' at d'
  obtain ⟨w, -, -, hWSpec⟩ := d'.exists_central_inv_casimir
  have s : ∑ k, b k * ∑ j, F (b j) * b' k * b' j = (∑ k, ρ k * ρ' k) * ∑ j, b j * b' j := by
    have : ∀ j, ∑ k, b k * F (b j) * b' k = ∑ k, (ρ' k * (∑ j, b j * b' j) * b j).trace • ρ k := fun j => by
      rw [← (d'.e' _ ⟨em _ (f1 _ (d.m' j).1), fun _ k => d.lieCenter k _⟩).1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have o := mul_mem (d'.m' k).2 (show _ ∈ A ⊓ Subalgebra.centralizer K (A : Set (Matrix ι ι K)) from d.height_mul2)
      rw [d.trace_averaged_mul_central _ _ (d'.m' k).2.2, trace_mul_comm _ (b j), ← hTracePreserved _ (mul_mem (d.m' j).1 o.1), f2 _ (d.m' j).1 _ o.1, hCombined3 _ o.1 o.2]
    calc _ = ∑ j, (∑ k, b k * F (b j) * b' k) * b' j := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = ∑ k, ρ k * ∑ j, (ρ' k * (∑ j, b j * b' j) * b j).trace • b' j := by
          generalize ∑ j, b j * b' j = z at this
          simp only [this, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]; exact Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [(d.e' _ (mul_mem (d'.m' k).2.1 d.height_mul2.1)).2, mul_assoc]
  obtain ⟨n, n0, n1⟩ : ∃ n : κ → Matrix ι ι K, (∀ k, n k ∈ A ∧ ∀ a ∈ A, F a * n k = n k * a) ∧
      ∑ k, b k * n k = (∑ k, ρ k * ρ' k) * ∑ j, b j * b' j :=
    ⟨_, fun k => ⟨sum_mem fun j _ => mul_mem (mul_mem (f1 _ (d.m' j).1) (d.m' k).2) (d.m' j).2, fun a m => d.averaging_intertwines F f2 m _⟩, s⟩
  obtain ⟨n', hIntertwinerMem, hIntertwinerAux⟩ : ∃ n' : κ → Matrix ι ι K, (∀ k, n' k ∈ A ∧ ∀ a ∈ A, a * n' k = n' k * F a) ∧
      ∑ k, n' k * n k = ∑ j, b j * (∑ k, b k * n k) * b' j := by
    refine ⟨fun k => ∑ j, b j * b k * F (b' j), fun k => ⟨sum_mem fun j _ => mul_mem (mul_mem (d.m' j).1 (d.m' k).1)
      (f1 _ (d.m' j).2), fun a m => ?_⟩, ?_⟩
    · simpa [Finset.mul_sum, Finset.sum_mul, f2 _ (d.m' _).2 a m, mul_assoc] using
        d.swapLabel (((LinearMap.mul K _) ∘ₗ LinearMap.mulRight K (b k)).compl₂ F) m
    · simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, (n0 _).2 _ (d.m' _).2]; exact Finset.sum_comm
  have ce : ∀ {p q : Matrix ι ι K}, (∀ a ∈ A, a * p = p * F a) → (∀ a ∈ A, F a * q = q * a) →
      ∀ a ∈ A, a * (p * q) = p * q * a := fun h h' a m => by rw [← mul_assoc, h a m, mul_assoc, h' a m, mul_assoc]
  have ind : ∀ t : Finset κ, ∃ p q, (p ∈ A ∧ ∀ a ∈ A, a * p = p * F a) ∧ (q ∈ A ∧ ∀ a ∈ A, F a * q = q * a) ∧
      p * q * (p * q) = p * q ∧ ∀ k ∈ t, p * q * (n' k * n k) = n' k * n k := fun t => by
    induction t using Finset.induction with
    | empty => exact ⟨0, 0, by simp, by simp, by simp, by simp⟩
    | insert k t _ ih =>
      obtain ⟨p, q, h1, h2, h3, h4⟩ := ih
      obtain ⟨e, u, e1, u1, -, e2, e3, hDecompAux⟩ := d.exists_fitting_idempotent (mul_mem (hIntertwinerMem k).1 (n0 k).1) (ce (hIntertwinerMem k).2 (n0 k).2)
      have a1 := e1.2 q h2.1
      have a2 := e1.2 _ (n0 k).1
      have a3 := e1.2 _ (mul_mem h1.1 h2.1)
      have : (p * e + u * n' k * (1 - e)) * (e * q + (1 - e) * n k) = p * q * e + (1 - e) := by
        linear_combination (norm := noncomm_ring) p * e2 * (q - n k) - u * n' k * e2 * (q - n k) - p * a1 +
          u * n' k * a2 + hDecompAux - u * e3
      refine ⟨p * e + u * n' k * (1 - e), e * q + (1 - e) * n k, ⟨add_mem (mul_mem h1.1 e1.1) (mul_mem (mul_mem u1.1 (hIntertwinerMem k).1)
        (sub_mem (one_mem _) e1.1)), fun a m => ?_⟩, ⟨add_mem (mul_mem e1.1 h2.1) (mul_mem (sub_mem (one_mem _) e1.1) (n0 k).1),
          fun a m => ?_⟩, ?_, fun l m => ?_⟩
      · linear_combination (norm := noncomm_ring) h1.2 a m * e + (p - u * n' k) * e1.2 _ (f1 a m) +
          u1.2 a m * n' k * (1 - e) + u * (hIntertwinerMem k).2 a m * (1 - e)
      · linear_combination (norm := noncomm_ring) e1.2 _ (f1 a m) * (q - n k) + e * h2.2 a m + (1 - e) * (n0 k).2 a m
      · rw [this]
        generalize p * q = r at h3 a3
        linear_combination (norm := noncomm_ring) (1 - r) * a3 * e + h3 * e * e + (1 - r) * e2
      · rw [this, a3, add_mul, mul_assoc e]
        obtain rfl | m := Finset.mem_insert.1 m
        · rw [← mul_assoc, ← a3, sub_mul, mul_assoc _ e, ← e1.2 _ (mul_mem (hIntertwinerMem l).1 (n0 l).1), e3]; simp
        · rw [h4 l m, ← add_mul, add_sub_cancel, one_mul]
  obtain ⟨p, q, -, h2, -, h4⟩ := ind Finset.univ
  refine ⟨q, h2.1, IsUnit.of_mul_eq_one_right p ?_, h2.2⟩
  have u : IsUnit (∑ k, n' k * n k) := by
    have o := mul_mem d'.height_mul2.1 (show _ ∈ A ⊓ Subalgebra.centralizer K (A : Set (Matrix ι ι K)) from d.height_mul2)
    have z := IsUnit.of_mul_eq_one_right _ hCubeEq
    have u := ((IsUnit.of_mul_eq_one_right _ hWSpec).mul z).mul z
    rw [hIntertwinerAux, n1]
    generalize (∑ k, ρ k * ρ' k) * ∑ j, b j * b' j = w at o u ⊢
    rw [Finset.mul_sum] at u
    rwa [Finset.sum_congr rfl fun j _ => show b j * w * b' j = w * (b j * b' j) by rw [o.2 _ (d.m' j).1, mul_assoc]]
  exact u.mul_right_cancel (by rw [one_mul, Finset.mul_sum]; exact Finset.sum_congr rfl h4)

end PureShimura2.HasPermutationExpansion
