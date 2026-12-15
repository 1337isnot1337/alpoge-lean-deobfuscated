/- Reading edition
Develops lemmas on matrices diagonalized by an invertible change of basis, covering
kernels, powers and polynomial evaluation, and uses them to find regular semisimple
elements in toral subspaces of a structure-constant Lie algebra.
-/

import P.PureShimura.S.ScalarExtensionAndSemisimpleLieMatrices

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix Polynomial Module LieAlgebra LieModule

variable {ι R k K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Field K] {c : ι → Matrix ι ι ℤ}
variable {P P' A B g δ : Matrix ι ι k} {d : ι → k} {v : ι → k}
theorem transpose_row_ne_zero (e : P * P' = 1) (i) : Pᵀ i ≠ 0 := fun p => by
  have : P' i ⬝ᵥ Pᵀ i = 1 := show (P' * P) i i = 1 by rw [mul_eq_one_comm.1 e, one_apply_eq]
  simp [p] at this
theorem mulVec_eq_zero_of_diagonal (e : P * P' = 1) (h : A * P = P * diagonal d) (z : ∀ i, d i = 0 → B *ᵥ Pᵀ i = 0) (a : A *ᵥ v = 0) : B *ᵥ v = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, v = P *ᵥ u := ⟨P' *ᵥ v, by rw [mulVec_mulVec, e, one_mulVec]⟩
  have := congrArg (P' *ᵥ ·) a
  simp only [mulVec_mulVec, h, ← mul_assoc, mul_eq_one_comm.1 e, one_mul, mulVec_zero] at this
  rw [show P *ᵥ u = ∑ j, u j • Pᵀ j by ext; simp [mulVec, dotProduct, mul_comm], mulVec_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mulVec_smul]
  exact smul_eq_zero.2 ((mul_eq_zero.1 ((mulVec_diagonal _ _ j).symm.trans (congrFun this j))).symm.imp_right (z j))
theorem mulVec_eq_zero_of_diag_zero_imp {d'} (e : P * P' = 1) (h : A * P = P * diagonal d) (h' : B * P = P * diagonal d') (z : ∀ i, d i = 0 → d' i = 0)
    (a : A *ᵥ v = 0) : B *ᵥ v = 0 := mulVec_eq_zero_of_diagonal e h (fun i p => by rw [(mul_diagonal_iff_mulVec_cols _ _ _).1 h', z i p, zero_smul]) a
theorem hPrimeCase (e : P * P' = 1) (h : A * P = P * diagonal d) {i} : A *ᵥ Pᵀ i = 0 ↔ d i = 0 := by
  rw [(mul_diagonal_iff_mulVec_cols _ _ _).1 h, smul_eq_zero_iff_left (transpose_row_ne_zero e i)]
theorem pow_mul_eq_mul_diagonal_pow (h : A * P = P * diagonal d) (m : ℕ) : A ^ m * P = P * diagonal (d ^ m) :=
  diagonal_pow d m ▸ (SemiconjBy.pow_right h.symm m).symm
theorem sub_one_mul_eq_mul_diagonal_sub_one (h : A * P = P * diagonal d) : (A - 1) * P = P * diagonal (d - 1) := by
  rw [sub_mul, h, one_mul, ← mul_sub_one, ← diagonal_one, diagonal_sub]; rfl
theorem aeval_mul_eq_mul_diagonal_eval (h : A * P = P * diagonal d) (p : k[X]) : aeval A p * P = P * diagonal fun i => p.eval (d i) := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  ext i j
  simp [pow_mul_eq_mul_diagonal_pow h, Matrix.sum_apply, eval_eq_sum_range, Finset.mul_sum, mul_left_comm]
theorem exists_integral_conjugate (e : P * P' = 1) (h : A * P = P * diagonal d) : P' * A * P = diagonal d := by
  rw [mul_assoc, h, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem sub_one_mulVec_eq_zero_iff {g : Matrix ι ι R} {v} : (g - 1) *ᵥ v = 0 ↔ g *ᵥ v = v := by rw [sub_mulVec, one_mulVec, sub_eq_zero]
theorem map_sub_one (φ : R →+* k) (g : Matrix ι ι R) : (g - 1).map φ = g.map φ - 1 := by
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
theorem exists_iterated_contraction (h : ∀ v, B *ᵥ B *ᵥ v = 0 → B *ᵥ v = 0) (x) : ∃ a z, B *ᵥ a = 0 ∧ x = a + B *ᵥ z := by
  have := (Submodule.isCompl_iff_disjoint (LinearMap.range B.mulVecLin) (LinearMap.ker B.mulVecLin)
    B.mulVecLin.finrank_range_add_finrank_ker.ge).2 (Submodule.disjoint_def.2 fun _ ⟨v, a⟩ b => a ▸ h v (a ▸ b :))
  obtain ⟨_, ⟨z, rfl⟩, a, b, e⟩ := Submodule.mem_sup.1 (this.sup_eq_top.ge (Submodule.mem_top (x := x)))
  exact ⟨a, z, b, e.symm.trans (add_comm _ _)⟩
def SubFamily (A : Matrix ι ι K) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : K →+* k), ∃ (P P' : Matrix ι ι k) (d : ι → k),
  P * P' = 1 ∧ A.map φ * P = P * diagonal d ∧ ∀ i j, d i = d j → i = j ∨ d i = 0
theorem SubFamily.map {A : Matrix ι ι K} (h : SubFamily A) (ψ : K →+* k) : SubFamily (A.map ψ) := fun k' _ _ φ => h k' (φ.comp ψ)
theorem SubFamily.smul (h : SubFamily A) {u : k} (z : u ≠ 0) : SubFamily (u • A) := fun k' _ _ φ =>
  let ⟨P, P', d, e, a, b⟩ := h k' φ
  ⟨P, P', φ u • d, e, by rw [diagonal_smul, mul_smul_comm, ← a, ← smul_mul_assoc]; congr 1; ext; simp, fun i j p =>
    (b i j (mul_left_cancel₀ ((map_ne_zero φ).2 z) p)).imp_right fun q => by simp [q]⟩
theorem quarterMin [Algebra K k] {A B : Matrix ι ι K} (h : ∀ v, A *ᵥ v = 0 → B *ᵥ v = 0) (v : ι → k) (a : A.map (algebraMap K k) *ᵥ v = 0) :
    B.map (algebraMap K k) *ᵥ v = 0 := eq_zero_of_dual_comp_eq_zero fun φ => by
  rw [dual_comp_mulVec_map]; exact h _ (by rw [← dual_comp_mulVec_map, a]; exact funext fun _ => φ.map_zero)
theorem down2 (φ : K →+* k) {A : Matrix ι ι K} {v : ι → K} : A.map φ *ᵥ (φ ∘ v) = 0 ↔ A *ᵥ v = 0 := by
  rw [← map_comp_mulVec2]; simp [funext_iff]
theorem SubFamily.indexWeight (h : SubFamily A) {U : Submodule k (ι → k)} (s : ∀ v, A *ᵥ v = 0 → v ∈ U) (z : A = 0 ∨ ∃ v ≠ 0, A *ᵥ v = 0) :
    Fintype.card ι ≤ (minpoly k A).natDegree - 1 + finrank k U := by
  classical
  let k' := AlgebraicClosure k
  obtain ⟨P, P', d, e, a, b⟩ := h k' (algebraMap k k')
  have h1 : Fintype.card {i // d i = 0} ≤ finrank k U := by
    let β := finBasis k U
    have l : ex k' U ≤ .span k' (Set.range fun j => algebraMap k k' ∘ (β j).1) := extend_le fun x m => by
      rw [show algebraMap k k' ∘ x = ∑ j, β.repr ⟨x, m⟩ j • algebraMap k k' ∘ (β j).1 by
        ext i
        have := congrFun (congrArg Subtype.val (β.sum_repr ⟨x, m⟩)) i
        refine (congrArg (algebraMap k k') this.symm).trans ?_
        simp [Algebra.smul_def, -Basis.sum_repr]]
      exact sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have i : LinearIndependent k' fun i : {i // d i = 0} => Pᵀ i.1 :=
      (linearIndependent_cols_iff_isUnit.2 (.of_mul_eq_one _ e)).comp _ Subtype.val_injective
    rw [← finrank_span_eq_card i]
    exact (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => l (mem_extension_of_kernel_subset s ((hPrimeCase e a).2 i.2))))).trans
      ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  have m0 : (minpoly k A).map (algebraMap k k') ≠ 0 := map_ne_zero (minpoly.ne_zero_of_finite k A)
  have h2 : ∀ i, d i ∈ ((minpoly k A).map (algebraMap k k')).roots.toFinset := fun i => Multiset.mem_toFinset.2 ((mem_roots m0).2
    ((hPrimeCase e (aeval_mul_eq_mul_diagonal_eval a _)).1 (by rw [← aeval_map, minpoly.aeval, Matrix.map_zero _ (map_zero _), zero_mulVec])))
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  obtain ⟨i, hi⟩ : ∃ i, d i = 0 := by
    by_contra! n
    rcases z with rfl | ⟨v, p, q⟩
    · exact n i₀ ((hPrimeCase e a).1 (by simp))
    · exact p (by simpa [funext_iff] using mulVec_eq_zero_of_diagonal (B := 1) e a (fun i t => (n i t).elim) ((down2 _).2 q))
  have h3 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun i => ¬ d i = 0) d
    (fun j p => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨by simpa using p, h2 j⟩)) fun j p l _ q => (b j l q).resolve_right (by simpa using p)
  rw [Finset.card_erase_of_mem (hi ▸ h2 i)] at h3
  have h4 := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le (p := minpoly k A) (f := algebraMap k k')))
  have h5 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => d i = 0
  rw [Fintype.card_subtype] at h1
  rw [Finset.card_univ] at h5
  omega
theorem SubFamily.right_base_of_compatible_forms (h : SubFamily A) (r : A * g = g * A) (z : ∀ v, A *ᵥ v = 0 → g *ᵥ v = v) : g ∈ Algebra.adjoin k {A} := by
  obtain ⟨k', _, _, _⟩ : ∃ (k' : Type) (_ : Field k') (_ : Algebra k k'), IsAlgClosed k' := ⟨AlgebraicClosure k, _, inferInstance, inferInstance⟩
  obtain ⟨P, P', d, e, a, b⟩ := h k' (algebraMap k k')
  obtain ⟨γ, f, f'⟩ := exists_diagonal_of_commute e a b (M := g.map (algebraMap k k')) (μ := 1) (by rw [← Matrix.map_mul, r, Matrix.map_mul]) fun v p => by
    rw [one_smul, ← sub_one_mulVec_eq_zero_iff, ← map_sub_one]
    exact quarterMin (fun v q => sub_one_mulVec_eq_zero_iff.2 (z v q)) v p
  obtain ⟨q, hq⟩ := (exists_eval_eq_iff d γ).2 fun i j p => (b i j p).elim (congrArg γ) fun t => (f' i t).trans (f' j (p ▸ t)).symm
  have := aeval_mul_eq_mul_diagonal_eval a q
  simp only [hq] at this
  replace : g.map (algebraMap k k') = aeval (A.map (algebraMap k k')) q := (IsUnit.of_mul_eq_one P' e).mul_right_cancel (f.trans this.symm)
  obtain ⟨φ, hφ⟩ := exists_linear_retraction (K := k) (k := k')
  have : g = ∑ m ∈ Finset.range (q.natDegree + 1), φ (q.coeff m) • A ^ m := by
    ext i j
    rw [← hφ (g i j)]
    rw [← map_apply (f := algebraMap k k'), this, aeval_eq_sum_range, Matrix.sum_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Matrix.map_pow, Matrix.smul_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul]
    exact mul_comm _ _
  rw [this]
  exact Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton k A) _) _

variable (h : IsLieStructure c) [CharZero k] [CharZero K]
include h
theorem IsLieStructure.genericFiberMap {x y : ι → R} (e : structureMatrix3 c R x *ᵥ y = 0) : structureMatrix3 c R x * structureMatrix3 c R y = structureMatrix3 c R y * structureMatrix3 c R x :=
  sub_eq_zero.1 (by rw [← h.monoElt, e]; exact (structureMatrixLinear c R).map_zero)
theorem IsLieStructure.swapLabel {x y : ι → R} (e : structureMatrix3 c R x *ᵥ y = 0) : structureMatrix3 c R y *ᵥ x = 0 := by rw [h.alt, e, neg_zero]
theorem IsLieStructure.structureMatrix_mulVec_eq_zero_extend [Algebra K k] {𝔱 : Submodule K (ι → K)} (structureMatrix_mulVec_eq_zero : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, structureMatrix3 c K a *ᵥ b = 0) :
    ∀ a ∈ ex k 𝔱, ∀ b ∈ ex k 𝔱, structureMatrix3 c k a *ᵥ b = 0 := fun _ p _ =>
  mulVec_eq_zero_on_extension fun x q => h.swapLabel (mulVec_eq_zero_on_extension (fun y r => by rw [← ad_map_ringHom, down2, structureMatrix_mulVec_eq_zero x q y r]) p)
theorem IsLieStructure.sector_and_auxiliary_inputs (𝔱 : Submodule K (ι → K)) (structureMatrix_mulVec_eq_zero : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, structureMatrix3 c K a *ᵥ b = 0)
    (left_combined_of_linear_input : ∀ x, (∀ a ∈ 𝔱, structureMatrix3 c K a *ᵥ x ∈ 𝔱) → x ∈ 𝔱) : ∃ t ∈ 𝔱, (∀ b, structureMatrix3 c K t *ᵥ b = 0 → b ∈ 𝔱) ∧ SubFamily (structureMatrix3 c K t) := by
  let k := AlgebraicClosure K
  obtain ⟨P, P', d, e, f, s⟩ := h.exists_simultaneous_diagonalization2 (ex k 𝔱) (h.structureMatrix_mulVec_eq_zero_extend structureMatrix_mulVec_eq_zero) fun x p => mem_extension_iff_dual_comp_mem.2 fun φ => left_combined_of_linear_input _ fun a q => by
    rw [← dual_comp_mulVec_map, ad_map_ringHom]; exact mem_extension_iff_dual_comp_mem.1 (p _ (mem_extend q)) φ
  let W : Option ι → (ι → k) →ₗ[k] k := fun i => i.elim 0 fun i =>
    entryLinearMap k k i i ∘ₗ LinearMap.mulRight k P ∘ₗ LinearMap.mulLeft k P' ∘ₗ structureMatrixLinear c k
  have hW : ∀ a i, W (some i) a.1 = d a i := fun a i => (congrFun (congrFun (exists_integral_conjugate e (f a)) i) i).trans (diagonal_apply_eq _ _)
  let w : Option ι → 𝔱 →ₗ[K] k := fun i => (W i).restrictScalars K ∘ₗ (Algebra.linearMap K k).compLeft ι ∘ₗ 𝔱.subtype
  obtain ⟨t, ht⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p : {p : Option ι × Option ι // w p.1 ≠ w p.2} => LinearMap.ker (w p.1.1 - w p.1.2))
    fun p q => p.2 (sub_eq_zero.1 (LinearMap.ker_eq_top.1 q))
  let T : ex k 𝔱 := ⟨_, mem_extend t.2⟩
  have q : ∀ i j, W i T.1 = W j T.1 → ∀ a : ex k 𝔱, W i a.1 = W j a.1 := fun i j p a =>
    extend_le (W := LinearMap.eqLocus (W i) (W j)) (fun x m => LinearMap.congr_fun
      (by_contra fun n => ht ⟨(i, j), n⟩ (sub_eq_zero.2 p) : w i = w j) ⟨x, m⟩) a.2
  refine ⟨t, t.2, fun b p => left_combined_of_linear_input b fun a m => ?_, fun k' _ _ φ => ?_⟩
  · have := mulVec_eq_zero_of_diag_zero_imp e (f T) (f ⟨_, mem_extend m⟩) (fun i z => (hW _ i).symm.trans (q (some i) none ((hW T i).trans z) _))
      (v := algebraMap K k ∘ b) (by rw [← ad_map_ringHom, down2, p])
    rw [← ad_map_ringHom, down2] at this
    exact this ▸ 𝔱.zero_mem
  · letI := φ.toAlgebra
    let ψ : k →ₐ[K] k' := IsAlgClosed.lift
    have := congrArg (Matrix.map · ψ) (f T)
    simp only [Matrix.map_mul, diagonal_map (map_zero ψ)] at this
    refine ⟨P.map ψ, P'.map ψ, ψ ∘ d T, by rw [← Matrix.map_mul, e]; simp, (congrArg (· * _) ?_).trans this, fun i j p =>
      (s i j fun a => by rw [← hW, ← hW, q (some i) (some j) (by rw [hW, hW, ψ.injective p])]).imp_right fun z => by simp [z]⟩
    rw [ad_map_ringHom]
    exact ((ad_map_ringHom ψ.toRingHom _).trans (congrArg _ (funext fun i => ψ.commutes _))).symm
theorem IsLieStructure.torus_fixing_statement [IsAlgClosed k] {t : ι → k} (s : SubFamily (structureMatrix3 c k t))
    (structureMatrix_mulVec_eq_zero : ∀ u v, structureMatrix3 c k t *ᵥ u = 0 → structureMatrix3 c k t *ᵥ v = 0 → structureMatrix3 c k u *ᵥ v = 0)
    (hm : ∀ x, δ * structureMatrix3 c k x = structureMatrix3 c k (δ *ᵥ x) * δ) (u : δ.det ≠ 0) (fx : ∀ v, structureMatrix3 c k t *ᵥ v = 0 → δ *ᵥ v = v)
    (hFlatRep : ∀ m : ℕ, 0 < m → ∀ v, (δ ^ m - 1) *ᵥ v = 0 → structureMatrix3 c k t *ᵥ v = 0) (hg : g ∈ LocalChartModel k c) (r : δ * g = g * δ)
    (z : structureMatrix3 c k t *ᵥ v = 0) : g *ᵥ v = v := by
  obtain ⟨P, P', d, e, a, b⟩ := s k (RingHom.id k)
  replace a : structureMatrix3 c k t * P = _ := a
  obtain ⟨γ, f, f'⟩ := exists_diagonal_of_commute e a b (M := δ) (μ := 1) (by rw [hm, fx t (h.structureMatrix_mulVec_self t)]) fun v p => by rw [fx v p, one_smul]
  have n : ∀ i, γ i ≠ 0 := fun i p => transpose_row_ne_zero e i (eq_zero_of_mulVec_eq_zero u ((hPrimeCase e f).2 p))
  have t1 : ∀ i (m : ℕ), 0 < m → γ i ^ m = 1 → d i = 0 := fun i m p q =>
    (hPrimeCase e a).1 (hFlatRep m p _ ((hPrimeCase e (sub_one_mul_eq_mul_diagonal_sub_one (pow_mul_eq_mul_diagonal_pow f m))).2 (sub_eq_zero.2 q)))
  have := mulVec_eq_zero_of_diagonal (B := g - 1) e a (fun i p => ?_) z
  · rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
  rw [sub_mulVec, one_mulVec, sub_eq_zero]
  refine fixes_zero_weight_vector_of_grading h.inj e (fun i => Additive.ofMul (Units.mk0 _ (n i))) (fun i q m m0 w => q (Units.ext (f' i (t1 i m m0 (congrArg Units.val w)))))
    (fun i a' b' q => ⟨Units.ext ((partitionEntropy e f (v := 0) ?_ q).trans (add_zero _)), fun w => ?_⟩) hg
    (fun a' b' q => by_contra fun w => q (Units.ext (show γ a' = γ b' by simpa using partitionEntropy e f (u := 1) (v := 0) (by simpa using r) w))) i (Units.ext (f' i p))
  · rw [hm, (mul_diagonal_iff_mulVec_cols _ _ _).1 f, structureMatrix_eq_linear, map_smul, smul_mul_assoc, zero_smul, add_zero]; rfl
  · have w := (hPrimeCase e a).2 (t1 i 1 one_pos ((pow_one _).trans (congrArg Units.val w)))
    obtain ⟨γ', y, -⟩ := exists_diagonal_of_commute e a b (μ := 0) (h.genericFiberMap w) fun v p => by rw [structureMatrix_mulVec_eq_zero _ v w p, zero_smul]
    exact by_contra fun x => q (by rw [exists_integral_conjugate e y, diagonal_apply_ne _ x])
theorem IsLieStructure.tripleUltrafilter (r : ∀ x, structureMatrix3 c k (A *ᵥ x) = A * structureMatrix3 c k x - structureMatrix3 c k x * A) : ∃ y, structureMatrix3 c k y = A := by
  obtain ⟨y, hy⟩ := LieDerivation.IsKilling.exists_eq_ad (R := k) (L := LieCarrier h k) ⟨A.mulVecLin, fun x y : ι → k =>
    show A *ᵥ structureMatrix3 c k x *ᵥ y = structureMatrix3 c k x *ᵥ A *ᵥ y - structureMatrix3 c k y *ᵥ A *ᵥ x by
      rw [h.alt k y, r, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; abel⟩
  exact ⟨y, ext_iff_mulVec.2 fun x => (LieDerivation.ad_apply_apply (R := k) (L := LieCarrier h k) y x).symm.trans (DFunLike.congr_fun hy x)⟩
theorem IsLieStructure.intervalGrading (e : P * P' = 1) (inducedMap : ∀ i a b, (P' * structureMatrix3 c k (Pᵀ i) * P) a b ≠ 0 → d a = d i + d b) :
    ∃ y, structureMatrix3 c k y * P = P * diagonal d := by
  have e' := mul_eq_one_comm.1 e
  have f : P * diagonal d * P' * P = P * diagonal d := by rw [mul_assoc, e', mul_one]
  refine (h.tripleUltrafilter (A := P * diagonal d * P') fun x => ?_).imp fun y q => by rw [q, f]
  obtain ⟨u, rfl⟩ : ∃ u, x = P *ᵥ u := ⟨P' *ᵥ x, by rw [mulVec_mulVec, e, one_mulVec]⟩
  rw [show P *ᵥ u = ∑ j, u j • Pᵀ j by ext; simp [mulVec, dotProduct, mul_comm]]
  simp only [mulVec_sum, mulVec_smul, structureMatrix_eq_linear, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, (mul_diagonal_iff_mulVec_cols _ _ _).1 f]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have : d i • (P' * structureMatrix3 c k (Pᵀ i) * P) = diagonal d * (P' * structureMatrix3 c k (Pᵀ i) * P) - P' * structureMatrix3 c k (Pᵀ i) * P * diagonal d := by
    ext a b
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases z : (P' * structureMatrix3 c k (Pᵀ i) * P) a b = 0
    · simp [z]
    · rw [inducedMap i a b z]; ring
  have := congrArg (P * · * P') this
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← mul_assoc, e, one_mul] at this
  simp only [mul_assoc, e, mul_one] at this ⊢
  exact this
theorem IsLieStructure.galois_statement_of_inputs {δ : Matrix ι ι K} (hm : ∀ x, δ * structureMatrix3 c K x = structureMatrix3 c K (δ *ᵥ x) * δ) (u : δ.det ≠ 0) (s : (minpoly K δ).Separable) :
    (∀ m v, (δ ^ m - 1) *ᵥ (δ ^ m - 1) *ᵥ v = 0 → (δ ^ m - 1) *ᵥ v = 0) ∧ ∃ M : ℕ, 0 < M ∧
      (∀ m : ℕ, 0 < m → ∀ v, (δ ^ m - 1) *ᵥ v = 0 → (δ ^ M - 1) *ᵥ v = 0) ∧
      ∀ b, (∀ a, (δ ^ M - 1) *ᵥ a = 0 → structureMatrix3 c K a *ᵥ b = 0) → (δ ^ M - 1) *ᵥ b = 0 := by
  let k := AlgebraicClosure K
  let φ := algebraMap K k
  obtain ⟨P, P', γ, e, f⟩ := exists_simultaneous_diagonalization3 (fun _ : Unit => δ.map φ) (fun _ _ => rfl) fun _ => semisimple_map_of_separable_minpoly φ s
  replace f := f ()
  generalize γ () = γ at f
  have p : ∀ m : ℕ, (δ ^ m - 1).map φ * P = P * diagonal (γ ^ m - 1) := fun m => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_pow, sub_one_mul_eq_mul_diagonal_sub_one (pow_mul_eq_mul_diagonal_pow f m)]
  have n : ∀ i, γ i ≠ 0 := fun i p => transpose_row_ne_zero e i (eq_zero_of_mulVec_eq_zero (φ.map_det δ ▸ (map_ne_zero φ).2 u :) ((hPrimeCase e f).2 p))
  have t : ∀ i (m : ℕ), 0 < m → γ i ^ m = 1 → γ i ^ ∏ j, max 1 (orderOf (γ j)) = 1 := fun i m a b => orderOf_dvd_iff_pow_eq_one.1
    (max_eq_right (a := 1) (isOfFinOrder_iff_pow_eq_one.2 ⟨m, a, b⟩).orderOf_pos ▸
      Finset.dvd_prod_of_mem (fun j => max 1 (orderOf (γ j))) (Finset.mem_univ i))
  refine ⟨fun m v a => (down2 φ).1 (mulVec_eq_zero_of_diag_zero_imp e (pow_mul_eq_mul_diagonal_pow (p m) 2) (p m) (fun i => eq_zero_of_pow_eq_zero) ?_), _,
    Finset.prod_pos fun j _ => le_max_left 1 (orderOf (γ j)), fun m m0 v a => (down2 φ).1 (mulVec_eq_zero_of_diag_zero_imp e (p m) (p _)
      (fun i z => sub_eq_zero.2 (t i m m0 (sub_eq_zero.1 z))) ((down2 φ).2 a)), fun b a => ?_⟩
  · rw [← Matrix.map_pow, down2, pow_two, ← mulVec_mulVec, a]
  obtain ⟨l, hl⟩ := lam fun i => Additive.ofMul (Units.mk0 _ (n i))
  obtain ⟨y, hy⟩ := h.intervalGrading e (d := fun i => (l (Additive.ofMul (Units.mk0 _ (n i))) : k)) fun i a' b' q => by
    rw [← Rat.cast_add, ← l.map_add]
    refine congrArg (fun x => (l x : k)) (Units.ext ((partitionEntropy e f (v := 0) ?_ q).trans (add_zero _)))
    have : ∀ x, δ.map φ * structureMatrix3 c k x = structureMatrix3 c k (δ.map φ *ᵥ x) * δ.map φ := fun x =>
      extend_le (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft k (δ.map φ) ∘ₗ structureMatrixLinear c k)
        (LinearMap.mulRight k (δ.map φ) ∘ₗ structureMatrixLinear c k ∘ₗ (δ.map φ).mulVecLin)) (fun x _ => by
          have := congrArg (Matrix.map · φ) (hm x)
          simp only [Matrix.map_mul, ad_map_ringHom, map_comp_mulVec2] at this
          exact this) (mem_extension_iff_dual_comp_mem.2 fun _ => trivial)
    rw [this, (mul_diagonal_iff_mulVec_cols _ _ _).1 f, structureMatrix_eq_linear, map_smul, smul_mul_assoc, zero_smul, add_zero]; rfl
  have q := fun v => mulVec_eq_zero_of_diag_zero_imp (v := v) e hy (p _) fun i z => sub_eq_zero.2 (by_contra fun w =>
    hl i (fun m m0 x => w (t i m m0 (congrArg Units.val x))) (Rat.cast_eq_zero.1 z))
  exact (down2 φ).1 (q _ (h.swapLabel (ad_map_ringHom φ b ▸ quarterMin (fun v x => h.swapLabel (a v x)) y (q y (h.structureMatrix_mulVec_self y)))))

end PureShimura2.BinaryField
