/- Reading edition
Uses Schur complements and block determinants to build orthogonal frames in subspaces with
controlled minors, computing the Fubini–Study form in such frames and bounding product
determinants.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace ProjectiveVarieties2.OperatorModel.FrameDeterminantBounds2
open SmoothHypersurfaces2.OperatorModel

theorem det_eq_schur_complement_of_corner_one {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (h : Q 0 0 = 1) :
    Q.det = (Matrix.of fun j b : Fin n => Q j.succ b.succ - Q j.succ 0 * Q 0 b.succ).det := by
  let c : Fin (n + 1) → ℂ := Fin.cons 0 fun j => Q j.succ 0
  rw [det_eq_of_forall_row_eq_smul_add_const (A := Q) (B := Matrix.of fun i j => Q i j - c i * Q 0 j) c 0 rfl (fun i j => by simp [c]),
    det_succ_column_zero, Fin.sum_univ_succ]
  simp [c, h]
  rfl

theorem exists_blockDiagonal_det {r n : ℕ} (P : Fin r → SquareMatrix n) : ∃ D : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ, D.det = ∏ i, (P i).det ∧
    ∀ (M : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ) a b, (M * D) a b = ∑ j, M a (b.1, j) * P b.1 j b.2 := by
  refine ⟨(blockDiagonal P).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _), by rw [det_submatrix_equiv_self, det_blockDiagonal], fun M a b => ?_⟩
  rw [mul_apply, Fintype.sum_prod_type_right]
  simp [blockDiagonal_apply]

theorem exists_orthogonal_frame_det_le (gp : GramDeterminantProperties) {N n : ℕ} (x : E N) (T : Submodule ℂ (E N)) (hT : Module.finrank ℂ T = n + 1) (hx : x ∈ T) (h0 : x ≠ 0) :
    ∃ (f : Fin (n + 1) → E N) (κ : ℝ), 0 < κ ∧ κ ^ 2 ≤ N ∧ f 0 = x ∧ (∀ a, f a ∈ T) ∧ (∀ a b, pairing2 (f a) (f b) = if a = b then pairing2 x x else 0) ∧ pairing2 x x ≠ 0 ∧
      (∀ v ∈ T, ∃ m : Fin (n + 1) → ℂ, v = ∑ c, m c • f c) ∧
      ∀ S : Fin (n + 1) → Fin N, ‖(Matrix.of fun a b => f a (S b)).det‖ ≤ (κ * ‖x‖) ^ (n + 1) := by
  let L := (WithLp.linearEquiv 2 ℂ (E N)).symm
  let T' : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := T.map L.toLinearMap
  have mem : ∀ v : EuclideanSpace ℂ (Fin N), v ∈ T' ↔ v.ofLp ∈ T := fun v => Submodule.mem_map_equiv T
  have hInnerEq : ∀ u v : EuclideanSpace ℂ (Fin N), pairing2 u.ofLp v.ofLp = ⟪u, v⟫_ℂ := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, pairing2, dotProduct_comm]
  let x' : T' := ⟨WithLp.toLp 2 x, (mem _).2 hx⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ‖x'‖ := ⟨_, rfl⟩
  have hNuPos : 0 < ν := hν ▸ norm_pos_iff.2 fun h => h0 (congrArg (fun v : T' => v.1.ofLp) h)
  have hNuNe : (ν : ℂ) ≠ 0 := by exact_mod_cast hNuPos.ne'
  have x0 : 0 < ‖x‖ := norm_pos_iff.2 h0
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (E := T') (ι := Fin (n + 1))
    (by rw [Fintype.card_fin, ← hT]; exact LinearEquiv.finrank_map_eq L T) (v := fun _ => (ν⁻¹ : ℂ) • x') (s := {0})
    (orthonormal_subsingleton_iff.2 fun i => by simp [norm_smul, ← hν, abs_of_pos hNuPos, hNuPos.ne', -Submodule.coe_norm, -AddSubgroupClass.coe_norm])
  have hNuSmul : (ν : ℂ) • b 0 = x' := by rw [hb 0 rfl, smul_inv_smul₀ hNuNe]
  have io : ∀ a c, pairing2 ((ν : ℂ) • b a).1.ofLp ((ν : ℂ) • b c).1.ofLp = if a = c then (ν : ℂ) ^ 2 else 0 := fun a c => by
    rw [hInnerEq, ← Submodule.coe_inner, inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
    split_ifs <;> simp [sq]
  have hInnerSelf : pairing2 x x = (ν : ℂ) ^ 2 := by simpa only [hNuSmul, ite_true] using io 0 0
  refine ⟨fun a => ((ν : ℂ) • b a).1.ofLp, ν / ‖x‖, by positivity, ?_, by simp only [hNuSmul]; rfl, fun a => (mem _).1 (Subtype.prop _), by rw [hInnerSelf]; exact io,
    by rw [hInnerSelf]; exact pow_ne_zero _ hNuNe, fun v hvMem => ?_, fun S => ?_⟩
  · rw [div_pow, div_le_iff₀ (by positivity), hν, Submodule.coe_norm, EuclideanSpace.norm_sq_eq]
    calc _ ≤ ∑ _i : Fin N, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
      _ = _ := by simp
  · let v' : T' := ⟨WithLp.toLp 2 v, (mem _).2 hvMem⟩
    refine ⟨fun c => b.repr v' c / ν, ?_⟩
    have := congrArg (fun v : T' => v.1.ofLp) (b.sum_repr v')
    refine Eq.trans this.symm ?_
    simp [smul_smul, hNuNe, -Complex.coe_smul]
  · obtain ⟨-, -, p, -, q, -⟩ := gp (EuclideanSpace ℂ (Fin N)) (n + 1) fun a => ((ν : ℂ) • b a).1
    have q := q fun a => EuclideanSpace.single (S a) 1
    have nb : ∀ a, ‖((ν : ℂ) • b a).1‖ = ν := fun a => by
      rw [← Submodule.coe_norm, norm_smul, b.orthonormal.1 a]
      simp [hNuPos.le]
    simp only [nb, EuclideanSpace.inner_single_left, PiLp.norm_single, norm_one, one_pow, Finset.prod_const_one, mul_one, map_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at p q
    rw [div_mul_cancel₀ _ x0.ne', ← det_transpose]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((q.trans p).trans_eq (by ring))

theorem fubiniStudy_orthogonal_frame {N n : ℕ} (f : Fin (n + 1) → E N) (h : ∀ a b, pairing2 (f a) (f b) = if a = b then pairing2 (f 0) (f 0) else 0) (h0 : pairing2 (f 0) (f 0) ≠ 0)
    (m m' : Fin (n + 1) → ℂ) : fubiniStudyForm (f 0) (∑ c, m c • f c) (∑ c, m' c • f c) = ∑ j : Fin n, m j.succ * star (m' j.succ) := by
  have a : ∀ u (m : Fin (n + 1) → ℂ), pairing2 u (∑ c, m c • f c) = ∑ c, m c * pairing2 u (f c) := fun u m => by simp [pairing2, dotProduct_sum]
  have b : ∀ u (m : Fin (n + 1) → ℂ), pairing2 (∑ c, m c • f c) u = ∑ c, star (m c) * pairing2 (f c) u := fun u m => by simp [pairing2, sum_dotProduct]
  obtain ⟨q, hq⟩ : ∃ q, pairing2 (f 0) (f 0) = q := ⟨_, rfl⟩
  rw [hq] at h h0
  simp only [fubiniStudyForm, a, b, h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul]
  rw [Fin.sum_univ_succ]
  field_simp
  ring

theorem norm_det_block_eq (gp : GramDeterminantProperties) {N n r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (φ : Fin r × Fin n ≃ ι) (x : Fin r → E N) (T : Fin r → Submodule ℂ (E N)) (A : Fin r → ι → E N)
    (l : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (hT : ∀ i, Module.finrank ℂ (T i) = n + 1 ∧ x i ∈ T i ∧ x i (l i) = 1 ∧ ∀ a, A i a ∈ T i ∧ A i a (l i) = 0) :
    ∃ (w : Fin r → Fin (n + 1) → E N) (μ : ℝ), (∀ i, (∀ a, w i a ∈ T i) ∧ ∀ S' : Fin (n + 1) → Fin N, ‖(Matrix.of fun a b => w i a (S' b)).det‖ ≤ ‖x i‖ ^ (n + 1)) ∧
      (∑ i, Matrix.of fun a b => fubiniStudyForm (x i) (A i a) (A i b)).det.re = μ ^ 2 ∧ ∃ κ : ℝ, κ ^ 2 ≤ N ^ ((n + 1) * r) ∧
      ‖(Matrix.of fun a b : Fin r × Fin n => A b.1 (φ a) (S b.1 b.2)).det‖ =
        κ * μ * ‖∏ i, (Matrix.of fun a b => w i a ((Fin.cons (l i) (S i) : Fin (n + 1) → _) b)).det‖ := by
  choose f κ hKappa hKappaLe18 hAtZero3 hfMem16 rational_phase_finite_order fx hDescend7 fd using fun i => exists_orthogonal_frame_det_le gp (x i) (T i) (hT i).1 (hT i).2.1 fun h => by simpa [h] using (hT i).2.2.1
  choose m hm using fun i a => hDescend7 i (A i a) ((hT i).2.2.2 a).1
  have sc : ∀ i (S' : Fin (n + 1) → Fin N), ‖(Matrix.of fun a b => f i a (S' b)).det‖ = κ i ^ (n + 1) * ‖(Matrix.of fun a b => (((κ i)⁻¹ : ℂ) • f i a) (S' b)).det‖ := fun i S' => by
    have : (Matrix.of fun a b => f i a (S' b)) = (κ i : ℂ) • Matrix.of fun a b => (((κ i)⁻¹ : ℂ) • f i a) (S' b) := by
      ext a b
      simp [(hKappa i).ne']
    rw [this, det_smul]
    simp [(hKappa i).le]
  let M : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ := Matrix.of fun a b => m b.1 (φ a) b.2.succ
  refine ⟨fun i a => ((κ i)⁻¹ : ℂ) • f i a, ‖M.det‖, fun i => ⟨fun a => (T i).smul_mem _ (hfMem16 i a), fun S' => ?_⟩, ?_, ∏ i, κ i ^ (n + 1), ?_, ?_⟩
  · have := fd i S'
    rw [sc, mul_pow] at this
    exact le_of_mul_le_mul_left this (pow_pos (hKappa i) _)
  · have : (∑ i, Matrix.of fun a b => fubiniStudyForm (x i) (A i a) (A i b)).submatrix φ φ = M * Mᴴ := by
      ext a b
      rw [mul_apply, Fintype.sum_prod_type, submatrix_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [of_apply, hm i (φ a), hm i (φ b), ← hAtZero3 i, fubiniStudy_orthogonal_frame (f i) (by rw [hAtZero3]; exact rational_phase_finite_order i) (by rw [hAtZero3]; exact fx i)]
      rfl
    rw [← det_submatrix_equiv_self φ, this, det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · calc _ = ∏ i, (κ i ^ 2) ^ (n + 1) := by rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by ring
      _ ≤ ∏ _i : Fin r, (N : ℝ) ^ (n + 1) := Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => pow_le_pow_left₀ (sq_nonneg _) (hKappaLe18 i) _
      _ = _ := by simp [pow_mul]
  · obtain ⟨D, d1, d2⟩ := exists_blockDiagonal_det fun i => Matrix.of fun j b => f i j.succ (S i b) - f i j.succ (l i) * f i 0 (S i b)
    have : (Matrix.of fun a b : Fin r × Fin n => A b.1 (φ a) (S b.1 b.2)) = M * D := by
      ext a ⟨i, b⟩
      have e := ((hT i).2.2.2 (φ a)).2
      rw [d2, of_apply]
      rw [hm i (φ a)] at e ⊢
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, hAtZero3, (hT i).2.2.1, M, of_apply, mul_sub, Finset.sum_sub_distrib,
        ← mul_assoc, ← Finset.sum_mul] at e ⊢
      linear_combination x i (S i b) * e
    rw [this, det_mul, norm_mul, d1, norm_prod, norm_prod, mul_right_comm, ← Finset.prod_mul_distrib, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← sc, det_eq_schur_complement_of_corner_one _ (by simpa [hAtZero3] using (hT i).2.2.1)]
    rfl

end ProjectiveVarieties2.OperatorModel.FrameDeterminantBounds2
