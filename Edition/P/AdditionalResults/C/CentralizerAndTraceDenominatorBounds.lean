/- Reading edition
Combines trace divisibility, bounded projections, and matrix subspace estimates to bound
the rational centralizer and a denominator for Lie algebra trace projection.
-/

import P.AdditionalResults.M.MatrixCastsAndTensorPairingBounds

set_option autoImplicit false
noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_congr_iff_exists_smul {N : ℤ} {x y : Matrix ι ι ℤ} : CongruentMod N x y ↔ ∃ m : Matrix ι ι ℤ, x = y + N • m := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ i j => ⟨m i j, by simp [h]⟩⟩
  choose m hm using h
  exact ⟨of m, Matrix.ext fun i j => (sub_eq_iff_eq_add'.1 (hm i j))⟩

theorem nearIntertwine_trans {N : ℤ} {u v x y z : Matrix ι ι ℤ} (h : CongruentMod N (v * x) (y * v)) (h' : CongruentMod N (u * y) (z * u)) :
    CongruentMod N (u * v * x) (z * (u * v)) := by
  obtain ⟨m, h⟩ := matrix_congr_iff_exists_smul.1 h
  obtain ⟨m', h'⟩ := matrix_congr_iff_exists_smul.1 h'
  refine matrix_congr_iff_exists_smul.2 ⟨u * m + m' * v, ?_⟩
  rw [mul_assoc, h, mul_add, ← mul_assoc, h', add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

theorem integral_trace_on_add_closure {S : Set (Matrix ι ι ℤ)} {y : Matrix ι ι ℚ} (h : ∀ a ∈ S, ∃ z : ℤ, (y * queryKey a).trace = z) :
    ∀ a ∈ AddSubgroup.closure S, ∃ z : ℤ, (y * queryKey a).trace = z := by
  intro a ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨0, by simp [queryKey]⟩
  | add a b _ _ p q =>
    obtain ⟨z, p⟩ := p
    obtain ⟨w, q⟩ := q
    exact ⟨z + w, by rw [intMatrixToRat_add, mul_add, trace_add, p, q, Int.cast_add]⟩
  | neg a _ p =>
    obtain ⟨z, p⟩ := p
    exact ⟨-z, by rw [intMatrixToRat_neg, mul_neg, trace_neg, p, Int.cast_neg]⟩

omit [Fintype ι] in
theorem intMatrixToRat_single_one (i j : ι) : queryKey (single i j 1) = single i j 1 := by
  ext a b
  simp [queryKey, single]

theorem trace_projection_of_divisibility {U : Submodule ℚ (Matrix ι ι ℚ)} {q R : ℕ} (h : Lower2 (U : Set (Matrix ι ι ℚ)) q) (hRPos5 : 0 < R)
    (H : ∀ x, queryKey x ∈ U → (∀ y, queryKey y ∈ U → (q : ℤ) ∣ (x * y).trace) → ∀ i j, (q : ℤ) ∣ R * x i j) :
    Lower2 (U : Set (Matrix ι ι ℚ)) R := by
  refine ⟨hRPos5, fun A => ?_⟩
  obtain ⟨B, hB, h2⟩ := h.2 A
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  choose m hm using H B hB fun y hy => ⟨(A * y).trace, by
    have := h2 _ hy
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, ← intMatrixToRat_mul, ← intMatrixToRat_mul, trace_intMatrixToRat, trace_intMatrixToRat, smul_eq_mul,
      sub_eq_zero] at this
    exact_mod_cast this.symm⟩
  have e : queryKey (of m) = ((R : ℚ) / q) • queryKey B := by
    ext i j
    have : (R : ℚ) * B i j = q * m i j := by exact_mod_cast hm i j
    simp only [queryKey, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  refine ⟨of m, e ▸ U.smul_mem _ hB, fun Y hY => ?_⟩
  rw [e, show (R : ℚ) • queryKey A = ((R : ℚ) / q) • (q : ℚ) • queryKey A by rw [smul_smul, div_mul_cancel₀ _ q0], ← smul_sub,
    Matrix.smul_mul, trace_smul, h2 Y hY, smul_zero]

theorem small_of_bounded_integral_projection {C : Submodule ℚ (Matrix ι ι ℚ)} {pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} {δ : ℕ} {Y : ℝ}
    (δ0 : 0 < δ) (m1 : ∀ x, pr x ∈ C) (rho_inv_mul_rho : ∀ x ∈ C, pr x = x)
    (hPullData : ∀ i j a b, δ * |(pr (single i j 1) a b : ℝ)| ≤ Y)
    (H : ∀ i j a b, ∃ z : ℤ, δ * pr (single i j 1) a b = z) : Small2 (C : Set (Matrix ι ι ℚ)) Y := by
  intro x hx
  choose z hz using H
  rw [← rho_inv_mul_rho x hx, matrix_eq_sum_single x]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (x i j) = (x i j / δ) • (δ : ℚ) • single i j (1 : ℚ) by
    rw [smul_smul, div_mul_cancel₀ _ (by positivity), smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.smul_mem _ (m1 _), of (z i j), Matrix.ext (hz i j),
    fun a b => le_of_eq_of_le ?_ (hPullData i j a b)⟩)
  rw [of_apply, show (z i j a b : ℝ) = δ * (pr (single i j 1) a b : ℝ) by exact_mod_cast (hz i j a b).symm,
    abs_mul, Nat.abs_cast]

theorem hRelBound (c0 : ArithmeticComputability) (hOneLeZ2 : TraceOrthogonalAndProjectionBounds) (dvd_of_hat_eq_zero : MatrixSubspaceSizeProperties) (hExplicitTower : LieTraceDivisibilityBound) (e2 : EuclideanPlane) (e3 : GeometricPointStabilizers) (hEstimate12 : hEAux7) : EffectiveLieBound := by
  intro ι _ _
  obtain ⟨a1, hOneLeZ2⟩ := hOneLeZ2 ι
  obtain ⟨a2, dvd_of_hat_eq_zero⟩ := dvd_of_hat_eq_zero ι
  obtain ⟨c, hExplicitTower⟩ := hExplicitTower ι
  obtain ⟨a3, e3⟩ := e3 ι
  obtain ⟨projConst, hEstimate12⟩ := hEstimate12 ι
  refine ⟨(a3 + projConst + 2) * a2 + (c.factorial + (a3 + (a3 + projConst + 2) * a1)) * c, ?_⟩
  intro E J θ k _ η X 𝔫 q T D hE hNonneg hBound pf mt down G
  obtain ⟨C, env⟩ := e2 ι E J T.right_base_of_compatible_forms
  obtain ⟨pr, e, e0, m1, rho_inv_mul_rho, hProjSpec, hPullData, hProjAux, hProjLast⟩ := hEstimate12 E J X C T.right_base_of_compatible_forms hE hNonneg hBound env
  have q0 := down.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    normalizesModN (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ commutesModWithEndos J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := e3 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE hNonneg hBound env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N hPos13 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, huMem, u1, huSpec⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.right_base_of_compatible_forms.wittVariables huMem).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N hPos13).1 _ p huMem, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (hWitness | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 hWitness
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => nearIntertwine_trans (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := huSpec y hy
        exact ⟨z, hz, nearIntertwine_trans h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear e3 hEstimate12 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • queryKey l))ᵀ * queryKey E * queryKey a).trace = z := fun l r reindexRat hl => integral_trace_on_add_closure fun a ha => by
    have hrZeroCond : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos reindexRat q0).ne'
    have hrDvdQ : (r : ℤ) ∣ q := by exact_mod_cast reindexRat
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (queryKey a) = queryKey b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := hProjLast _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((hrDvdQ.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := hProjAux m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, intMatrixToRat_zsmul, intMatrixToRat_zsmul, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact hrDvdQ.mul_right _
    refine ⟨z, ?_⟩
    rw [hProjSpec, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (queryKey l)ᵀ = queryKey lᵀ from rfl,
      ← intMatrixToRat_mul, ← intMatrixToRat_mul, trace_intMatrixToRat, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (queryKey x * pr (queryKey y)).trace = r * z := fun x r reindexRat hx y => by
    have hrZeroCond : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos reindexRat q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r reindexRat fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [hProjSpec, rho_inv_mul_rho _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (queryKey (-(x * E))ᵀ)ᵀ = queryKey (-(x * E))ᵀᵀ from rfl, ← intMatrixToRat_mul, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hDNonneg := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have hXLe : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 hXLe hδ ⊢
  have hProjBound := small_of_bounded_integral_projection (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + projConst)) δ0 m1 rho_inv_mul_rho (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((hPullData i j a b).trans (pow_le_pow_left₀ (by linarith) hXLe _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [intMatrixToRat_single_one, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have hPowAddLe : ∀ n, (p ^ (a3 + projConst) + 2) ^ n ≤ p ^ ((a3 + projConst + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + projConst) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, hNSpec, hN⟩ := (hOneLeZ2 _ _ (by positivity) hProjBound).2 env.nd
  have hPos13 := hNSpec.1
  refine ⟨(dvd_of_hat_eq_zero _ (by positivity)).1 _ _ ((hPowAddLe a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, trace_projection_of_divisibility (U := 𝔫.toSubmodule) down (by positivity)
      (hExplicitTower 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r reindexRat x hx h i j => ?_), ?_⟩
  · rw [env.lieCenter]
    exact ((dvd_of_hat_eq_zero _ (by positivity)).2.2 _ ⊥ hProjBound fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := hNSpec.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r reindexRat h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, intMatrixToRat_single_one, trace_single_mul, sub_eq_zero] at this
    rw [rho_inv_mul_rho _ hB, trace_mul_comm, ← this] at hz
    simp only [queryKey, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nat_le_pow_of_two_le p2 _) (mul_le_mul hδ (hN.trans (hPowAddLe a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end ThetaMatrixArithmetic
