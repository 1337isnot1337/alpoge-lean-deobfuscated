/- Reading edition
Introduces subalgebras of polynomially bounded functions, defines frame coordinates and an
inverse determinant, and shows the resulting exponential characters are modular with
moderate growth, yielding the automorphic separation statement.
-/

import P.Shimura.P.PoincareSeriesSeparateAutomorphicPoints
import P.Shimura.H.HodgePointEigenspacesAndDeterminantBounds
import P.Shimura.I.IntegralChangeOfBasisStatements

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.productCoeff
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S Set Filter Topology
open MixedShimura2 (hIdem4 local_rules)
section
variable {ι κ κ' OuterIdx : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {M M' : ι → Matrix κ κ' ℂ} {v v' : ι → κ → ℂ}
def MatrixEntriesIn (𝓡 : Subalgebra ℂ (ι → ℂ)) (M : ι → Matrix κ κ' ℂ) : Prop := ∀ i j, (fun x => M x i j) ∈ 𝓡
def CoordinatesIn2 (𝓡 : Subalgebra ℂ (ι → ℂ)) (v : ι → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
theorem const_mem (z : ℂ) : (fun _ => z) ∈ 𝓡 := 𝓡.algebraMap_mem z
theorem sum_mem2 {s : Finset κ} {f : κ → ι → ℂ} (h : ∀ i, f i ∈ 𝓡) : (fun x => ∑ i ∈ s, f i x) ∈ 𝓡 := Finset.sum_fn s f ▸ sum_mem fun i _ => h i
theorem MatrixEntriesIn.c (A : Matrix κ κ' ℂ) : MatrixEntriesIn 𝓡 fun _ => A := fun _ _ => const_mem _
theorem CoordinatesIn2.c (A : κ → ℂ) : CoordinatesIn2 𝓡 fun _ => A := fun _ => const_mem _
theorem MatrixEntriesIn.translateWitt (h : MatrixEntriesIn 𝓡 M) : MatrixEntriesIn 𝓡 fun x => (M x)ᵀ := fun i j => h j i
theorem MatrixEntriesIn.add (h : MatrixEntriesIn 𝓡 M) (h' : MatrixEntriesIn 𝓡 M') : MatrixEntriesIn 𝓡 fun x => M x + M' x := fun i j => add_mem (h i j) (h' i j)
theorem MatrixEntriesIn.scaleChain (h : MatrixEntriesIn 𝓡 M) (c : ℂ) : MatrixEntriesIn 𝓡 fun x => c • M x := fun i j => mul_mem (const_mem c) (h i j)
theorem CoordinatesIn2.add (h : CoordinatesIn2 𝓡 v) (h' : CoordinatesIn2 𝓡 v') : CoordinatesIn2 𝓡 fun x => v x + v' x := fun i => add_mem (h i) (h' i)
theorem CoordinatesIn2.sub2 (h : CoordinatesIn2 𝓡 v) (h' : CoordinatesIn2 𝓡 v') : CoordinatesIn2 𝓡 fun x => v x - v' x := fun i => sub_mem (h i) (h' i)
theorem CoordinatesIn2.scaleChain (h : CoordinatesIn2 𝓡 v) (c : ℂ) : CoordinatesIn2 𝓡 fun x => c • v x := fun i => mul_mem (const_mem c) (h i)
theorem CoordinatesIn2.ad {n : ℕ} (L : LieLattice2 n) {v : ι → Vec2 n ℂ} (h : CoordinatesIn2 𝓡 v) : MatrixEntriesIn 𝓡 fun x => ad L ℂ (v x) := fun i j => by
  simp only [PureShimura2.ad, Matrix.sum_apply]; exact sum_mem2 fun l => mul_mem (h l) (const_mem _)
variable [Fintype κ']
theorem MatrixEntriesIn.mul {N : ι → Matrix κ' OuterIdx ℂ} (h : MatrixEntriesIn 𝓡 M) (h' : MatrixEntriesIn 𝓡 N) : MatrixEntriesIn 𝓡 fun x => M x * N x := fun i j => sum_mem2 fun l => mul_mem (h i l) (h' l j)
theorem MatrixEntriesIn.modularAction {u : ι → κ' → ℂ} (h : MatrixEntriesIn 𝓡 M) (h' : CoordinatesIn2 𝓡 u) : CoordinatesIn2 𝓡 fun x => M x *ᵥ u x := fun i => sum_mem2 fun l => mul_mem (h i l) (h' l)
variable [DecidableEq κ'] {N : ι → Matrix κ' κ' ℂ}
theorem MatrixEntriesIn.det (h : MatrixEntriesIn 𝓡 N) : (fun x => (N x).det) ∈ 𝓡 := by
  simp only [det_apply']
  exact sum_mem2 fun σ => mul_mem (const_mem _) (Finset.prod_fn Finset.univ (fun i x => N x (σ i) i) ▸ prod_mem fun i _ => h _ i)
theorem MatrixEntriesIn.inv2 (h : MatrixEntriesIn 𝓡 N) (d : (fun x => (N x).det⁻¹) ∈ 𝓡) : MatrixEntriesIn 𝓡 fun x => (N x)⁻¹ := fun i j => by
  have : MatrixEntriesIn 𝓡 fun x => (N x).updateRow j (Pi.single i 1) := fun p q => by
    simp only [updateRow_apply]
    split_ifs
    exacts [const_mem _, h p q]
  rw [show (fun x => (N x)⁻¹ i j) = fun x => (N x).det⁻¹ * ((N x).updateRow j (Pi.single i 1)).det from funext fun x => by
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact mul_mem d this.det
def hAnalytic2 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def hgProfile (S : Set ι) (t : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k}
  algebraMap_mem' z := ⟨‖z‖, 0, norm_nonneg _, fun _ _ => by simp⟩
  mul_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C * C', k + k', mul_nonneg p p', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C + C', k + k', add_nonneg p p', fun y u => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k.le_add_right k')) p))
      ((h' y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k'.le_add_left k)) p')))⟩
theorem mem_polyGrowth_of_bound {S : Set ι} {t : ι → ℝ} {f : ι → ℂ} (C : ℝ) (k : ℕ) (p : 0 ≤ C) (h : ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k) : f ∈ hgProfile S t :=
  ⟨C, k, p, h⟩
theorem mem_polyGrowth_of_norm_le {S : Set ι} {t : ι → ℝ} {f f' : ι → ℂ} (h : f' ∈ hgProfile S t) (u : ∀ x ∈ S, ‖f x‖ ≤ ‖f' x‖) : f ∈ hgProfile S t :=
  let ⟨C, k, p, q⟩ := h; ⟨C, k, p, fun x v => (u x v).trans (q x v)⟩
theorem polynomial_norm_mem_polyGrowth {S : Set ι} {t : ι → ℝ} {u : ι → κ' → ℂ} (h : CoordinatesIn2 (hgProfile S t) u) (C : ℝ) (N : ℕ) :
    (fun x => ((C * (1 + ‖u x‖) ^ N : ℝ) : ℂ)) ∈ hgProfile S t := by
  push_cast
  refine mul_mem (const_mem _) (pow_mem (add_mem (const_mem _) (mem_polyGrowth_of_norm_le (sum_mem2 (s := Finset.univ) fun i => mem_polyGrowth_of_norm_le (f := fun x => (‖u x i‖ : ℂ)) (h i)
    fun _ _ => by simp) fun x _ => ?_)) N)
  rw [← ofReal_sum, norm_real, norm_real, norm_norm]
  exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (f := fun i => ‖u x i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_abs_self _)
end
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' x y s : Vec2 n ℂ} {J : Vec2 n ℝ} {a b : SquareMatrix n ℝ} {B B' B₁ : Frame2 D μ₀} {χ : Vec2 n ℚ}
  {A : Matrix (Fin n) (Fin (complexDimension2 D μ₀)) ℂ}
theorem exists_mul_vec_eq_of_rank_eq_nullity {m : ℕ} {N : SquareMatrix n ℂ} {F : Matrix (Fin n) (Fin m) ℂ} (h : N * F = 0) (r : F.rank = n - N.rank) (u : N *ᵥ x = 0) : ∃ c, F *ᵥ c = x := by
  have := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact (Submodule.eq_of_le_of_finrank_eq (S₁ := F.mulVecLin.range) (S₂ := N.mulVecLin.ker) (by
    rintro _ ⟨c, rfl⟩; exact (mulVec_mulVec c N F).trans (by rw [h, zero_mulVec])) (r.trans (by rw [rank]; omega))).ge u
theorem transpose_ad_add_one_mul_frame_eq_zero (h : IsAdaptedFrame2 D μ₀ μ B) : (ad D.L ℂ μ + 1)ᵀ * of B = 0 := by
  rw [transpose_add, transpose_one, Matrix.add_mul, h.2.1, Matrix.one_mul, neg_add_cancel]
theorem complex_dimension_sl_two (convex_frame_parametrization : convexFrameParametrization) (h : μ ∈ hermitianDomain2 D μ₀) : hermitianDomain2 D μ = hermitianDomain2 D μ₀ ∧ complexDimension2 D μ = complexDimension2 D μ₀ := by
  have k : ∀ μ₀ μ, μ ∈ hermitianDomain2 D μ₀ → complexDimension2 D μ₀ ≤ complexDimension2 D μ := fun μ₀ μ u => by
    obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := convex_frame_parametrization n D μ₀ (connectedComponentIn_nonempty_iff.1 ⟨μ, u⟩)
    obtain ⟨w, v, rfl⟩ := c.surjOn u
    have := rank_add_rank_le_card_of_mul_eq_zero (transpose_ad_add_one_mul_frame_eq_zero (f w v))
    rw [(f w v).2.2, rank_transpose, Fintype.card_fin] at this
    exact Nat.le_sub_of_add_le' this
  have e : hermitianDomain2 D μ = hermitianDomain2 D μ₀ := (connectedComponentIn_eq h).symm
  exact ⟨e, le_antisymm (k _ _ (e ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨μ, h⟩))) (k _ _ h)⟩
theorem hcLe2 (convex_frame_parametrization : convexFrameParametrization) (aut : domainAutomorphismProperties) (h : μ₀ ∈ periodPoints2 D) : KernelTestBounds D μ₀ := by
  obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := convex_frame_parametrization n D μ₀ h
  refine ⟨(aut n D μ₀ h).1, fun μ u => ((aut n D μ₀ h).2.1 μ u).1, fun μ u => (c.surjOn u).elim fun w v => ⟨_, v.2 ▸ f w v.1⟩,
    fun μ B B' u u' => ?_⟩
  choose g e using fun j => exists_mul_vec_eq_of_rank_eq_nullity (x := fun i => B' i j) (transpose_ad_add_one_mul_frame_eq_zero u) (by rw [u.2.2, rank_transpose, ← (complex_dimension_sl_two convex_frame_parametrization u.1).2, complexDimension2])
    (funext fun i => congrFun₂ (transpose_ad_add_one_mul_frame_eq_zero u') i j)
  have e' : of B' = of B * of fun i j => g j i := Matrix.ext fun i j => (congrFun (e j) i).symm
  refine ⟨_, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (S := (of fun i j => g j i).mulVecLin.range) (le_antisymm (Submodule.finrank_le _) ?_))))).ne_zero, e'⟩
  rw [Module.finrank_fin_fun]
  exact u'.2.2.ge.trans (e' ▸ rank_mul_le_right _ _)
theorem closed_iff_bot_closed_and_hull (convex_frame_parametrization : convexFrameParametrization) (aut : domainAutomorphismProperties) : closedSetEquivalence := fun _ _ _ h _ W A => (hcLe2 convex_frame_parametrization aut h).closed_iff_bot_closed_and_hull A W
theorem base_ad_cube_mul_vec (h : IsHodgeGenerator D J) (x) : ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ x = ad D.L ℂ (hodgePoint D J) *ᵥ x := by
  rw [← exists_scaled_trace_projection (D := D) x]
  simp only [mulVec_add, ad_hodgePoint_cube h (proj_zero_mul_vec_mem_grade_zero x), (grade_one_eigen_decomposition h (proj_one_mul_vec_mem_grade_one x)).1.2, ad_hodgePoint_grade_two h (rho_inv_mul_rho x), mulVec_neg, neg_neg]
theorem ad_mul_vec_eq_zero_of_neg_eigenvectors (h : IsHodgeGenerator D J) (u : ad D.L ℂ (hodgePoint D J) *ᵥ x = -x) (v : ad D.L ℂ (hodgePoint D J) *ᵥ y = -y) : ad D.L ℂ x *ᵥ y = 0 := by
  have e : ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ x *ᵥ y = (-2 : ℂ) • ad D.L ℂ x *ᵥ y := by rw [base_scale_input, u, v, ad_neg, neg_mulVec, mulVec_neg]; module
  have := base_ad_cube_mul_vec h (ad D.L ℂ x *ᵥ y)
  simp only [e, mulVec_smul] at this
  linear_combination (norm := module) -(6 : ℂ)⁻¹ • this
theorem unipotent_mulVec_hodgePoint (h : IsHodgeGenerator D J) (u : s ∈ G D ℂ 2) : nu2 D s *ᵥ hodgePoint D J = hodgePoint D J + s := by rw [nu2, add_mulVec, one_mulVec, ad_mul_vec_antisymm, ad_hodgePoint_grade_two h u, neg_neg]
theorem exists_norm_sq_le_neg_pairing {χ : Vec2 n ℝ} (P : ArithmeticCompatibleForms D J χ) : ∃ c : ℝ, 0 < c ∧ ∀ x, IsGradeOneNegEigenvector D J x → c * ‖x‖ ^ 2 ≤ -imaginaryBracketPairing D χ x := by
  refine (((isCompact_sphere (0 : Vec2 n ℂ) 1).inter_right (t := {x | IsGradeOneNegEigenvector D J x}) ((G D ℂ 1).closed_of_finiteDimensional.inter
    (isClosed_eq (by fun_prop) (by fun_prop)))).exists_forall_le' (f := fun x => -imaginaryBracketPairing D χ x) (Continuous.continuousOn (by
      unfold imaginaryBracketPairing ad; fun_prop)) fun x u => neg_pos.2 (lt_of_not_ge fun v => by simpa [u.2.neg2 P v] using u.1)).imp fun c q => ⟨q.1, fun x u => ?_⟩
  by_cases z : x = 0
  · simp [z, imaginaryBracketPairing]
  have p := norm_pos_iff.2 z
  have := q.2 (((‖x‖ : ℂ))⁻¹ • x) ⟨by simp [norm_smul, p.ne'], Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rwa [jetNormSum_smul, norm_inv, norm_real, norm_norm, inv_pow, ← mul_neg, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
structure FrameProjectionBounds (J : Vec2 n ℝ) (A : Matrix (Fin n) (Fin (complexDimension2 D μ₀)) ℂ) (B₁ : Frame2 D μ₀) : Prop extends KernelTestBounds D μ₀ where
  pu : IsHodgeGenerator D J
  fr : IsAdaptedFrame2 D μ₀ (hodgePoint D J) B₁
  hA : ∀ c, ad D.L ℂ (hodgePoint D J) *ᵥ A *ᵥ c = -(A *ᵥ c)
  one : ∀ c, (of B₁)ᵀ *ᵥ A *ᵥ c = c
  hRangeSurj : ∀ x, ad D.L ℂ (hodgePoint D J) *ᵥ x = -x → ∃ c, A *ᵥ c = x
  tr : ∀ B ∈ frameDomain D μ₀, ((of B)ᵀ * A).det ≠ 0
  pt : ∀ μ ∈ hermitianDomain2 D μ₀, ∃ J' ∈ tailComplementSum D J, jNumeratorPoly2 D ℂ *ᵥ μ = hodgePoint D J'
  size : ∃ (C : ℝ) (N : ℕ), ∀ a, IsAut2 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖local_rules a *ᵥ hodgePoint D J‖) ^ N
def netParams (J : Vec2 n ℝ) (A : Matrix (Fin n) (Fin (complexDimension2 D μ₀)) ℂ) (B : Frame2 D μ₀) : Vec2 (complexDimension2 D μ₀) ℂ := ((of B)ᵀ * A)⁻¹ *ᵥ (of B)ᵀ *ᵥ hodgePoint D J
def detInvWeight (A : Matrix (Fin n) (Fin (complexDimension2 D μ₀)) ℂ) (B : Frame2 D μ₀) : ℂ := ((of B)ᵀ * A).det⁻¹
def ex (J : Vec2 n ℝ) (A : Matrix (Fin n) (Fin (complexDimension2 D μ₀)) ℂ) (χ : Vec2 n ℚ) (B : Frame2 D μ₀) : ℂ := hIdem4 (splitting_map ℂ χ ⬝ᵥ BinaryPolynomial2 D ℂ *ᵥ A *ᵥ netParams J A B)
theorem transpose_frame_left_action (h : SquareMatrix n ℂ) : (of (modularAction h B))ᵀ = (of B)ᵀ * h := (transpose_mul hᵀ (of B)).trans (by rw [transpose_transpose])
theorem transpose_frame_right_mul (g) : (of (frameRightMul B g))ᵀ = gᵀ * (of B)ᵀ := transpose_mul (of B) g
theorem coords_mem_of_frame_mem {ι : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {β : ι → Frame2 D μ₀} (h : MatrixEntriesIn 𝓡 fun x => of (β x)) (d : (fun x => detInvWeight A (β x)) ∈ 𝓡) :
    CoordinatesIn2 𝓡 fun x => netParams J A (β x) := ((h.translateWitt.mul (.c A)).inv2 d).modularAction (h.translateWitt.modularAction (.c _))
variable (K : FrameProjectionBounds J A B₁)
include K
theorem FrameProjectionBounds.coords_eq_iff (m : B ∈ frameDomain D μ₀) {c} : netParams J A B = c ↔ (of B)ᵀ *ᵥ A *ᵥ c = (of B)ᵀ *ᵥ hodgePoint D J :=
  ⟨fun e => by rw [← e, netParams, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (K.tr B m).isUnit, one_mulVec], fun e => by
    rw [netParams, ← e, mulVec_mulVec c, mulVec_mulVec, nonsing_inv_mul _ (K.tr B m).isUnit, one_mulVec]⟩
theorem FrameProjectionBounds.nu_mul_eq (u : s ∈ G D ℂ 2) : nu2 D s * A = A := matrix_ext_of_mul_vec fun c => by
  rw [← mulVec_mulVec, nu2, add_mulVec, one_mulVec, ad_mul_vec_antisymm, ad_mul_grade_two_eq_zero_of_eigen K.pu (K.hA c) u, neg_zero, add_zero]
theorem FrameProjectionBounds.coords_right_mul_invariant (m : B ∈ frameDomain D μ₀) {g} (d : g.det ≠ 0) : netParams J A (frameRightMul B g) = netParams J A B := by
  obtain ⟨μ, u⟩ := m
  rw [K.coords_eq_iff ⟨μ, isFrame_rightMul d u⟩, transpose_frame_right_mul, ← mulVec_mulVec, ← mulVec_mulVec, (K.coords_eq_iff ⟨μ, u⟩).1 rfl]
theorem FrameProjectionBounds.coords_unipotent_shift (m : B ∈ frameDomain D μ₀) (u : s ∈ G D ℂ 2) : A *ᵥ netParams J A (modularAction (nu2 D s) B) = A *ᵥ netParams J A B + s := by
  obtain ⟨σ, rfl⟩ := K.hRangeSurj s (ad_hodgePoint_grade_two K.pu u)
  rw [← mulVec_add, (K.coords_eq_iff (m.elim fun _ v => ⟨_, K.isFrame_unipotent_shift u v⟩) (c := netParams J A B + σ)).2]
  rw [transpose_frame_left_action, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ _ A, K.nu_mul_eq u, unipotent_mulVec_hodgePoint K.pu u, mulVec_add, mulVec_add, mulVec_add, (K.coords_eq_iff m).1 rfl]
theorem FrameProjectionBounds.hAnalytic2 (m : B ∈ frameDomain D μ₀) : detInvWeight A ∈ hAnalytic2 B ∧ CoordinatesIn2 (hAnalytic2 B) (netParams J A) :=
  have h : MatrixEntriesIn (productCoeff.hAnalytic2 B) fun x => of x := analyticAt_entry B
  have d : detInvWeight A ∈ productCoeff.hAnalytic2 B := AnalyticAt.inv (h.translateWitt.mul (.c A)).det (K.tr B m)
  ⟨d, coords_mem_of_frame_mem h d⟩
theorem FrameProjectionBounds.inverseFrameDet_weight_one : coefficientSpace D μ₀ 1 0 (detInvWeight A) := ⟨fun _ m => AnalyticAt.analyticWithinAt (K.hAnalytic2 m).1, fun B _ g d => by
  rw [detInvWeight, transpose_frame_right_mul, Matrix.mul_assoc, det_mul, det_transpose, pow_one, mul_inv, mul_right_comm, inv_mul_cancel₀ d, one_mul, detInvWeight], fun s u B _ => by
  rw [detInvWeight, transpose_frame_left_action, Matrix.mul_assoc, K.nu_mul_eq u, detInvWeight]; simp [hIdem4, splitting_map, dotProduct]⟩
theorem FrameProjectionBounds.exponential_character_form (χ) : coefficientSpace D μ₀ 0 χ (ex J A χ) := ⟨fun _ m => (AnalyticAt.cexp' (analyticAt_const.mul (show _ ∈ productCoeff.hAnalytic2 _ from
  sum_mem2 fun i => mul_mem (const_mem _) ((MatrixEntriesIn.c _).modularAction ((MatrixEntriesIn.c A).modularAction (K.hAnalytic2 m).2) i)))).analyticWithinAt, fun B m g d => by
  rw [ex, K.coords_right_mul_invariant m d, pow_zero, mul_one, ex], fun s u B m => by
  rw [ex, K.coords_unipotent_shift m u, mulVec_add, (projections_of_mem_grade_two u).2.2, dotProduct_add, expTwoPiI_add, mul_comm, ex]⟩
theorem FrameProjectionBounds.idealUnit (u : IsAut2 D μ₀ a) : IsIntegralAutomorph D a := ⟨u.2.1, fun _ => aut_mulVec_fixes_weightTwo u, by
  obtain ⟨J', -, e⟩ := K.pt _ (aut_mulVec_mem_domain u K.fr.1)
  have := congrArg star e
  rw [← cast_projections_real_complex.1, star_realCast_mulVec, star_realCast_mulVec, star_hodgePoint, star_hodgePoint, cast_projections_real_complex.1, mulVec_sub, mulVec_sub, e, mulVec_neg, mulVec_neg] at this
  exact neg_injective (sub_left_injective this)⟩
theorem FrameProjectionBounds.mul_frame_transpose_eq_neg_eigenproj (x) : A *ᵥ (of B₁)ᵀ *ᵥ x = (2 : ℂ)⁻¹ • (ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ x - ad D.L ℂ (hodgePoint D J) *ᵥ x) := by
  obtain ⟨c, e⟩ := K.hRangeSurj ((2 : ℂ)⁻¹ • (ad D.L ℂ (hodgePoint D J) *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ x - ad D.L ℂ (hodgePoint D J) *ᵥ x))
    (by rw [mulVec_smul, mulVec_sub, base_ad_cube_mul_vec K.pu]; module)
  have z : ∀ y, (of B₁)ᵀ *ᵥ ad D.L ℂ (hodgePoint D J) *ᵥ y = -((of B₁)ᵀ *ᵥ y) := fun y => by
    rw [mulVec_mulVec, ← transpose_transpose (ad _ _ _), ← transpose_mul, K.fr.2.1, transpose_neg, neg_mulVec]
  rw [← e, ← K.one c, e, mulVec_smul, mulVec_sub, z, z]
  congr 1; module
theorem FrameProjectionBounds.exists_scheme_bound_of_orthogonality (cone : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) : ∃ C : ℝ, ∀ a b, IsAut2 D μ₀ a → IsAut2 D μ₀ b → a * b = 1 → ∃ J' η, IsHodgeGenerator D J' ∧
    jNumeratorPoly2 D ℂ *ᵥ local_rules a *ᵥ hodgePoint D J = hodgePoint D J' ∧ ‖detInvWeight A (modularAction (local_rules b) B₁)‖ ≤ 1 ∧ ‖J'‖ ≤ C * ‖detInvWeight A (modularAction (local_rules b) B₁)‖⁻¹ ^ 2 ∧ IsGradeOneNegEigenvector D J η ∧
    (∀ χ, ArithmeticCompatibleForms D J (splitting_map ℝ (-χ)) → ‖ex J A χ (modularAction (local_rules b) B₁)‖ ≤ Real.exp (imaginaryBracketPairing D (splitting_map ℝ (-χ)) η)) ∧
    ad D.L ℂ (hodgePoint D J') *ᵥ (hMulBound6 D ℂ *ᵥ local_rules a *ᵥ splitting_map ℂ D.w + η) = 0 := by
  obtain ⟨C, c⟩ := exists_det_lower_and_orbit_norm_bound K.pu cone
  refine ⟨|C|, fun a b u v e => ?_⟩
  obtain ⟨J', p, q⟩ := K.pt _ (aut_mulVec_mem_domain u K.fr.1)
  obtain ⟨c1, c2⟩ := c a b J' (K.idealUnit u) (K.idealUnit v) e p q
  have hCubicBound2 := one_le_norm_grade_one_det K.pu (K.idealUnit v)
  obtain ⟨g1, g2, hgSpec⟩ := imaginary_pairing_and_ad_vanishing K.pu (K.idealUnit u) (K.idealUnit v) e (η := -(A *ᵥ netParams J A (modularAction (local_rules b) B₁))) (by rw [mulVec_neg, K.hA]) (by
    have := K.mul_frame_transpose_eq_neg_eigenproj (local_rules b *ᵥ (hodgePoint D J + -(A *ᵥ netParams J A (modularAction (local_rules b) B₁))))
    rw [mulVec_mulVec _ _ (local_rules b), ← transpose_frame_left_action, mulVec_add (of _)ᵀ, mulVec_neg, (K.coords_eq_iff (modularAction_mem_frameDomain v ⟨_, K.fr⟩)).1 rfl, add_neg_cancel, mulVec_zero] at this
    linear_combination (norm := module) -(2 : ℂ) • this)
  have d : ‖detInvWeight A (modularAction (local_rules b) B₁)‖⁻¹ = ‖(1 + gradeZeroNegEigenproj D J * (local_rules b - 1)).det‖ * ‖(1 + cartanForm_map_one D J * (local_rules b - 1)).det‖ := by
    rw [detInvWeight, norm_inv, inv_inv, ← norm_mul, ← det_projected_action_factorization K.pu (K.idealUnit v), show gradeZeroNegEigenproj D J + cartanForm_map_one D J + BinaryPolynomial2 D ℂ = A * (of B₁)ᵀ from matrix_ext_of_mul_vec fun x => by
      rw [← mulVec_mulVec, K.mul_frame_transpose_eq_neg_eigenproj]
      conv_rhs => rw [← exists_scaled_trace_projection (D := D) x]
      simp only [gradeZeroNegEigenproj, cartanForm_map_one, add_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, one_mulVec, mulVec_add, (grade_one_eigen_decomposition K.pu (proj_one_mul_vec_mem_grade_one x)).1.2,
        ad_hodgePoint_grade_two K.pu (rho_inv_mul_rho x), mulVec_neg]
      module, Matrix.mul_assoc, det_one_add_mul_comm, transpose_frame_left_action, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      show (of B₁)ᵀ * A = 1 from matrix_ext_of_mul_vec fun c => by rw [← mulVec_mulVec, K.one, one_mulVec], add_sub_cancel]
  refine ⟨J', _, tailComplementSum.is_integral_saturated p, q, by rw [← inv_inv ‖_‖, d]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le c1 hCubicBound2), c2.trans ?_, g1,
    fun χ P => ?_, q ▸ hgSpec⟩
  · rw [d]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) hCubicBound2) 2) (by positivity)
      (abs_nonneg C)
  · have := g2 _ P
    rw [show permutationTags (splitting_map ℝ (-χ)) = -splitting_map ℂ χ from funext fun i => by simp [permutationTags, splitting_map], mulVec_neg _ (BinaryPolynomial2 D ℂ), neg_dotProduct_neg] at this
    rw [ex, norm_expTwoPiI, Real.exp_le_exp]
    nlinarith [g1.le P, Real.pi_gt_three]
theorem FrameProjectionBounds.exponential_moderate_growth (cone : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (P : ArithmeticCompatibleForms D J (splitting_map ℝ (-χ))) : IsPolynomialGrowthCoefficient B₁ 0 χ (ex J A χ) := ⟨K.exponential_character_form χ, 1, 0, fun b v => by
  obtain ⟨_, c⟩ := K.exists_scheme_bound_of_orthogonality cone
  obtain ⟨_, η, -, -, -, -, e1, e2, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  simpa using (e2 χ P).trans (Real.exp_le_one_iff.2 (e1.le P))⟩
theorem FrameProjectionBounds.coords_moderate_growth (cone : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (i) : IsPolynomialGrowthCoefficient B₁ 0 0 fun B => ((1 - BinaryPolynomial2 D ℂ) *ᵥ A *ᵥ netParams J A B) i := by
  refine ⟨⟨fun _ m => AnalyticAt.analyticWithinAt ((MatrixEntriesIn.c _).modularAction ((MatrixEntriesIn.c A).modularAction (K.hAnalytic2 m).2) i), fun B m g d => by
    rw [K.coords_right_mul_invariant m d, pow_zero, mul_one], fun s u B m => by
    rw [K.coords_unipotent_shift m u, mulVec_add, sub_mulVec _ _ s, (projections_of_mem_grade_two u).2.2]; simp [hIdem4, splitting_map, dotProduct]⟩, ?_⟩
  obtain ⟨_, c⟩ := K.exists_scheme_bound_of_orthogonality cone
  obtain ⟨C, N, -, q⟩ := (MatrixEntriesIn.c (1 - BinaryPolynomial2 D ℂ)).modularAction ((MatrixEntriesIn.c A).modularAction (coords_mem_of_frame_mem (J := J) (A := A) (𝓡 := hgProfile {a | IsAut2 D μ₀ a} matrixSize) (β := fun a => modularAction (local_rules a) B₁)
    (MatrixEntriesIn.mul (MatrixEntriesIn.translateWitt (M := local_rules) fun i j => mem_polyGrowth_of_bound 1 1 zero_le_one fun a _ => by simpa [local_rules] using .inr (abs_entry_le_matrix_size a i j)) (.c (of B₁)))
    ⟨1, 0, zero_le_one, fun b v => by
      obtain ⟨_, _, -, -, e, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
      simpa using e⟩)) i
  exact ⟨C, N, fun a v => max_eq_right (one_le_entryNorm a) ▸ q a v⟩
theorem FrameProjectionBounds.exists_scaled_trace_projection (cone : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (P : ArithmeticCompatibleForms D J (splitting_map ℝ (-χ))) : ∃ (C : ℝ) (N : ℕ), ∀ a, IsAut2 D μ₀ a → ∃ s ∈ G D ℝ 2,
    matrixSize (a * nu2 D s) * ‖(detInvWeight A * ex J A χ) (modularAction (local_rules a) B₁)‖ ^ (N + 1) ≤ C ∧ matrixSize (a * nu2 D s)⁻¹ * ‖(detInvWeight A * ex J A χ) (modularAction (local_rules a) B₁)‖ ^ (N + 1) ≤ C := by
  obtain ⟨C, c⟩ := K.exists_scheme_bound_of_orthogonality cone
  obtain ⟨κ, hKappaSpec, q⟩ := exists_norm_sq_le_neg_pairing P
  obtain ⟨Z, N, z⟩ := K.size
  choose! Y η c1 c2 hCubicBound2 slotLabels hEtaLt2 hBoundAt3 hMulVecEq6 using fun b (v : IsAut2 D μ₀ b) => c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  obtain ⟨ε, e⟩ : ∃ ε : SquareMatrix n ℝ → ℝ, ∀ a, ‖(detInvWeight A * ex J A χ) (modularAction (local_rules a) B₁)‖ = ε a := ⟨_, fun _ => rfl⟩
  have t : ∀ b, IsAut2 D μ₀ b → 0 < ε b ∧ ε b ≤ 1 ∧ ‖Y b‖ ≤ |C| * max 1 (ε b)⁻¹ ^ 2 ∧ ‖η b‖ ≤ (1 + κ⁻¹) * max 1 (ε b)⁻¹ ^ 1 := fun b v => by
    have d0 : 0 < ‖detInvWeight A (modularAction (local_rules b) B₁)‖ := norm_pos_iff.2 (inv_ne_zero (K.tr _ (modularAction_mem_frameDomain v ⟨_, K.fr⟩)))
    have x0 : 0 < ‖ex J A χ (modularAction (local_rules b) B₁)‖ := norm_pos_iff.2 (expTwoPiI_ne_zero _)
    have x1 := hBoundAt3 b v χ P
    have hExpLe := x1.trans (Real.exp_le_one_iff.2 ((hEtaLt2 b v).le P))
    have hW := hCubicBound2 b v
    have hInvMul := (le_inv_mul_iff₀ hKappaSpec).2 ((q _ (hEtaLt2 b v)).trans (((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
      ((Real.exp_neg _).trans_le ((inv_anti₀ (mul_pos d0 x0) ((mul_le_of_le_one_left x0.le hW).trans x1)).trans (le_max_right 1 _)))))
    rw [← e, Pi.mul_apply, norm_mul]
    exact ⟨mul_pos d0 x0, mul_le_one₀ hW x0.le hExpLe, (slotLabels b v).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (inv_pos.2 d0).le
      (le_max_of_le_right (inv_anti₀ (mul_pos d0 x0) (mul_le_of_le_one_right d0.le hExpLe))) 2) (sq_nonneg _) (abs_nonneg C)), by
      nlinarith [le_max_left 1 (‖detInvWeight A (modularAction (local_rules b) B₁)‖ * ‖ex J A χ (modularAction (local_rules b) B₁)‖)⁻¹, sq_nonneg (‖η b‖ - 1), norm_nonneg (η b)]⟩
  simp only [e]
  have v1 : CoordinatesIn2 (hgProfile {a | IsAut2 D μ₀ a} fun a => (ε a)⁻¹) fun b => hodgePoint D (Y b) := (CoordinatesIn2.scaleChain (v := fun b => permutationTags (Y b)) (fun i => mem_polyGrowth_of_bound _ 2 (abs_nonneg C)
    fun b v => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (t b v).2.2.1)) _).sub2 (.c _)
  have v2 := (v1.ad D.L).modularAction (u := η) fun i => ⟨_, 1, by positivity, fun b v => (norm_le_pi_norm _ i).trans (t b v).2.2.2⟩
  have v3 : CoordinatesIn2 (hgProfile {a | IsAut2 D μ₀ a} fun a => (ε a)⁻¹) fun b => hMulBound6 D ℂ *ᵥ local_rules b⁻¹ *ᵥ splitting_map ℂ D.w := fun i => mem_polyGrowth_of_norm_le (add_mem (v2 i)
    (mem_polyGrowth_of_norm_le (f := fun b => star (ad D.L ℂ (hodgePoint D (Y b)) *ᵥ η b) i) (v2 i) fun _ _ => (norm_star _).le)) fun b v => le_of_eq (by
      have k := hMulVecEq6 b v
      rw [mulVec_add] at k
      have k' := congrArg star k
      rw [star_add, star_ad_mulVec2, ← cast_projections_real_complex.2.1, star_realCast_mulVec, star_realCast_mulVec, ← complexify_realCast_weight, star_complexify2, complexify_realCast_weight, cast_projections_real_complex.2.1, star_hodgePoint, ad_sub, ad_neg, sub_mulVec, neg_mulVec, ← W,
        mem_grade_iff2.1 (proj_one_mul_vec_mem_grade_one _), star_zero] at k'
      exact congrArg (‖· i‖) (show hMulBound6 D ℂ *ᵥ local_rules b⁻¹ *ᵥ splitting_map ℂ D.w = ad D.L ℂ (hodgePoint D (Y b)) *ᵥ η b + star (ad D.L ℂ (hodgePoint D (Y b)) *ᵥ η b) by
        linear_combination (norm := module) -k - k'))
  obtain ⟨X, r, hRBound22, x⟩ := polynomial_norm_mem_polyGrowth ((v1.add ((v1.ad D.L).modularAction v3)).sub2 (((v3.ad D.L).modularAction ((v1.ad D.L).modularAction v3)).scaleChain 2⁻¹)) Z N
  refine ⟨1 + n * (n * X), r, fun b v => ?_⟩
  have u := (K.grp b b v v).2
  have m := (G D ℝ 2).smul_mem 2⁻¹ (rho_inv_mul_rho (b⁻¹ *ᵥ splitting_map ℝ D.w))
  have u' := (K.grp _ _ u (K.isAut_unipotent_real m)).1
  have k := (K.idealUnit u).monoElt (splitting_map ℂ D.w) (hodgePoint D J)
  rw [← W, mem_grade_iff2.1 (hodgePoint_mem_grade_zero K.pu), Nat.cast_zero, zero_smul, mulVec_zero] at k
  have hFirstMulVecEq := congrArg (hMulBound6 D ℂ *ᵥ ·) k
  have hMulVec := congrArg (BinaryPolynomial2 D ℂ *ᵥ ·) k
  simp only [(minimalBreakpoints (local_rules b⁻¹ *ᵥ _) _).2, (K.idealUnit u).w, ← W.eq_1, c2 b v, mem_grade_iff2.1 (proj_one_mul_vec_mem_grade_one _), mem_grade_iff2.1 (rho_inv_mul_rho _), mulVec_zero, ad_mul_vec_antisymm _ (hodgePoint D (Y b)),
    ad_hodgePoint_grade_two (c1 b v) (rho_inv_mul_rho _), Nat.cast_one, one_smul] at hFirstMulVecEq hMulVec
  have hz := z _ u'
  rw [complexify_mul, complexify_unipotent, ← mulVec_mulVec, unipotent_mulVec_hodgePoint K.pu (ofReal_mem_weightSpace m), mulVec_add, aut_mulVec_fixes_weightTwo u (ofReal_mem_weightSpace m), ← S.exists_scaled_trace_projection (D := D) (local_rules b⁻¹ *ᵥ _), c2 b v, add_assoc,
    show BinaryPolynomial2 D ℂ *ᵥ _ + permutationTags _ = -((2 : ℂ)⁻¹ • ad D.L ℂ (hMulBound6 D ℂ *ᵥ local_rules b⁻¹ *ᵥ splitting_map ℂ D.w) *ᵥ hMulBound6 D ℂ *ᵥ local_rules b⁻¹ *ᵥ hodgePoint D J) by
      rw [show permutationTags _ = (2 : ℂ)⁻¹ • BinaryPolynomial2 D ℂ *ᵥ local_rules b⁻¹ *ᵥ splitting_map ℂ D.w by
        rw [← complexify_realCast_weight, ← cast_projections_real_complex.2.2, local_rules, local_rules, ← complexify_mulVec2, ← complexify_mulVec2]; exact funext fun i => by simp [permutationTags, -mulVec_mulVec]]
      linear_combination (norm := module) -(2 : ℂ)⁻¹ • hMulVec, add_neg_eq_zero.1 hFirstMulVecEq.symm, ← sub_eq_add_neg] at hz
  obtain ⟨t1, t2, -⟩ := t b v
  have x1 := ((le_abs_self _).trans (norm_real _).ge).trans (x b v)
  rw [max_eq_right ((one_le_inv₀ t1).2 t2), inv_pow, ← div_eq_mul_inv] at x1
  have f : ∀ a : SquareMatrix n ℝ, (∀ i j, |a i j| ≤ X / ε b ^ r) → matrixSize a * ε b ^ (r + 1) ≤ 1 + n * (n * X) := fun a w => by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => w i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (pow_pos t1 r)] at this
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t1.le t2 r.le_succ) (zero_le_one.trans (one_le_entryNorm a))).trans ?_
    rw [matrixSize, add_mul, one_mul]
    exact add_le_add (pow_le_one₀ t1.le t2) this
  refine ⟨_, neg_mem m, ?_⟩
  generalize (2 : ℝ)⁻¹ • BinaryPolynomial2 D ℝ *ᵥ b⁻¹ *ᵥ splitting_map ℝ D.w = σ at m u' hz
  rw [show b * nu2 D (-σ) = (b⁻¹ * nu2 D σ)⁻¹ from (inv_eq_right_inv (by
    rw [show b * nu2 D (-σ) = nu2 D (-σ) * b by rw [nu2, mul_add, add_mul, v.2.1, v.2.2.1 _ (neg_mem m), mul_one, one_mul], mul_assoc,
      ← mul_assoc (nu2 D σ), unipotent_mul_neg m, one_mul, nonsing_inv_mul _ v.1.isUnit])).symm, nonsing_inv_nonsing_inv _ u'.1.isUnit]
  exact ⟨f _ fun i j => ((le_add_of_nonneg_left (abs_nonneg _)).trans (hz i j)).trans x1,
    f _ fun i j => ((le_add_of_nonneg_right (abs_nonneg _)).trans (hz i j)).trans x1⟩
omit K
theorem eventually_positive_shifted_character {ψ : Vec2 n ℚ} (P : ArithmeticCompatibleForms D J (splitting_map ℝ (-ψ))) (χ : Vec2 n ℚ) : ∀ᶠ m : ℕ in atTop, ArithmeticCompatibleForms D J (splitting_map ℝ (-(χ + m • ψ))) := by
  have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (splitting_map ℝ χ)).const_sub (splitting_map ℝ (-ψ))
  rw [zero_smul, sub_zero] at this
  filter_upwards [this.eventually (compatibleForms_eventually_near P), eventually_gt_atTop 0] with m u m0 v w z
  have p : (0 : ℝ) < m := Nat.cast_pos.2 m0
  rw [show splitting_map ℝ (-(χ + m • ψ)) = (m : ℝ) • (splitting_map ℝ (-ψ) - (m : ℝ)⁻¹ • splitting_map ℝ χ) from funext fun i => by
    simp [splitting_map, p.ne', sub_eq_add_neg, mul_add], smul_dotProduct]
  exact mul_pos p (u v w z)
def HasOpenFrameParametrization (D : ActionCompatibilityData n) (μ : Vec2 n ℂ) (X : Set (Vec2 n ℂ)) (m : ℕ) : Prop := ∃ (B₀ A : Matrix (Fin n) (Fin m) ℂ) (Ω : Set (Vec2 m ℂ)) (Φ : _ → Vec2 n ℂ),
  IsOpen Ω ∧ BijOn Φ Ω X ∧ ad D.L ℂ μ * A = -A ∧ Aᵀ * B₀ = 1 ∧ ∀ w ∈ Ω, ContinuousAt Φ w ∧
    (ad D.L ℂ (Φ w))ᵀ * ((e2 D (-(A *ᵥ w)))ᵀ * B₀) = -((e2 D (-(A *ᵥ w)))ᵀ * B₀) ∧ ((e2 D (-(A *ᵥ w)))ᵀ * B₀).rank = m
theorem change_support_weight_bound (cone : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (convex_frame_parametrization : convexFrameParametrization) (aut : domainAutomorphismProperties) (h : μ₀ ∈ periodPoints2 D) : ∃ B₀ : Frame2 D μ₀, ∃ k χ E, FrameSeparationInputs B₀ k χ E := by
  have c := hcLe2 convex_frame_parametrization aut h
  obtain ⟨J, v₀, s₀, pu, hvZero, hs, e0⟩ := id h
  have dq := fun μ => mem_hermitian_domain_iff_exists_period (μ := μ) pu hvZero hs
  rw [← show μ₀ = periodPoint D J v₀ s₀ from e0] at dq
  have m : hodgePoint D J ∈ hermitianDomain2 D μ₀ := (dq _).2 ⟨J, mem_connectedComponentIn pu, 0, zero_mem _, 0, zero_mem _, by
    obtain ⟨a, b, c⟩ := liftPair_coordinate_components pu (zero_mem (G D ℝ 1)) (zero_mem (G D ℂ 2))
    rw [← S.exists_scaled_trace_projection (D := D) (periodPoint D J 0 0), a, b, c, show permutationTags (0 : Vec2 n ℝ) = 0 from funext fun _ => ofReal_zero, hodgePoint]; simp⟩
  obtain ⟨de, hDe⟩ := complex_dimension_sl_two convex_frame_parametrization m
  obtain ⟨B₀, A, Ω, Φ, op, hOp, hA, hBA, f⟩ : HasOpenFrameParametrization D (hodgePoint D J) (hermitianDomain2 D μ₀) (complexDimension2 D μ₀) := by
    rw [← de, ← hDe]
    obtain ⟨B₀, A, Ω, Φ, a1, -, a2, a3, -, hChartA, hChartB, hChartC, -⟩ := convex_frame_parametrization n D _ (connectedComponentIn_subset _ _ m)
    exact ⟨B₀, A, Ω, Φ, a1, a2, hChartA, hChartB, fun w v => ⟨(a3 w v).continuousAt, (hChartC w v).2⟩⟩
  have tr := fun μ u => ((aut n D _ (connectedComponentIn_subset _ _ m)).2.1 μ u).2.1
  simp only [show ∀ a, IsAut2 D (hodgePoint D J) a ↔ IsAut2 D μ₀ a from fun a => by simp only [IsAut2, de], de] at tr
  have hA' : ∀ c, ad D.L ℂ (hodgePoint D J) *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => by rw [mulVec_mulVec, hA, neg_mulVec]
  have hLeftInv : ∀ c, B₀ᵀ *ᵥ A *ᵥ c = c := fun c => by rw [mulVec_mulVec, ← transpose_transpose A, ← transpose_mul, hBA, transpose_one, one_mulVec]
  obtain ⟨fb, hfbAnalytic, hfbMem, f1, f2⟩ : ∃ fb : _ → Frame2 D μ₀, (∀ x, AnalyticAt ℂ fb x) ∧ (∀ w ∈ Ω, IsAdaptedFrame2 D μ₀ (Φ w) (fb w)) ∧
      (∀ w c, (of (fb w))ᵀ *ᵥ A *ᵥ c = c) ∧ ∀ w, (of (fb w))ᵀ *ᵥ hodgePoint D J = B₀ᵀ *ᵥ hodgePoint D J - w := by
    refine ⟨fun w => modularAction (e2 D (-(A *ᵥ w))) (of.symm B₀), fun x => AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_,
      fun w v => ⟨hOp.mapsTo v, (f w v).2⟩, fun w c => ?_, fun w => ?_⟩
    · have a : MatrixEntriesIn (hAnalytic2 x) fun w => ad D.L ℂ (-(A *ᵥ w)) := CoordinatesIn2.ad _ fun i => neg_mem
        ((MatrixEntriesIn.c A).modularAction (u := id) (fun i => analyticAt_pi_iff.1 analyticAt_id i) i)
      simp only [e2, pow_two]
      exact ((((MatrixEntriesIn.c 1).add a).add ((a.mul a).scaleChain _)).translateWitt.mul (.c B₀)) i j
    all_goals simp only [transpose_frame_left_action, Equiv.apply_symm_apply, hLeftInv, sub_eq_add_neg, e2, pow_two, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, ad_neg, neg_mulVec, mulVec_neg,
      ad_mul_vec_eq_zero_of_neg_eigenvectors pu (hA' _) (hA' _), ad_mul_vec_antisymm _ (hodgePoint D J), hA', neg_neg, neg_zero, mulVec_zero, smul_zero, add_zero, mulVec_add]
  have hTransMul : ∀ w, (of (fb w))ᵀ * A = 1 := fun w => matrix_ext_of_mul_vec fun c => by rw [← mulVec_mulVec, f1, one_mulVec]
  have st : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → ∃ w ∈ Ω, Φ w = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧ B = frameRightMul (fb w) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v, rfl⟩ := hOp.surjOn u.1
    obtain ⟨g, d, rfl⟩ := c.two _ _ _ (hfbMem w v) u
    rw [transpose_frame_right_mul, Matrix.mul_assoc, hTransMul, Matrix.mul_one, transpose_transpose]
    exact ⟨w, v, rfl, d, rfl⟩
  obtain ⟨w₀, o, e1⟩ := hOp.surjOn m
  have K : FrameProjectionBounds J A (fb w₀) := ⟨c, pu, e1 ▸ hfbMem w₀ o, hA', f1 w₀, fun x u => exists_mul_vec_eq_of_rank_eq_nullity (N := ad D.L ℂ (hodgePoint D J) + 1)
    (by rw [Matrix.add_mul, hA, Matrix.one_mul, neg_add_cancel]) ((le_antisymm (rank_le_width A) (by
      simpa [hTransMul] using rank_mul_le_right (of (fb w₀))ᵀ A)).trans hDe.symm) (by rw [add_mulVec, u, one_mulVec, neg_add_cancel]),
    fun B ⟨μ, u⟩ => (st μ B u).elim fun _ v => det_transpose ((of B)ᵀ * A) ▸ v.2.2.1,
    fun μ u => let ⟨y, a, _, b, _, d, e⟩ := (dq μ).1 u; ⟨y, a, e ▸ (liftPair_coordinate_components (tailComplementSum.is_integral_saturated a) b d).1⟩, ((aut n D μ₀ h).2.1 _ m).2.2⟩
  replace st : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → B₀ᵀ *ᵥ hodgePoint D J - netParams J A B ∈ Ω ∧ Φ (B₀ᵀ *ᵥ hodgePoint D J - netParams J A B) = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧
      B = frameRightMul (fb (B₀ᵀ *ᵥ hodgePoint D J - netParams J A B)) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v⟩ := st μ B u
    rwa [show netParams J A B = B₀ᵀ *ᵥ hodgePoint D J - w by
      rw [v.2.2.2, K.coords_right_mul_invariant ⟨_, hfbMem w v.1⟩ v.2.2.1, K.coords_eq_iff ⟨_, hfbMem w v.1⟩, f1, f2], sub_sub_cancel]
  obtain ⟨ψ, P⟩ := (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (compatibleForms_eventually_near (show ArithmeticCompatibleForms D J _ from fun v m => (pu.2.2.1.choose_spec v m).2))
  replace P : ArithmeticCompatibleForms D J (splitting_map ℝ (- -ψ)) := (neg_neg ψ).symm ▸ P
  refine ⟨fb w₀, 1, -ψ, detInvWeight A * ex J A (-ψ), c, ⟨_, K.fr⟩, ⟨Ω, fb, fun B => B₀ᵀ *ᵥ hodgePoint D J - netParams J A B, fun B => ((of B)ᵀ * A)ᵀ, op, hfbAnalytic,
    fun w v => ⟨_, hfbMem w v⟩, fun B ⟨μ, u⟩ => ⟨AnalyticAt.pi ((CoordinatesIn2.c _).sub2 (K.hAnalytic2 ⟨μ, u⟩).2), ((MatrixEntriesIn.translateWitt (𝓡 := hAnalytic2 B) (M := fun x => of x)
      (analyticAt_entry B)).mul (.c A)).translateWitt.det, (st μ B u).1, (st μ B u).2.2⟩, fun x u => ?_⟩, by simpa using K.inverseFrameDet_weight_one.mul (K.exponential_character_form (-ψ)),
    fun B u => mul_ne_zero (inv_ne_zero (K.tr B u)) (expTwoPiI_ne_zero _), K.exists_scaled_trace_projection cone P, fun μ μ' B B' u u' ne => by_contra fun z => ?_, fun χ => ?_⟩
  · obtain ⟨Z, N, z⟩ := K.size
    obtain ⟨X, r, hRBound22, q⟩ := (((MatrixEntriesIn.c (of (fb w₀))ᵀ).mul (N := fun a => local_rules a⁻¹) (𝓡 := hgProfile {a | IsAut2 D μ₀ a} fun a => 1 + ‖local_rules a *ᵥ hodgePoint D J‖)
      fun i j => ⟨|Z|, N, abs_nonneg Z, fun a v => (norm_real _).trans_le (((le_add_of_nonneg_left (abs_nonneg _)).trans (z a v i j)).trans
        (mul_le_mul (le_abs_self Z) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) N) (by positivity) (abs_nonneg Z)))⟩).mul (.c A)).det
    obtain ⟨R, -, w⟩ := exists_pos_bound_on_ball (φ := fun μ : Vec2 n ℂ => max ‖-((2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ)‖
      (X * max 1 (1 + ‖μ - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ‖) ^ r)) (by unfold ad; fun_prop) (‖Φ x‖ + 1)
    refine ⟨R, ((f x u).1.norm.eventually_lt_const (lt_add_one _)).mp (mem_of_superset (op.mem_nhds u) fun y v t => ?_)⟩
    obtain ⟨a, s, a1, s1, e⟩ := tr _ (hOp.mapsTo v)
    obtain ⟨p, p1, t', t1, rfl⟩ := exists_real_imaginary_decomposition s1
    have a2 := (c.grp _ _ a1 (c.isAut_unipotent_real p1)).1
    have s2 := (G D ℂ 2).smul_mem I (ofReal_mem_weightSpace t1)
    have hStarSmul : star (I • permutationTags t') = -(I • permutationTags t') := by rw [star_smul, star_complexify2, star_def, conj_I, neg_smul]
    rw [← nu2, ← unipotent_mul (ofReal_mem_weightSpace p1) s2, ← complexify_unipotent, ← mul_assoc, ← local_rules, ← complexify_mul] at e
    generalize a * nu2 D p = a' at a2 e
    generalize I • permutationTags t' = σ at s2 hStarSmul e
    have e' : (2 : ℂ)⁻¹ • ad D.L ℂ (Φ y) *ᵥ star (Φ y) = σ := by
      rw [e, ← mulVec_mulVec, star_realCast_mulVec, ← (K.idealUnit a2).monoElt, unipotent_mulVec_hodgePoint pu s2, star_add, hStarSmul, star_hodgePoint, ← mulVec_smul]
      refine Eq.trans (congrArg _ ?_) (aut_mulVec_fixes_weightTwo a2 s2)
      simp only [ad_add, add_mulVec, mulVec_add, mulVec_sub, mulVec_neg, ad_mulVec_self, ad_mulVec_grading_vector (hodgePoint_mem_grade_zero pu), ad_mulVec_grading_vector s2, ad_hodgePoint_grade_two pu s2, ad_mul_vec_antisymm σ (hodgePoint D J)]
      module
    have hMem := c.isFrame_unipotent_shift (neg_mem s2) (isFrame_modularAction (preservesLie_complexify (c.grp _ _ a2 a2).2.2.1) (aut_complexify_det_ne_zero (c.grp _ _ a2 a2).2) (aut_mulVec_mem_domain a2 m)
      (by rw [mulVec_mulVec, ← complexify_mul, nonsing_inv_mul _ a2.1.isUnit, complexify_one, one_mulVec]; exact K.fr))
    rw [neg_neg, mulVec_mulVec, ← aut_commutes_unipotent a2 s2, ← e] at hMem
    obtain ⟨g, d, y2⟩ := c.two _ _ _ hMem (hfbMem y v)
    have hDetEq := congrArg det (hTransMul y)
    rw [y2, transpose_frame_right_mul, transpose_frame_left_action, transpose_frame_left_action, Matrix.mul_assoc, Matrix.mul_assoc, K.nu_mul_eq (neg_mem s2), det_mul, det_transpose, det_one] at hDetEq
    have hBound := w _ t.le
    rw [e', max_le_iff, e, ← mulVec_mulVec, unipotent_mulVec_hodgePoint pu s2, mulVec_add, aut_mulVec_fixes_weightTwo a2 s2, add_sub_cancel_right] at hBound
    exact ⟨_, _, g, ⟨(c.grp _ _ a2 a2).2, neg_mem s2, d, y2⟩, hBound.1, (inv_eq_of_mul_eq_one_right hDetEq).symm ▸ (q _ a2).trans hBound.2⟩
  · have s : A *ᵥ netParams J A B' - A *ᵥ netParams J A B ∈ G D ℂ 2 := by
      have : (1 - BinaryPolynomial2 D ℂ) *ᵥ A *ᵥ netParams J A B = (1 - BinaryPolynomial2 D ℂ) *ᵥ A *ᵥ netParams J A B' := funext fun i => not_not.1 fun v => z ⟨_, K.coords_moderate_growth cone i, v⟩
      rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at this
      rw [show _ - _ = BinaryPolynomial2 D ℂ *ᵥ (A *ᵥ netParams J A B' - A *ᵥ netParams J A B) by rw [mulVec_sub]; linear_combination (norm := module) -this]
      exact rho_inv_mul_rho _
    have := (st _ _ (c.isFrame_unipotent_shift s u)).2.1
    rw [← hLeftInv (netParams _ _ _), K.coords_unipotent_shift ⟨_, u⟩ s, add_sub_cancel, hLeftInv, (st _ _ u').2.1] at this
    exact ne _ s (by rw [this, mulVec_mulVec, unipotent_mul_neg s, one_mulVec])
  · obtain ⟨j, u, v⟩ := ((eventually_positive_shifted_character P χ).and (eventually_positive_shifted_character P 0)).exists
    rw [zero_add] at v
    exact ⟨j, _, _, K.exponential_moderate_growth cone u, K.exponential_moderate_growth cone v, fun _ _ => expTwoPiI_ne_zero _, fun _ _ => expTwoPiI_ne_zero _⟩
theorem automorphic_separation_main (cone : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (convex_frame_parametrization : convexFrameParametrization) (aut : domainAutomorphismProperties) : formClosureAndSeparation := fun _ _ _ h _ A => let ⟨_, _, _, _, K⟩ := change_support_weight_bound cone convex_frame_parametrization aut h; K.closed_iff_and_separation A
end MixedShimura3.productCoeff
