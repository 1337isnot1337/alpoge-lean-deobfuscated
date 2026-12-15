/- Reading edition
Studies evaluation of a symplectic Lie representation through period inclusion and
quotient matrices, identifying its kernel and symmetric image, and proving transformation
rules for imaginary parts under integral symplectic actions.
-/

import P.Shimura.H.HermitianDomainModelStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly
open Matrix Complex PureShimura2
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex periodGraphQuotient periodGraphInclusion IsInfinitesimallySymplectic)
section
variable {n G N : ℕ} {L : LieLattice2 n} {φ : Vec2 n ℂ →ₗ[ℂ] MatrixFamily G ℂ} {T T' : CoordinateFamily G} {μ : Vec2 n ℂ}

theorem matrix_ext_of_vec_mul {a b : Type} [Fintype a] [DecidableEq a] {A B : Matrix a b ℂ} (h : ∀ x, x ᵥ* A = x ᵥ* B) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single i 1)) j
theorem vecMul_basis_matrix_eq_apply (ψ : Vec2 n ℂ →ₗ[ℂ] Vec2 N ℂ) (x : Vec2 n ℂ) : x ᵥ* (of fun i => ψ (Pi.single i 1)) = ψ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext j; simp [vecMul, dotProduct]
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
omit [Fintype a] [DecidableEq a] in
theorem analytic_at_mul_entry {A : E → Matrix a b ℂ} {B : E → Matrix b c ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (h' : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x) (i j) : AnalyticAt ℂ (fun z => (A z * B z) i j) x := by
  simp only [mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem analytic_at_det {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) : AnalyticAt ℂ (fun z => (A z).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem analytic_at_inv_entry {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) (o : (A x).det ≠ 0) (i j) :
    AnalyticAt ℂ (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine ((analytic_at_det h).inv o).mul (analytic_at_det fun k l => ?_)
  by_cases e : k = j
  · simp only [updateRow_apply, ite_eq_left e]; exact analyticAt_const
  · simp only [updateRow_apply, ite_eq_right e]; exact h k l
omit [DecidableEq a] in
theorem analyticAt_matrix_entry {F : a → b → ℂ} (i j) : AnalyticAt ℂ (fun z : a → b → ℂ => z i j) F :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : b => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : a => b → ℂ) i)).analyticAt F
end
theorem analytic_at_graph_action_entry (X : MatrixFamily G ℂ) (T : Fin G → Fin G → ℂ) (a b) :
    AnalyticAt ℂ (fun T : Fin G → Fin G → ℂ => (periodGraphQuotient (of T) * X * periodGraphInclusion (of T)) a b) T := by
  refine analytic_at_mul_entry (A := fun T => periodGraphQuotient (of T) * X) (B := fun T => periodGraphInclusion (of T))
    (analytic_at_mul_entry (A := fun T => periodGraphQuotient (of T)) (B := fun _ => X) ?_ fun _ _ => analyticAt_const) ?_ a b
  · rintro a (b | b)
    · simp only [periodGraphQuotient, fromCols_apply_inl]; exact analyticAt_const
    · simp only [periodGraphQuotient, fromCols_apply_inr]; exact (analyticAt_matrix_entry a b).neg
  · rintro (a | a) b
    · simp only [periodGraphInclusion, fromRows_apply_inl, of_apply]; exact analyticAt_matrix_entry a b
    · simp only [periodGraphInclusion, fromRows_apply_inr]; exact analyticAt_const

theorem transpose_graph_mul_j (h : T.IsSymm) : (periodGraphInclusion T)ᵀ * J (Fin G) ℂ = periodGraphQuotient T := by
  rw [periodGraphInclusion, periodGraphQuotient, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem quotient_mul_inclusion_zero (T : CoordinateFamily G) : periodGraphQuotient T * periodGraphInclusion T = 0 := by rw [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows]; simp
theorem eq_graph_mul_bottom_rows_of_mul_eq_zero {b : Type} {Z : Matrix (SymplecticIndex G) b ℂ} (h : periodGraphQuotient T * Z = 0) : Z = periodGraphInclusion T * Z.toRows₂ := by
  rw [← fromRows_toRows Z, periodGraphQuotient, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [periodGraphInclusion, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem eq_cols_mul_quotient_of_mul_zero {b : Type} {Z : Matrix b (SymplecticIndex G) ℂ} (h : Z * periodGraphInclusion T = 0) : Z = Z.toCols₁ * periodGraphQuotient T := by
  rw [← fromCols_toCols Z, periodGraphInclusion, fromCols_mul_fromRows, Matrix.mul_one] at h
  rw [periodGraphQuotient, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h, fromCols_toCols]
theorem fromCols_mul_inclusion_one (T : CoordinateFamily G) : fromCols (0 : CoordinateFamily G) (1 : CoordinateFamily G) * periodGraphInclusion T = 1 := by rw [periodGraphInclusion, fromCols_mul_fromRows]; simp
theorem transpose_mul_j_eq_neg_j_mul {X : MatrixFamily G ℂ} (h : IsInfinitesimallySymplectic X) : Xᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * X) := eq_neg_of_add_eq_zero_left h

def ev (φ : Vec2 n ℂ →ₗ[ℂ] MatrixFamily G ℂ) (T : CoordinateFamily G) : Vec2 n ℂ →ₗ[ℂ] CoordinateFamily G where
  toFun x := periodGraphQuotient T * φ x * periodGraphInclusion T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem ev_eq_matrix_expression (x : Vec2 n ℂ) : ev φ T x = periodGraphQuotient T * φ x * periodGraphInclusion T := rfl
theorem ev_of_block_upper_triangular {x : Vec2 n ℂ} {a b d : CoordinateFamily G} (h : φ x = fromBlocks a b 0 d) : ev φ T x = a * T + (b - T * d) := by
  rw [ev_eq_matrix_expression, h, periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromBlocks, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
structure SymplecticLieEmbedding (L : LieLattice2 n) (φ : Vec2 n ℂ →ₗ[ℂ] MatrixFamily G ℂ) : Prop where
  inj : Function.Injective φ
  sp : ∀ x, IsInfinitesimallySymplectic (φ x)
  monoElt : ∀ x y, φ (ad L ℂ x *ᵥ y) = φ x * φ y - φ y * φ x
  tr : ∀ S : CoordinateFamily G, S.IsSymm → ∃ x, φ x = fromBlocks 0 S 0 0
  h : ∃ x, φ x = fromBlocks 1 0 0 (-1)
def IsSymmetricGraphEigenpair (φ : Vec2 n ℂ →ₗ[ℂ] MatrixFamily G ℂ) (T : CoordinateFamily G) (μ : Vec2 n ℂ) : Prop := T.IsSymm ∧ φ μ * periodGraphInclusion T = (2 : ℂ)⁻¹ • periodGraphInclusion T
namespace SymplecticLieEmbedding
variable (R : SymplecticLieEmbedding L φ)
include R
theorem sym (h : T.IsSymm) (x : Vec2 n ℂ) : (ev φ T x).IsSymm := by
  rw [IsSymm, ev_eq_matrix_expression, ← transpose_graph_mul_j h, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc (φ x)ᵀ, transpose_mul_j_eq_neg_j_mul (R.sp x), Matrix.neg_mul, neg_neg]
  simp only [Matrix.mul_assoc]
variable (h : IsSymmetricGraphEigenpair φ T μ)
include h
theorem graph_annihilator_mul_eq_neg_half_smul : periodGraphQuotient T * φ μ = -((2 : ℂ)⁻¹ • periodGraphQuotient T) := by
  rw [← transpose_graph_mul_j h.1, Matrix.mul_assoc, ← neg_neg (J _ _ * φ μ), ← transpose_mul_j_eq_neg_j_mul (R.sp μ), Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul,
    h.2, transpose_smul, Matrix.smul_mul]
theorem ev_ad_base_neg (x : Vec2 n ℂ) : ev φ T (ad L ℂ μ *ᵥ x) = -ev φ T x := by
  rw [ev_eq_matrix_expression, ev_eq_matrix_expression, R.monoElt, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, R.graph_annihilator_mul_eq_neg_half_smul h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (φ μ),
    h.2, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module
theorem ad_sq_mul_vec_eq_ad_of_ev_eq_zero {x : Vec2 n ℂ} (e : ev φ T x = 0) : ad L ℂ μ *ᵥ ad L ℂ μ *ᵥ x = ad L ℂ μ *ᵥ x := by
  have a := eq_graph_mul_bottom_rows_of_mul_eq_zero (T := T) (Z := 1 + (φ μ + φ μ)) (by
    rw [Matrix.mul_add, Matrix.mul_add, R.graph_annihilator_mul_eq_neg_half_smul h, Matrix.mul_one]; module)
  have b := eq_cols_mul_quotient_of_mul_zero (T := T) (Z := 1 - (φ μ + φ μ)) (by
    rw [Matrix.sub_mul, Matrix.add_mul, h.2, Matrix.one_mul]; module)
  have c : ∀ X : MatrixFamily G ℂ, periodGraphQuotient T * X * periodGraphInclusion T = 0 → (1 - (φ μ + φ μ)) * X * (1 + (φ μ + φ μ)) = 0 := fun X e => by
    rw [a, b, ← Matrix.mul_assoc, Matrix.mul_assoc _ (periodGraphQuotient T), Matrix.mul_assoc _ _ (periodGraphInclusion T), e, Matrix.mul_zero, Matrix.zero_mul]
  have c1 := c 1 (by rw [Matrix.mul_one, quotient_mul_inclusion_zero])
  have c2 := c _ e
  refine R.inj (smul_right_injective _ (by norm_num : (2 + 2 : ℂ) ≠ 0) ?_)
  simp only [R.monoElt, add_smul, two_smul]
  linear_combination (norm := noncomm_ring) 2 * c2 - c1 * φ x - φ x * c1
theorem ker_ev_eq_range_ad_add_one : LinearMap.ker (ev φ T) = LinearMap.range (ad L ℂ μ + 1).mulVecLin := by
  refine le_antisymm (fun x e => ?_) ?_
  · refine ⟨x - (2 : ℂ)⁻¹ • ad L ℂ μ *ᵥ x, ?_⟩
    rw [mulVecLin_apply, add_mulVec, one_mulVec, mulVec_sub, mulVec_smul, R.ad_sq_mul_vec_eq_ad_of_ev_eq_zero h e]; module
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, map_add, R.ev_ad_base_neg h, neg_add_cancel]
theorem mem_range_ev_iff_is_symm (S : CoordinateFamily G) : S ∈ LinearMap.range (ev φ T) ↔ S.IsSymm :=
  ⟨by rintro ⟨x, rfl⟩; exact R.sym h.1 x, fun s => (R.tr S s).imp fun x e => by simp [ev_of_block_upper_triangular e]⟩
theorem exists_linear_coordinates_symm_matrices (e : N = n - (ad L ℂ μ + 1).rank) : ∃ (l : CoordinateFamily G →ₗ[ℂ] Vec2 N ℂ) (l' : Vec2 N ℂ →ₗ[ℂ] CoordinateFamily G),
    (∀ w, l (l' w) = w ∧ (l' w).IsSymm) ∧ ∀ S : CoordinateFamily G, S.IsSymm → l' (l S) = S := by
  have k := (ev φ T).finrank_range_add_finrank_ker
  rw [R.ker_ev_eq_range_ad_add_one h, Module.finrank_fin_fun] at k
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (ev φ T)) (n := N) ((Nat.eq_sub_of_add_eq k).trans e.symm)
  obtain ⟨l, q⟩ := ((LinearMap.range (ev φ T)).subtype ∘ₗ b.equivFun.symm.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.equivFun.symm.injective))
  refine ⟨l, _, fun w => ⟨LinearMap.congr_fun q w, (R.mem_range_ev_iff_is_symm h _).1 (b.equivFun.symm w).2⟩, fun S s => ?_⟩
  obtain ⟨w, e⟩ := b.equivFun.symm.surjective ⟨S, (R.mem_range_ev_iff_is_symm h S).2 s⟩
  obtain rfl : (b.equivFun.symm w).1 = S := congrArg Subtype.val e
  exact congrArg (fun z => (b.equivFun.symm z).1) (LinearMap.congr_fun q w)
omit h
theorem left_supplement_of_base {l : CoordinateFamily G →ₗ[ℂ] Vec2 N ℂ} {l' : Vec2 N ℂ →ₗ[ℂ] CoordinateFamily G} (q : ∀ w, l (l' w) = w ∧ (l' w).IsSymm)
    (q' : ∀ S : CoordinateFamily G, S.IsSymm → l' (l S) = S) :
    ∃ (B : CoordinateFamily G → Fin n → Fin N → ℂ) (t : (Fin n → Fin N → ℂ) → Fin G → Fin G → ℂ),
      Differentiable ℂ (fun T : Fin G → Fin G → ℂ => B (of T)) ∧ (∀ F, (of (t F)).IsSymm) ∧ ∀ T μ, IsSymmetricGraphEigenpair φ T μ →
        ((ad L ℂ μ)ᵀ * of (B T) = -of (B T) ∧ (of (B T)).rank = N) ∧
        (∀ F, (ad L ℂ μ)ᵀ * of F = -of F → (of F).rank = N → of (t F) = T ∧ AnalyticAt ℂ t F) ∧
        ∀ (p : MatrixFamily G ℂ) (a : SquareMatrix n ℂ) T', pᵀ * J (Fin G) ℂ * p = J (Fin G) ℂ → (∀ x, φ (a *ᵥ x) * p = p * φ x) → IsSymmetricGraphEigenpair φ T' (a *ᵥ μ) →
          ∃ d : CoordinateFamily G, p * periodGraphInclusion T = periodGraphInclusion T' * d ∧ d.det ≠ 0 ∧
            aᵀ * of (B T') * (of fun i => l (dᵀ * l' (Pi.single i 1) * d)) = of (B T) := by
  choose A eA using fun j : Fin N => R.tr _ (q (Pi.single j 1)).2
  obtain ⟨η, eη⟩ := R.h
  have vA : ∀ T w, ev φ T (w ᵥ* of A) = l' w := fun T w => LinearMap.congr_fun
    ((Pi.basisFun ℂ (Fin N)).ext (f₁ := ev φ T ∘ₗ (of A).vecMulLinear) (f₂ := l') fun j => by
      have : (of A).row j = A j := rfl
      simp [this, ev_of_block_upper_triangular (eA j)]) w
  have hVecMulEval : ∀ T x, x ᵥ* (of fun i => l (ev φ T (Pi.single i 1))) = l (ev φ T x) := fun T x => vecMul_basis_matrix_eq_apply (l ∘ₗ ev φ T) x
  refine ⟨fun T i => l (ev φ T (Pi.single i 1)), fun F => l' (((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)),
    differentiable_pi.2 fun i T => ?_, fun F => (q _).2, fun T μ h => ⟨⟨matrix_ext_of_vec_mul fun x => ?_, ?_⟩, fun F e k => ?_, fun p a T' s c h' => ?_⟩⟩
  · exact (((LinearMap.toContinuousLinearMap (l ∘ₗ (ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp
      (f := fun T : Fin G → Fin G → ℂ => fun a b => (periodGraphQuotient (of T) * φ (Pi.single i 1) * periodGraphInclusion (of T)) a b)
      (analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => analytic_at_graph_action_entry _ T a b)).differentiableAt
  · rw [← vecMul_vecMul, vecMul_transpose, vecMul_neg, hVecMulEval, hVecMulEval, R.ev_ad_base_neg h, map_neg]
  · refine le_antisymm (rank_le_width _) ?_
    have : of A * (of fun i => l (ev φ T (Pi.single i 1))) = 1 := matrix_ext_of_vec_mul fun w => by
      rw [← vecMul_vecMul, hVecMulEval, vA, vecMul_one, (q w).1]
    have k := rank_mul_le_right (of A) (of fun i => l (ev φ T (Pi.single i 1)))
    rwa [this, rank_one, Fintype.card_fin] at k
  · have f : of F = (of fun i => l (ev φ T (Pi.single i 1))) * (of A * of F) := matrix_ext_of_vec_mul fun x => by
      obtain ⟨z, u⟩ := (R.ker_ev_eq_range_ad_add_one h).le (show ev φ T (x - l (ev φ T x) ᵥ* of A) = 0 by
        rw [map_sub, vA, q' _ (R.sym h.1 x), sub_self])
      rw [← vecMul_vecMul, ← vecMul_vecMul, hVecMulEval, ← sub_eq_zero, ← sub_vecMul, ← u, mulVecLin_apply, ← vecMul_transpose,
        vecMul_vecMul, transpose_add, Matrix.add_mul, e, transpose_one, Matrix.one_mul, neg_add_cancel, vecMul_zero]
    have o : (of A * of F).det ≠ 0 := fun o => by
      obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 o
      have u := (of F).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, ← Matrix.rank, k, add_eq_left, Submodule.finrank_eq_zero] at u
      exact v0 ((LinearMap.ker_eq_bot'.1 u) v (by rw [mulVecLin_apply, f, ← mulVec_mulVec, v1, mulVec_zero]))
    refine ⟨?_, ((LinearMap.toContinuousLinearMap ((ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ l')).analyticAt _).comp
      (f := fun F : Fin n → Fin N → ℂ => ((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)) (analyticAt_pi_iff.2 fun j =>
        Finset.analyticAt_fun_sum (f := fun i (F : Fin n → Fin N → ℂ) => ((2 : ℂ)⁻¹ • η) i * (of F * (of A * of F)⁻¹) i j) Finset.univ fun i _ =>
          analyticAt_const.mul (analytic_at_mul_entry (A := fun F => of F) analyticAt_matrix_entry
          (analytic_at_inv_entry (A := fun F => of A * of F) (analytic_at_mul_entry (B := fun F => of F) (fun _ _ => analyticAt_const) analyticAt_matrix_entry) o) i j))⟩
    show l' (_ ᵥ* (of F * _)) = T
    nth_rw 1 [f]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit o), Matrix.mul_one, hVecMulEval, q' _ (R.sym h.1 _), map_smul, ev_of_block_upper_triangular eη,
      one_mul, mul_neg, mul_one]
    module
  · have z : periodGraphQuotient T' * (p * periodGraphInclusion T) = 0 := by
      have u : periodGraphQuotient T' * (φ (a *ᵥ μ) * p) * periodGraphInclusion T = periodGraphQuotient T' * (p * φ μ) * periodGraphInclusion T := by rw [c]
      rw [← Matrix.mul_assoc, R.graph_annihilator_mul_eq_neg_half_smul h', Matrix.mul_assoc (periodGraphQuotient T'), Matrix.mul_assoc p, h.2, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc, neg_eq_iff_add_eq_zero, ← add_smul] at u
      exact (smul_eq_zero_iff_right (by norm_num)).1 u
    obtain ⟨d, e⟩ : ∃ d, p * periodGraphInclusion T = periodGraphInclusion T' * d := ⟨_, eq_graph_mul_bottom_rows_of_mul_eq_zero z⟩
    refine ⟨d, e, (isUnit_det_of_left_inverse
      (B := fromCols (0 : CoordinateFamily G) (1 : CoordinateFamily G) * (-J (Fin G) ℂ * (pᵀ * J (Fin G) ℂ)) * periodGraphInclusion T') ?_).ne_zero, matrix_ext_of_vec_mul fun x => ?_⟩
    · rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ p, Matrix.mul_assoc _ _ p, s, neg_mul, J_squared, neg_neg,
        Matrix.mul_one, fromCols_mul_inclusion_one]
    · rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, hVecMulEval, hVecMulEval]
      refine (vecMul_basis_matrix_eq_apply (l ∘ₗ LinearMap.mulLeftRight ℂ (dᵀ, d) ∘ₗ l') _).trans (congrArg l ?_)
      show dᵀ * l' _ * d = _
      rw [q' _ (R.sym h'.1 _), ev_eq_matrix_expression, ev_eq_matrix_expression, ← transpose_graph_mul_j h.1, ← transpose_graph_mul_j h'.1]
      calc _ = (periodGraphInclusion T' * d)ᵀ * J (Fin G) ℂ * φ (a *ᵥ x) * (periodGraphInclusion T' * d) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = (periodGraphInclusion T)ᵀ * (pᵀ * J (Fin G) ℂ * (φ (a *ᵥ x) * p)) * periodGraphInclusion T := by simp only [← e, transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [c, ← Matrix.mul_assoc _ p, s, ← Matrix.mul_assoc]
end SymplecticLieEmbedding

section
open MixedShimura2 (tau2 low idempotent_combination_mul toSubmodule2)
variable {g r : ℕ}
theorem symm_matrix_sum_basis {S : CoordinateFamily r} (h : S.IsSymm) : ∑ i, ∑ j, (S i j / 2) • (single i j 1 + single j i 1 : CoordinateFamily r) = S := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, single_apply, ite_and, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [h.apply a b]; ring
theorem blocks_corner_eq_fromBlocks (S : CoordinateFamily r) : toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℂ) S = fromBlocks 0 (idempotent_combination_mul g S) 0 0 := by
  ext a b
  obtain ⟨a, rfl⟩ := (MixedShimura2.e3 g r).surjective a
  obtain ⟨b, rfl⟩ := (MixedShimura2.e3 g r).surjective b
  rcases a with (a | a) | a | a <;> rcases b with (b | b) | b | b <;> simp [toSubmodule2, MixedShimura2.matrixBlock, MixedShimura2.e3, idempotent_combination_mul]
theorem cocycle_eq_blocks {p : MatrixFamily G ℂ} {d : CoordinateFamily G} (e : p * periodGraphInclusion T = periodGraphInclusion T' * d) : d = p.toBlocks₂₁ * T + p.toBlocks₂₂ := by
  have := congrArg toRows₂ e
  rw [← fromBlocks_toBlocks p, periodGraphInclusion, periodGraphInclusion, fromBlocks_mul_fromRows, fromRows_mul] at this
  simpa using this.symm
theorem int_mul_inclusion_eq_action {γ : MatrixFamily G ℤ} (h : (Siegel2.den γ T).det ≠ 0) : γ.map (Int.cast : ℤ → ℂ) * periodGraphInclusion T = periodGraphInclusion (Siegel2.act2 γ T) * Siegel2.den γ T := by
  rw [periodGraphInclusion, periodGraphInclusion, fromRows_mul, Siegel2.act2, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), Siegel2.den]
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), fromBlocks_mul_fromRows]
  simp
def detImTau (T : CoordinateFamily (g + r)) : ℝ := ((tau2 T).map im).det
theorem inclusion_hermitian_pairing (h : T.IsSymm) : (periodGraphInclusion T)ᴴ * J (Fin G) ℂ * periodGraphInclusion T = (2 * I) • (T.map im).map ofReal := by
  rw [periodGraphInclusion, conjTranspose_fromRows_eq_fromCols_conjTranspose, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext a b
  simp [conjTranspose_apply, h.apply a b, Complex.ext_iff]
  ring
theorem imag_det_transform {T T' d : CoordinateFamily (g + r)} {p : MatrixFamily (g + r) ℂ} (h : T.IsSymm) (h' : T'.IsSymm) (c : pᴴ = pᵀ)
    (s : pᵀ * J _ ℂ * p = J _ ℂ) (l : ∀ j, p *ᵥ low ℂ g j = low ℂ g j) (e : p * periodGraphInclusion T = periodGraphInclusion T' * d) : detImTau T = ‖d.det‖ ^ 2 * detImTau T' := by
  have a : (T.map im).map ofReal = dᴴ * (T'.map im).map ofReal * d :=
    smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      show (2 * I) • _ = (2 * I) • _
      rw [← smul_mul_assoc, ← mul_smul_comm, ← inclusion_hermitian_pairing h, ← inclusion_hermitian_pairing h']
      calc _ = (p * periodGraphInclusion T)ᴴ * J (Fin (g + r)) ℂ * (p * periodGraphInclusion T) := by
            conv_lhs => rw [← s]
            simp only [conjTranspose_mul, c, Matrix.mul_assoc]
        _ = _ := by simp only [e, conjTranspose_mul, Matrix.mul_assoc])
  have u : ∀ (T : CoordinateFamily (g + r)) j, low ℂ g j ᵥ* J (Fin (g + r)) ℂ ᵥ* periodGraphInclusion T = -Pi.single (Fin.natAdd g j) 1 := fun T j => by
    rw [vecMul_vecMul, J, periodGraphInclusion, fromBlocks_mul_fromRows]
    ext b; simp [low, one_apply, Pi.single_apply, eq_comm]
  have v : ∀ j b, d (Fin.natAdd g j) b = (Pi.single (Fin.natAdd g j) 1 : Fin (g + r) → ℂ) b := fun j b => by
    have := u T j
    rw [← s, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, l, vecMul_vecMul _ p, e, ← vecMul_vecMul, u,
      neg_vecMul, neg_inj] at this
    simpa using congrFun this b
  have w : d.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks (tau2 d) (MixedShimura2.traceOrthogonalCenter d) 0 1 := by
    ext (a | a) (b | b)
    exacts [rfl, rfl, (v a _).trans (by simp [Pi.single_apply, Fin.ext_iff]; omega),
      (v a _).trans (by simp [Pi.single_apply, one_apply, eq_comm])]
  have x : d.det = (tau2 d).det := by rw [← det_submatrix_equiv_self finSumFinEquiv, w, det_fromBlocks_zero₂₁, det_one, mul_one]
  have y := congrArg (fun A : CoordinateFamily (g + r) => (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det) a
  simp only [← submatrix_mul_equiv _ _ _ finSumFinEquiv, ← conjTranspose_submatrix, w] at y
  rw [← fromBlocks_toBlocks (((T'.map im).map ofReal).submatrix _ _), fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply] at y
  simp only [toBlocks_fromBlocks₁₁, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, det_mul, det_conjTranspose] at y
  have k : ∀ T : CoordinateFamily (g + r), (((T.map im).map ofReal).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det = (detImTau T : ℂ) :=
    fun T => (ofRealHom.map_det ((tau2 T).map im)).symm
  rw [k, k, ← x, mul_right_comm, star_def, conj_mul'] at y
  exact_mod_cast y
theorem pow_sq_le_det_im {c : ℝ} (c0 : 0 < c) {τ : CoordinateFamily g} (h : Siegel2.IsReduced3 c τ) : (c ^ 2) ^ g ≤ (τ.map im).det := by
  have H := h.1.2.isHermitian
  rw [H.det_eq_prod_eigenvalues, ← Fin.prod_const]
  gcongr with i
  have a := h.2.2.2.1 (H.eigenvectorBasis i)
  have b : ⇑(H.eigenvectorBasis i) ⬝ᵥ ⇑(H.eigenvectorBasis i) = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (H.eigenvectorBasis i)
    rw [H.eigenvectorBasis.orthonormal.1 i] at this
    simpa [dotProduct, pow_two] using this.symm
  rw [H.mulVec_eigenvectorBasis, dotProduct_smul, b, smul_eq_mul, mul_one] at a
  refine le_trans ?_ a
  rw [pow_two, ← mul_one (c * c), ← b, mul_assoc, dotProduct, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) c0.le
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h.2.1 j) (mul_self_nonneg _)
end

end

open Siegel2 (SubFamily intToRat)
open MixedShimura2 (siegelBlockMatrices hSignSq tau2 low toSubmodule2 idempotent_combination_mul LieBlockAlgebraStatement MixedCoordinateStatement ComplexStructureEquivariance MumfordTateAlgebraStatement)
variable {n g r : ℕ} {𝔲 : MixedShimura2.Sub r} {D : ActionCompatibilityData n} {ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} {T : CoordinateFamily (g + r)} {μ : Vec2 n ℂ}
  {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']

theorem rep_map_ringHom (f : K →+* K') (x : Vec2 n K) : growthRate ρ K' (f ∘ x) = f.mapMatrix (growthRate ρ K x) := by
  ext a b; simp [growthRate, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem rep_ratCast (x : Vec2 n ℚ) : growthRate ρ K (splitting_map K x) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [growthRate, splitting_map, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem IsSymplecticIntertwiner.map (f : K →+* K') {p : MatrixFamily (g + r) K} {a : SquareMatrix n K} (h : IsSymplecticIntertwiner ρ K p a) : IsSymplecticIntertwiner ρ K' (p.map f) (a.map f) := by
  have l : ∀ {ι : Type} [DecidableEq ι] (i : ι), (Pi.single i 1 : ι → K') = f ∘ Pi.single i 1 := fun i => funext fun k => by
    simp [Pi.single_apply, apply_ite f]
  refine ⟨SymplecticGroup.mem_iff'.2 ?_, fun j => funext fun k => ?_, fun x => ?_⟩
  · rw [← Matrix.map_J _ f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 h.1]
  · rw [low, l, ← RingHom.map_mulVec]
    exact congrArg f (congrFun (h.2.1 j) k)
  · refine LinearMap.congr_fun ((Pi.basisFun K' (Fin n)).ext
      (f₁ := LinearMap.mulRight K' (p.map f) ∘ₗ growthRate ρ K' ∘ₗ (a.map f).mulVecLin) (f₂ := LinearMap.mulLeft K' (p.map f) ∘ₗ growthRate ρ K')
      fun i => ?_) x
    show growthRate ρ K' (a.map f *ᵥ _) * f.mapMatrix p = f.mapMatrix p * growthRate ρ K' _
    rw [Pi.basisFun_apply, l, show a.map f *ᵥ (f ∘ Pi.single i 1) = f ∘ (a *ᵥ Pi.single i 1) from
      funext fun k => (RingHom.map_mulVec _ _ _ _).symm, rep_map_ringHom, rep_map_ringHom, ← map_mul, ← map_mul, h.2.2]
theorem FieldInequalityAt.is_symmetric_graph_eigenpair (hPullData : ComplexStructureEquivariance) (h : FieldInequalityAt ρ T μ) : IsSymmetricGraphEigenpair (growthRate ρ ℂ) T μ := ⟨h.1.1, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
  have e : MixedShimura2.inducedMap T * periodGraphInclusion T = I • periodGraphInclusion T := (((hPullData g r T h.1).2.1 _).2 rfl).1
  show (2 * I) • (growthRate ρ ℂ μ * periodGraphInclusion T) = (2 * I) • (2 : ℂ)⁻¹ • periodGraphInclusion T
  rw [← Matrix.smul_mul, ← h.2, e, smul_smul]
  congr 1; ring)⟩
theorem FieldInequalityAt.act2 (routing_lower_bound : Siegel2.GramDeterminantBounds) (hPullData : ComplexStructureEquivariance) {β : SubFamily (g + r)} {a : SquareMatrix n ℤ} (A : IsSymplecticIntertwiner ρ ℚ (intToRat β.1) (a.map Int.cast)) (h : FieldInequalityAt ρ T μ) :
    IsSymplecticIntertwiner ρ ℂ (β.1.map Int.cast) (a.map Int.cast) ∧ FieldInequalityAt ρ (Siegel2.act2 β.1 T) (a.map (Int.cast : ℤ → ℂ) *ᵥ μ) := by
  have c : ∀ {ι : Type} (b : Matrix ι ι ℤ), (b.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) = b.map Int.cast :=
    fun b => Matrix.ext fun _ _ => Rat.cast_intCast _
  have A' := A.map (Rat.castHom ℂ)
  obtain ⟨x, y, -⟩ := (hPullData g r T h.1).2.2.2 _ ⟨A.1, A.2.1⟩
  rw [← (routing_lower_bound _).1] at x y
  rw [show MixedShimura2.toC (intToRat β.1) = _ from c β.1] at y
  rw [intToRat, c, c] at A'
  refine ⟨A', x, ?_⟩
  rw [y, h.2, mul_smul_comm, ← A'.2.2, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det A'.1)]
theorem RepresentationData.exists_period_lift (P : RepresentationData 𝔲 D ρ) (hPullCompat : MumfordTateAlgebraStatement) (t : T ∈ siegelBlockMatrices g r) : ∃ μ, FieldInequalityAt ρ T μ := by
  obtain ⟨𝔭, a, b⟩ := (hPullCompat g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (growthRate ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (P.mem_range_ev_iff_is_symm A).1 ((a A).1 m)
    exact ⟨_, rep_ratCast x⟩) (b T t).1.2.2
  exact ⟨(2 * I)⁻¹ • x, t, by rw [map_smul, smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero), e]⟩
def e2 (g : ℕ) (K : Type) [Field K] (m1 : LieBlockAlgebraStatement) : MixedShimura2.ReducedFourVertexData r K →ₗ[K] MatrixFamily (g + r) K where
  toFun S := toSubmodule2 0 0 0 S
  map_add' S S' := by simpa using ((m1 g r).1 K 0 0 1 0 0 0 0 S S').1.symm
  map_smul' c S := by
    have := ((m1 g r).1 K 0 0 (c - 1) 0 0 0 0 S S).1
    simpa [sub_smul] using this.symm
omit [CharZero K] [CharZero K'] in
theorem mapMatrix_corner_block (f : K →+* K') (S : MixedShimura2.ReducedFourVertexData r K) : f.mapMatrix (toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g r K) S) = toSubmodule2 0 0 0 (S.map f) := by
  ext a b
  obtain ⟨a, rfl⟩ := (MixedShimura2.e3 g r).surjective a
  obtain ⟨b, rfl⟩ := (MixedShimura2.e3 g r).surjective b
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [toSubmodule2, MixedShimura2.matrixBlock]
omit [CharZero K] in
theorem zero_mem_symplectic_lie {G : ℕ} : IsInfinitesimallySymplectic (0 : MatrixFamily G K) := by simp [IsInfinitesimallySymplectic]

variable (P : RepresentationData 𝔲 D ρ) (fiberPoint : ScalarExtendedLieEmbedding) (m1 : LieBlockAlgebraStatement)
include P fiberPoint
theorem RepresentationData.truncatedExp {S : MixedShimura2.ReducedFourVertexData r K} (h : S.IsSymm) : ∃ s ∈ inducedMap D.L D.w K 2, growthRate ρ K s = toSubmodule2 0 0 0 S := by
  obtain ⟨s, e⟩ := ((fiberPoint n g r 𝔲 D ρ P K).2.1 _).2 ⟨0, 0, 0, S, zero_mem_symplectic_lie, h, rfl⟩
  exact ⟨s, ((fiberPoint n g r 𝔲 D ρ P K).2.2.2.2.2 s).2 ⟨S, e⟩, e⟩
include m1
theorem RepresentationData.symmetric_corner_translation (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) {S : CoordinateFamily r} (h : S.IsSymm) {s : Vec2 n ℂ} (e : growthRate ρ ℂ s = toSubmodule2 0 0 0 S) :
    IsSymplecticIntertwiner ρ ℂ (1 + toSubmodule2 0 0 0 S) (1 + ad D.L ℂ s) ∧ ∀ T μ, FieldInequalityAt ρ T μ → FieldInequalityAt ρ (T + idempotent_combination_mul g S) ((1 + ad D.L ℂ s) *ᵥ μ) := by
  obtain ⟨-, b, c, -⟩ := fiberPoint n g r 𝔲 D ρ P ℂ
  have z : ∀ S' : CoordinateFamily r, toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℂ) S' * toSubmodule2 0 0 0 S = 0 := fun S' => by
    rw [blocks_corner_eq_fromBlocks, blocks_corner_eq_fromBlocks, fromBlocks_multiply]; simp
  obtain ⟨p, q⟩ := ((m1 g r).2.1 ℂ _ 0).2 ⟨0, 0, S, zero_mem_symplectic_lie, h, rfl⟩
  have k : ∀ c' a v S', IsInfinitesimallySymplectic a → toSubmodule2 0 0 0 S * toSubmodule2 c' a v S' - toSubmodule2 c' a v S' * toSubmodule2 0 0 0 S = toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℂ) ((2 * c') • S) :=
    fun c' a v S' i => by simpa [MixedShimura2.scaledBoxBudget] using ((m1 g r).1 ℂ 0 c' 0 0 a 0 v S S').2.2.2.2 zero_mem_symplectic_lie i
  refine ⟨⟨SymplecticGroup.mem_iff'.2 ?_, fun j => by rw [add_mulVec, one_mulVec, q]; simp, fun x => ?_⟩, fun T μ t => ?_⟩
  · rw [transpose_add, transpose_one, add_mul, transpose_mul_j_eq_neg_j_mul p]
    linear_combination (norm := noncomm_ring) -(J (Fin (g + r)) ℂ * z S)
  · obtain ⟨c', a, v, S', i, -, w⟩ := (b _).1 ⟨x, rfl⟩
    have u := z ((2 * c') • S)
    rw [← k c' a v S' i, ← w] at u
    rw [add_mulVec, one_mulVec, map_add, c, e]
    linear_combination (norm := noncomm_ring) u
  · obtain ⟨x, y, y', w, -⟩ := (base_ad_cube_mul_vec g r).2.1 (tau2 T) t.1.2 (MixedShimura2.lowerUnit T) _ (((base_ad_cube_mul_vec g r).1 T t.1).2.1.add h)
    rw [show MixedShimura2.point2 _ _ _ = _ from (((base_ad_cube_mul_vec g r).1 T t.1).2.2.2 S).symm] at x y y' w
    have u := (hPullData g r T t.1).2.2.1
    obtain ⟨c', a, v, S', i, -, o⟩ := (b _).1 ⟨(2 * I) • μ, rfl⟩
    rw [map_smul, ← t.2, u] at o
    obtain rfl := (((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1.1 o).2.1
    refine ⟨x, ?_⟩
    rw [add_mulVec, one_mulVec, map_add, c, e, smul_add, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← t.2, u, k _ _ _ _ i,
      (hPullData g r _ x).2.2.1, y, w, y', ← one_smul ℂ (toSubmodule2 0 0 0 _), ((m1 g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    congr 1
    exacts [by simp, by simp, by simp, by module]
theorem RepresentationData.exists_preimage_of_symplectic_low_action {A : MatrixFamily (g + r) K} {c : K} (h : IsInfinitesimallySymplectic A) (l : ∀ j, A *ᵥ low K g j = -c • low K g j) : ∃ x, growthRate ρ K x = A :=
  ((fiberPoint n g r 𝔲 D ρ P K).2.1 _).2 ⟨c, ((m1 g r).2.1 K A c).1 ⟨h, l⟩⟩
theorem RepresentationData.symplectic_lie_embedding : SymplecticLieEmbedding D.L (growthRate ρ ℂ) := by
  obtain ⟨a, b, c, -⟩ := fiberPoint n g r 𝔲 D ρ P ℂ
  refine ⟨a, fun x => ?_, c, fun S s => P.exists_preimage_of_symplectic_low_action fiberPoint m1 (c := 0) ?_ fun j => ?_, P.exists_preimage_of_symplectic_low_action fiberPoint m1 (c := -1) ?_ fun j => ?_⟩
  · obtain ⟨c, e⟩ := (b _).1 ⟨x, rfl⟩
    exact (((m1 g r).2.1 ℂ _ c).2 e).1
  · simp [IsInfinitesimallySymplectic, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, s.eq]
  · ext (a | a) <;> simp [low]
  · simp [IsInfinitesimallySymplectic, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
  · ext (a | a) <;> simp [low, one_apply, Pi.single_apply]
theorem RepresentationData.exists_trace_character_inverse (χ : Vec2 n ℚ) : ∃ m : MixedShimura2.ReducedFourVertexData r ℚ, ∀ (S : CoordinateFamily r) s, S.IsSymm → growthRate ρ ℂ s = toSubmodule2 0 0 0 S →
    MixedShimura2.hIdem4 (m.map (Rat.cast : ℚ → ℂ) * S).trace * MixedShimura2.hIdem4 (splitting_map ℂ χ ⬝ᵥ s) = 1 := by
  choose x _ e using fun i j : Fin r => P.truncatedExp fiberPoint (K := ℚ) (S := single i j 1 + single j i 1) (by
    rw [IsSymm, transpose_add, transpose_single, transpose_single, add_comm])
  refine ⟨of fun j i => -(χ ⬝ᵥ x i j) / 2, fun S s h q => ?_⟩
  obtain rfl : s = ∑ i, ∑ j, (S i j / 2) • (Rat.castHom ℂ ∘ x i j) := (fiberPoint n g r 𝔲 D ρ P ℂ).1 (by
    rw [q, ← congrArg (toSubmodule2 0 0 0) (symm_matrix_sum_basis h)]
    refine (map_sum (e2 g ℂ m1) _ _).trans ?_
    simp only [map_sum, map_smul, rep_map_ringHom, e, mapMatrix_corner_block]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    show toSubmodule2 _ _ _ _ = _
    congr 1
    ext; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)])
  have k : ∀ y : Vec2 n ℚ, splitting_map ℂ χ ⬝ᵥ (Rat.castHom ℂ ∘ y) = (χ ⬝ᵥ y : ℚ) := fun y => ((Rat.castHom ℂ).map_dotProduct _ _).symm
  rw [MixedShimura2.hIdem4, MixedShimura2.hIdem4, ← Complex.exp_add, ← mul_add, trace_mul_comm]
  simp only [trace, diag, mul_apply, dotProduct_sum, dotProduct_smul, k, ← Finset.sum_add_distrib, map_apply, of_apply]
  rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by push_cast; rw [smul_eq_mul]; ring, mul_zero, Complex.exp_zero]
omit P

theorem left_supplement_of_base (hPullData : ComplexStructureEquivariance) (pt : DomainPointsHaveHermitianLifts) (hyPolar : SymmetricCoordinateDeterminant) : AnalyticFrameCoordinates := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ => by
  have R := P.symplectic_lie_embedding fiberPoint m1
  obtain ⟨l, l', q, q'⟩ := R.exists_linear_coordinates_symm_matrices (h₀.is_symmetric_graph_eigenpair hPullData) (N := complexDimension2 D μ₀) rfl
  obtain ⟨e, dt⟩ := hyPolar _ _ l l' q q'
  obtain ⟨B, t, a, b, c⟩ := R.left_supplement_of_base q q'
  refine ⟨e, B, t, a, b, fun T μ h => ?_⟩
  obtain ⟨c1, c2, hComparison⟩ := c T μ (h.is_symmetric_graph_eigenpair hPullData)
  refine ⟨⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, h⟩, c1⟩, fun F f => c2 F f.2.1 f.2.2, fun p a T' A h' => ?_⟩
  obtain ⟨d, d1, d2, d3⟩ := hComparison p a T' (SymplecticGroup.mem_iff'.1 A.1) A.2.2 (h'.is_symmetric_graph_eigenpair hPullData)
  refine ⟨d, _, d1, d2, ?_, dt d, d3⟩
  rintro rfl
  ext i j
  simp [(q _).1, one_apply, Pi.single_apply, eq_comm]

end MixedShimura3.FinalAssembly
