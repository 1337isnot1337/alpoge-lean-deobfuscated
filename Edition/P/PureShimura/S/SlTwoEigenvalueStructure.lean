/- Reading edition
Analyzes eigenvalues of a Hermitian-adjoint element acting on a matrix Lie algebra,
showing raising operators shift eigenvalues, bounding eigenvalues when spaces are
nontrivial, and building a polynomial complex structure.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Polynomial
open scoped ComplexOrder MatrixOrder
variable {m : Type} [Fintype m] [DecidableEq m] {μ H : Matrix m m ℂ} {𝔘 : Submodule ℂ (Matrix m m ℂ)}

theorem consequence_of_common_and_shared (W : Submodule ℂ (m → ℂ)) : ∃ P : Matrix m m ℂ, (∀ v, P *ᵥ v ∈ W) ∧ ∀ v ∈ W, P *ᵥ v = v := by
  obtain ⟨f, h⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  refine ⟨LinearMap.toMatrix' (W.subtype ∘ₗ f), fun v => ?_, fun v a => ?_⟩ <;>
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exacts [(f v).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨v, a⟩)]
theorem trace_mul_neg {W : Submodule ℂ (m → ℂ)} {P : Matrix m m ℂ} (a : ∀ v, P *ᵥ v ∈ W) (b : ∀ v ∈ W, P *ᵥ v = v) :
    P.trace = Module.finrank ℂ W := by
  rw [← LinearMap.IsProj.trace (f := Matrix.toLin' P) ⟨a, b⟩, Matrix.trace_toLin'_eq]
theorem exists_real_eigen_vanishing_test (p : H.PosDef) (h : μᴴ * H = H * μ) :
    ∃ d : m → ℝ, ∀ A : Matrix m m ℂ, (∀ k v, μ *ᵥ v = (d k : ℂ) • v → A *ᵥ v = 0) → A = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have u : IsUnit B.det := by
    have := p.det_pos.ne'
    rw [det_mul] at this
    exact (right_ne_zero_of_mul this).isUnit
  have s : (B * μ * B⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, ← mul_nonsing_inv_cancel_right B (μᴴ * Bᴴ) u, mul_assoc μᴴ,
      ← star_eq_conjTranspose B, h, star_eq_conjTranspose, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul,
      mul_nonsing_inv _ u, conjTranspose_one, one_mul]
  refine ⟨s.eigenvalues, fun A z => ?_⟩
  have : A * (B⁻¹ * s.eigenvectorUnitary) = 0 := by
    ext a k
    refine congrFun (z k (B⁻¹ *ᵥ s.eigenvectorBasis k) ?_) a
    rw [← mulVec_smul, Complex.coe_smul, ← s.mulVec_eigenvectorBasis, mulVec_mulVec, mulVec_mulVec, ← mul_assoc B⁻¹,
      nonsing_inv_mul_cancel_left _ _ u]
  rw [← nonsing_inv_mul_cancel_right B A u, ← mul_one (A * B⁻¹), ← Unitary.coe_mul_star_self s.eigenvectorUnitary,
    ← mul_assoc, mul_assoc A, this, zero_mul, zero_mul]
theorem aeval_mulVec_of_eigenvector3 {A : Matrix m m ℂ} {v : m → ℂ} {t : ℝ} (h : A *ᵥ v = t • v) (r : ℝ[X]) : aeval A r *ᵥ v = r.eval t • v := by
  induction r using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add p q a b => rw [map_add, add_mulVec, a, b, eval_add, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, eval_mul (q := X), eval_X, mul_comm _ t,
      mul_smul]

variable (μ 𝔘) in
def extremalWeightSpace (s l : ℂ) : Submodule ℂ (m → ℂ) where
  carrier := {w | μ *ᵥ w = l • w ∧ ∀ E ∈ 𝔘, μ * E - E * μ = s • E → E *ᵥ w = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨by rw [mulVec_add, a.1, b.1, smul_add], fun E x y => by rw [mulVec_add, a.2 E x y, b.2 E x y, add_zero]⟩
  smul_mem' c _ a := ⟨by rw [mulVec_smul, a.1, smul_comm], fun E x y => by rw [mulVec_smul, a.2 E x y, smul_zero]⟩
omit [DecidableEq m] in
theorem eigen_shift_of_ad_eigen {E : Matrix m m ℂ} {s l : ℂ} {v : m → ℂ} (e : μ * E - E * μ = s • E) (h : μ *ᵥ v = l • v) :
    μ *ᵥ E *ᵥ v = (l + s) • E *ᵥ v := by
  rw [mulVec_mulVec, eq_add_of_sub_eq' e, add_mulVec, ← mulVec_mulVec, h, mulVec_smul, smul_mulVec, add_smul]
theorem bracket_mem_weight_add {E F : Matrix m m ℂ} {s t : ℂ} (e : μ * E - E * μ = s • E) (f : μ * F - F * μ = t • F) :
    μ * (E * F - F * E) - (E * F - F * E) * μ = (s + t) • (E * F - F * E) := by
  have : μ * (E * F - F * E) - (E * F - F * E) * μ = (μ * E - E * μ) * F + E * (μ * F - F * μ) -
      ((μ * F - F * μ) * E + F * (μ * E - E * μ)) := by noncomm_ring
  rw [this, e, f]
  simp only [smul_mul_assoc, mul_smul_comm]; module

variable (monoElt : ∀ X ∈ 𝔘, ∀ Y ∈ 𝔘, X * Y - Y * X ∈ 𝔘) (pf : μ ∈ Submodule.span ℂ {Z | ∃ X ∈ 𝔘, ∃ Y ∈ 𝔘, X * Y - Y * X = Z})
  (hTripleBracket : ∀ X ∈ 𝔘, ∀ Y Z, μ * X - X * μ = Y → μ * Y - Y * μ = Z → μ * Z - Z * μ = Y)
  (sq : ∀ E ∈ 𝔘, ∀ s : ℂ, s * s = 1 → μ * E - E * μ = s • E → E * E = 0)
include monoElt hTripleBracket sq
theorem raised_vector_mem_highestSpace {E : Matrix m m ℂ} {s l : ℂ} {v : m → ℂ} (s1 : s * s = 1) (a : E ∈ 𝔘) (e : μ * E - E * μ = s • E)
    (h : μ *ᵥ v = l • v) : E *ᵥ v ∈ extremalWeightSpace μ 𝔘 s (l + s) := by
  refine ⟨eigen_shift_of_ad_eigen e h, fun F b f => ?_⟩
  have c1 := sq _ (add_mem a b) s s1 (by rw [smul_add, ← e, ← f]; noncomm_ring)
  have c2 := bracket_mem_weight_add f e
  have hCommutatorAux := hTripleBracket _ (monoElt F b E a) _ ((s + s) • (s + s) • (F * E - E * F)) c2 (by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, c2])
  rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_sub, ← smul_sub, c2, smul_smul, smul_smul,
    ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right fun z => by
      have : (6 : ℂ) = 0 := by linear_combination s * z - (8 * s * s + 6) * s1
      norm_num at this] at hCommutatorAux
  rw [add_mul, mul_add, mul_add, sq E a s s1 e, sq F b s s1 f, zero_add, add_zero, ← sub_eq_zero.1 hCommutatorAux, ← two_smul ℂ,
    smul_eq_zero_iff_right two_ne_zero] at c1
  rw [mulVec_mulVec, c1, zero_mulVec]
include pf
theorem eigenvalue_bounds_of_nontrivial {l : ℝ} (h1 : extremalWeightSpace μ 𝔘 1 (l + 1) ≠ ⊥) (h2 : extremalWeightSpace μ 𝔘 (-1) l ≠ ⊥) : -1 < l ∧ l < 0 := by
  obtain ⟨P, p1, p2⟩ := consequence_of_common_and_shared (extremalWeightSpace μ 𝔘 1 (l + 1) ⊔ extremalWeightSpace μ 𝔘 (-1) l)
  have mu : μ ∈ 𝔘 := Submodule.span_le.2 (by rintro _ ⟨X, a, Y, b, rfl⟩; exact monoElt X a Y b) pf
  have z : ∀ Z ∈ 𝔘, μ * Z - Z * μ = (0 : ℂ) • Z → ∀ s l, ∀ w ∈ extremalWeightSpace μ 𝔘 s l, Z *ᵥ w ∈ extremalWeightSpace μ 𝔘 s l := fun Z a e s l w h =>
    ⟨by simpa using eigen_shift_of_ad_eigen e h.1, fun E b f => by
      have := h.2 _ (monoElt E b Z a) (by simpa only [add_zero] using bracket_mem_weight_add f e)
      rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h.2 E b f, mulVec_zero, sub_zero] at this⟩
  have st : ∀ X ∈ 𝔘, P * (X * P) = X * P := fun X a => by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    obtain ⟨u, b, w, c, e⟩ := Submodule.mem_sup.1 (p1 (Pi.single i 1))
    have y := monoElt μ mu X a
    have y' := monoElt μ mu _ y
    have k := hTripleBracket X a _ _ rfl rfl
    generalize e1 : μ * X - X * μ = Y at y y' k
    generalize e2 : μ * Y - Y * μ = Z at y' k
    have f1 : μ * (Z + Y) - (Z + Y) * μ = (1 : ℂ) • (Z + Y) := by
      rw [one_smul]; linear_combination (norm := noncomm_ring) k + e2
    have f2 : μ * (Z - Y) - (Z - Y) * μ = (-1 : ℂ) • (Z - Y) := by
      rw [neg_smul, one_smul]; linear_combination (norm := noncomm_ring) k - e2
    have hCommEqZeroSmul : μ * (X - Z) - (X - Z) * μ = (0 : ℂ) • (X - Z) := by
      rw [zero_smul]; linear_combination (norm := noncomm_ring) e1 - k
    refine p2 _ ?_
    rw [← e, show X = (X - Z) + (2 : ℂ)⁻¹ • ((Z + Y) + (Z - Y)) by module, add_mulVec, smul_mulVec, add_mulVec, mulVec_add,
      mulVec_add, mulVec_add, b.2 _ (add_mem y' y) f1, c.2 _ (sub_mem y' y) f2, zero_add, add_zero]
    refine add_mem (Submodule.add_mem_sup (z _ (sub_mem a y') hCommEqZeroSmul _ _ u b) (z _ (sub_mem a y') hCommEqZeroSmul _ _ w c))
      (Submodule.smul_mem _ _ (Submodule.add_mem_sup (raised_vector_mem_highestSpace monoElt hTripleBracket sq (one_mul 1) (add_mem y' y) f1 c.1) ?_))
    simpa only [add_neg_cancel_right] using raised_vector_mem_highestSpace monoElt hTripleBracket sq (by simp) (sub_mem y' y) f2 b.1
  have t0 : (μ * P).trace = 0 := by
    refine Submodule.span_le (p := LinearMap.ker (traceLinearMap m ℂ ℂ ∘ₗ LinearMap.mulRight ℂ P)).2 ?_ pf
    rintro _ ⟨X, a, Y, b, rfl⟩
    change ((X * Y - Y * X) * P).trace = 0
    rw [sub_mul, trace_sub, mul_assoc, mul_assoc, ← st Y b, ← st X a, ← mul_assoc, ← mul_assoc Y, trace_mul_comm, sub_self]
  have g : ∀ u ∈ extremalWeightSpace μ 𝔘 1 (l + 1), ∀ w ∈ extremalWeightSpace μ 𝔘 (-1) l, ∀ v, u + w = P *ᵥ v → (μ * P - (l : ℂ) • P) *ᵥ v = u ∧
      ((l + 1 : ℂ) • P - μ * P) *ᵥ v = w := fun u b w c v e => by
    simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← e, mulVec_add, b.1, c.1]
    constructor <;> module
  have t1 := trace_mul_neg (W := extremalWeightSpace μ 𝔘 1 (l + 1)) (fun v => by
    obtain ⟨u, b, w, c, e⟩ := Submodule.mem_sup.1 (p1 v)
    exact (g u b w c v e).1.symm ▸ b) fun v a =>
      (g v a 0 (zero_mem _) v (by rw [add_zero, p2 v (Submodule.mem_sup_left a)])).1
  have t2 := trace_mul_neg (W := extremalWeightSpace μ 𝔘 (-1) l) (fun v => by
    obtain ⟨u, b, w, c, e⟩ := Submodule.mem_sup.1 (p1 v)
    exact (g u b w c v e).2.symm ▸ c) fun v a =>
      (g 0 (zero_mem _) v a v (by rw [zero_add, p2 v (Submodule.mem_sup_right a)])).2
  rw [trace_sub, trace_smul, t0, trace_mul_neg p1 p2, smul_eq_mul] at t1 t2
  have n1 : (0 : ℝ) < _ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 h1))
  have hFinrankCastPos : (0 : ℝ) < _ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 h2))
  norm_cast at t1 t2
  rw [← t1] at n1
  rw [← t2] at hFinrankCastPos
  constructor <;> nlinarith
theorem exists_polynomial_complex_structure (p : H.PosDef) (h : μᴴ * H = H * μ) (ad : ∀ X ∈ 𝔘, ∃ Y ∈ 𝔘, Xᴴ * H = H * Y) :
    ∃ r : ℝ[X], ∀ J, J = I • μ * aeval (I • μ * I • μ) r → J * J * J = -J ∧
      ∀ E ∈ 𝔘, ∀ s : ℝ, s = 1 ∨ s = -1 → μ * E - E * μ = (s : ℂ) • E → J * E = (I * s) • E ∧ E * J = -(I * s) • E := by
  obtain ⟨d, hd⟩ := exists_real_eigen_vanishing_test p h
  let S : Finset ℝ := (Finset.univ ×ˢ ({0, 1, -1} : Finset ℝ)).image fun q : m × ℝ => -(d q.1 + q.2) ^ 2
  refine ⟨Lagrange.interpolate S id fun y => (√(-y))⁻¹, fun J hJ => ?_⟩
  have j : ∀ k, ∀ s ∈ ({0, 1, -1} : Finset ℝ), ∀ v, μ *ᵥ v = (d k + s : ℂ) • v →
      J *ᵥ v = (I * (|d k + s|⁻¹ * (d k + s) : ℝ)) • v := fun k s a v e => by
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) (fun y => (√(-y))⁻¹) (Set.injOn_id _)
      (Finset.mem_image.2 ⟨(k, s), Finset.mem_product.2 ⟨Finset.mem_univ _, a⟩, rfl⟩)
    rw [hJ, ← mulVec_mulVec, aeval_mulVec_of_eigenvector3 (t := id (-(d k + s) ^ 2)) (by
      simp only [← mulVec_mulVec, smul_mulVec, mulVec_smul, e, smul_smul, ← Complex.coe_smul]
      congr 1; simp only [id]; push_cast; linear_combination (d k + s : ℂ) ^ 2 * I_mul_I), this, mulVec_smul,
      smul_mulVec, e, neg_neg, Real.sqrt_sq_eq_abs, ← Complex.coe_smul, smul_smul, smul_smul]
    congr 1; push_cast; ring
  have hJOnEigenvector : ∀ k v, μ *ᵥ v = (d k : ℂ) • v → J *ᵥ v = (I * (|d k|⁻¹ * d k : ℝ)) • v := fun k v e => by
    simpa only [add_zero] using j k 0 (by simp) v (by simpa using e)
  refine ⟨eq_neg_of_add_eq_zero_left (hd _ fun k v e => ?_), fun E a s hs e => ?_⟩
  · have : (|d k|⁻¹ * d k) ^ 3 = |d k|⁻¹ * d k := by
      rcases lt_trichotomy (d k) 0 with c | c | c
      · rw [abs_of_neg c, inv_neg, neg_mul, inv_mul_cancel₀ c.ne]; norm_num
      · simp [c]
      · rw [abs_of_pos c, inv_mul_cancel₀ c.ne', one_pow]
    simp only [add_mulVec, ← mulVec_mulVec, hJOnEigenvector k v e, mulVec_smul, smul_smul, ← add_smul]
    generalize |d k|⁻¹ * d k = t at this
    have : (t : ℂ) ^ 3 = t := by exact_mod_cast this
    rw [show I * t * (I * t * (I * t)) + I * t = 0 by linear_combination I * t ^ 3 * I_mul_I - I * this, zero_smul]
  have s1 : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> simp
  have k : ∀ k v, μ *ᵥ v = (d k : ℂ) • v → E *ᵥ v = 0 ∨ |d k + s|⁻¹ * (d k + s) = s ∧ |d k|⁻¹ * d k = -s := fun k v c => by
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨F, b, f⟩ := ad E a
    have f' : μ * F - F * μ = (-s : ℂ) • F := p.isUnit.mul_left_cancel (by
      have := congrArg (·ᴴ * H) e
      simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, sub_mul, mul_assoc, smul_mul_assoc, h, f,
        RCLike.star_def, conj_ofReal] at this
      rw [← mul_assoc, ← mul_assoc, f, h] at this
      rw [mul_smul_comm, neg_smul, ← this, mul_sub, neg_sub, mul_assoc, mul_assoc])
    have hFirstStep := raised_vector_mem_highestSpace monoElt hTripleBracket sq s1 a e c
    have hSecondStep := raised_vector_mem_highestSpace monoElt hTripleBracket sq (by simpa using s1) b f' hFirstStep.1
    have n' : F *ᵥ E *ᵥ v ≠ 0 := fun z => (p.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, f, ← mulVec_mulVec, z, mulVec_zero, dotProduct_zero])
    have hFirstNeBot := (Submodule.ne_bot_iff _).2 ⟨_, hFirstStep, n⟩
    have hSecondNeBot := (Submodule.ne_bot_iff _).2 ⟨_, hSecondStep, n'⟩
    rcases hs with rfl | rfl
    · obtain ⟨x, y⟩ := eigenvalue_bounds_of_nontrivial monoElt pf hTripleBracket sq (l := d k) (by simpa using hFirstNeBot) (by simpa using hSecondNeBot)
      rw [abs_of_pos (by linarith), abs_of_neg y, inv_neg, neg_mul, inv_mul_cancel₀ y.ne, inv_mul_cancel₀ (by linarith)]
      exact ⟨rfl, rfl⟩
    · obtain ⟨x, y⟩ := eigenvalue_bounds_of_nontrivial monoElt pf hTripleBracket sq (l := d k + -1) (by simpa using hSecondNeBot) (by simpa using hFirstNeBot)
      rw [abs_of_neg y, abs_of_pos (by linarith), inv_neg, neg_mul, inv_mul_cancel₀ y.ne, inv_mul_cancel₀ (by linarith)]
      exact ⟨rfl, (neg_neg _).symm⟩
  refine ⟨sub_eq_zero.1 (hd _ fun l v c => ?_), sub_eq_zero.1 (hd _ fun l v c => ?_)⟩ <;>
    rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec]
  · rw [j l s (by simp [hs]) _ (eigen_shift_of_ad_eigen e c)]
    obtain z | z := k l v c
    exacts [by simp [z], by rw [z.1, sub_self]]
  · rw [hJOnEigenvector l v c, mulVec_smul]
    obtain z | z := k l v c
    exacts [by simp [z], by rw [z.2]; simp]

end PureShimura2.HasPermutationExpansion
