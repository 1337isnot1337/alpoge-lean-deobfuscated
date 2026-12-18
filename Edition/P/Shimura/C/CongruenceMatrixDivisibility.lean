/- Reading edition
Develops a predicate that rational matrix entries lie in a fixed cyclic subgroup, proves
algebraic closure properties, and uses congruence with positive definite forms to show
commutation and preserved column spans.
-/

import P.Shimura.T.ThreeStepGradingProjectors

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.ProjectiveVarieties2
open Matrix PureShimura2 MixedShimura3.S AddSubgroup Kronecker
open Siegel2 (EventuallyOnPositiveMultiples)
variable {a b c d : Type} {q q' : ℚ}

theorem eventually_and2 {P Q : ℕ → Prop} (h : EventuallyOnPositiveMultiples P) (h' : EventuallyOnPositiveMultiples Q) : EventuallyOnPositiveMultiples fun M => P M ∧ Q M :=
  let ⟨m, p, h⟩ := h; let ⟨m', p', h'⟩ := h'
  ⟨m * m', Nat.mul_pos p p', fun M o e => ⟨h M o (dvd_of_mul_right_dvd e), h' M o (dvd_of_mul_left_dvd e)⟩⟩
theorem eventually_mono {P Q : ℕ → Prop} (h : EventuallyOnPositiveMultiples P) (i : ∀ M, 0 < M → P M → Q M) : EventuallyOnPositiveMultiples Q :=
  let ⟨m, p, h⟩ := h; ⟨m, p, fun M o e => i M o (h M o e)⟩
theorem eventually_forall_finite [Fintype a] {P : a → ℕ → Prop} (h : ∀ i, EventuallyOnPositiveMultiples (P i)) : EventuallyOnPositiveMultiples fun M => ∀ i, P i M := by
  choose m p h using h
  exact ⟨∏ i, m i, Finset.prod_pos fun i _ => p i, fun M o e i => h i M o ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans e)⟩
theorem exists_pos_of_eventually_div {P : ℕ → Prop} (h : EventuallyOnPositiveMultiples P) : ∃ M, 0 < M ∧ P M := let ⟨m, p, h⟩ := h; ⟨m, p, h m p dvd_rfl⟩

def Support2 (q : ℚ) (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ zmultiples q
theorem mul_mem_zmultiples_mul {x y : ℚ} (h : x ∈ zmultiples q) (h' : y ∈ zmultiples q') : x * y ∈ zmultiples (q * q') := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨k * l, by simp only [zsmul_eq_mul]; push_cast; ring⟩
theorem mem_zmultiples_of_eq_mul {x : ℚ} (k : ℤ) (e : q = k * q') (h : x ∈ zmultiples q) : x ∈ zmultiples q' := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l * k, by simp only [zsmul_eq_mul, e]; push_cast; ring⟩
section
variable {A A' : Matrix a b ℚ} {B : Matrix b c ℚ}
theorem Support2.mul [Fintype b] (h : Support2 q A) (h' : Support2 q' B) : Support2 (q * q') (A * B) := fun i j => sum_mem fun k _ => mul_mem_zmultiples_mul (h i k) (h' k j)
theorem Support2.realSquareMatrix [Fintype b] (h : Support2 q A) (h' : Support2 1 B) : Support2 q (A * B) := by simpa using h.mul h'
theorem Support2.mul_of_left_integral [Fintype b] (h : Support2 1 A) (h' : Support2 q B) : Support2 q (A * B) := by simpa using h.mul h'
theorem Support2.add (h : Support2 q A) (h' : Support2 q A') : Support2 q (A + A') := fun i j => add_mem (h i j) (h' i j)
theorem Support2.sub2 (h : Support2 q A) (h' : Support2 q A') : Support2 q (A - A') := fun i j => sub_mem (h i j) (h' i j)
theorem Support2.neg2 (h : Support2 q A) : Support2 q (-A) := fun i j => neg_mem (h i j)
theorem Support2.translateWitt (h : Support2 q A) : Support2 q Aᵀ := fun i j => h j i
theorem Support2.mono (h : Support2 q A) (k : ℤ) (e : q = k * q') : Support2 q' A := fun i j => mem_zmultiples_of_eq_mul k e (h i j)
theorem Support2.one2 {N : ℕ} (h : Support2 N A) : Support2 1 A := h.mono N (by simp)
theorem Support2.scaleChain (h : Support2 q A) (t : ℚ) : Support2 (t * q) (t • A) := fun i j => mul_mem_zmultiples_mul (mem_zmultiples t) (h i j)
theorem supportedOn_zero : Support2 q (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem int_cast_supported_on_one (A : Matrix a b ℤ) : Support2 1 (A.map (Int.cast : ℤ → ℚ)) := fun i j => ⟨A i j, by simp⟩
theorem one_supported_on_one [DecidableEq a] : Support2 1 (1 : Matrix a a ℚ) := by simpa using int_cast_supported_on_one (1 : Matrix a a ℤ)
theorem Support2.lift (h : Support2 1 A) : ∃ Z : Matrix a b ℤ, Z.map (Int.cast : ℤ → ℚ) = A := by
  choose k e using h
  exact ⟨of k, Matrix.ext fun i j => by simpa using e i j⟩
theorem supportedOn_of_dvd {N : ℕ} {Z : Matrix a b ℤ} (h : ∀ i j, (N : ℤ) ∣ Z i j) : Support2 N (Z.map (Int.cast : ℤ → ℚ)) := fun i j =>
  let ⟨k, e⟩ := h i j; ⟨k, by simp [e, mul_comm]⟩
theorem supportedOn_sub_one_of_dvd [DecidableEq a] {N : ℕ} {Z : Matrix a a ℤ} (h : ∀ i j, (N : ℤ) ∣ (Z - 1) i j) :
    Support2 N (Z.map (Int.cast : ℤ → ℚ) - 1) := by
  simpa [Matrix.map_sub] using supportedOn_of_dvd h
theorem Support2.matrixBlock {B : Matrix a d ℚ} {C : Matrix c b ℚ} {E : Matrix c d ℚ} (h : Support2 q A) (h' : Support2 q B) (k : Support2 q C) (k' : Support2 q E) :
    Support2 q (fromBlocks A B C E) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem Support2.tensor2 {E : Matrix c d ℚ} (h : Support2 q A) (h' : Support2 q' E) : Support2 (q * q') (A ⊗ₖ E) := fun i j => mul_mem_zmultiples_mul (h i.1 j.1) (h' i.2 j.2)
end
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem linear_preserves_congruence {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) : EventuallyOnPositiveMultiples fun M => ∀ X, Support2 M X → Support2 N (f X) := by
  classical
  refine eventually_mono (eventually_forall_finite (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p => ?_)
    fun M _ h X x i j => ?_
  · generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t
    refine ⟨t.den * N, Nat.mul_pos t.den_pos hN, ?_⟩
    rintro _ - ⟨k, rfl⟩
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
theorem exists_generalized_inverse {R : Type} [Field R] (G : Matrix a b R) : ∃ C : Matrix b a R, G * C * G = G := by
  classical
  obtain ⟨s, hs⟩ := (toLin' G).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨p, hp⟩ := (LinearMap.range (toLin' G)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (s ∘ₗ p), toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hs (p (toLin' G v)))
  rw [show p (toLin' G v) = _ from LinearMap.congr_fun hp ⟨_, v, rfl⟩] at this
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  exact (congrArg (fun u => toLin' G (s u)) (LinearMap.congr_fun hp ⟨_, v, rfl⟩)).trans this
variable [DecidableEq a] [DecidableEq b]
theorem cast_transpose {R : Type} [Field R] (A : Matrix a b ℚ) : hqMem3 R Aᵀ = (hqMem3 R A)ᵀ := rfl
theorem cast_injective5 {R : Type} [Field R] [CharZero R] {A B : Matrix c d ℚ} (h : hqMem3 R A = hqMem3 R B) : A = B :=
  Matrix.ext fun i j => Rat.cast_injective (α := R) (congrFun (congrFun h i) j)
theorem posDef_transpose_eq {Q : Matrix a a ℝ} (p : Q.PosDef) : Qᵀ = Q := p.isHermitian
theorem inv_mul_of_pos_def_mul {K : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (hqMem3 ℝ K * θ).PosDef) : K⁻¹ * K = 1 := nonsing_inv_mul _ (Ne.isUnit fun e => by
  have := p.det_pos
  rw [det_mul, show (hqMem3 ℝ K).det = _ from ((Rat.castHom ℝ).map_det K).symm, e, map_zero, zero_mul] at this
  exact this.false)
theorem norm2 {K x : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (hqMem3 ℝ K * θ).PosDef) (c : hqMem3 ℝ x * θ = θ * hqMem3 ℝ x) :
    x = 0 ∨ 0 < (K⁻¹ * xᵀ * K * x).trace := or_iff_not_imp_left.2 fun z => by
  have k : hqMem3 ℝ K⁻¹ * hqMem3 ℝ K = 1 := by rw [← ratCastMatrix_mul2, inv_mul_of_pos_def_mul p, ratCastMatrix_one]
  have i := mul_nonsing_inv _ p.det_pos.ne'.isUnit
  have := (p.inv.kronecker p).dotProduct_mulVec_pos (x := (hqMem3 ℝ x).vec) fun e =>
    z (Matrix.ext fun i j => by simpa [hqMem3] using congrFun e (j, i))
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, posDef_transpose_eq p.inv, mul_assoc _ θ, ← c, mul_assoc, mul_assoc,
    show θ * (hqMem3 ℝ K * θ)⁻¹ = hqMem3 ℝ K⁻¹ by rw [← one_mul θ, ← k, mul_assoc, mul_assoc, k, one_mul, ← mul_assoc _ θ, i, mul_one],
    ← mul_assoc, ← mul_assoc, trace_mul_comm, ← cast_transpose, ← ratCastMatrix_mul2, ← ratCastMatrix_mul2, ← ratCastMatrix_mul2,
    show (hqMem3 ℝ _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
  simpa [mul_assoc] using this
theorem eventually_commute_of_intertwining (K e : Matrix a a ℚ) : EventuallyOnPositiveMultiples fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → Support2 M (g - 1) → Support2 1 g' →
    gᵀ * K * g = K → (hqMem3 ℝ K * θ').PosDef → hqMem3 ℝ e * θ = θ * hqMem3 ℝ e → hqMem3 ℝ e * θ' = θ' * hqMem3 ℝ e → hqMem3 ℝ g * θ = θ' * hqMem3 ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (K⁻¹ * eᵀ * K * e).trace)
  obtain ⟨N, hN, l⟩ := exists_pos_of_eventually_div (linear_preserves_congruence (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos)
  refine eventually_mono (linear_preserves_congruence (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN)
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : Support2 N (g * e * g' - e) := by
    convert (h _ m).realSquareMatrix m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : hqMem3 ℝ g * hqMem3 ℝ g' = 1 := by rw [← ratCastMatrix_mul2, i, ratCastMatrix_one]
  have x : hqMem3 ℝ (g * e * g') * θ' = θ' * hqMem3 ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [ratCastMatrix_mul2, ratCastMatrix_mul2, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (hqMem3 ℝ g'), ← mul_assoc (hqMem3 ℝ g'), this, one_mul]
  have hInvPreserved : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, inv_mul_of_pos_def_mul p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← hInvPreserved]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := norm2 (x := y + e) p (by rw [show hqMem3 ℝ (y + e) = hqMem3 ℝ y + hqMem3 ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases norm2 (x := y - e) p (by rw [show hqMem3 ℝ (y - e) = hqMem3 ℝ y - hqMem3 ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).realSquareMatrix d.one2 i i
  have hTraceNonneg : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have hTraceDiffLe : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at hTraceNonneg ⊢
    linarith
  rw [← hj] at z hTraceDiffLe
  simp only [zsmul_eq_mul, Nat.cast_succ] at z hTraceDiffLe
  have hKSuccPos : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right hKSuccPos).1 z)
  nlinarith
theorem congruence_preserves_column_span (K : Matrix a a ℚ) (hK : Kᵀ = K) (A : Matrix a b ℚ) : EventuallyOnPositiveMultiples fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → Support2 M (g - 1) → Support2 1 g' → gᵀ * K * g = K → (hqMem3 ℝ K * θ).PosDef → (hqMem3 ℝ K * θ').PosDef → θ * hqMem3 ℝ A = hqMem3 ℝ A * t →
      θ' * hqMem3 ℝ A = hqMem3 ℝ A * t' → hqMem3 ℝ g * θ = θ' * hqMem3 ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, hSymm13, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h⟩ := exists_generalized_inverse (Aᵀ * K * A)
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (hqMem3 ℝ K * θ).PosDef → θ * hqMem3 ℝ A = hqMem3 ℝ A * t → A * C * Aᵀ * K * A = A ∧
      hqMem3 ℝ (A * C * Aᵀ * K) * θ = θ * hqMem3 ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : hqMem3 ℝ K⁻¹ * hqMem3 ℝ K = 1 := by rw [← ratCastMatrix_mul2, inv_mul_of_pos_def_mul p, ratCastMatrix_one]
    have hC := congrArg (hqMem3 ℝ) hC
    have hK := congrArg (hqMem3 ℝ) hK
    have hSymm13 := congrArg (hqMem3 ℝ) hSymm13
    suffices hqMem3 ℝ (A * C * Aᵀ * K * A) = hqMem3 ℝ A ∧ _ from ⟨cast_injective5 this.1, this.2⟩
    simp only [ratCastMatrix_mul2, cast_transpose] at *
    generalize hqMem3 ℝ K = K, hqMem3 ℝ A = A, hqMem3 ℝ C = C, hqMem3 ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (matrix_ext_of_mul_vec fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, hSymm13, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have hTransposeEq := congrArg transpose (congrArg (K * ·) e2)
    have s := posDef_transpose_eq p
    simp only [transpose_mul, hK, hSymm13, transpose_transpose, Matrix.mul_assoc] at hTransposeEq s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at hTransposeEq
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) hTransposeEq
  refine eventually_mono (eventually_commute_of_intertwining K (A * C * Aᵀ * K)) fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
theorem posDef_fromBlocks_diag3 {P : Matrix a a ℝ} {Q : Matrix b b ℝ} (p : P.PosDef) (p' : Q.PosDef) : (fromBlocks P 0 0 Q).PosDef :=
  .of_dotProduct_mulVec_pos (p.isHermitian.fromBlocks (by simp) p'.isHermitian) fun x z => by
    rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, star_trivial, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases h : x ∘ .inl = 0
    · have := p'.dotProduct_mulVec_pos (x := x ∘ .inr) fun h' => z (by rw [← Sum.elim_comp_inl_inr x, h, h']; simp)
      simpa [h] using this
    · exact add_pos_of_pos_of_nonneg (p.dotProduct_mulVec_pos h) (p'.posSemidef.dotProduct_mulVec_nonneg _)
end MixedShimura3.ProjectiveVarieties2
