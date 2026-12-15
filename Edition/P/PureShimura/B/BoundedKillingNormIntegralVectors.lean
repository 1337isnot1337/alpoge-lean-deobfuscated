/- Reading edition
Under entry bounds for intertwiners, finds integral vectors whose Killing self-pairing
grows at most polynomially in N for isolated fixed points of rational automorphisms.
-/

import P.PureShimura.F.FixedPointSmallVectorBounds
import P.PureShimura.P.PolynomialHeightBoundsForSubspaces
import P.PureShimura.C.ClosedSetsAndOrbitTransport
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.W.WeightedPolynomialScalingAndAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.FixedPointFrames
open Matrix PureShimura2.L
open heightSubmodule.E (PolynomiallyBounded2)
open Transfer4 (queryKey)

theorem intCast_mul2 {n : ℕ} (A B : SquareMatrix n ℤ) : queryKey (A * B) = queryKey A * queryKey B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem hControl5 {n N : ℕ} {A : SquareMatrix n ℤ} {δ : SquareMatrix n ℚ} (h : queryKey A = (N : ℚ) • δ) : Siegel2.intMatrixToReal2 A = (N : ℝ) • realMatrix δ := Matrix.ext fun i j => by
  have : (A i j : ℚ) = N * δ i j := congrFun₂ h i j
  change (A i j : ℝ) = N * (δ i j : ℝ)
  exact_mod_cast this
theorem reduce2 (bs : LinearGroup.IntertwinerEntryBound) (D : Datum2) (P : IntGL D.n) {c : ℝ} (c0 : 0 < c) : ∃ b : ℕ, ∀ x (δ δ' : SquareMatrix D.n ℚ) (N : ℕ) A B, D.IntegralChangeOfBasis P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → queryKey A = (N : ℚ) • δ → queryKey B = (N : ℚ) • δ' → (∀ y ∈ D.X, realMatrix δ *ᵥ y = y ↔ y = x) →
    ∃ t : Vec2 D.n ℤ, E.RationalSlTwoFrame D ⊤ t x ∧ |t ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  obtain ⟨C, hC⟩ := bs D P P c c0
  obtain ⟨c₁, h₁⟩ := LinearGroup.HeightBoundedSubspaces.nsmul_eq_zero_of_mem_kernel D.n
  obtain ⟨c₂, h₂⟩ := exists_small_full_vector D
  obtain ⟨b, hb⟩ := (PolynomiallyBounded2.c (∑ i, ∑ j, (killingMatrix2 D.L ℤ i j).natAbs)).mul ((((((((((PolynomiallyBounded2.c ⌈C⌉₊).mul ((PolynomiallyBounded2.id2.mul PolynomiallyBounded2.id2).mul (PolynomiallyBounded2.c (D.n + 1)))).add
    PolynomiallyBounded2.id2).add (PolynomiallyBounded2.c 2)).pow c₁).add (PolynomiallyBounded2.c (charpolyDegreeSum D))).add (PolynomiallyBounded2.c 2)).pow c₂).pow 2))
  refine ⟨b, fun x δ δ' N A B r m h i hPos13 a a' f => ?_⟩
  have i' : realMatrix δ * realMatrix δ' = 1 := by rw [← ratMatrixToReal_mul, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have hTransposeMulEq : (realMatrix δ)ᵀ * D.twistedKillingForm (realMatrix δ *ᵥ x) = D.twistedKillingForm x * realMatrix δ' := by
    change _ * -(killingMatrix2 D.L ℝ * twistMatrix D.L _) = -(killingMatrix2 D.L ℝ * twistMatrix D.L x) * _
    rw [harm.twistMatrix (realMatrix_mul_ad_eq_ad_mul h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, harm.killingMatrix2 (realMatrix_mul_ad_eq_ad_mul h) i']
  rw [(f x m).2 rfl] at hTransposeMulEq
  have hBAEqScalar : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (intCast_mul2 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have hMatrixComparison := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [hControl5 a, hControl5 a', transpose_smul, smul_mul_assoc, mul_smul_comm, hTransposeMulEq])
    (by positivity) (by
      rw [hBAEqScalar, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have hDeltaSetBound : LinearGroup.HeightBoundedSubspaces.CutOutInWeight2 (fixedSpace δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : SquareMatrix D.n ℤ) : SquareMatrix D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (hMatrixComparison p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [mem_fixedSpace_iff2, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : matrixCentralizer ((A - (N : ℤ) • (1 : SquareMatrix D.n ℤ) : SquareMatrix D.n ℤ) p) = (N : ℚ) • (δ - 1 : SquareMatrix D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [matrixCentralizer, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hPos13.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ hDeltaSetBound)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem fix_advice (re : AdaptedPolynomialBasis) (bs : LinearGroup.IntertwinerEntryBound) : IsolatedFixedPointHeightBound := fun D _ => by
  obtain ⟨c, PP, c0, hCSpec⟩ := re D
  choose b hb using fun P => reduce2 bs D P c0
  refine ⟨∑ P ∈ PP, b P, fun x δ N h ⟨hPos13, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := hCSpec x m
  have u := LinearGroup.UniformStatement.isAut_unipotent_real g
  have u' := LinearGroup.UniformStatement.isAut_unipotent_real (inv_mem g)
  have e : ∀ y, realMatrix (castMap2 γ * δ * castMap2 γ⁻¹) *ᵥ y = act2 γ (realMatrix δ *ᵥ act2 γ⁻¹ y) := fun y => by
    rw [ratMatrixToReal_mul, ratMatrixToReal_mul, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ), congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ⁻¹)]
  have k : ∀ y, act2 γ⁻¹ (act2 γ y) = y := fun y => by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have k' : ∀ y, act2 γ (act2 γ⁻¹ y) = y := fun y => by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, mul_inv_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have z : ∀ {A ε}, queryKey A = (N : ℚ) • ε → queryKey (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (castMap2 γ * ε * castMap2 γ⁻¹) := fun q => by
    rw [intCast_mul2, intCast_mul2, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : castMap2 γ * castMap2 γ⁻¹ = 1 ∧ castMap2 γ⁻¹ * castMap2 γ = 1 := cast_integral_matrix_inv_products γ
  obtain ⟨t, p, s⟩ := hb P _ (castMap2 γ * δ * castMap2 γ⁻¹) (castMap2 γ * δ⁻¹ * castMap2 γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨harm.mul (harm.mul (cast_matrix_intertwines_ad u) h.1) (cast_matrix_intertwines_ad u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (castMap2 γ⁻¹), ← mul_assoc (castMap2 γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    hPos13 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP))))⟩
  · have := harm.monoElt (cast_matrix_intertwines_ad (R := ℚ) u) v (castMap2 γ⁻¹ *ᵥ matrixCentralizer t)
    rw [mulVec_mulVec _ (hgZero2 ℚ γ) (castMap2 γ⁻¹), show hgZero2 ℚ γ * castMap2 γ⁻¹ = 1 from i.1, one_mulVec, show castMap2 γ⁻¹ *ᵥ matrixCentralizer t = _ from (PrimeFiltrationFamily.int_cast_mulVec_rat _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← realMatrix_mulVec_cast, show realMatrix (hgZero2 ℚ γ) *ᵥ countable_algebraicClosure_rat v = _ from congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((harm.monoElt (cast_matrix_intertwines_ad (R := ℝ) u) x (countable_algebraicClosure_rat v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← harm.killingMatrix2 u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end PureShimura2.GeometricPointStabilizers.FixedPointFrames
