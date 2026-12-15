/- Reading edition
P.M49154 · How can a unit make one polarization form small compared with another?

Let j be a real matrix of size at most t, and let E and E' be polarization forms for j of
exponent k = t! (P.M10297). R is a subring of End(j) with three properties: if a is in R and the
integer matrix b satisfies E b = aᵀ E or E' b = aᵀ E, then b is in R; and every additive
φ : R → ℤ has some b in R with trace(a b) = k φ(a) for all a in R. The theorem (source lines
121–193) finds u in R, invertible as an integer matrix, such that
  jᵀ (c E − uᵀ E' u) is positive semidefinite,        c = formComparisonBound2 t.
The number c is a computable function of t.

Write jᵀE = UᵀU and jᵀE' = U'ᵀU' with U and U' invertible, and put V = U⁻¹. The two forms become
two embeddings of the same group R in the space of real matrices:
  ι(a) = k U a V,        ι'(a) = k U' a V.

1. Inner products (lines 68–95). For x, y in R there is an integer matrix b with E b = k yᵀ E',
   because E has exponent k. Then ⟨ι'(x), ι'(y)⟩ = k trace(x b) is an integer. For an additive φ
   take b in R with trace(a b) = k φ(a), and y with E' y = k bᵀ E. The element y is in R, and
   ⟨ι'(x), ι'(y)⟩ = k⁴ φ(x). With E' = E this also covers ι.
2. Finitely many multiplications. By step 2 of P.M80916 there are at most t² elements x i of R,
   with ‖ι(x i)‖ ≤ k⁴ · approximationBound(t²), that generate R up to a nonzero factor n (line
   143). Let the maps be right multiplication by k x i and by y i, where E y i = k (x i)ᵀ E.
   After the change of basis these two are transposes of each other (lines 147–154). So the list
   contains the adjoint of each of its maps, and the bound for ‖ι(x i)‖ bounds all of them.
3. The automorphism (lines 171–185). P.M80916 applies to ι, ι' and these at most 2t² maps. Its
   parameter is T = intertwinerBound t (line 107), which is at least 2t², k⁴ and the bound in
   step 2. It gives an additive automorphism v of R that commutes with the maps and satisfies
   ‖ι'(v(m))‖² ≤ latticeComparisonBound T · ‖ι(m)‖² for all m.
4. It is a multiplication (lines 99–105 and 186–190). Put u = v(1). Then v(k x i) = u k x i. Every
   k n m is an integral combination of the k x i, and R has no torsion, so v(m) = u m. Applied to
   m = v⁻¹(1), this says that u has an inverse in R.
5. Back to forms. For m = 1 the bound in step 3 says that W = U' u V satisfies
   ‖W‖² ≤ latticeComparisonBound T · t, since ‖U V‖² is the size of the matrices. For a real
   vector z, ‖U' u z‖² = ‖W (U z)‖² ≤ ‖W‖² ‖U z‖² (lines 41–66). The left side is the value of
   uᵀ jᵀE' u at z, and ‖U z‖² is the value of jᵀE. As u commutes with j, this is the claim.

P.M67127 takes for R the endomorphisms fixed by a group.
-/

import P.Periods.P.PolarizedEndomorphismTraceLemmas
import P.AdditionalResults.E.EuclideanMatrixRingRealization
import P.AdditionalResults.C.ComputableScaledIdempotentFactorization
import P.AdditionalResults.E.EffectiveEquivariantLatticeComparison

namespace PeriodLatticeRealization

open Matrix Independence4 RealInnerProductSpace Computable2

open private exists_matrix_frobenius_isometry from P.AdditionalResults.E.EuclideanMatrixRingRealization

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j U U' V : Matrix κ κ ℝ} {E E' a b : Matrix κ κ ℤ} {k : ℕ}

private abbrev realCast : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix

private theorem transpose_mul_realCast_mul (ha : a ∈ endomorphismRing j) (E : Matrix κ κ ℤ) :
    jᵀ * realCast (aᵀ * E) = (realCast a)ᵀ * (jᵀ * realCast E) := by
  rw [map_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, show j * realCast a = realCast a * j from (intertwines_self_iff_mem.2 ha).symm,
    transpose_mul]
  rfl

private theorem exists_mul_eq_smul (h : IsPolarizationForm j E k) (X : Matrix κ κ ℤ) : ∃ b, E * b = k • X := by
  obtain ⟨D, hD⟩ := h.exponent
  refine ⟨-Dᵀ * X, ?_⟩
  rw [← mul_assoc, mul_neg, ← neg_mul, ← h.alternating, ← transpose_mul, hD, transpose_smul, transpose_one,
    smul_mul_assoc, one_mul]

open scoped MatrixOrder in
private theorem exists_unit_factorization3 (h : IsPolarizationForm j E k) : ∃ U, IsUnit U ∧ jᵀ * realCast E = Uᵀ * U :=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive

private theorem mul_realCast_eq_smul_transpose (hU : jᵀ * realCast E = Uᵀ * U) (hU' : jᵀ * realCast E' = U'ᵀ * U') (hV : U * V = 1)
    (ha : a ∈ endomorphismRing j) (hb : E * b = k • (aᵀ * E')) : U * realCast b = k • ((U' * realCast a * V)ᵀ * U') := by
  have e := congrArg (fun X => Vᵀ * (jᵀ * realCast X)) hb
  simp only [map_nsmul, mul_smul_comm, transpose_mul_realCast_mul ha, hU'] at e
  rw [map_mul, ← mul_assoc jᵀ, hU, ← mul_assoc, ← mul_assoc, ← transpose_mul, hV, transpose_one, one_mul] at e
  simp only [e, transpose_mul, mul_assoc]

omit [DecidableEq κ] in
private theorem gram_difference_posSemidef_of_trace_le {c : ℝ} (h : (V * Vᵀ).trace ≤ c) (U : Matrix κ κ ℝ) :
    (c • (Uᵀ * U) - (V * U)ᵀ * (V * U)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (by simp [IsHermitian, mul_assoc]) fun z => ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, dotProduct_mulVec z, vecMul_transpose, vecMul_transpose, ← mulVec_mulVec, sub_nonneg]
  generalize U *ᵥ z = y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)))
  simp only [trace, diag, mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul Finset.univ (fun i => ∑ _l, _),
    ← sq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem form_difference_posSemidef_of_trace_le (hU : jᵀ * realCast E = Uᵀ * U) (hU' : jᵀ * realCast E' = U'ᵀ * U') (hV : U * V = 1)
    (k₀ : k ≠ 0) (ha : a ∈ endomorphismRing j) {c t : ℕ} (ht : Fintype.card κ ≤ t)
    (h : (k • (U' * realCast a * V) * (k • (U' * realCast a * V))ᵀ).trace ≤
      c * (k • (U * realCast 1 * V) * (k • (U * realCast 1 * V))ᵀ).trace) :
    (jᵀ * ((c * t) • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef := by
  rw [show ∀ X : Matrix κ κ ℤ, X.map ((↑) : ℤ → ℝ) = realCast X from fun _ => rfl]
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  rw [map_one, mul_one, hV] at h
  generalize hW : U' * realCast a * V = W at h
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul, transpose_one, mul_one, trace_one] at h
  simp only [nsmul_eq_mul, mul_le_mul_iff_right₀ k₁] at h
  have e : W * U = U' * realCast a := by rw [← hW, mul_assoc, mul_eq_one_comm.1 hV, mul_one]
  have key := gram_difference_posSemidef_of_trace_le (h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ht) c.cast_nonneg)) U
  rw [e, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, transpose_mul, ← mul_assoc, mul_assoc _ U'ᵀ] at key
  rwa [map_sub, map_nsmul, mul_sub, mul_smul_comm, hU, map_mul, ← mul_assoc, transpose_mul_realCast_mul ha, hU']

private theorem integral_embedding_with_scaled_dual {R : Subring (Matrix κ κ ℤ)} (le : R ≤ endomorphismRing j) (h : IsPolarizationForm j E k)
    (h' : IsPolarizationForm j E' k) (k₀ : k ≠ 0) (hU : jᵀ * realCast E = Uᵀ * U) (hU' : jᵀ * realCast E' = U'ᵀ * U')
    (unit : IsUnit U') (hV : U * V = 1) (closed : ∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R)
    (dual : ∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = k * φ a)
    {e : Matrix κ κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × κ)} (inner : ∀ A B, ⟪e A, e B⟫ = (A * Bᵀ).trace)
    {ι : R →+ EuclideanSpace ℝ (κ × κ)} (hι : ∀ a, ι a = e (k • (U' * realCast a * V))) :
    IntegralEmbeddingWithScaledDual ι (k ^ 4) := by
  have value (x y : R) (b) (hb : E * b = k • (y.1ᵀ * E')) : ⟪ι x, ι y⟫ = (k * (x.1 * b).trace : ℤ) := by
    rw [hι, hι, inner, smul_mul_assoc, trace_smul, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc,
      transpose_smul, smul_mul_assoc, ← mul_realCast_eq_smul_transpose hU hU' hV (le y.2) hb, ← mul_assoc V, mul_eq_one_comm.1 hV, one_mul,
      ← map_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact congrArg _ (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
  refine ⟨(injective_iff_map_eq_zero ι).2 fun a ha => ?_, fun x y => ?_, fun φ => ?_⟩
  · rw [hι, e.map_eq_zero_iff, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 k₀),
      (IsUnit.of_mul_eq_one_right U hV).mul_left_eq_zero, unit.mul_right_eq_zero] at ha
    exact Subtype.ext (map_injective Int.cast_injective (ha.trans (map_zero realCast).symm))
  · exact (exists_mul_eq_smul h _).elim fun b hb => ⟨_, value x y b hb⟩
  obtain ⟨b, hb⟩ := dual φ
  obtain ⟨y, hy⟩ := exists_mul_eq_smul h' (b.1ᵀ * E)
  refine ⟨⟨y, closed _ (nsmul_mem b.2 k) y (by rw [hy, transpose_smul, smul_mul_assoc])⟩, fun x => ?_⟩
  rw [value x _ (k • k • b.1) (by
    have t := congrArg transpose hy
    rw [transpose_mul, transpose_smul, transpose_mul, transpose_transpose, h.alternating, h'.alternating, mul_neg,
      neg_mul, smul_neg, neg_inj] at t
    rw [t, mul_smul_comm, mul_smul_comm]), mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, hb]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end

private theorem eq_left_mul_of_scaled_generators {R : Type} [Ring R] [Module.IsTorsionFree ℤ R] {u : R ≃+ R} {k n r : ℕ} (h : k * n ≠ 0)
    {x : Fin r → R} (span : ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i) (one : ∀ i, u (k • x i) = u 1 * k • x i)
    (m : R) : u m = u 1 * m := by
  obtain ⟨c, hc⟩ := span m
  refine smul_right_injective R (r := ((k * n : ℕ) : ℤ)) (Nat.cast_ne_zero.2 h) ?_
  simp only [natCast_zsmul, ← map_nsmul, ← mul_smul_comm, mul_smul, hc, Finset.smul_sum, smul_comm k (c _), map_sum,
    map_zsmul, one, Finset.mul_sum]

def intertwinerBound (t : ℕ) : ℕ := t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * approximationBound (t * t))

private theorem computable_form_comparison_input : Computable intertwinerBound :=
  have s : Computable fun t : ℕ => t * t := tailComplementSum.mul .id .id
  have f : Computable fun t : ℕ => t.factorial ^ 4 := tailComplementSum.pow (tailComplementSum.factorial2 .id) (.const 4)
  have c : Computable fun t : ℕ => approximationBound (t * t) := computable_coordinate_bound.comp s
  tailComplementSum.add (tailComplementSum.add s s) (tailComplementSum.add f (tailComplementSum.mul f c))

def formComparisonBound2 (t : ℕ) : ℕ := latticeComparisonBound (intertwinerBound t) * t

theorem computable_form_comparison_bound : Computable formComparisonBound2 :=
  have h : Computable fun t => latticeComparisonBound (intertwinerBound t) := computable_lattice_comparison_bound.comp computable_form_comparison_input
  tailComplementSum.mul h .id

theorem exists_unit_with_bounded_pullback : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (R : Subring (Matrix κ κ ℤ)) (E E' : Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t → R ≤ endomorphismRing j →
    IsPolarizationForm j E t.factorial → IsPolarizationForm j E' t.factorial →
    (∀ a ∈ R, ∀ b, E * b = aᵀ * E → b ∈ R) → (∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R) →
    (∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = t.factorial * φ a) →
    ∃ u ∈ R, IsUnit u ∧ (jᵀ * (formComparisonBound2 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ _ _ j R E E' t hκ le h h' closed closed' dual
  unfold formComparisonBound2
  have k₀ := t.factorial_ne_zero
  generalize hk : t.factorial = k at *
  obtain ⟨e, inner, norm⟩ := exists_matrix_frobenius_isometry κ
  obtain ⟨U, unit, hU⟩ := exists_unit_factorization3 h
  obtain ⟨U', unit', hU'⟩ := exists_unit_factorization3 h'
  obtain ⟨V, hV, hV'⟩ := isUnit_iff_exists.1 unit
  let ρ (X : Matrix κ κ ℝ) : R →+ Matrix κ κ ℝ := .mk' (fun a => k • (X * realCast a * V)) fun a b => by
    rw [Subring.coe_add, map_add, mul_add, add_mul, smul_add]
  obtain ⟨ι, hι⟩ : ∃ ι : Matrix κ κ ℝ → R →+ EuclideanSpace ℝ (κ × κ), ∀ X a, ι X a = e (k • (X * realCast a * V)) :=
    ⟨fun X => e.toAddEquiv.toAddMonoidHom.comp (ρ X), fun _ _ => rfl⟩
  have emb := integral_embedding_with_scaled_dual le h h k₀ hU hU unit hV closed dual inner (hι U)
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (κ × κ)) ≤ t * t := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    gcongr
  obtain ⟨r, hr, x, basis, n, n₀, span⟩ := emb.exists_short_spanning_family (pow_ne_zero 4 k₀) dim
  choose y hy using fun i => exists_mul_eq_smul h ((x i).1ᵀ * E)
  let w : Fin r ⊕ Fin r → R := Sum.elim (fun i => k • x i) fun i =>
    ⟨y i, closed _ (nsmul_mem (x i).2 k) _ (by rw [hy, transpose_smul, smul_mul_assoc])⟩
  have left (i) : U * realCast (w (.inl i)) * V = k • (U * realCast (x i) * V) := by
    rw [show (w (.inl i)).1 = k • (x i).1 from rfl, map_nsmul, mul_smul_comm, smul_mul_assoc]
  have right (i) : U * realCast (w (.inr i)) * V = (U * realCast (w (.inl i)) * V)ᵀ := by
    rw [left, show (w (.inr i)).1 = y i from rfl, mul_realCast_eq_smul_transpose hU hU hV (le (x i).2) (hy i), smul_mul_assoc, mul_assoc, hV,
      mul_one, transpose_smul]
  have star (a) : U * realCast (w a.swap) * V = (U * realCast (w a) * V)ᵀ := by
    rcases a with i | i
    exacts [right i, by rw [right, transpose_transpose]; rfl]
  have small (a) : ‖e (U * realCast (w a) * V)‖ ≤ intertwinerBound t := by
    have s (i) : ‖e (U * realCast (w (.inl i)) * V)‖ ≤ intertwinerBound t := by
      rw [left, ← hι]
      exact (basis.short i).trans (Nat.cast_le.2 (hk ▸ le_add_left le_add_self))
    rcases a with i | i
    · exact s i
    · refine le_of_eq_of_le ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (s i)
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner, inner, right, transpose_transpose,
        trace_mul_comm]
  have act (X a) (m : R) : ι X (m * w a) = e.conj (LinearMap.mulRight ℝ (U * realCast (w a) * V)) (ι X m) := by
    simp only [hι, LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, Subring.coe_mul, map_mul,
      smul_mul_assoc, mul_assoc]
    rw [← mul_assoc V U, hV', one_mul]
  have : Module.Finite ℤ R := .of_injective R.subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  have : Module.IsTorsionFree ℤ R :=
    Function.Injective.moduleIsTorsionFree R.subtype Subtype.val_injective fun _ _ => map_zsmul R.subtype _ _
  obtain ⟨u, comm, bound⟩ := exists_equivariant_aut_norm_sq_le R _ _ (fun a => AddMonoidHom.mulRight (w a)) _ Sum.swap (ι U) (ι U') _
    (intertwinerBound t)
    (dim.trans (le_add_right le_self_add)) (by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact le_add_right (add_le_add hr hr)) (pow_ne_zero 4 k₀) (hk ▸ le_add_left le_self_add) emb
    (integral_embedding_with_scaled_dual le h h' k₀ hU hU' unit' hV closed' dual inner (hι U')) (act U) (act U')
    (fun a p q => by
      obtain ⟨p, rfl⟩ := e.surjective p
      obtain ⟨q, rfl⟩ := e.surjective q
      simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, inner, star]
      rw [transpose_mul q, transpose_transpose, mul_assoc p])
    fun a p => by
      obtain ⟨p, rfl⟩ := e.surjective p
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, mul_comm]
      exact (norm _ _).trans (mul_le_mul_of_nonneg_left (small a) (norm_nonneg _))
  have mul := eq_left_mul_of_scaled_generators (u := u) (mul_ne_zero k₀ n₀) span
    fun i => (congrArg u (one_mul _)).symm.trans (comm (.inl i) 1)
  generalize latticeComparisonBound (intertwinerBound t) = c at bound
  refine ⟨u 1, (u 1).2,
    .of_mul_eq_one (u.symm 1).1 (congrArg Subtype.val ((mul _).symm.trans (u.apply_symm_apply 1))), ?_⟩
  have key := bound 1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hι, hι, inner, inner] at key
  exact form_difference_posSemidef_of_trace_le hU hU' hV k₀ (le (u 1).2) hκ key

end PeriodLatticeRealization
