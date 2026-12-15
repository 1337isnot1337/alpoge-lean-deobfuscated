/- Reading edition
Proves that integer matrix congruences are additive differences, that casting commutes
with natural scalars and sums, and combines these to verify the arithmetic group axioms
for congruence subgroups.
-/

import P.PureShimura.R.ReductionSchemeAxiomsAssembly
import P.PureShimura.C.CommensuratorCongruenceGaloisLinks
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix PureShimura2.normProduct
open L (harm killing_det_ne_zero)
namespace boundConstant
variable {D : Datum2} {d M n : ℕ} {α β : SquareMatrix D.n ℚ}
theorem sameValueAt_iff {A B : SquareMatrix n ℤ} : sameValueAt M A B ↔ ∃ X : SquareMatrix n ℤ, A = B + (M : ℤ) • X :=
  ⟨fun h => by
    choose X e using h
    exact ⟨of X, Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (e i j)⟩, fun ⟨X, e⟩ i j => ⟨X i j, sub_eq_iff_eq_add'.2 (congrFun₂ e i j)⟩⟩
theorem intMatrixToRat_natSmul (e : ℕ) (A : SquareMatrix n ℤ) : queryKey ((e : ℤ) • A) = (e : ℚ) • queryKey A :=
  Matrix.ext fun _ _ => (Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast e))
theorem cast_add2 (A B : SquareMatrix n ℤ) : queryKey (A + B) = queryKey A + queryKey B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem smul_cancel_natCast {e : ℕ} (p : 0 < e) {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {a b : V}
    (h : (e : K) • a = (e : K) • b) : a = b := smul_right_injective _ (Nat.cast_ne_zero.2 p.ne' : (e : K) ≠ 0) h
theorem exists_congruence_lift (h : IsBoundedIsogeny D D d α) {A : SquareMatrix D.n ℤ} (e : queryKey A = α) (c : sameValueAt M A 1) : ∃ γ ∈ D.level2 M, γ.1 = A := by
  have k := congrArg det (harm.killingMatrix2 (L := D.L) h.2.1.1 (rationalAut_mul_inv h))
  rw [det_mul, det_mul, det_transpose, ← e, show (queryKey A).det = (A.det : ℚ) from (Int.cast_det A).symm] at k
  have u : IsUnit A.det := isUnit_iff_exists_inv.2 ⟨A.det, by
    exact_mod_cast mul_right_cancel₀ (killing_det_ne_zero (R := ℚ) D.mem)
      (show (A.det : ℚ) * A.det * (killingMatrix2 D.L ℚ).det = 1 * (killingMatrix2 D.L ℚ).det by linear_combination k)⟩
  obtain ⟨γ, a, rfl⟩ := exists_aut_of_integral_inverse h e (B := A⁻¹) (inv_eq_right_inv (by rw [← e, ← cast_mul3, mul_nonsing_inv _ u, cast_one2])).symm
  exact ⟨γ, mem_congruenceSubgroup_iff2.2 ⟨a, c⟩, rfl⟩
theorem exists_quotient_congr (h' : IsBoundedIsogeny D D d β) {A B W : SquareMatrix D.n ℤ} (a : queryKey A = (d : ℚ) • α) (b : queryKey B = (d : ℚ) • β) (c : sameValueAt (M * d ^ 2) A (W * B)) :
    ∃ G, queryKey G = α * β⁻¹ ∧ sameValueAt M G W := by
  obtain ⟨B', b'⟩ := (absoluteHeight_iff.1 h').2.2.2.2.2
  obtain ⟨X, e⟩ := sameValueAt_iff.1 c
  refine ⟨W + (M : ℤ) • (X * B'), smul_cancel_natCast (K := ℚ) h'.1 ?_, sameValueAt_iff.2 ⟨_, rfl⟩⟩
  rw [← smul_mul_assoc (d : ℚ) α, ← a, e, cast_add2, cast_add2, intMatrixToRat_natSmul, intMatrixToRat_natSmul, cast_mul3, cast_mul3, b, b', add_mul, mul_assoc]
  simp only [smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, rationalAut_mul_inv h', mul_one]
  congr 2
  push_cast
  ring
theorem first_joint_of_inputs (h : IsBoundedIsogeny D D d α) : D.EquivariantBasisChanges D α :=
  ⟨(rank_of_isUnit α (isUnit_iff_exists.2 ⟨_, rationalAut_mul_inv h, rationalAut_inv_mul h⟩)).trans (Fintype.card_fin _), rfl, h.2.1⟩
end boundConstant
open boundConstant
theorem hKindsBound : heckeOperatorAxioms := fun D => by
  refine ⟨fun M γ m => ⟨rationalAut_of_mem_congruenceSubgroup m, (mem_congruenceSubgroup_iff2.1 m).2, mulVec_castInt_eq γ, fun M' c => mem_congruenceSubgroup_iff2.2 ⟨(mem_congruenceSubgroup_iff2.1 m).1, c⟩⟩, fun d α h =>
    ⟨isUnit_iff_exists.2 ⟨_, rationalAut_mul_inv h, rationalAut_inv_mul h⟩, rationalAut_inv h, fun _ _ => rationalAut_mul h, fun _ _ => exists_congruence_conj_mul h⟩, fun d M l => ?_,
    fun d α h a b => ext_iff_mulVec.2 fun x => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  · obtain rfl | p := d.eq_zero_or_pos
    · exact ⟨∅, fun α h => h.1.false.elim⟩
    have : NeZero (M * d ^ 2) := ⟨(mul_pos l.1 (pow_pos p 2)).ne'⟩
    let z : SquareMatrix D.n ℚ → SquareMatrix D.n ℤ := fun α => of fun i j => (d * α i j).num
    let f : SquareMatrix D.n ℚ → SquareMatrix D.n (ZMod (M * d ^ 2)) := fun α => (z α).map Int.cast
    have k : ∀ α, IsBoundedIsogeny D D d α → queryKey (z α) = (d : ℚ) • α := fun α h => Matrix.ext fun i j =>
      Rat.coe_int_num_of_den_eq_one (h.2.2.choose_spec.2.2.2 i j).1
    refine ⟨(Set.finite_range (Function.invFunOn f {α | IsBoundedIsogeny D D d α})).toFinset, fun α h =>
      ⟨_, (Set.Finite.mem_toFinset _).2 ⟨f α, rfl⟩, ?_⟩⟩
    have h' : IsBoundedIsogeny D D d _ := Function.invFunOn_apply_mem (f := f) (s := {α | IsBoundedIsogeny D D d α}) h
    have e := Function.invFunOn_apply_eq (f := f) (s := {α | IsBoundedIsogeny D D d α}) h
    obtain ⟨G, g, c⟩ := exists_quotient_congr (M := M) (W := 1) h' (k _ h) (k _ h') fun i j => by
      rw [one_mul]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    obtain ⟨γ, m, rfl⟩ := exists_congruence_lift (rationalAut_mul h (rationalAut_inv h')) g c
    exact ⟨γ, m, by rw [g, mul_assoc, rationalAut_inv_mul h', mul_one]⟩
  · rw [← sub_mulVec] at z
    have e : ((α - 1) *ᵥ x) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ (α - 1) *ᵥ x = 0 := by
      have k := b _ (a x)
      generalize hc : (α - 1) *ᵥ x = c at k
      conv_lhs => enter [1]; rw [← hc]
      rw [sub_mulVec, one_mulVec, sub_dotProduct, sub_eq_zero]
      conv_lhs => rw [← k, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        harm.killingMatrix2 (L := D.L) h.2.1.1 (rationalAut_mul_inv h)]
    have y := a x D.y₀ (mem_connectedComponentIn D.mem)
    generalize (α - 1) *ᵥ x = c at z e y
    have p := D.mem.2.dotProduct_mulVec_pos (x := countable_algebraicClosure_rat c) fun q => z (funext fun i => Rat.cast_eq_zero.1 (congrFun q i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, show ad D.L ℝ D.y₀ *ᵥ countable_algebraicClosure_rat c = 0 from y,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, show countable_algebraicClosure_rat c ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat c =
        ((c ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ c : ℚ) : ℝ) by simp [killingMatrix2, countable_algebraicClosure_rat, mulVec, dotProduct], e] at p
    simp at p
end PureShimura2.extendLie
