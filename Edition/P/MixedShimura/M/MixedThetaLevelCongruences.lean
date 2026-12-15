/- Reading edition
Studies index embeddings for size g+r, shift and congruence behaviour of the mixed theta
function, and integer matrices congruent to the identity modulo N on selected columns.
-/

import P.MixedShimura.T.ThetaCharacteristicsAndRiemannRelation
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.IsKeyConsistent
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints Siegel2.uniformHeightOrSubspace Siegel2.IsKeyConsistent
variable {g r N : ℕ}

abbrev pairing2 (g r : ℕ) : SymplecticIndex g → SymplecticIndex (g + r) := Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem indexEmbed_injective : Function.Injective (pairing2 g r) := Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩
theorem indexEmbed_ne_tail (i : SymplecticIndex g) (j : Fin r) : pairing2 g r i ≠ .inl (Fin.natAdd g j) ∧ pairing2 g r i ≠ .inr (Fin.natAdd g j) := by
  rcases i with i | i <;> simp [Fin.ext_iff] <;> omega
theorem index_cases2 (x : SymplecticIndex (g + r)) : (∃ i, x = pairing2 g r i) ∨ (∃ j, x = .inl (Fin.natAdd g j)) ∨ ∃ j, x = .inr (Fin.natAdd g j) := by
  rcases x with x | x <;> induction x using Fin.addCases
  exacts [.inl ⟨.inl _, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inl ⟨.inr _, rfl⟩, .inr (.inr ⟨_, rfl⟩)]
theorem segmentProfile_smul_eq_zero (c : ℂ) {a : AuxVar2 (g + r)} (e : segmentProfile a = 0) : segmentProfile (c • matrixCentralizer a) = 0 :=
  funext fun j => mul_eq_zero_of_right c (Int.cast_eq_zero.2 (congrFun e j))
theorem mixedTheta_of_tail_zero_scaled (T : CoordinateFamily (g + r)) {a : AuxVar2 (g + r)} (e : segmentProfile a = 0) (N : ℚ) : hScaleBound11 T ((N : ℂ)⁻¹ • matrixCentralizer a) =
    exceptionRateNNReal (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) fun i => ((restrictToFirst a i : ℤ) : ℚ) / N := by
  rw [theta_rational_eq, mixedTheta_of_tail_zero _ (segmentProfile_smul_eq_zero _ e)]; rfl
theorem mixedTheta_shift_single (T : CoordinateFamily (g + r)) (c : ℂ) (a : AuxVar2 (g + r)) (j : Fin r) : hScaleBound11 T (c • matrixCentralizer (a + Pi.single (.inl (Fin.natAdd g j)) 1)) =
    ex (c * c * toFamily2 (Pi.single (.inl (Fin.natAdd g j)) 1) a / 2) * hScaleBound11 T (c • matrixCentralizer a) := by
  rw [map_add, smul_add, mixedTheta_add_integer T _ (n := 0) ?_ (segmentProfile_smul_eq_zero _ (a := Pi.single _ 1) (funext fun i => by simp)), form_smul_left, form_smul_right,
    form_intCast_eq, show signMatrix (0 : AuxVar2 g) = 0 by simp [signMatrix], Int.cast_zero, zero_div, zero_add, mul_assoc]
  funext i
  simp [intVecToComplex_apply, (indexEmbed_ne_tail i j).1]
theorem mixedTheta_congr_of_dvd (T : CoordinateFamily (g + r)) (h0 : 0 < N) {a b : AuxVar2 (g + r)} (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : segmentProfile a = segmentProfile b) :
    hScaleBound11 T ((N : ℂ)⁻¹ • matrixCentralizer a) = hScaleBound11 T ((N : ℂ)⁻¹ • matrixCentralizer b) := by
  choose n hn using d
  have hc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have m0 : segmentProfile n = 0 := funext fun j => (mul_eq_zero.1 ((hn (.inr (Fin.natAdd g j))).symm.trans
    (sub_eq_zero.2 (congrFun e j)))).resolve_left (Int.natCast_ne_zero.2 (by positivity))
  obtain rfl : a = b + (N : ℤ) • (2 * N : ℤ) • n := funext fun i => by
    have := hn i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this
    linear_combination this
  rw [map_add, intVecToComplex_zsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ hc, intVecToComplex_zsmul,
    mixedTheta_add_integer T _ (n := (2 * N : ℤ) • restrictToFirst n) ?_ (segmentProfile_smul_eq_zero _ m0), form_smul_right, form_smul_left, form_intCast_eq,
    ex_add_int2 (b := 0) (2 * N ^ 2 * signMatrix (restrictToFirst n) + toFamily2 n b), ex_zero, one_mul]
  · simp only [signMatrix, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 * N : ℤ) _ (2 * N), ← Finset.mul_sum]
    push_cast; field_simp; ring
  · exact (intVecToComplex_zsmul _ _).symm
section
variable {A : MatrixFamily (g + r) ℤ}
theorem tail_mulVec_eq (h : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (y : AuxVar2 (g + r)) :
    segmentProfile (A *ᵥ y) = segmentProfile y := funext fun j => (congrArg (· ⬝ᵥ y) (h j)).trans (single_one_dotProduct _ _)
theorem restrict_mulVec_eq_submatrix {y : AuxVar2 (g + r)} (h1 : lowerTailCoords y = 0) (h2 : segmentProfile y = 0) : restrictToFirst (A *ᵥ y) = A.submatrix (pairing2 g r) (pairing2 g r) *ᵥ restrictToFirst y :=
  funext fun i => (Fintype.sum_of_injective _ indexEmbed_injective _ _ (fun x h => mul_eq_zero_of_right _ (by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ := index_cases2 x
    exacts [(h ⟨i, rfl⟩).elim, congrFun h1 j, congrFun h2 j])) fun _ => rfl).symm
theorem row_eq_single_of_fixes_basis {G : ℕ} (γ : SubFamily G) {j : Fin G} (h : γ.1 *ᵥ Pi.single (.inl j) 1 = Pi.single (.inl j) 1) :
    γ.1 (.inr j) = Pi.single (.inr j) 1 := by
  have a : Pi.single (.inl j) 1 ᵥ* J (Fin G) ℤ = -Pi.single (.inr j) 1 := by
    rw [single_one_vecMul]; ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  have := congrArg (Pi.single (.inl j) 1 ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [← vecMul_vecMul] at this
  rwa [vecMul_transpose, h, a, neg_vecMul, single_one_vecMul, neg_inj] at this
def IsCongruentToOne (N : ℕ) (A : MatrixFamily (g + r) ℤ) : Prop := ∀ i x, (∀ j, x ≠ .inl (Fin.natAdd g j)) → (N : ℤ) ∣ (A - 1) i x
theorem congruent_one_of_near_identity {s : ℤ} (h1 : CongruentMod N (A.submatrix (pairing2 g r) (pairing2 g r)) 1)
    (h2 : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h3 : ∀ j, A *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h4 : CongruentMod N (Aᵀ * J (Fin (g + r)) ℤ * A) (s • J (Fin (g + r)) ℤ)) : IsCongruentToOne N A := by
  intro i x hx
  simp only [mulVec_single_one] at h3
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := index_cases2 x
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ := index_cases2 i
    · exact (submatrix_one _ indexEmbed_injective).symm.subst (motive := CongruentMod N _) h1 i x
    · have a : J (Fin (g + r)) ℤ (.inr (Fin.natAdd g i)) = Pi.single (.inl (Fin.natAdd g i)) 1 := by
        ext (j | j) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
      have := h4 (.inr (Fin.natAdd g i)) (pairing2 g r x)
      rw [Matrix.sub_apply, mul_apply_eq_vecMul, mul_apply_eq_vecMul, show Aᵀ _ = _ from h3 i, single_one_vecMul, row, a,
        single_one_vecMul, Matrix.smul_apply, a, Pi.single_eq_of_ne (hx i), smul_zero] at this
      rwa [Matrix.sub_apply, one_apply_ne (hx i).symm]
    · rw [Matrix.sub_apply, h2, Pi.single_eq_of_ne (indexEmbed_ne_tail x i).2, one_apply_ne (indexEmbed_ne_tail x i).2.symm]
      exact dvd_zero _
  · exact (hx x rfl).elim
  · exact ⟨0, (sub_eq_zero.2 ((congrFun (h3 x) i).trans (Pi.single_apply _ _ _))).trans (mul_zero _).symm⟩
theorem IsCongruentToOne.mul_vec_eq_of_cm_fixed_torsion (h : IsCongruentToOne N A) {y : AuxVar2 (g + r)} (e : lowerTailCoords y = 0) (i : SymplecticIndex (g + r)) : (N : ℤ) ∣ (A *ᵥ y) i - y i := by
  rw [← sub_add_cancel A 1, add_mulVec, one_mulVec, Pi.add_apply, add_sub_cancel_right, mulVec, dotProduct]
  refine Finset.dvd_sum fun x _ => ?_
  by_cases! c : ∀ j, x ≠ .inl (Fin.natAdd g j)
  · exact (h i x c).mul_right _
  · obtain ⟨j, rfl⟩ := c
    exact Dvd.dvd.mul_left ⟨0, (congrFun e j).trans (mul_zero _).symm⟩ _
theorem IsCongruentToOne.mul (h : IsCongruentToOne N A) (B : MatrixFamily (g + r) ℤ) (i : SymplecticIndex (g + r)) {x : SymplecticIndex (g + r)} (hx : ∀ j, x ≠ .inl (Fin.natAdd g j)) :
    (N : ℤ) ∣ (B * A) i x - B i x := by
  rw [← Matrix.sub_apply, ← mul_sub_one]
  exact Finset.dvd_sum (s := Finset.univ) fun y _ => (h y x hx).mul_left _
end
theorem action_neg2 (A : MatrixFamily g ℤ) (T : CoordinateFamily g) : act2 (-A) T = act2 A T := by
  have e : ∀ f : Fin g → SymplecticIndex g, (hMem8 (-A)).submatrix f .inl * T + (hMem8 (-A)).submatrix f .inr =
      ((hMem8 A).submatrix f .inl * T + (hMem8 A).submatrix f .inr) * -1 := fun f => by
    rw [mul_neg_one, map_neg, neg_add, ← Matrix.neg_mul]; rfl
  refine (congrArg₂ (fun a b : CoordinateFamily g => a * b⁻¹) (e .inl) (e .inr)).trans ?_
  beta_reduce
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (A := -1) (B := -1) (by simp), mul_neg_one, neg_one_mul, neg_mul_neg]; rfl
theorem nearInteger_neg_of_neg_one {A : MatrixFamily g ℤ} (h : CongruentMod N A (-1)) : CongruentMod N (-A) 1 := fun i j =>
  (dvd_neg.2 (h i j)).trans (Eq.dvd (by simp only [Matrix.sub_apply, Matrix.neg_apply]; ring))
theorem dvd_sub_one_of_ex_eq (h : 0 < N) {k : ℤ} (e : ex (k / N) = ex (1 / N)) : (N : ℤ) ∣ k - 1 := by
  obtain ⟨s, hs⟩ := ex_eq_exp_value e
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  exact ⟨s, Int.cast_injective (α := ℂ) (by push_cast; field_simp at hs; linear_combination hs)⟩
theorem nearInteger_smul_of_dvd {k : ℤ} (h : (N : ℤ) ∣ k - 1) (A : MatrixFamily g ℤ) : CongruentMod N (k • A) A := fun i j =>
  (h.mul_right (A i j)).trans (sub_one_mul k (A i j)).dvd
theorem nearInteger_diag_block {k : ℤ} (h : (N : ℤ) ∣ k - 1) : CongruentMod N (fromBlocks (k • 1) 0 0 1 : MatrixFamily g ℤ) 1 := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  exacts [(h.mul_right _).trans (sub_one_mul k ((1 : Matrix _ _ ℤ) i j)).dvd, dvd_zero _, dvd_zero _, by simp [Matrix.one_apply]]

end MixedShimura2.IsKeyConsistent
