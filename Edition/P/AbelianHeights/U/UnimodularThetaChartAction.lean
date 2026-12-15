/- Reading edition
Constructs a theta chart transformation for conjugation by a unimodular integer matrix at
positive levels divisible by four, using modular permutations of characteristics.
-/

module
public import P.AbelianHeights.T.ThetaChartAlgebraAndReductionActions
public import P.AbelianHeights.U.UnimodularThetaTransformation
public import P.AbelianHeights.C.CongruenceChartActionJacobian
public import P.AbelianHeights.D.DerivedThetaCharacteristicShifts

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem map_int_cast_mul_eq_one {R : Type*} [Ring R] {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix h
  rwa [map_mul, map_one] at this

private theorem im_int_matrix_congruence (U : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im =
      (U.map ((↑) : ℤ → ℝ))ᵀ * τ.map Complex.im * U.map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private theorem sourceSiegel_unimodular_conj {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    sourceSiegel ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) := by
  refine ⟨?_, ?_⟩
  · have h := hτ.1
    unfold Matrix.IsSymm at h ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]
  · rw [im_int_matrix_congruence]
    have hinj : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := by
      intro x y hxy
      have h1 := congrArg (V.map ((↑) : ℤ → ℝ)).mulVec hxy
      simp only [Matrix.mulVec_mulVec, map_int_cast_mul_eq_one hVU, Matrix.one_mulVec] at h1
      exact h1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hτ.2.conjTranspose_mul_mul_same hinj

private def unimodularChartLinearMap (U : Matrix (Fin g) (Fin g) ℤ) :
    (ExtendedSymmetricIndex g → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex g → ℂ where
  toFun := reducedChartAction (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
  map_add' x y := by
    funext o
    cases o with
    | none => simp [reducedChartAction]
    | some p =>
      simp only [reducedChartAction, Option.elim_some, Pi.add_apply, symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, symmetricMatrixCoords, add_smul,
        Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
      split_ifs <;> simp [add_div]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [reducedChartAction]
    | some p =>
      simp only [reducedChartAction, Option.elim_some, Pi.smul_apply, symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, symmetricMatrixCoords,
        RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply]
      split_ifs <;> ring

private theorem fderiv_unimodular_chart_action (U : Matrix (Fin g) (Fin g) ℤ) (x : ExtendedSymmetricIndex g → ℂ) :
    fderiv ℂ (reducedChartAction (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1) x =
      LinearMap.toContinuousLinearMap (unimodularChartLinearMap U) :=
  (LinearMap.toContinuousLinearMap (unimodularChartLinearMap U)).fderiv

private def intResidueFin3 (M : ℕ) [NeZero M] (x : ℤ) : Fin M := ⟨(x : ZMod M).val, ZMod.val_lt _⟩

private theorem int_residue_fin_modEq (M : ℕ) [NeZero M] (x : ℤ) : ((intResidueFin3 M x : ℕ) : ℤ) ≡ x [ZMOD M] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [intResidueFin3]

private theorem eq_int_residue_fin_of_modEq {M : ℕ} [NeZero M] {x : Fin M} {y : ℤ} (h : ((x : ℕ) : ℤ) ≡ y [ZMOD M]) :
    x = intResidueFin3 M y := by
  rw [← ZMod.intCast_eq_intCast_iff] at h
  refine Fin.ext ?_
  simp only [intResidueFin3, ← h]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]

private def matrixMulVecMod (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) : Fin g → Fin M :=
  fun i => intResidueFin3 M ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) i)

private theorem matrix_mulVec_mod_modEq (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M)
    (i : Fin g) : ((matrixMulVecMod M A a i : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
  int_residue_fin_modEq M _

private theorem matrix_mulVec_mod_inverse (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1)
    (a : Fin g → Fin M) : matrixMulVecMod M A (matrixMulVecMod M B a) = a := by
  funext i
  symm
  refine eq_int_residue_fin_of_modEq ?_
  have hs : (A *ᵥ fun k => ((matrixMulVecMod M B a k : ℕ) : ℤ)) i ≡ (A *ᵥ B *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A i k * ((matrixMulVecMod M B a k : ℕ) : ℤ))
      (g := fun k => A i k * (B *ᵥ fun k => ((a k : ℕ) : ℤ)) k) fun k _ => (matrix_mulVec_mod_modEq M B a k).mul_left _
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hs
  exact hs.symm

private def matrixMulVecModPerm (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (hAB : A * B = 1)
    (hBA : B * A = 1) : Equiv.Perm (Fin g → Fin M) where
  toFun := matrixMulVecMod M A
  invFun := matrixMulVecMod M B
  left_inv a := matrix_mulVec_mod_inverse M hBA a
  right_inv a := matrix_mulVec_mod_inverse M hAB a

private theorem matrix_mulVec_mod_quarter_residue {M : ℕ} [NeZero M] (h4 : 4 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) (s : Fin g → Fin 2) (h : ∀ k, (a k : ℕ) % (M / 2) = (s k : ℕ) * (M / 4)) (j : Fin g) :
    (matrixMulVecMod M A a j : ℕ) % (M / 2) = (matrixMulVecMod 2 A s j : ℕ) * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by
    have := NeZero.ne (4 * m)
    omega
  have e2 : 4 * m / 2 = 2 * m := by omega
  have hFourMulDiv : 4 * m / 4 = m := by omega
  rw [e2, hFourMulDiv] at h ⊢
  have hSMulLtTwoMul : ∀ k, (s k : ℕ) * m < 2 * m := fun k => by
    have := (s k).2
    nlinarith
  have ha : ∀ k, ((a k : ℕ) : ℤ) ≡ (((s k : ℕ) * m : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := fun k =>
    Int.natCast_modEq_iff.2 (by
      unfold Nat.ModEq
      rw [h k, Nat.mod_eq_of_lt (hSMulLtTwoMul k)])
  have hx : ((matrixMulVecMod (4 * m) A a j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j [ZMOD ((2 * m : ℕ) : ℤ)] :=
    (matrix_mulVec_mod_modEq (4 * m) A a j).of_dvd (Int.natCast_dvd_natCast.2 ⟨2, by ring⟩)
  have hsum : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have h1 := Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * (((s k : ℕ) * m : ℕ) : ℤ)) fun k _ => (ha k).mul_left _
    have h2 : ∑ k, A j k * (((s k : ℕ) * m : ℕ) : ℤ) = (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [← h2]
    exact h1
  have hy : (m : ℤ) * ((matrixMulVecMod 2 A s j : ℕ) : ℤ) ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (matrix_mulVec_mod_modEq 2 A s j).mul_left' (c := (m : ℤ))
    have e : ((2 * m : ℕ) : ℤ) = (m : ℤ) * ((2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    exact this
  have hfin : ((matrixMulVecMod (4 * m) A a j : ℕ) : ℤ) ≡ (((matrixMulVecMod 2 A s j : ℕ) * m : ℕ) : ℤ)
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (hx.trans hsum).trans hy.symm
    push_cast at this ⊢
    rw [mul_comm ((matrixMulVecMod 2 A s j : ℕ) : ℤ) (m : ℤ)]
    exact this
  have hlt : (matrixMulVecMod 2 A s j : ℕ) * m < 2 * m := by
    have := (matrixMulVecMod 2 A s j).2
    nlinarith
  have := Int.natCast_modEq_iff.1 hfin
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem matrix_mulVec_mod_preserves_parity {M : ℕ} [NeZero M] (h2 : 2 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a b : Fin g → Fin M) (h : ∀ k, (a k : ℕ) % 2 = (b k : ℕ) % 2) (j : Fin g) :
    (matrixMulVecMod M A a j : ℕ) % 2 = (matrixMulVecMod M A b j : ℕ) % 2 := by
  have key : ∀ c : Fin g → Fin M,
      ((matrixMulVecMod M A c j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((c k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] := fun c =>
    (matrix_mulVec_mod_modEq M A c j).of_dvd (Int.natCast_dvd_natCast.2 h2)
  have hab : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (A *ᵥ fun k => ((b k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * ((b k : ℕ) : ℤ)) fun k _ => (Int.natCast_modEq_iff.2 (h k)).mul_left _
  exact Int.natCast_modEq_iff.1 (((key a).trans hab).trans (key b).symm)

private theorem twist_root_pow_four_sq_eq_neg_one {M : ℕ} (hM : 0 < M) : thetaRootOfUnity M ^ (4 * M ^ 2) = -1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
  have e : ((4 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_pi_mul_I]

private theorem twist_root_pow_eight_mul {M : ℕ} (hM : 0 < M) (k : ℕ) :
    thetaRootOfUnity M ^ (8 * M * k) = exp (2 * Real.pi * I / M) ^ k := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [pow_mul, thetaRootOfUnity, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

private theorem real_matrix_mulVec_fraction (A : Matrix (Fin g) (Fin g) ℤ) (M : ℕ) (a : Fin g → Fin M) :
    A.map ((↑) : ℤ → ℝ) *ᵥ (fun j => ((a j : ℕ) : ℝ) / M) =
      fun j => ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) j : ℝ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

private theorem complex_transpose_mulVec_fraction (U : Matrix (Fin g) (Fin g) ℤ) (M : ℕ)
    (b : Fin g → Fin M) :
    (U.map ((↑) : ℤ → ℂ))ᵀ *ᵥ (fun j => (0 : Fin g → ℂ) j + ((b j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((Uᵀ *ᵥ fun k => ((b k : ℕ) : ℤ)) j : ℂ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem exists_unimodular_theta_chart_action {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) : ∃ Γ : ThetaChartTransformation g M, ∀ τ, Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hTransInvRight : Uᵀ * (U⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have hTransInvLeft : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hsym : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have hInvCongruenceCancel : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *
        (U⁻¹).map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := map_int_cast_mul_eq_one (R := ℂ) hUV
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have hSymmCase : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have hCongruenceInvCancel : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      (U.map ((↑) : ℤ → ℂ))ᵀ * (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) *
        U.map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := map_int_cast_mul_eq_one (R := ℂ) hVU
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have hExistsK : ∀ c : ThetaCharacteristic g M, ∃ k : ℕ, ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
      weightedShiftedThetaSum s τ (fun j => ((U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j : ℝ) / M)
          (fun j => z j + ((Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ)) j : ℂ) / M) =
        exp (2 * Real.pi * I / M) ^ k * weightedThetaSeries2 s M τ z (matrixMulVecMod M U⁻¹ c.1, matrixMulVecMod M Uᵀ c.2) := by
    intro c
    obtain ⟨d, k, hd, h⟩ := exists_level_char_representative hM (U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ))
      (Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ))
    have hdc : d = (matrixMulVecMod M U⁻¹ c.1, matrixMulVecMod M Uᵀ c.2) :=
      Prod.ext (funext fun j => eq_int_residue_fin_of_modEq (hd j).1) (funext fun j => eq_int_residue_fin_of_modEq (hd j).2)
    subst hdc
    exact ⟨k, h⟩
  choose kf hkf using hExistsK
  have hDetCastEqPow : (U.map ((↑) : ℤ → ℂ)).det = thetaRootOfUnity M ^ (if U.det = 1 then 0 else 4 * M ^ 2) := by
    have e : (U.map ((↑) : ℤ → ℂ)).det = (U.det : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) U).symm
    rw [e]
    rcases Int.isUnit_iff.1 hU with h | h
    · simp [h]
    · simp [h, twist_root_pow_four_sq_eq_neg_one hM]
  have hvol : ∀ d : ℂ, d = 1 ∨ d = -1 → d = thetaRootOfUnity M ^ (if d = 1 then 0 else 4 * M ^ 2) := by
    intro d hd
    rcases hd with h | h
    · simp [h]
    · have hNegOneNeOne : (-1 : ℂ) ≠ 1 := by norm_num
      simp [h, hNegOneNeOne, twist_root_pow_four_sq_eq_neg_one          hM]
  have hAtZero := det_fderiv_congruenceAction_eq_pm_one hU 0
  rw [fderiv_unimodular_chart_action] at hAtZero
  refine ⟨{
    map := reducedChartAction (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
    contDiffOn := (contDiff_congruenceChartAction U).contDiffOn
    mapsTo := fun x hx => by
      change sourceSiegel (symmetricMatrixOfCoordinates _)
      rw [evaluation_matrix_reduced_action hsym]
      exact sourceSiegel_unimodular_conj hVU hx
    surjOn := fun y hy => by
      change sourceSiegel (symmetricMatrixOfCoordinates y) at hy
      refine ⟨reducedChartAction (fun τ => ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) (fun _ => 1) y, ?_, ?_⟩
      · change sourceSiegel (symmetricMatrixOfCoordinates _)
        rw [evaluation_matrix_reduced_action hSymmCase]
        exact sourceSiegel_unimodular_conj hUV hy
      · have hy' : symmetricMatrixCoords (symmetricMatrixOfCoordinates y) = fun p => y (some p) :=
          symmetricMatrixOfCoords_injective (matrix_of_symmetric_coords (symmetricMatrixOfCoords_isSymm _))
        funext o
        cases o with
        | none => simp [reducedChartAction]
        | some p =>
          change symmetricMatrixCoords ((U.map ((↑) : ℤ → ℂ))ᵀ * symmetricMatrixOfCoordinates (reducedChartAction _ _ y) * U.map ((↑) : ℤ → ℂ)) p =
            y (some p)
          rw [evaluation_matrix_reduced_action hSymmCase, hCongruenceInvCancel, hy']
    act := fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)
    factor := fun _ => 1
    map_eq2 := fun x => evaluation_matrix_reduced_action hsym _ x.1
    map_none := fun x => reduced_chart_action_none _ _ x.1
    hNeZero40 := fun _ _ => one_ne_zero
    perm := Equiv.prodCongr (matrixMulVecModPerm M hVU hUV) (matrixMulVecModPerm M hTransInvRight hTransInvLeft)
    perm3 := Equiv.prodCongr (matrixMulVecModPerm 2 hVU hUV) (matrixMulVecModPerm 2 hTransInvRight hTransInvLeft)
    exponent := fun c => 8 * M * kf c
    slope2 := if LinearMap.det ((LinearMap.toContinuousLinearMap (unimodularChartLinearMap U) :
        (ExtendedSymmetricIndex g → ℂ) →L[ℂ] ExtendedSymmetricIndex g → ℂ) : (ExtendedSymmetricIndex g → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex g → ℂ) = 1 then 0
      else 4 * M ^ 2
    offset3 := if U.det = 1 then 0 else 4 * M ^ 2
    preservesMembership := fun a s h j =>
      ⟨matrix_mulVec_mod_quarter_residue h4 U⁻¹ a.1 s.1 (fun k => (h k).1) j, matrix_mulVec_mod_quarter_residue h4 Uᵀ a.2 s.2 (fun k => (h k).2) j⟩
    preservesRelation := fun a b h j =>
      ⟨matrix_mulVec_mod_preserves_parity (dvd_trans ⟨2, rfl⟩ h4) U⁻¹ a.1 b.1 (fun k => (h k).1) j,
        matrix_mulVec_mod_preserves_parity (dvd_trans ⟨2, rfl⟩ h4) Uᵀ a.2 b.2 (fun k => (h k).2) j⟩
    hPerm3 := fun τ hτ c => by
      have hτ' := sourceSiegel_unimodular_conj hVU hτ
      have h0 := theta_unimodular_transform hVU hUV hτ' (fun j => ((c.1 j : ℕ) : ℝ) / M)
        (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      rw [hInvCongruenceCancel] at h0
      rw [thetaConstant, thetaConstant, theta_eq_weightedTheta_zero, theta_eq_weightedTheta_zero, weightedThetaSeries2, h0,
        real_matrix_mulVec_fraction, complex_transpose_mulVec_fraction, hkf, twist_root_pow_eight_mul hM,
        mul_one]
      rfl
    gradientDet_eq_det_mul := fun τ hτ E => by
      have hτ' := sourceSiegel_unimodular_conj hVU hτ
      have hEntryTransform : ∀ i j, weightedThetaSeries2 {j} M τ 0 (E i) = thetaRootOfUnity M ^ (8 * M * kf (E i)) *
          ∑ k, weightedThetaSeries2 {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
            (matrixMulVecMod M U⁻¹ (E i).1, matrixMulVecMod M Uᵀ (E i).2) * (U.map ((↑) : ℤ → ℂ))ᵀ k j := by
        intro i j
        have h1 := theta_derivative_unimodular_transform hVU hUV hτ' (fun j => (((E i).1 j : ℕ) : ℝ) / M)
          (fun j => (0 : Fin g → ℂ) j + (((E i).2 j : ℕ) : ℂ) / M) j
        rw [hInvCongruenceCancel] at h1
        rw [weightedThetaSeries2, h1, real_matrix_mulVec_fraction, complex_transpose_mulVec_fraction,
          twist_root_pow_eight_mul hM, Finset.mul_sum]
        simp only [hkf]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.transpose_apply, Matrix.map_apply]
        ring
      have hMatrixTransform : (Matrix.of fun i j => weightedThetaSeries2 {j} M τ 0 (E i)) = Matrix.of fun i j =>
          thetaRootOfUnity M ^ (8 * M * kf (E i)) *
            ((Matrix.of fun i k => weightedThetaSeries2 {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
              (matrixMulVecMod M U⁻¹ (E i).1, matrixMulVecMod M Uᵀ (E i).2)) * (U.map ((↑) : ℤ → ℂ))ᵀ) i j := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, hEntryTransform, Matrix.mul_apply]
        rfl
      rw [gradientThetaDet, gradientThetaDet, hMatrixTransform, Matrix.det_mul_column, Matrix.det_mul,
        Matrix.det_transpose, hDetCastEqPow, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, one_pow, mul_one, pow_add]
      ring_nf
      rfl
    fderiv_eq2 := fun x => by
      rw [fderiv_unimodular_chart_action, one_pow, mul_one]
      exact hvol _ hAtZero }, fun τ => rfl⟩

end ArithmeticCore.AbelianHeights2
