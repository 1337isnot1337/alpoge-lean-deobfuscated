/- Reading edition
Shows that scaled theta derivative series and the scaled determinant built from frames
have bounded cyclotomic Fourier expansions. It controls shifted index products, fiber
sizes, and the polynomial weights of each term.
-/

module
public import P.AbelianHeights.T.ThetaConstantExpansionBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex

variable {g M : ℕ}

private def scaledShiftedCoordinate (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def shiftedProductIndex (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (p : SymmetricIndex g) : ℤ :=
  scaledShiftedCoordinate M c n p.1.1 * scaledShiftedCoordinate M c n p.1.2

private def thetaTwistExponent (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℤ :=
  8 * ∑ j, scaledShiftedCoordinate M c n j * ((c.2 j : ℕ) : ℤ)

private def scaledTupleWeight (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℤ :=
  (s.map fun j => scaledShiftedCoordinate M c n j).prod

private def weightedThetaCoefficient (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℂ :=
  multisetMonomial s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) * thetaRootOfUnity M ^ thetaTwistExponent M c n

private theorem shifted_cast_eq (hM : 0 < M) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    (scaledShiftedCoordinate M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [scaledShiftedCoordinate]
  push_cast
  field_simp

private theorem shifted_index_admissible (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    isAdmissibleFrequency (shiftedProductIndex M c n) := by
  intro p
  simp only [shiftedProductIndex, diagonalSymmetricIndex, abs_mul]
  have h := two_mul_le_add_sq |scaledShiftedCoordinate M c n p.1.1| |scaledShiftedCoordinate M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem abs_shifted_le_trace (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    |scaledShiftedCoordinate M c n j| ≤ frequencyTrace (shiftedProductIndex M c n) := by
  have h1 : scaledShiftedCoordinate M c n j * scaledShiftedCoordinate M c n j ≤ frequencyTrace (shiftedProductIndex M c n) := by
    unfold frequencyTrace shiftedProductIndex diagonalSymmetricIndex
    exact Finset.single_le_sum (f := fun i => scaledShiftedCoordinate M c n i * scaledShiftedCoordinate M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 := Int.le_self_sq |scaledShiftedCoordinate M c n j|
  rw [sq_abs, sq] at h2
  exact h2.trans h1

private theorem finite_shifts_trace_le (hM : 0 < M) (c : ThetaCharacteristic g M) (B : ℕ) :
    {n : Fin g → ℤ | frequencyTrace (shiftedProductIndex M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : frequencyTrace (shiftedProductIndex M c n) ≤ B := hn
  have hj : ∀ j, |scaledShiftedCoordinate M c n j| ≤ B := fun j => (abs_shifted_le_trace c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := abs_le.1 (hj j)
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    simp only [scaledShiftedCoordinate] at h
    rcases le_or_gt 0 (n j) with hSign7 | hSign7
    · nlinarith [mul_le_mul_of_nonneg_right hM1 hSign7]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 hSign7.le]

private theorem coeff_mul_term_eq (hM : 0 < M) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M)
    (n : Fin g → ℤ) (x : ExtendedSymmetricIndex g → ℂ) :
    weightedThetaCoefficient s M c n * homogeneousFourierTerm M 0 (shiftedProductIndex M c n) x =
      multisetMonomial s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        thetaExpTerm (symmetricMatrixOfCoordinates x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := shifted_cast_eq hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (shiftedProductIndex M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [shiftedProductIndex, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, scaledShiftedCoordinate M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [weightedThetaCoefficient, thetaTwistExponent, homogeneousFourierTerm, thetaExpTerm, symmetricMatrixOfCoordinates, quadForm_symmetricMatrixOfCoords, pow_zero, one_mul,
    Complex.exp_add, thetaRootOfUnity, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem has_sum_theta_expansion_and_summable_norm (hM : 0 < M) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M) (x : siegelChartOpen g) :
    HasSum (fun n => weightedThetaCoefficient s M c n * homogeneousFourierTerm M 0 (shiftedProductIndex M c n) x.1) ((derivedThetaFunction s M c).1 x) ∧
      Summable fun n => ‖weightedThetaCoefficient s M c n * homogeneousFourierTerm M 0 (shiftedProductIndex M c n) x.1‖ := by
  have hs := summable_norm_weighted_term s (τ := symmetricMatrixOfCoordinates x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [coeff_mul_term_eq hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem exists_finset_fourier_coeff_eq (hM : 0 < M) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M)
    (m : SymmetricIndex g → ℤ) : ∃ S : Finset (Fin g → ℤ), (∀ n ∈ S, shiftedProductIndex M c n = m) ∧
      fourierCoeffFunctional M 0 m (derivedThetaFunction s M c) = ∑ n ∈ S, weightedThetaCoefficient s M c n := by
  classical
  have hfin : ∀ D B : ℕ,
      {n : Fin g → ℤ | (fun _ => 0) n ≤ D ∧ frequencyTrace (shiftedProductIndex M c n) ≤ B}.Finite := fun D B => by
    simp only [zero_le, true_and]
    exact finite_shifts_trace_le hM c B
  rw [fourier_coeff_eq_tsum_matching hM (d := fun _ => 0) (shifted_index_admissible M c) hfin
    (has_sum_theta_expansion_and_summable_norm hM s c) 0 m]
  refine ⟨(finite_shifts_trace_le hM c (frequencyTrace m).toNat).toFinset.filter fun n => shiftedProductIndex M c n = m,
    fun n hn => (Finset.mem_filter.1 hn).2, ?_⟩
  rw [tsum_eq_sum (s := (finite_shifts_trace_le hM c (frequencyTrace m).toNat).toFinset) fun n hn => ?_,
    Finset.sum_filter]
  · simp
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    split_ifs with h
    · rw [h.2] at hn
      exact absurd (Int.self_le_toNat _) hn
    · rfl

private theorem shift_weights_cons (j : Fin g) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    scaledTupleWeight (j ::ₘ s) M c n = scaledShiftedCoordinate M c n j * scaledTupleWeight s M c n := by
  simp [scaledTupleWeight]

private theorem pow_mul_tuple_weight_eq (hM : 0 < M) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M)
    (n : Fin g → ℤ) :
    (M : ℂ) ^ Multiset.card s * multisetMonomial s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) = scaledTupleWeight s M c n := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetMonomial, scaledTupleWeight]
  | cons j s ih =>
    rw [tupleWeight_cons, Multiset.card_cons, pow_succ, shift_weights_cons, Int.cast_mul, ← ih, shifted_cast_eq hM]
    ring

private theorem abs_shift_weights_le_pow (s : Multiset (Fin g)) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) {T : ℕ}
    (hT : ∀ j, |scaledShiftedCoordinate M c n j| ≤ T) : |scaledTupleWeight s M c n| ≤ (T : ℤ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [scaledTupleWeight]
  | cons j s ih =>
    rw [shift_weights_cons, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hT j) ih (abs_nonneg _) (Int.natCast_nonneg T)

private theorem card_fiber_le_two_pow (hM : 0 < M) (c : ThetaCharacteristic g M) (m : SymmetricIndex g → ℤ)
    (S : Finset (Fin g → ℤ)) (hS : ∀ n ∈ S, shiftedProductIndex M c n = m) : S.card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ scaledShiftedCoordinate M c n j))
    (s := S) (t := (Finset.univ : Finset (Fin g → Bool))) (fun _ _ => by simp) ?_
  · simpa using h
  · intro n hn n' hn' he
    funext j
    have h1 : scaledShiftedCoordinate M c n j * scaledShiftedCoordinate M c n j = scaledShiftedCoordinate M c n' j * scaledShiftedCoordinate M c n' j := by
      have := congrFun ((hS n hn).trans (hS n' hn').symm) (diagonalSymmetricIndex j)
      simpa [shiftedProductIndex, diagonalSymmetricIndex] using this
    have h2 := congrFun he j
    simp only [decide_eq_decide] at h2
    have h3 : scaledShiftedCoordinate M c n j = scaledShiftedCoordinate M c n' j := by
      rcases mul_self_eq_mul_self_iff.1 h1 with h | h
      · exact h
      · by_cases ha : 0 ≤ scaledShiftedCoordinate M c n j
        · have hb := h2.1 ha
          omega
        · have hb : ¬ 0 ≤ scaledShiftedCoordinate M c n' j := fun hb => ha (h2.2 hb)
          omega
    simp only [scaledShiftedCoordinate] at h3
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem root_pow_eq_one (hM : 0 < M) : thetaRootOfUnity M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

private theorem discriminant_twist_root_zpow_mod_order (hM : 0 < M) (e : ℤ) :
    thetaRootOfUnity M ^ e = thetaRootOfUnity M ^ (e % ((8 * M ^ 2 : ℕ) : ℤ)).toNat := by
  have h0 : thetaRootOfUnity M ≠ 0 := Complex.exp_ne_zero _
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  conv_lhs => rw [← Int.emod_add_mul_ediv e ((8 * M ^ 2 : ℕ) : ℤ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, root_pow_eq_one hM, _root_.one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hK.ne')]

private theorem bounded_expansion_theta_derivative (hM : 0 < M) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M) :
    hasBoundedCyclotomicExpansion M 0 (2 ^ g) (Multiset.card s) (((M : ℂ) ^ Multiset.card s) • derivedThetaFunction s M c) := by
  classical
  refine ⟨(hasAdmissibleFourierExpansion.mono le_top (derived_theta_has_fourier_expansion hM s c)).smul (Subfield.mem_top _),
    ⟨fun τ => (M : ℂ) ^ Multiset.card s * weightedThetaSeries2 s M τ 0 c, fun x => by rw [pow_zero, one_mul]; rfl⟩,
    fun m => ?_⟩
  obtain ⟨S, hS, hcoeff⟩ := exists_finset_fourier_coeff_eq hM s c m
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  let k : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n =>
    ⟨(thetaTwistExponent M c n % ((8 * M ^ 2 : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (thetaTwistExponent M c n) hK
      have h2 := Int.emod_nonneg (thetaTwistExponent M c n) hK.ne'
      omega⟩
  refine ⟨fun j => ∑ n ∈ S, if k n = j then scaledTupleWeight s M c n else 0, ?_, ?_⟩
  · rw [map_smul, hcoeff, smul_eq_mul, Finset.mul_sum]
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [weightedThetaCoefficient, ← mul_assoc, pow_mul_tuple_weight_eq hM, discriminant_twist_root_zpow_mod_order hM]
  · have hT : ∀ n ∈ S, |scaledTupleWeight s M c n| ≤ (((frequencyTrace m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s :=
      fun n hn => abs_shift_weights_le_pow s c n fun j => (abs_shifted_le_trace c n j).trans (by
        rw [hS n hn]
        push_cast
        linarith [Int.self_le_toNat (frequencyTrace m)])
    have hcard := card_fiber_le_two_pow hM c m S hS
    calc ∑ j, |∑ n ∈ S, if k n = j then scaledTupleWeight s M c n else 0|
        ≤ ∑ j, ∑ n ∈ S, |if k n = j then scaledTupleWeight s M c n else 0| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |scaledTupleWeight s M c n| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ n ∈ S, (((frequencyTrace m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := Finset.sum_le_sum hT
      _ = (S.card : ℤ) * (((frequencyTrace m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ g : ℕ) : ℤ) * (((frequencyTrace m).toNat : ℤ) + 1) ^ Multiset.card s := by
          push_cast
          gcongr
          exact_mod_cast hcard

private theorem card_symmetric_index3 (g : ℕ) : Fintype.card (SymmetricIndex g) = normalizedDimensionGain g := by
  unfold normalizedDimensionGain
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private def indexMultiset : ExtendedSymmetricIndex g → Multiset (Fin g) := fun t => t.elim 0 fun p => p.1.1 ::ₘ p.1.2 ::ₘ 0

private def determinantEntry (M : ℕ) (f : Frame g M) (s t : ExtendedSymmetricIndex g) : SiegelChartAlgebra g :=
  ((M : ℂ) ^ Multiset.card (indexMultiset t)) • derivedThetaFunction (indexMultiset t) M (f s)

private theorem derivative_theta_constant_eq (hM : 0 < M) (c : ThetaCharacteristic g M) (t : ExtendedSymmetricIndex g) :
    ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M c) =
      (t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • scaleCoordinate2 g) *
        ((M : ℂ) ^ Multiset.card (indexMultiset t)) • derivedThetaFunction (indexMultiset t) M c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [thetaGenerator, Derivation.leibniz, deriv_scaleCoordinate]
  cases t with
  | none =>
    simp [scaleDeriv_derivedTheta_eq_zero, indexMultiset]
  | some p =>
    have hc : Multiset.card (p.1.1 ::ₘ p.1.2 ::ₘ (0 : Multiset (Fin g))) = 2 := by simp
    simp only [periodDeriv_derivedTheta_eq_heat, indexMultiset, Option.elim_some, hc, reduceCtorEq, ↓reduceIte,
      smul_zero, add_zero]
    rw [smul_eq_mul, mul_smul_comm, smul_mul_smul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hM')]

private theorem scaled_determinant_eq (hM : 0 < M) (f : Frame g M) :
    ((M : ℂ) ^ (2 * normalizedDimensionGain g)) • frameJacobianForm M f = scaleCoordinate2 g ^ determinantWeight g * (Matrix.of (determinantEntry M f)).det := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hn := card_symmetric_index3 g
  have hk : determinantWeight g = normalizedDimensionGain g + (2 * g + 3) := by
    simp only [determinantWeight]
    ring
  have hA : (Matrix.of fun s t : ExtendedSymmetricIndex g =>
      ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M (f s))) =
      Matrix.of fun s t => (fun t : ExtendedSymmetricIndex g => t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • scaleCoordinate2 g) t *
        Matrix.of (determinantEntry M f) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, derivative_theta_constant_eq hM]
    rfl
  have hSumEq : ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6 (fun s => thetaGenerator M (f s)) =
      ((2 * Real.pi * I / (M : ℂ) ^ 2) • scaleCoordinate2 g) ^ normalizedDimensionGain g * (Matrix.of (determinantEntry M f)).det := by
    rw [ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6, hA, det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, hn]
  have hs : (M : ℂ) ^ (2 * normalizedDimensionGain g) * ((2 * Real.pi * I) ^ normalizedDimensionGain g)⁻¹ * (2 * Real.pi * I / (M : ℂ) ^ 2) ^ normalizedDimensionGain g
      = 1 := by
    rw [div_pow, ← pow_mul]
    field_simp [Complex.two_pi_I_ne_zero]
  have key : algebraMap ℂ (SiegelChartAlgebra g) ((M : ℂ) ^ (2 * normalizedDimensionGain g)) *
      algebraMap ℂ (SiegelChartAlgebra g) ((2 * Real.pi * I) ^ normalizedDimensionGain g)⁻¹ *
      algebraMap ℂ (SiegelChartAlgebra g) (2 * Real.pi * I / (M : ℂ) ^ 2) ^ normalizedDimensionGain g = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, hs, map_one]
  rw [frameJacobianForm, normalizedJacobian, hSumEq, hn, hk]
  simp only [Algebra.smul_def]
  linear_combination (scaleCoordinate2 g ^ (normalizedDimensionGain g + (2 * g + 3)) * (Matrix.of (determinantEntry M f)).det) * key

theorem bounded_expansion_determinant (hM : 0 < M) (f : Frame g M) :
    hasBoundedCyclotomicExpansion M (determinantWeight g) (determinantHeightConst g) (determinantExponent g) (((M : ℂ) ^ (2 * normalizedDimensionGain g)) • frameJacobianForm M f) := by
  classical
  rw [scaled_determinant_eq hM f]
  have hn := card_symmetric_index3 g
  have hE : ∀ s t, hasBoundedCyclotomicExpansion M 0 (2 ^ g) 2 (determinantEntry M f s t) := fun s t =>
    (bounded_expansion_theta_derivative hM (indexMultiset t) (f s)).mono le_rfl (by cases t <;> simp [indexMultiset])
  have hP : ∀ σ : Equiv.Perm (ExtendedSymmetricIndex g), hasBoundedCyclotomicExpansion M 0 ((2 ^ normalizedDimensionGain g * 2 ^ g) ^ (normalizedDimensionGain g + 1))
      ((normalizedDimensionGain g + 1) * (2 + normalizedDimensionGain g)) (∏ i, Matrix.of (determinantEntry M f) (σ i) i) := fun σ => by
    have h := bounded_expansion_prod hM Finset.univ (fun _ => 0) (fun _ => 2 ^ g) (fun _ => 2)
      (fun i => Matrix.of (determinantEntry M f) (σ i) i) fun i _ => hE _ _
    convert h using 2 <;> simp [Finset.card_univ, Fintype.card_option, hn]
  have hD : hasBoundedCyclotomicExpansion M 0 ((normalizedDimensionGain g + 1).factorial * (2 ^ normalizedDimensionGain g * 2 ^ g) ^ (normalizedDimensionGain g + 1))
      ((normalizedDimensionGain g + 1) * (2 + normalizedDimensionGain g)) (Matrix.of (determinantEntry M f)).det := by
    rw [Matrix.det_apply]
    have h := bounded_expansion_sum Finset.univ (fun _ => (2 ^ normalizedDimensionGain g * 2 ^ g) ^ (normalizedDimensionGain g + 1))
      (fun σ : Equiv.Perm (ExtendedSymmetricIndex g) => Equiv.Perm.sign σ • ∏ i, Matrix.of (determinantEntry M f) (σ i) i)
      fun σ _ => by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
        simpa [Int.units_natAbs] using (hP σ).int_smul2 (Equiv.Perm.sign σ : ℤ)
    convert h using 2
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_option, hn]
  have h := ((bounded_expansion_scale_coordinate (g := g) hM).pow hM (determinantWeight g)).mul hM hD
  rw [hn, show 1 * determinantWeight g + 0 = determinantWeight g by ring] at h
  refine h.mono ?_ ?_
  · have h1 : 2 ^ normalizedDimensionGain g * (2 ^ normalizedDimensionGain g * 1) ^ determinantWeight g *
        ((normalizedDimensionGain g + 1).factorial * (2 ^ normalizedDimensionGain g * 2 ^ g) ^ (normalizedDimensionGain g + 1)) =
        (normalizedDimensionGain g + 1).factorial * 2 ^ (normalizedDimensionGain g + normalizedDimensionGain g * determinantWeight g + (normalizedDimensionGain g + g) * (normalizedDimensionGain g + 1)) := by
      ring
    rw [h1, determinantHeightConst]
    gcongr
    nlinarith [Nat.zero_le (normalizedDimensionGain g * determinantWeight g), Nat.zero_le (g * determinantWeight g), Nat.zero_le (normalizedDimensionGain g * g),
      Nat.zero_le (normalizedDimensionGain g * normalizedDimensionGain g)]
  · rw [determinantExponent]
    nlinarith [Nat.zero_le (normalizedDimensionGain g * determinantWeight g), Nat.zero_le (normalizedDimensionGain g * normalizedDimensionGain g)]

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
