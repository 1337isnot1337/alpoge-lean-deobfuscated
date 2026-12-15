/- Reading edition
Proves matrix cast and vectorization identities and uses tensor power estimates to bound
denominators of trace pairings on a dual lattice.
-/

import P.AdditionalResults.T.ThetaArithmeticAndTracePairingBounds

set_option autoImplicit false
noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev intMatrixToRatHom : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev ratMatrixToRealHom : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
theorem intMatrixToRat_mul (x y : Matrix ι ι ℤ) : queryKey (x * y) = queryKey x * queryKey y := intMatrixToRatHom.map_mul x y
theorem intMatrixToRat_add (x y : Matrix ι ι ℤ) : queryKey (x + y) = queryKey x + queryKey y := intMatrixToRatHom.map_add x y
theorem intMatrixToRat_neg (x : Matrix ι ι ℤ) : queryKey (-x) = -queryKey x := intMatrixToRatHom.map_neg x
theorem intMatrixToRat_one : queryKey (1 : Matrix ι ι ℤ) = 1 := intMatrixToRatHom.map_one
theorem ratMatrixToReal_mul (x y : Matrix ι ι ℚ) : realMatrix (x * y) = realMatrix x * realMatrix y := ratMatrixToRealHom.map_mul x y
omit [Fintype ι] [DecidableEq ι] in
theorem intMatrixToRat_zsmul (n : ℤ) (x : Matrix ι ι ℤ) : queryKey (n • x) = (n : ℚ) • queryKey x := by
  ext i j
  simp [queryKey]
omit [Fintype ι] [DecidableEq ι] in
theorem intMatrixToRat_injective {x y : Matrix ι ι ℤ} (h : queryKey x = queryKey y) : x = y := map_injective Int.cast_injective h
omit [Fintype ι] [DecidableEq ι] in
theorem ratMatrixToReal_injective {x y : Matrix ι ι ℚ} (h : realMatrix x = realMatrix y) : x = y := map_injective Rat.cast_injective h
omit [DecidableEq ι] in
theorem trace_intMatrixToRat (x : Matrix ι ι ℤ) : (queryKey x).trace = (x.trace : ℤ) := by simp [queryKey, Matrix.trace]
omit [DecidableEq ι] in
theorem trace_ratMatrixToReal (x : Matrix ι ι ℚ) : (realMatrix x).trace = (x.trace : ℚ) := by simp [realMatrix, Matrix.trace]
theorem blockDiagonal_mulVec_flatten {R : Type} [CommRing R] (x y : Matrix ι ι R) : rowSchedule x *ᵥ flattenMatrix y = flattenMatrix (x * y) := by
  ext ⟨i, j⟩
  simp [rowSchedule, flattenMatrix, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem cast_flatten_intMatrix (a : Matrix ι ι ℤ) : augmentedCoords (flattenMatrix a) = flattenMatrix (realMatrix (queryKey a)) := by
  ext p
  simp [augmentedCoords, flattenMatrix, realMatrix, queryKey]
theorem block_pairing_eq_rat_trace (thetaTensorPowerProperties_holds : ThetaTensorPowerProperties) (E : Matrix ι ι ℤ) (x y : Matrix ι ι ℚ) :
    logDeriv2 (rowSchedule E) (flattenMatrix (realMatrix x)) (flattenMatrix (realMatrix y)) = ((xᵀ * queryKey E * y).trace : ℚ) := by
  rw [((thetaTensorPowerProperties_holds ι E 0 0).1 _ _).1, ← trace_ratMatrixToReal, ratMatrixToReal_mul, ratMatrixToReal_mul]
  rfl
theorem nat_le_pow_of_two_le {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp n)

theorem block_quadratic_double_one_le (thetaTensorPowerProperties_holds : ThetaTensorPowerProperties) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {X : ℝ} (hE : Std E) (hIndexJ : ∀ i j, |J i j| ≤ X) :
    normSq2 (rowSchedule E) (rowSchedule J) (augmentedCoords (flattenMatrix (2 • (1 : Matrix ι ι ℤ)))) ≤ 4 * Fintype.card ι ^ 2 * X := by
  have e : realMatrix (queryKey (2 • (1 : Matrix ι ι ℤ))) = 2 • 1 := by
    change ratMatrixToRealHom (intMatrixToRatHom _) = _
    rw [map_nsmul, map_nsmul, map_one, map_one]
  rw [normSq2, cast_flatten_intMatrix, blockDiagonal_mulVec_flatten, ((thetaTensorPowerProperties_holds ι E 0 0).1 _ _).1, e]
  have : (Jᵀ * realMatrix (queryKey E)).trace ≤ Fintype.card ι ^ 2 * X := by
    simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ X fun j _ =>
      (le_abs_self _).trans ?_).trans_eq (by simp only [Finset.card_univ, nsmul_eq_mul]; ring)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hIndexJ _ _)
    simp only [realMatrix, queryKey, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 j i
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, transpose_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem e3 (P : DualPairingDenominatorBound) (thetaTensorPowerProperties_holds : ThetaTensorPowerProperties) : GeometricPointStabilizers := by
  intro ι _ _
  obtain ⟨c, P⟩ := P (ι × ι)
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, ?_⟩
  intro E J θ k _ η X C 𝒪 N' T D hE hCond hIndexJ env hPos13 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hDNonneg := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, hWLeast⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => flattenMatrix (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (thetaTensorPowerProperties_holds ι E J θ).2.2.2.1 T
    have ne : flattenMatrix (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (flattenMatrix (2 • 1)) W T' ((thetaTensorPowerProperties_holds ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨flattenMatrix a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N hPos13 => by
        obtain ⟨u, hUSpec, hu⟩ := G σ hσ N hPos13
        refine ⟨_, (thetaTensorPowerProperties_holds ι E J θ).2.2.2.2.2 N σ u hUSpec, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((blockDiagonal_mulVec_flatten u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * queryKey E * queryKey a).trace = z) →
        Dual (rowSchedule E) (𝒪.map φ) (flattenMatrix (realMatrix w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = flattenMatrix (2 • a) from rfl, cast_flatten_intMatrix, block_pairing_eq_rat_trace thetaTensorPowerProperties_holds, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.right_base_of_compatible_forms.pos (augmentedCoords (flattenMatrix (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((flattenMatrix (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := block_quadratic_double_one_le thetaTensorPowerProperties_holds hE hIndexJ
      have hBound := nat_le_pow_of_two_le p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize normSq2 (rowSchedule E) (rowSchedule J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hBound (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 hCond, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) hDNonneg, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((hWLeast _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((hWLeast _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [block_pairing_eq_rat_trace thetaTensorPowerProperties_holds] at hz
      exact ⟨z, by exact_mod_cast hz⟩

end ThetaMatrixArithmetic
