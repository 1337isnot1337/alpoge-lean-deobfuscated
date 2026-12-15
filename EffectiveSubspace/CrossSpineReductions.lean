import EffectiveSubspace.CrossSpineHelpers

/-!
# Cross-Spine Reductions for Effective Subspace

Reading edition of project 11:
- `P.M05043` (lines 64–275): single-unit minor existence (`unitFormMinorExistence_of_specs`)
- `P.M57086` (lines 15–482): two-term GCD reduction (`twoTermGcdReductionSpec`)
- `P.M70568` (lines 9–33): simultaneous integral approximation (`integerRoundingSpec`)
- `P.M59566` (lines 11–60): computability of the multi-unit explicit cutoff
  (`multiUnitExplicitCutoffComputable`)
-/

open scoped BigOperators
open Module NumberField
open RationalAbcReading

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Single-Unit Minor Existence (`P.M05043`) -/

-- Project 11 · P.M05043 · lines 64–275
theorem unitFormMinorExistence_of_specs (hMN : CofactorProportionalSpec)
    (hPair : TwoCoordHeightSpec) (hP : TwoTermGcdReductionSpec) :
    UnitFormMinorExistence minorCutoff := by
  intro N q d t u hN F _ _ hd B y hy J hyH hJ ξ hξ hDot hXi
  have hcoe : ∀ j, ((signedMaximalMinor y j : 𝓞 F) : F) =
      signedMaximalMinor (fun b i => ((y b i : 𝓞 F) : F)) j := coe_signedMaximalMinor y
  obtain ⟨μ, hμ, hCoordScale⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ hDot
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = signedMaximalMinor (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at hCoordScale
  have hCoeEqX : ∀ j, ((signedMaximalMinor y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have hXEqSmul : X = μ • ξ := funext fun j => by simp [hCoordScale j]
  have hXNeZero : X ≠ 0 := by rw [hXEqSmul]; exact smul_ne_zero hμ hξ
  have hHeightXEq : affineHeight X = affineHeight ξ := by
    rw [hXEqSmul]; exact crossSpine_affineHeight_smul ξ hμ
  obtain ⟨j₁, j₂, hj, hX1, hPairProp⟩ := hPair N F hN X hXNeZero
  have hMinorNeZero : signedMaximalMinor y j₁ ≠ 0 :=
    fun h => hX1 (by simpa [h] using (hCoeEqX j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, s, hsLe, hM0NeZero, hM0Log, hr1, hRelSecond, hBezout, hcc, hPolyWitness,
      hg, hnorm⟩ :=
    hP d F hd (signedMaximalMinor y j₁) (signedMaximalMinor y j₂) hMinorNeZero
  have hPairVecEq : (![((signedMaximalMinor y j₁ : 𝓞 F) : F), ((signedMaximalMinor y j₂ : 𝓞 F) : F)] :
      Fin 2 → F) = ![X j₁, X j₂] := by
    rw [hCoeEqX, hCoeEqX]
  obtain ⟨H, hH⟩ : ∃ H, H = affineHeight (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [hPairVecEq, ← hH] at hPolyWitness hnorm
  rw [← hH] at hPairProp
  obtain ⟨S, hS⟩ : ∃ S, S = discLogBound F d := ⟨_, rfl⟩
  rw [← hS] at hPolyWitness hnorm hg hM0Log
  have hdPos : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have hdGe1 : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := crossSpine_log_abs_discr_nonneg F
  have hLogMaxNonneg : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg (le_max_left _ _)
  have hOneLeOver : 1 ≤ integralMatrixOverhead B := by unfold integralMatrixOverhead; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold discLogBound; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hSUpper : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B := by
    rw [hS]; unfold discLogBound discLogScale integralMatrixOverhead; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log (matrixEntryHouse B)
        by linarith) h0
    linarith
  have hc : ((minorCutoff N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold minorCutoff; push_cast; ring
  rw [hc] at hJ
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at hJ
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hDSuccSqLeP : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) hDSuccSqLeP
  have hJPos : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) hOneLeOver (by norm_num)
      (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hProductLeP : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hProductLeJ : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B) *
        (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * integralMatrixOverhead B := by
      ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) *
        integralMatrixOverhead B ≤ 64 * P * integralMatrixOverhead B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * integralMatrixOverhead B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have hYNonneg : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) hJPos.le
  obtain ⟨logBound, hLogBoundDef⟩ :
      ∃ logBound : ℝ, logBound = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y := ⟨_, rfl⟩
  have hOneLeFactorial : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hLogBoundNonneg : 0 ≤ logBound := by
    rw [hLogBoundDef]; exact add_nonneg (Real.log_nonneg hOneLeFactorial) (mul_nonneg (Nat.cast_nonneg _) hYNonneg)
  have hHouseYBound : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := hyH b i
    rw [← hY] at h1
    unfold ringIntLogHouse at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have hHouseXBound : ∀ j, house (X j) ≤ Real.exp logBound := fun j => by
    rw [hX]
    refine (house_signedMaximalMinor_le _ _ hHouseYBound j).trans (le_of_eq ?_)
    rw [hLogBoundDef, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, ringIntLogHouse (signedMaximalMinor y j) ≤ logBound := fun j => by
    unfold ringIntLogHouse
    rw [hCoeEqX]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp logBound)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (hHouseXBound j))
      _ = logBound := by rw [max_eq_right (Real.one_le_exp hLogBoundNonneg), Real.log_exp]
  have hHLeLogBound : H ≤ logBound := by
    rw [hH]
    refine crossSpine_affineHeight_le_of_integral_house (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact hCoeEqX j₁ ▸ RingOfIntegers.isIntegral_coe (signedMaximalMinor y j₁)
      · show IsIntegral ℤ (X j₂)
        exact hCoeEqX j₂ ▸ RingOfIntegers.isIntegral_coe (signedMaximalMinor y j₂)
    · intro k
      fin_cases k
      · exact hHouseXBound j₁
      · exact hHouseXBound j₂
  have E2 : logBound + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hOneLeFactorial)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) = (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 hJPos.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * integralMatrixOverhead B :=
        le_mul_of_one_le_right (by positivity) hOneLeOver
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B ≤ 16 * P * integralMatrixOverhead B := by
        gcongr
      have hFacMulNonneg : 0 ≤ (N.factorial : ℝ) * integralMatrixOverhead B := by positivity
      have h7 : 0 ≤ P * integralMatrixOverhead B := mul_nonneg hP0 (by linarith)
      linarith
    rw [hLogBoundDef]
    linarith
  have hJStrictUpper : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [hHeightXEq.symm] at hXi
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le hXi hPairProp
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have hFourDSLeH : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) < H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have hSLeDiv : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ auxLargeWeightBound N q d t := by
    have : N + 1 ≤ auxLargeWeightBound N q d t := by unfold auxLargeWeightBound; omega
    exact_mod_cast this
  have hDivJMulJ : H / J * J = H := div_mul_cancel₀ H hJPos.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀],
      ringIntLogHouse x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J := fun x hx => by
    rw [mul_assoc, hDivJMulJ]
    have h1 := hPolyWitness x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have hListHeightBound : ∀ x ∈ [a, cc, s₀, t₀],
      ringIntLogHouse x ≤ (auxLargeWeightBound N q d t : ℝ) * J := fun x hx => by
    have h1 := hPolyWitness x hx
    have h2 := mul_le_mul_of_nonneg_right hwb hJPos.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 hM0NeZero) hMinorNeZero hr1
  refine ⟨j₁, j₂, s, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { jNe := hj
      shiftLe := hsLe
      m0NeZero := hM0NeZero
      m0Height := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B ≤ 16 * P * integralMatrixOverhead B := by
          gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * integralMatrixOverhead B := by positivity
        have h3 : 0 ≤ P * integralMatrixOverhead B := mul_nonneg hP0 (by linarith)
        linarith
      firstMinorEq := hr1
      combMinorEq := hRelSecond
      bezoutEq := hBezout
      gNeZero := hg0
      ccNeZero := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) = ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div hJPos]
        exact hJStrictUpper
      h_le := by rw [div_le_iff₀ hJPos]; linarith
      aHeight := hsize a (by simp)
      ccHeight := hsize cc (by simp)
      gHeight := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      s0Height := hListHeightBound s₀ (by simp)
      t0Height := hListHeightBound t₀ (by simp)
      norm := by
        rw [mul_assoc, hDivJMulJ]
        have := mul_le_mul_of_nonneg_right hdGe1 hS0
        linarith }

/-! ## House Bounds and Two-Term GCD Reduction (`P.M57086`) -/

namespace TwoTermGcdHelpers

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M57086 · lines 15–63
private theorem house_le_of_forall_infinitePlace (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

private theorem infinitePlace_le_house_of (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

private theorem infinitePlace_ringInt_le_exp (w : InfinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ Real.exp (ringIntLogHouse x) := by
  unfold ringIntLogHouse
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (infinitePlace_le_house_of w _).trans (le_max_right _ _)

private theorem ringIntLogHouse_le_of_forall_place (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : ringIntLogHouse x ≤ A := by
  unfold ringIntLogHouse
  have hh := house_le_of_forall_infinitePlace (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A

private theorem infinitePlace_add_le_add (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

private theorem infinitePlace_sub_le_add' (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
private theorem infinitePlace_natCast (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
private theorem embedding_im_eq_zero_of_isReal {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx

-- Project 11 · P.M57086 · lines 65–155
private theorem two_shifts_small_impossible (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) :
    False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have hDenPos : (0 : ℝ) < 2 * d + 2 := by positivity
  have hmEq : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have hqPos : 0 < q := div_pos hm hDenPos
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, infinitePlace_natCast]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := infinitePlace_sub_le_add' w _ _
  have hDiffGeOne : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have hmLe : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have hα'Le : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := infinitePlace_sub_le_add' w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, infinitePlace_natCast]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith

private theorem exists_shift_infinitePlace_lower (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ s : ℕ, s ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + s * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (two_shifts_small_impossible w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (two_shifts_small_impossible w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have hCardLe : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨s, hMem, hNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨s, by simpa [Nat.lt_succ_iff] using hMem, fun w => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hNotMem (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hMem, hlt⟩⟩)

private theorem infinitePlace_lower_of_weighted_sum (d : ℕ) (hd : Module.finrank ℚ F = d)
    (L : InfinitePlace F → ℝ) {h u : ℝ} (hhLeU : h ≤ u)
    (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) hd0) (sub_nonneg.2 hhLeU)]
  exact le_of_mul_le_mul_left key (by linarith)

omit [NumberField F] in
private theorem infiniteNorm_pair_eq_max (w : InfinitePlace F) (x : Fin 2 → F) :
    infiniteNorm w x = max (w (x 0)) (w (x 1)) := by
  unfold infiniteNorm
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)

-- Project 11 · P.M57086 · lines 156–254
private theorem exists_bezout_pair_bounds (d : ℕ) (hd : Module.finrank ℚ F = d)
    (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) +
          (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with hXDef
  have hXiCastNeZero : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => hXiCastNeZero (by simpa [hXDef] using congrFun h 0)
  obtain ⟨μ, hμ, hint, hScaleBound, hfin⟩ := integralPointScalingBound 2 d F hd X hX
  have hC : ((pointScalingConst d : ℕ) : ℝ) = 2 * d + 2 := by simp [pointScalingConst]
  rw [hC] at hScaleBound hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have hSmulNeZero : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have hVecNeZero : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ hXiCastNeZero h1
  have hProdFormula := NumberField.absNorm_mul_finprod_finitePlace_eq_one hVecNeZero
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with hNDef
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, finiteNorm v (μ • X) with hPDef
  have hP0 : 0 ≤ P := finprod_nonneg fun v => MinkowskiScaling.finiteNorm_nonneg' v _
  have hFinprodEq : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [hPDef]
    congr 1
    funext v
    unfold finiteNorm
    rw [← hY]
  rw [hFinprodEq] at hProdFormula
  have hNNeZero : N ≠ 0 := by
    intro h
    rw [h] at hProdFormula
    simp at hProdFormula
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 hNNeZero
  have hOneLeNCast : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNLeExp : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← hProdFormula]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have hLogNLe : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) hNLeExp
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hOneLeNCast hP0]
  have hPPos : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at hProdFormula; simp at hProdFormula)
  have hrel := relativeLogHeight_pos hSmulNeZero
  have hHeightNonneg := crossSpine_affineHeight_nonneg hX
  have hHeightSmul := crossSpine_relativeLogHeight_smul hμ hX
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hLogHeight : Real.log (relativeLogHeight (μ • X)) = d * affineHeight X := by
    rw [hHeightSmul]
    unfold affineHeight
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, infiniteNorm w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [infiniteNorm_pair_eq_max]
    rfl
  have hMaxPos : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact MinkowskiScaling.infiniteNorm_pos' w _ hSmulNeZero
  have hHeightEq : relativeLogHeight (μ • X) =
      (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult) * P := by
    unfold relativeLogHeight
    rw [hPDef]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, hLogNLe, hHeightNonneg, fun w => by
      rw [← hm]; exact hScaleBound w, ?_⟩
  have hProdPos2 : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hMaxPos w) _
  have hsplit : Real.log (relativeLogHeight (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F)))) + Real.log P := by
    rw [hHeightEq, Real.log_mul hProdPos2.ne' hPPos.ne',
      Real.log_prod (fun w _ => (pow_pos (hMaxPos w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have hLogPNonpos : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith

end TwoTermGcdHelpers

-- Project 11 · P.M57086 · lines 258–482
set_option maxHeartbeats 1000000 in
theorem twoTermGcdReductionSpec : TwoTermGcdReductionSpec := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, hLogNLe, _hHNonneg, hScaleBound, hsum⟩ :=
    TwoTermGcdHelpers.exists_bezout_pair_bounds d hd ξ₁ ξ₂ hξ
  set h := affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with hhDef
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have hSGeOne : 1 ≤ s0 := by
    have := Real.log_nonneg (MinkowskiScaling.one_le_abs_discr (K := F))
    linarith
  have hdGeOne : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : discLogBound F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [discLogBound, discLogScale]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with hCDef
  have hCPos : 0 < C := by positivity
  have hOneLeNCast : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNLeExp : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 hLogNLe
  have hXiCastNeZero : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hANeZero : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ hXiCastNeZero
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with hMDef
  have hMPos : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 hANeZero) (le_max_left _ _)
  have hALeM : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have hAPrimeLeM : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have hMUpper : ∀ w, M w ≤ Real.exp (h + C * s0) := hScaleBound
  have hLogMLower : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := TwoTermGcdHelpers.infinitePlace_lower_of_weighted_sum d hd
      (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (hMPos w) (hMUpper w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have hExpLeM : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (hMPos w)]
    exact Real.exp_le_exp.2 (hLogMLower w)
  obtain ⟨sShift, hsShiftLe, hShiftLower⟩ :=
    TwoTermGcdHelpers.exists_shift_infinitePlace_lower d hd (a : F) (a' : F) hMPos
  set cc : 𝓞 F := a' + (sShift : 𝓞 F) * a with hCCDef
  have hCCEq : (cc : F) = a' + (sShift : F) * a := by rw [hCCDef]; push_cast; ring
  have hCCLower : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by
    rw [hCCEq]; exact hShiftLower w
  have hCCPos : ∀ w : InfinitePlace F, 0 < w (cc : F) :=
    fun w => lt_of_lt_of_le (div_pos (hMPos w) hCPos) (hCCLower w)
  have hCCNeZero : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (hCCPos w)
  have hCCNeZeroInt : cc ≠ 0 := fun h => hCCNeZero (by rw [h]; simp)
  have hShiftLeR : (sShift : ℝ) ≤ d := by exact_mod_cast hsShiftLe
  have hCCUpper : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [hCCEq]
    calc w ((a' : F) + sShift * a) ≤ w (a' : F) + w ((sShift : F) * a) :=
          TwoTermGcdHelpers.infinitePlace_add_le_add w _ _
      _ = w (a' : F) + sShift * w (a : F) := by rw [map_mul, TwoTermGcdHelpers.infinitePlace_natCast]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), hALeM w, hAPrimeLeM w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * sShift, c₁, by rw [← hc, hCCDef]; ring⟩
  have hBezout : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, hBetaInt, hβ⟩ := integral_approximation_bound d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => TwoTermGcdHelpers.embedding_im_eq_zero_of_isReal hw _)
  have hK : ((approxExpConst d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [approxExpConst]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with hKEq
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, hBetaInt⟩, rfl⟩
  have hApproxLe : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, hGEq⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * sShift) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * sShift) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [hGEq]
    rw [hCCEq, ha, ha'] at hBezout
    linear_combination hBezout
  have hSDiffEq : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ hCCNeZero]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination hBezout
  have hTSumEq : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have hDExp : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hCSLe : C * s0 ≤ discLogBound F d := by rw [hS, hCDef]; nlinarith
  have hCSDLe : C * s0 + d ≤ discLogBound F d := by rw [hS, hCDef]; nlinarith
  have hKCSLe : K * s0 + d + C * s0 ≤ discLogBound F d := by rw [hS, hCDef, hKEq]; nlinarith
  have hKCSumLe : (K + C) * s0 + (2 * d + 2) ≤ discLogBound F d := by rw [hS, hCDef, hKEq]; nlinarith
  have hDCSLe : (d : ℝ) * (C * s0) ≤ discLogBound F d := by rw [hS, hCDef]; nlinarith
  have hS0 : 0 ≤ discLogBound F d := le_trans (by positivity) hCSLe
  have hA : 0 ≤ h + discLogBound F d := by linarith
  have hCCExpLe : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := hCCUpper w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul hDExp (hMUpper w) (hMPos w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have hHeightsLe : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a],
      ringIntLogHouse x ≤ h + discLogBound F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine TwoTermGcdHelpers.ringIntLogHouse_le_of_forall_place _ hA fun w => ?_
      exact (hALeM w).trans ((hMUpper w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine TwoTermGcdHelpers.ringIntLogHouse_le_of_forall_place _ hA fun w => ?_
      exact (hCCExpLe w).trans (Real.exp_le_exp.2 (by linarith))
    · refine TwoTermGcdHelpers.ringIntLogHouse_le_of_forall_place _ hA fun w => ?_
      rw [hSDiffEq, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (hApproxLe w) (hCCExpLe w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + discLogBound F d) := Real.exp_le_exp.2 (by linarith)
    · refine TwoTermGcdHelpers.ringIntLogHouse_le_of_forall_place _ hA fun w => ?_
      rw [hTSumEq]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have hProdLeE : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (hApproxLe w) ((hALeM w).trans (hMUpper w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have hNDivLe : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, TwoTermGcdHelpers.infinitePlace_natCast, div_le_iff₀ (hCCPos w)]
        have hCLeExp : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [hCDef]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul hCLeExp hNLeExp (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [hKEq, hCDef]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := hCCLower w
          rw [div_le_iff₀ hCPos] at this
          linarith [hExpLeM w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 hCPos
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) * a) :=
            TwoTermGcdHelpers.infinitePlace_sub_le_add' w _ _
        _ ≤ E + E := add_le_add hNDivLe hProdLeE
        _ ≤ Real.exp 1 * E := by
            nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + discLogBound F d) := Real.exp_le_exp.2 (by linarith)
  have hgBound : ringIntLogHouse g ≤ max (ringIntLogHouse ξ₁) (ringIntLogHouse ξ₂) + discLogBound F d := by
    set L := max (ringIntLogHouse ξ₁) (ringIntLogHouse ξ₂) with hL
    have hLNonneg : 0 ≤ L := le_trans (ringIntLogHouse_nonneg ξ₁) (le_max_left _ _)
    refine TwoTermGcdHelpers.ringIntLogHouse_le_of_forall_place _ (by linarith) fun w => ?_
    have hMuPos : 0 < w μ := w.pos_iff.2 hμ
    have hMaxLeExpL : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((TwoTermGcdHelpers.infinitePlace_ringInt_le_exp w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((TwoTermGcdHelpers.infinitePlace_ringInt_le_exp w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have hMFactor : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [hMDef, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ hMuPos.le).symm
    have hgMulMUpper : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [hMFactor, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg,
          TwoTermGcdHelpers.infinitePlace_natCast]
      rw [e]
      exact mul_le_mul hNLeExp hMaxLeExpL (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have hMLower2 : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (hExpLeM w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(hMPos w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) hgMulMUpper (Real.exp_pos _) hMLower2
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + discLogBound F d) := Real.exp_le_exp.2 (by linarith)
  have hLowerBound : (d : ℝ) * h - discLogBound F d ≤ Real.log |(Algebra.norm ℤ cc : ℝ)| := by
    have hProdEqAbsNorm : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← hProdEqAbsNorm, Real.log_prod (fun w _ => (pow_pos (hCCPos w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (hMPos w).ne' hCPos.ne']
      exact Real.log_le_log (div_pos (hMPos w) hCPos) (hCCLower w)
    have hSumMultEqD : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hSumMultEqD]
    have hLogCUpper : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos hCPos
      rw [hCDef] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ discLogBound F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left hLogCUpper (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), sShift, hsShiftLe, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, hCCNeZeroInt, hHeightsLe, hgBound, hLowerBound⟩
  · unfold integerLogHeight
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right hOneLeNCast]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + sShift * ξ₁) = (g : F) * cc := by
      rw [hCCEq, ha, ha']
      linear_combination (-((ξ₂ : F) + sShift * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring

/-! ## Simultaneous Integral Approximation (`P.M70568`) -/

-- Project 11 · P.M70568 · lines 9–33
theorem approxExpConst_le_discLogScale (d : ℕ) : approxExpConst d ≤ discLogScale d := by
  unfold approxExpConst discLogScale
  nlinarith

theorem integerRoundingSpec : IntegerRoundingSpec := by
  intro d F _ _ hd x
  obtain ⟨a, ha, haEmbedding⟩ := integral_approximation_bound d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hOneAddLogDiscrNonneg : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (approxExpConst d : ℝ) ≤ discLogScale d := by exact_mod_cast approxExpConst_le_discLogScale d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (approxExpConst d * (1 + Real.log |(discr F : ℝ)|)) := haEmbedding w
    _ ≤ Real.exp (discLogBound F d) := by
        rw [Real.exp_le_exp, discLogBound]
        exact mul_le_mul_of_nonneg_right hC hOneAddLogDiscrNonneg

/-! ## Computability of the Multi-Unit Explicit Cutoff (`P.M59566`) -/

section ComputableExplicitCutoff

variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

-- Project 11 · P.M59566 · lines 11–41
private theorem computable_discLogScale (hd : Computable d) :
    Computable fun a => discLogScale (d a) :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 16)
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
      (Primrec.nat_add.to_comp.comp hd (Computable.const 1)) (Computable.const 2))).of_eq
    fun _ => rfl

private theorem computable_minorAuxOverhead (hN : Computable N) (hd : Computable d) :
    Computable fun a => minorAuxOverhead (N a) (d a) :=
  let cadd := Primrec.nat_add.to_comp
  let cmul := Primrec.nat_mul.to_comp
  let cpow := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hd1 := cadd.comp hd (Computable.const 1)
  (cadd.comp
    (cadd.comp
      (cadd.comp
        (cadd.comp
          (cadd.comp
            (cmul.comp (Computable.const 16) (cpow.comp hd1 (Computable.const 2)))
            (cmul.comp hd1 (cpow.comp hN (Computable.const 2))))
          (cmul.comp hd1 hN))
        (cmul.comp (Computable.const 2) hN))
      hd)
    (Computable.const 3)).of_eq fun _ => rfl

private theorem computable_multiUnitArchimedeanCutoff (hN : Computable N) (hq : Computable q)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => multiUnitArchimedeanCutoff (N a) (q a) (d a) (t a) (u a) :=
  let cadd := Primrec.nat_add.to_comp
  let cmul := Primrec.nat_mul.to_comp
  (cmul.comp
    (cmul.comp
      (cmul.comp (Computable.const 8) (cadd.comp hN (Computable.const 1)))
      (cadd.comp (computable_frameScaleExponent hN hq hd ht) (Computable.const 1)))
    (computable_minorAuxOverhead hN hd)).of_eq fun _ => rfl

private theorem computable_multiUnitFinitePlaceCutoff (hN : Computable N) (hq : Computable q)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => multiUnitFinitePlaceCutoff (N a) (q a) (d a) (t a) (u a) :=
  let cadd := Primrec.nat_add.to_comp
  let cmul := Primrec.nat_mul.to_comp
  have hn := computable_frameUnitIndexCard hN hq ht
  have hg := computable_frameTotalShiftBound hN hq ht
  have hr := computable_frameMaxExponent hN ht
  (cadd.comp
    (cadd.comp
      (cmul.comp (computable_discLogScale hd)
        (cadd.comp
          (cadd.comp
            (cadd.comp
              (cadd.comp
                (cadd.comp
                  (cadd.comp (Computable.const 2) (cmul.comp hn hd))
                  (cmul.comp (cmul.comp (cadd.comp hd (Computable.const 2)) hg) hn))
                (cmul.comp (cmul.comp hg hn) hd))
              hn)
            (cmul.comp (cmul.comp hr hn) hd))
          (cmul.comp hr hd)))
      hN)
    (Computable.const 1)).of_eq fun _ => rfl

private theorem computable_minorCutoff (hN : Computable N) (hd : Computable d) (hu : Computable u) :
    Computable fun a => minorCutoff (N a) (q a) (d a) (t a) (u a) :=
  let cadd := Primrec.nat_add.to_comp
  let cmul := Primrec.nat_mul.to_comp
  let cpow := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  (cadd.comp
    (cmul.comp (Computable.const 2) (computable_factorial hN))
    (cmul.comp
      (cmul.comp (cmul.comp (Computable.const 64)
        (cpow.comp (cadd.comp hd (Computable.const 1)) (Computable.const 3)))
        (cadd.comp hu (Computable.const 1)))
      hN)).of_eq fun _ => rfl

end ComputableExplicitCutoff

-- Project 11 · P.M59566 · lines 45–60
theorem multiUnitExplicitCutoffComputable : MultiUnitExplicitCutoffComputable := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  let cadd := Primrec.nat_add.to_comp
  let cmul := Primrec.nat_mul.to_comp
  exact (cmul.comp
    (cadd.comp
      (cadd.comp
        (cadd.comp
          (cadd.comp (computable_frameTotalShiftBound hN hq ht) (computable_frameMaxExponent hN ht))
          (cmul.comp (computable_frameScaleExponent hN hq hd ht) hd))
        hd)
      (Computable.const 4))
    (cadd.comp
      (cadd.comp
        (cadd.comp
          (computable_multiUnitArchimedeanCutoff (u := fun p => p.2.2.2.2) hN hq hd ht)
          (computable_multiUnitFinitePlaceCutoff (u := fun p => p.2.2.2.2) hN hq hd ht))
        (computable_minorCutoff (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu))
      (Computable.const 1))).of_eq fun _ => rfl

end EffectiveSubspaceReading
