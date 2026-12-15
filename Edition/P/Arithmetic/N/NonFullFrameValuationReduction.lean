/- Reading edition
Combines lexicographic valuation comparisons, estimates for derivations and symmetries of
four coordinates to establish the frame reduction for the non-full dichotomy.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace frame_reduction_non_full_dichotomy

theorem eq_coe_of_add_dim_neg_valuation_order {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [size2, secondaryOrder]

theorem eq_of_dim_eq_of_valuation_order_eq7 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ') (ho : secondaryOrder γ = secondaryOrder γ') :
    γ = γ' := by
  rw [eq_coe_of_add_dim_neg_valuation_order h, eq_coe_of_add_dim_neg_valuation_order h', hl, ho]

theorem le_iff_valuation_order_ge_of_dim_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ') :
    γ ≤ γ' ↔ secondaryOrder γ' ≤ secondaryOrder γ := by
  have e : γ ≤ γ' ↔ toLex (size2 γ, -secondaryOrder γ) ≤ toLex (size2 γ', -secondaryOrder γ') := by
    conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order h, eq_coe_of_add_dim_neg_valuation_order h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem derivation_bound_at_prime {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (g : F) (h : ∀ d, 0 ≤ secondaryOrder (S.w d g)) (d : S.Dir) :
    secondaryOrder (S.w d g) = 0 := by
  by_contra hNonzero
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm hNonzero)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem derivation_order_at_prime {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  exact eq_of_dim_eq_of_valuation_order_eq7 (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d c, S.real2])

theorem derivation_value_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, derivation_order_at_prime S d, ← e]
  exact_mod_cast S.small

theorem exists_frame_of_choice (hCBound : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : F)
    (hz : ζ ^ 8 = -1) (hs : NondegenerateSolution D a) (d : S.Dir) (q : Fin 3 × Bool) :
    NondegenerateSolution D (selectedColumn a ζ q) ∧ (IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ q) →
      selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ = primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a ζ q) ∧
      selectedSecondaryBound D (S.w d) (S.δ d) a ζ = secondaryBound D (S.w d) (S.δ d) (selectedColumn a ζ q) ∧
      ∀ q', IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ q') → q'.1 = q.1) :=
  hCBound K F D (S.w d) (S.δ d) a ζ (derivation_value_comparison S d) (S.ap d) hz hs q

theorem derivation_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ} (hDataZ : AdmissiblePairBounds D w δ b X)
    (hF : ¬ ValuationAdmissibility D w δ b X) : o097893 w b ≠ pairMaxRatio w b ^ 8 ∧ w (weightedSymbol D δ b) ≠ X :=
  ⟨fun h => hF ⟨hDataZ, Or.inl h⟩, fun h => hF ⟨hDataZ, Or.inr h⟩⟩

def derivationScale {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (derivativeBracket D c 1 0 / (c 0 * c 1)) * (c 0 / c 1) ^ 8 * (c 1 / c 3) ^ 4

def normalizedDerivationScale {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (derivativeBracket D c 3 2 / (c 2 * c 3)) * (c 2 / c 3) ^ 8 / (c 1 / c 3) ^ 4

theorem normalized_derivation_scale_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h2 : primaryBoundSquared D w δ c = X ^ 2)
    (hA : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2) (hnb : o097893 w c < e721402 w c ^ 8)
    (hE : w (weightedSymbol D δ c) ^ 2 < X ^ 2) : p531163 D w c = X ^ 2 := by
  unfold primaryBoundSquared at h2
  rw [ite_cond_eq_true _ _ (eq_true hnb)] at h2
  have hle : p531163 D w c ≤ X ^ 2 := by
    rw [← h2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases lt_or_ge (p531163 D w c) (X ^ 2) with hlt | hControl4
  · have h := max_lt (max_lt hA hlt) hE
    rw [h2] at h
    exact absurd h (lt_irrefl _)
  · exact le_antisymm hle hControl4

theorem lt_of_le_small_mul {t t2 X : Γ} (h2 : t2 < 1) (hX : X ≠ 0) (ht : t ≤ t2 * X) :
    t ^ 2 < X ^ 2 := by
  have h1 : t2 * X < X := by
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
    simpa using this
  exact pow_lt_pow_left₀ (lt_of_le_of_lt ht h1) zero_le two_ne_zero

theorem derivation_scale_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hd : primaryBoundSquared D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    secondaryBound D w δ c = o153732 D w c * f670928 D w c := by
  simp only [secondaryBound, hd, ↓reduceIte]

namespace dyadic_frame_reduction

theorem dyadic_bound_for_b {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (h2 : w 2 < 1) (hw : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  have hB : w B ≤ 1 := by
    by_contra h
    push_neg at h
    have hMulLe33 : w 1 < w (B ^ 8) := by
      rw [Valuation.map_one, Valuation.map_pow]; exact one_lt_pow₀ h (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hMulLe33, Valuation.map_pow] at hw
    exact absurd hw (not_lt.mpr (one_lt_pow₀ h (by norm_num)).le)
  have hBi : B ∈ w.integer := (Valuation.mem_integer_iff w B).mpr hB
  have t : ∀ (n : ℤ) (k : ℕ), (n : F) * B ^ k ∈ w.integer := fun n k =>
    mul_mem (intCast_mem _ n) (pow_mem hBi k)
  have hP : ((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 + ((14 : ℤ) : F) * B ^ 2 +
      ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 + ((-28 : ℤ) : F) * B ^ 5 +
      ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7 ∈ w.integer :=
    add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (t _ _) (t _ _)) (t _ _))
      (t _ _)) (t _ _)) (t _ _)) (t _ _)) (t _ _)
  rw [Valuation.mem_integer_iff] at hP
  have key : (B - 1) ^ 8 = (B ^ 8 - 1) + 2 * (((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 +
      ((14 : ℤ) : F) * B ^ 2 + ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 +
      ((-28 : ℤ) : F) * B ^ 5 + ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7) := by
    push_cast; ring
  have hMulLe33 : w ((B - 1) ^ 8) < 1 := by
    rw [key]
    refine Valuation.map_add_lt w hw ?_
    rw [Valuation.map_mul]
    calc w 2 * _ ≤ w 2 * 1 := mul_le_mul_right hP _
      _ < 1 := by rw [mul_one]; exact h2
  rw [Valuation.map_pow] at hMulLe33
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp hMulLe33

theorem derivation_bound_char_zero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1) :
    (B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b) =
      (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * (D b / b) := by
  have hβ : B ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]; exact (map_ne_zero _).mpr two_ne_zero
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
      smul_eq_mul]
    push_cast; ring
  unfold symbol
  rw [hD]
  field_simp
  ring

theorem frame_scale_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hHeightEstimates : DyadicOcticApproximationBounds)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1)
    (hw : w (B ^ 8 - 1) < 1) :
    w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b)) ≤
      w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) := by
  rw [derivation_bound_char_zero D δ B b hB hb h1, Valuation.map_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_right
    ((hHeightEstimates K F w δ h2 hap).2 B (dyadic_bound_for_b w B h2 hw)) _)

theorem derivation_error_bound2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem approximation_value_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ x / x - δ y / y - δ (x / y) / (x / y)) ≤ w 2 := by
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy, ← map_mul, div_mul_cancel₀ x hy] at h
  have e : δ x / x - δ y / y - δ (x / y) / (x / y) =
      (δ x - x / y * δ y - y * δ (x / y)) / x := by
    field_simp
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hwx)]
  simpa using h

theorem valuation_bound_of_two_errors {F : Type} [Field F] (w : Valuation F Γ) (s x y e f : F)
    (he : w e ≤ w 2) (hf : w f ≤ w 2) :
    w (4 * s + 4 * (x * e - f * y)) ≤ max (w (4 * s)) (w 8 * max (w x) (w y)) := by
  refine le_trans (Valuation.map_add w _ _) (max_le_max le_rfl ?_)
  have hMulLe33 : (8 : F) = 4 * 2 := by norm_num
  rw [map_mul, hMulLe33, map_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact le_trans (mul_le_mul_left he _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hf _) (mul_le_mul_right (le_max_right _ _) _)

theorem frame_error_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    w (m768693 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (m768693 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have hMAux := derivation_error_bound2 D (c 2) (c 3) h2 h3
  have hDistBound5 := derivation_error_bound2 D (c 1) (c 3) h1 h3
  have dA := derivation_error_bound2 D (c 0) (c 1) h0 h1
  have eB := approximation_value_bound w δ hap (c 2) (c 3) h2 h3
  have hIdentity5 := approximation_value_bound w δ hap (c 1) (c 3) h1 h3
  have eA := approximation_value_bound w δ hap (c 0) (c 1) h0 h1
  have hB : c 2 / c 3 ≠ 0 := div_ne_zero h2 h3
  have hb : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have DerivationBasis : D (c 2 / c 3) = c 2 / c 3 * (D (c 2) / c 2 - D (c 3) / c 3) := by
    rw [← hMAux]; field_simp
  have hScaled3 : D (c 1 / c 3) = c 1 / c 3 * (D (c 1) / c 1 - D (c 3) / c 3) := by
    rw [← hDistBound5]; field_simp
  have weightBound : D (c 0 / c 1) = c 0 / c 1 * (D (c 0) / c 0 - D (c 1) / c 1) := by
    rw [← dA]; field_simp
  constructor
  · have e : m768693 D δ c 0 = c 1 * c 2 * c 3 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 2) / c 2 - δ (c 3) / c 3 -
          δ (c 2 / c 3) / (c 2 / c 3)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 2 / c 3) / (c 2 / c 3)))) := by
      unfold m768693 deletedRowDerivativeMinor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [DerivationBasis, hScaled3]
      generalize δ (c 2 / c 3) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, map_mul]
    exact mul_le_mul_right (valuation_bound_of_two_errors w _ _ _ _ _ eB hIdentity5) _
  · have e : m768693 D δ c 2 = -(c 0 * c 1 * c 3 * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 0) / c 0 - δ (c 1) / c 1 -
          δ (c 0 / c 1) / (c 0 / c 1)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 0 / c 1) / (c 0 / c 1))))) := by
      unfold m768693 deletedRowDerivativeMinor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [weightBound, hScaled3]
      generalize δ (c 0 / c 1) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_mul_right (valuation_bound_of_two_errors w _ _ _ _ _ eA hIdentity5) _

theorem mul_le_of_le_max_four {E x a b c d R : Γ} (h : x ≤ max a (max b (max c d)))
    (ha : (E * a) ^ 2 ≤ R) (hb : (E * b) ^ 2 ≤ R) (hc : (E * c) ^ 2 ≤ R)
    (hd : (E * d) ^ 2 ≤ R) : (E * x) ^ 2 ≤ R := by
  have key : ∀ t, x ≤ t → (E * t) ^ 2 ≤ R → (E * x) ^ 2 ≤ R := fun t hx ht =>
    le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left hx zero_le) 2) ht
  rcases le_max_iff.mp h with h' | h'
  · exact key _ h' ha
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hb
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hc
  · exact key _ h' hd

theorem derivation_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNonzero : ∀ k, c k ≠ 0) (i j : Fin 4) :
    D (c i / c j) / (c i / c j) = derivativeBracket D c j i / (c i * c j) := by
  rw [Derivation.leibniz_div, derivativeBracket]
  simp only [smul_eq_mul]
  field_simp [hNonzero i, hNonzero j]

theorem frame_max_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (hMin2 : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (m768693 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (m768693 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hc : ∀ k, w (c k) = n746359 w c) (hnb : o097893 w c < 1)
    (hla : w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2) :
    (f670928 D w c * normalizedCubicMinor D w δ c 0) ^ 2 ≤
      max (max (w (weightedSymbol D δ c) ^ 2) (p531163 D w c)) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have hNonzero := hs.ne
  have hNBound : n746359 w c ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hpBound : ∀ n : ℕ, 0 < n746359 w c ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n hNBound)
  have hem : e721402 w c = 1 := by rw [e721402, hc 0, hc 1, max_self, div_self hNBound]
  have hsup : ∀ i j, w (derivativeBracket D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hLogDerivRatio2 : ∀ i j, w (D (c i / c j) / (c i / c j)) = w (derivativeBracket D c j i) / n746359 w c ^ 2 := by
    intro i j
    rw [derivation_max_bound D c hNonzero, map_div₀, map_mul, hc i, hc j, ← sq]
  have h31 : derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 := by simp only [derivativeBracket]; ring
  have hdb : w (D (c 1 / c 3) / (c 1 / c 3)) = f670928 D w c := by
    rw [hLogDerivRatio2, h31, Valuation.map_neg, hla, mul_div_cancel_right₀ _ (pow_ne_zero 2 hNBound)]
  have hBBound2 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ f670928 D w c := by
    rw [hLogDerivRatio2, div_le_iff₀ (hpBound 2)]; exact hsup 3 2
  have hB1 : w (c 2 / c 3) = 1 := by rw [map_div₀, hc 2, hc 3, div_self hNBound]
  have hb1 : w (c 1 / c 3) = 1 := by rw [map_div₀, hc 1, hc 3, div_self hNBound]
  have hB0 : c 2 / c 3 ≠ 0 := div_ne_zero (hNonzero 2) (hNonzero 3)
  have hNonneg6 : c 1 / c 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hBetaEq : octicDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
    have e := hs.eq
    rw [div_pow, div_sub_one (pow_ne_zero 8 (hNonzero 3))]
    unfold octicDifference
    congr 1
    linear_combination e
  have hOffNe : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hUnitRatioEq : w ((c 2 / c 3) ^ 8 - 1) = o097893 w c := by
    rw [← hBetaEq, map_div₀, map_pow, hc 3]; rfl
  have hBetaLe : (c 2 / c 3) ^ 8 ≠ 1 := by
    intro h
    apply hOffNe
    have h0 : octicDifference c / c 3 ^ 8 = 0 := by rw [hBetaEq, h, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 8 (hNonzero 3))
  have hy := hsym _ _ hB0 hNonneg6 hBetaLe (hUnitRatioEq ▸ hnb)
  rw [hdb, hUnitRatioEq] at hy
  obtain ⟨x, hx⟩ : ∃ x, x = ((c 2 / c 3) ^ 8 - 1) / 2 *
      symbol D δ ((c 2 / c 3) ^ 8 - 1) (c 1 / c 3) := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (c 2 / c 3) ^ 4 - 1 := ⟨_, rfl⟩
  rw [← hx, ← hy', ← hq] at hy
  have hwy : w y = w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) := by
    rw [hy', show 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) =
      (c 2 / c 3) ^ 8 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) by ring, map_mul, map_pow, hB1,
      one_pow, one_mul]
  have hwz : w (q * (D (c 1 / c 3) / (c 1 / c 3))) = w q * f670928 D w c := by rw [map_mul, hdb]
  have hValLe : w y ≤ max (w x) (max (w (q * (D (c 1 / c 3) / (c 1 / c 3))))
      (w (x - y - q * (D (c 1 / c 3) / (c 1 / c 3))))) := by
    set z := q * (D (c 1 / c 3) / (c 1 / c 3))
    have e : y = x - (x - y - z) - z := by ring
    have h1 := w.map_sub (x - (x - y - z)) z
    have h2 := w.map_sub x (x - y - z)
    rw [← e] at h1
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_right _ _)))) (le_max_of_le_right (le_max_left _ _)))
  have hSymbolBound : w (weightedSymbol D δ c) = f670928 D w c * w x := by
    have e : weightedSymbol D δ c = lam D c * x * (c 3 ^ 4 / c 1 ^ 4) := by
      rw [weightedSymbol, hBetaEq, hx, ← hBetaEq]
      by_cases hPow20 : (2 : F) = 0
      · simp [hPow20]
      · field_simp [hNonzero 1, hNonzero 3]
    have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
      rw [lam, derivation_max_bound D c hNonzero]
    rw [e, map_mul, map_mul, hl, hdb, map_div₀, map_pow, map_pow, hc 1, hc 3,
      div_self (pow_ne_zero 4 hNBound), mul_one]
  have hFourth4 : w 4 = w 2 ^ 2 := by
    rw [sq, ← map_mul]; norm_num
  have hFourLeTwo : w 4 ≤ w 2 := by
    rw [hFourth4, sq]; exact (mul_le_mul_of_nonneg_left h2.le zero_le).trans (mul_one _).le
  have hFourLeOne2 : w 4 ≤ 1 := hFourLeTwo.trans h2.le
  have hEighthPower : w 8 ≤ w 2 := by
    have e : w 8 = w 2 * w 4 := by rw [← map_mul]; norm_num
    rw [e]; exact (mul_le_mul_of_nonneg_left hFourLeOne2 zero_le).trans (mul_one _).le
  have hLeOne2 : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 :=
    (w.map_sub _ _).trans (max_le (by rw [map_pow, hB1, one_pow]) w.map_one.le)
  have hPowTwentyTwo : w (2 * ((c 2 / c 3) ^ 2 - 1)) ≤ w 2 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hLeOne2 zero_le).trans (mul_one _).le
  have hS : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) ≤
      max (w x) (max (w q * f670928 D w c) (max (w 2 * f670928 D w c) (o097893 w c * f670928 D w c))) := by
    rw [← hwy]
    refine le_trans hValLe (max_le (le_max_left _ _) (max_le ?_ ?_))
    · rw [hwz]; exact le_max_of_le_right (le_max_left _ _)
    · refine le_trans hy ?_
      have hm : max (w (2 * ((c 2 / c 3) ^ 2 - 1))) (max (w 4) (o097893 w c)) ≤ max (w 2) (o097893 w c) :=
        max_le (le_max_of_le_left hPowTwentyTwo) (max_le (le_max_of_le_left hFourLeTwo) (le_max_right _ _))
      rcases le_max_iff.mp hm with h' | h'
      · calc _ ≤ f670928 D w c * w 2 := mul_le_mul_of_nonneg_left h' zero_le
          _ = w 2 * f670928 D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · calc _ ≤ f670928 D w c * o097893 w c := mul_le_mul_of_nonneg_left h' zero_le
          _ = o097893 w c * f670928 D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hmn : normalizedCubicMinor D w δ c 0 ≤ max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3))) (w 8 * f670928 D w c) := by
    have hm := (hMin2 c hNonzero).1
    rw [normalizedCubicMinor, div_le_iff₀ (hpBound 3)]
    calc w (m768693 D δ c 0) ≤ _ := hm
      _ = max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
          (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) *
          n746359 w c ^ 3 := by
        rw [map_mul, map_mul, hc 1, hc 2, hc 3, mul_comm]; congr 1; rw [pow_three, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (max_le_max le_rfl
          (mul_le_mul_of_nonneg_left (max_le hdb.le hBBound2) zero_le)) zero_le
  have hmn' : normalizedCubicMinor D w δ c 0 ≤
      max (w x) (max (w q * f670928 D w c) (max (w 2 * f670928 D w c) (o097893 w c * f670928 D w c))) :=
    hmn.trans (max_le hS (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (mul_le_mul_of_nonneg_right hEighthPower zero_le)))))
  have hpos : p531163 D w c = f670928 D w c ^ 4 * o097893 w c ^ 2 / max (o097893 w c) (w 4) := by
    rw [p531163, hem]; simp only [one_pow, one_mul, mul_one]
  have hONe : o097893 w c ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hOffNe) (pow_ne_zero 8 hNBound)
  have hMaxNonzero : 0 < max (o097893 w c) (w 4) := lt_of_lt_of_le (zero_lt_iff.mpr hONe) (le_max_left _ _)
  have hNegVal : max (o097893 w c) (w 4) ≤ 1 := max_le hnb.le hFourLeOne2
  refine mul_le_of_le_max_four hmn' ?_ ?_ ?_ ?_
  · rw [← hSymbolBound]; exact le_max_of_le_left (le_max_left _ _)
  · rcases le_or_gt (w q) (w 2) with hTwoLe7 | hTwoLe7
    · refine le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hTwoLe7 zero_le) zero_le) 2) ?_
      refine le_max_of_le_right (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hqScale : w (q + 2) = w q := w.map_add_eq_of_lt_left hTwoLe7
      have hqb : o097893 w c = w q ^ 2 := by
        rw [← hUnitRatioEq, show (c 2 / c 3) ^ 8 - 1 = q * (q + 2) by rw [hq]; ring, map_mul, hqScale, sq]
      have h4 : w 4 < o097893 w c := by rw [hFourth4, hqb]; exact pow_lt_pow_left₀ hTwoLe7 zero_le two_ne_zero
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hpos, max_eq_left h4.le, hqb, eq_div_iff (pow_ne_zero 2 (zero_le.trans_lt hTwoLe7).ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_right (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, le_div_iff₀ hMaxNonzero]
    calc _ ≤ (f670928 D w c * (o097893 w c * f670928 D w c)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hNegVal zero_le
      _ = _ := by simp only [mul_one, pow_succ, pow_zero, one_mul]; ac_rfl

theorem dyadic_approximation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (h d : F) (hh : w (δ h - d) ≤ w 2 * w h) :
    w (δ (h ^ 2) - 2 * h * d) ≤ w 2 * w h ^ 2 := by
  have e : δ (h ^ 2) - 2 * h * d = (δ (h * h) - h * δ h - h * δ h) + 2 * h * (δ h - d) := by
    rw [pow_two]; ring
  rw [e]
  apply Valuation.map_add_le
  · have hm := hap.mul h h
    push_cast at hm
    rw [pow_two]; exact hm
  · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
    calc w 2 * w h * w (δ h - d) ≤ w 2 * w h * (w 2 * w h) := mul_le_mul_right hh _
      _ = w 2 * (w h * w h) * w 2 := by simp only [mul_comm, mul_left_comm]
      _ ≤ w 2 * (w h * w h) := mul_le_of_le_one_right' h2.le

theorem dyadic_approximation_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (b : F) :
    w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 := by
  have s1 := dyadic_approximation_bound w δ h2 hap b (δ b) (by simp)
  have s2 := dyadic_approximation_bound w δ h2 hap (b ^ 2) (2 * b * δ b) (by
    rw [Valuation.map_pow]; exact s1)
  have hSumEstimate3 := dyadic_approximation_bound w δ h2 hap (b ^ 4) (2 * b ^ 2 * (2 * b * δ b)) (by
    have e1 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [e1, Valuation.map_pow w (b ^ 2) 2]; exact s2)
  have e2 : (8 : F) * b ^ 7 * δ b = 2 * b ^ 4 * (2 * b ^ 2 * (2 * b * δ b)) := by ring
  have e3 : b ^ 8 = (b ^ 4) ^ 2 := by ring
  have hEstimate12 : w b ^ 8 = w (b ^ 4) ^ 2 := by rw [Valuation.map_pow, ← pow_mul]
  rw [hEstimate12, e2, e3]
  exact hSumEstimate3

theorem derivation_dyadic_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (al b : F) (haLe4 : al ≠ 0) (hb : b ≠ 0) :
    w (symbol D δ (b ^ 8 * al) b - symbol D δ al b) ≤ w 2 * w (D b / b) := by
  have key : symbol D δ (b ^ 8 * al) b - symbol D δ al b =
      (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) / b ^ 8 / al * (D b / b) := by
    simp only [symbol, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    generalize δ (b ^ 8 * al) = d1
    generalize δ al = d2
    generalize δ b = d3
    generalize D b = twice_combined_width_bound
    generalize D al = combined_cost_le_second_height
    field_simp
    ring
  have hE : w (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) ≤
      w 2 * (w b ^ 8 * w al) := by
    have e : δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b) =
        (δ (b ^ 8 * al) - b ^ 8 * δ al - al * δ (b ^ 8)) + al * (δ (b ^ 8) - 8 * b ^ 7 * δ b) := by
      ring
    rw [e]
    apply Valuation.map_add_le
    · have hm := hap.mul (b ^ 8) al
      push_cast at hm
      rwa [Valuation.map_pow] at hm
    · rw [Valuation.map_mul]
      calc w al * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w al * (w 2 * w b ^ 8) :=
            mul_le_mul_right (dyadic_approximation_error w δ h2 hap b) _
        _ = w 2 * (w b ^ 8 * w al) := by simp only [mul_comm, mul_left_comm]
  have hbEightVal : w b ^ 8 * w al ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hb))
      ((Valuation.ne_zero_iff w).mpr haLe4)
  rw [key, Valuation.map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_pow]
  apply mul_le_mul_left
  rw [div_div, div_le_iff₀ (zero_lt_iff.mpr hbEightVal)]
  exact hE

theorem combine_dyadic_scale_bounds {M L S normalizedCubicMinor Y p2 t2 zilber_pink_of_orthogonal_to_both t8 a x hFrame10 hcLe3 : Γ}
    (hmn : normalizedCubicMinor ≤ M ^ 2 * max hcLe3 (t8 * max L hFrame10)) (hAAux6 : hFrame10 ≤ L)
    (hsA : hcLe3 ≤ max S (L * max t2 (max a x))) (hMulLe33 : t8 ≤ t2) (hY : Y = M ^ 4 * L * S)
    (hp : zilber_pink_of_orthogonal_to_both < a → p2 = (M * (M * L)) ^ 4 * a) (hx : x ≤ t2 ∨ a = x ^ 2) (ha : a ≤ 1)
    (h4 : zilber_pink_of_orthogonal_to_both = t2 ^ 2) :
    (M * (M * L) * normalizedCubicMinor) ^ 2 ≤ max (max (Y ^ 2) p2) ((t2 * (M * (M * L)) ^ 2) ^ 2) := by
  have hX : max hcLe3 (t8 * max L hFrame10) ≤ max S (L * max t2 (max a x)) := by
    refine max_le hsA (le_trans ?_ (le_max_right _ _))
    rw [max_eq_left hAAux6, mul_comm]
    exact mul_le_mul_right (le_trans hMulLe33 (le_max_left _ _)) _
  have h1 : M * (M * L) * normalizedCubicMinor ≤ max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
    calc M * (M * L) * normalizedCubicMinor ≤ M * (M * L) * (M ^ 2 * max S (L * max t2 (max a x))) :=
          mul_le_mul_right (le_trans hmn (mul_le_mul_right hX _)) _
      _ = max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
        rw [mul_max, mul_max, hY]
        congr 1
        all_goals
          (simp only [pow_succ, pow_zero, one_mul]
           try simp only [mul_comm, mul_left_comm, mul_assoc])
  have h2' : (M * (M * L) * normalizedCubicMinor) ^ 2 ≤
      max (Y ^ 2) (((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2) := by
    rcases le_total Y ((M * (M * L)) ^ 2 * max t2 (max a x)) with h | h
    · rw [max_eq_right h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_right _ _)
    · rw [max_eq_left h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_left _ _)
  have haLe : a ^ 2 ≤ a := by rw [pow_two]; exact mul_le_of_le_one_right' ha
  have hc : max t2 (max a x) ^ 2 ≤ t2 ^ 2 ∨ (zilber_pink_of_orthogonal_to_both < a ∧ max t2 (max a x) ^ 2 ≤ a) := by
    rcases le_or_gt a zilber_pink_of_orthogonal_to_both with hat | hat
    · left
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact le_trans haLe (h4 ▸ hat)
      · rcases hx with hx | hx
        · exact pow_le_pow_left₀ zero_le hx 2
        · rw [← hx]; exact h4 ▸ hat
    · right
      refine ⟨hat, ?_⟩
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      · exact (h4 ▸ hat).le
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact haLe
      · rcases hx with hx | hx
        · exact le_trans (pow_le_pow_left₀ zero_le hx 2) (h4 ▸ hat).le
        · exact hx.symm.le
  have e2 : ((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2 =
      (M * (M * L)) ^ 4 * max t2 (max a x) ^ 2 := by
    rw [mul_pow, ← pow_mul]
  refine le_trans h2' (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
  rw [e2]
  rcases hc with h | ⟨hlt, h⟩
  · refine le_trans ?_ (le_max_right _ _)
    have e3 : (t2 * (M * (M * L)) ^ 2) ^ 2 = (M * (M * L)) ^ 4 * t2 ^ 2 := by
      rw [mul_pow, mul_comm, ← pow_mul]
    rw [e3]
    exact mul_le_mul_right h _
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hp hlt]
    exact mul_le_mul_right h _

theorem scale_bound_of_product_le {M L a zilber_pink_of_orthogonal_to_both : Γ} (hM : M ≠ 0) (ha : a ≠ 0) (h : zilber_pink_of_orthogonal_to_both ≤ a) :
    (M * L) ^ 4 * (M ^ 8 * a) ^ 2 / (M ^ 4 * max (M ^ 8 * a) (zilber_pink_of_orthogonal_to_both * M ^ 8)) =
      (M * (M * L)) ^ 4 * a := by
  have hMaxBound : max (M ^ 8 * a) (zilber_pink_of_orthogonal_to_both * M ^ 8) = M ^ 8 * a :=
    max_eq_left (by rw [mul_comm]; exact mul_le_mul_right h _)
  have hn : M ^ 8 * a ≠ 0 := mul_ne_zero (pow_ne_zero 8 hM) ha
  rw [hMaxBound, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hM) hn)]
  have hProduct4 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
  rw [pow_two, hProduct4, mul_pow M (M * L)]
  generalize M ^ 4 = P
  generalize (M * L) ^ 4 = X
  simp only [mul_comm, mul_left_comm]

theorem frame_dyadic_scale_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (hMin2 : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (m768693 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (m768693 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hCZeroLeOne : w (c 0) = w (c 1)) (hcBound3 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hnb : o097893 w c < e721402 w c ^ 8) (hpn : normalizedFirstMinor D w c ≤ e721402 w c * f670928 D w c)
    (hla : w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2) :
    (e721402 w c * f670928 D w c * normalizedCubicMinor D w δ c 2) ^ 2 ≤
      max (max (w (weightedSymbol D δ c) ^ 2) (p531163 D w c)) ((w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) := by
  have hNonzero := hs.ne
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hNonzero k)
  have hNBound : n746359 w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hMN : w (c 1) = e721402 w c * n746359 w c := by
    unfold e721402; rw [hCZeroLeOne, max_self, div_mul_cancel₀ _ hNBound]
  have hMBound : e721402 w c ≠ 0 := by intro h; apply hw 1; rw [hMN, h, zero_mul]
  have hNormSq : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hWeightAux4 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr hNormSq
  have hNonneg : c 0 / c 1 ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 1)
  have hNonneg6 : c 1 / c 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hEighthPower2 : (c 0 / c 1) ^ 8 ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ (hNonzero 1))]; exact hs.off.1
  have hα0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hEighthPower2
  have hbe : octicDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := hNonzero 1
    unfold octicDifference; field_simp; try ring
  have hβ : octicDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := hNonzero 1; have := hNonzero 3
    unfold octicDifference; field_simp; try ring
  have hLamBound : D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
    have := hNonzero 1; have := hNonzero 3
    unfold lam derivativeBracket; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have hLogDerivEq3 : D (c 0 / c 1) / (c 0 / c 1) = derivativeBracket D c 1 0 / (c 0 * c 1) := by
    have := hNonzero 0; have := hNonzero 1
    unfold derivativeBracket; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have hSymbolBound : weightedSymbol D δ c = (c 1 / c 3) ^ 4 * (D (c 1 / c 3) / (c 1 / c 3)) *
      (((c 0 / c 1) ^ 8 - 1) / 2 *
        symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)) := by
    unfold weightedSymbol
    rw [hβ, hLamBound]
    generalize symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) = s
    generalize lam D c = l
    have := hNonzero 0; have := hNonzero 1; have := hNonzero 3
    unfold octicDifference; field_simp; try ring
  have hC31Ne : w (derivativeBracket D c 3 1) = w (derivativeBracket D c 1 3) := by
    rw [show derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 by unfold derivativeBracket; ring, Valuation.map_neg]
  have hComboSymm : w (derivativeBracket D c 1 0) = w (derivativeBracket D c 0 1) := by
    rw [show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by unfold derivativeBracket; ring, Valuation.map_neg]
  have hwb : w (c 1 / c 3) = e721402 w c := by
    rw [Valuation.map_div, hMN, hc3, mul_div_cancel_right₀ _ hNBound]
  have hODecomp : o097893 w c = e721402 w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    unfold o097893
    rw [hbe, Valuation.map_mul, Valuation.map_pow, hMN, mul_pow, div_eq_iff (pow_ne_zero 8 hNBound)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hA7 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    rw [hODecomp] at hnb
    by_contra hc
    exact absurd hnb (not_lt.mpr (le_mul_of_one_le_right' (not_lt.mp hc)))
  have hTLe4 : f670928 D w c = e721402 w c * w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [hLamBound]; unfold lam
    rw [Valuation.map_div, Valuation.map_mul, hC31Ne, hla, hMN, hc3, ← mul_div_assoc, eq_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero hMBound hNBound) hNBound), pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hAAux6 : w (D (c 0 / c 1) / (c 0 / c 1)) ≤ w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [hLogDerivEq3, Valuation.map_div, Valuation.map_mul, hComboSymm,
      div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero (hw 0) (hw 1)))]
    unfold normalizedFirstMinor at hpn
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hNBound)), hTLe4] at hpn
    refine le_trans hpn (le_of_eq ?_)
    rw [hCZeroLeOne, hMN, pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmn : normalizedCubicMinor D w δ c 2 ≤ e721402 w c ^ 2 * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
      (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
    unfold normalizedCubicMinor
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hNBound))]
    refine le_trans (hMin2 c hNonzero).2 (le_of_eq ?_)
    rw [Valuation.map_mul, Valuation.map_mul, hCZeroLeOne, hMN, hc3]
    simp only [pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hUpper4 : w (c 0 / c 1) = 1 := by rw [Valuation.map_div, hCZeroLeOne, div_self (hw 1)]
  have hRatioPowVal : w ((c 0 / c 1) ^ 8) = 1 := by rw [Valuation.map_pow, hUpper4, one_pow]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, pow_two]
  have h42 : w 4 ≤ w 2 := by rw [h4, pow_two]; exact mul_le_of_le_one_left' h2.le
  have hMulLe33 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    exact mul_le_of_le_one_right' (le_trans h42 h2.le)
  have hHalf3 : w (2 * ((c 0 / c 1) ^ 2 - 1)) ≤ w 2 := by
    rw [Valuation.map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le w ?_ ?_)
    · rw [Valuation.map_pow, hUpper4, one_pow]
    · rw [Valuation.map_one]
  have hx : w ((c 0 / c 1) ^ 4 - 1) ≤ w 2 ∨
      w ((c 0 / c 1) ^ 8 - 1) = w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    rcases le_or_gt (w ((c 0 / c 1) ^ 4 - 1)) (w 2) with h | h
    · exact Or.inl h
    · right
      have e : (c 0 / c 1) ^ 8 - 1 = ((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2) := by ring
      rw [e, Valuation.map_mul, Valuation.map_add_eq_of_lt_left w h, pow_two]
  have hsA := hsym (c 0 / c 1) (c 1 / c 3) hNonneg hNonneg6 hEighthPower2 hA7
  have hsb := derivation_dyadic_bound D w δ h2 hap ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3) hα0 hNonneg6
  have hAux : 4 * symbol D δ (c 0 / c 1) (c 1 / c 3) * (c 0 / c 1) ^ 8 =
      ((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
      - ((c 0 / c 1) ^ 8 - 1) / 2 *
        (symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
          - symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3))
      - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))
      - (((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)
        - 4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)
        - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))) := by ring
  set A := c 0 / c 1 with hA
  set b := c 1 / c 3 with hb
  set L := w (D b / b) with hL
  set a := w (A ^ 8 - 1) with ha
  set x := w (A ^ 4 - 1) with hxd
  have hG : w (4 * symbol D δ A b) ≤
      max (w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b)) (L * max (w 2) (max a x)) := by
    have e : w (4 * symbol D δ A b) = w (4 * symbol D δ A b * A ^ 8) := by
      rw [Valuation.map_mul w _ (A ^ 8), hRatioPowVal, mul_one]
    rw [e, hAux]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (le_max_left _ _) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, Valuation.map_div]
      calc w (A ^ 8 - 1) / w 2 * w (symbol D δ (b ^ 8 * (A ^ 8 - 1)) b
            - symbol D δ (A ^ 8 - 1) b) ≤ w (A ^ 8 - 1) / w 2 * (w 2 * L) :=
            mul_le_mul_right hsb _
        _ = L * a := by rw [← mul_assoc, div_mul_cancel₀ _ hWeightAux4, mul_comm]
        _ ≤ L * max (w 2) (max a x) :=
            mul_le_mul_right (le_trans (le_max_left _ _) (le_max_right _ _)) _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, mul_comm]
      exact mul_le_mul_right (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · refine le_trans hsA (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_right (max_le (le_trans hHalf3 (le_max_left _ _))
        (max_le (le_trans h42 (le_max_left _ _)) (le_trans (le_max_left a x) (le_max_right _ _)))) _
  have hY : w (weightedSymbol D δ c) = e721402 w c ^ 4 * L *
      w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b) := by
    rw [hSymbolBound, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hwb]
  have hp : w 4 < a → p531163 D w c = (e721402 w c * (e721402 w c * L)) ^ 4 * a := by
    intro hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    unfold p531163
    rw [hTLe4, hODecomp]
    exact scale_bound_of_product_le hMBound ha0 hlt.le
  rw [hTLe4]
  exact combine_dyadic_scale_bounds hmn hAAux6 hG hMulLe33 hY hp hx hA7.le h4

theorem derivation_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    w (derivativeBracket D c j i) = w (derivativeBracket D c i j) := by
  have e : derivativeBracket D c j i = -derivativeBracket D c i j := by simp only [derivativeBracket]; ring
  rw [e, Valuation.map_neg]

theorem valuation_eq_of_small_sub {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x - y) < w x) : w y = w x := by
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left w h]

theorem product_bound_of_factor_bounds {a a' b b' : Γ} (ha : a ≠ 0) (hab : a ≤ a') (hb : b ≤ b')
    (h : a * b = a' * b') : b = b' := by
  by_contra hNonzero
  have h1 : a * b < a * b' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb hNonzero) (zero_lt_iff.mpr ha)
  have h2 : a * b' ≤ a' * b' := mul_le_mul_left hab b'
  exact absurd h (ne_of_lt (lt_of_lt_of_le h1 h2))

theorem frame_difference_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hcBound3 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c) (hpn : normalizedFirstMinor D w c < e721402 w c * f670928 D w c)
    (h23 : w (derivativeBracket D c 2 3) < f670928 D w c * n746359 w c ^ 2) :
    (w (c 0) ≤ w (c 1) → w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (derivativeBracket D c 0 2) = f670928 D w c * n746359 w c ^ 2) := by
  have hN : n746359 w c ≠ 0 := by rw [← hcBound3]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have hLeading : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hE : f670928 D w c * n746359 w c ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) := by
    unfold f670928; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hP : normalizedFirstMinor D w c * n746359 w c ^ 2 = w (derivativeBracket D c 0 1) := by
    unfold normalizedFirstMinor; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hM : e721402 w c * n746359 w c = max (w (c 0)) (w (c 1)) := by
    unfold e721402; exact div_mul_cancel₀ _ hN
  have hCombo01Scale : w (derivativeBracket D c 0 1) * n746359 w c <
      max (w (c 0)) (w (c 1)) * (f670928 D w c * n746359 w c ^ 2) := by
    have h := mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 3 hN))
    rw [← hP, ← hM]
    calc normalizedFirstMinor D w c * n746359 w c ^ 2 * n746359 w c = normalizedFirstMinor D w c * n746359 w c ^ 3 := by
          rw [mul_assoc, show n746359 w c ^ 3 = n746359 w c ^ 2 * n746359 w c from pow_succ _ 2]
      _ < e721402 w c * f670928 D w c * n746359 w c ^ 3 := h
      _ = e721402 w c * n746359 w c * (f670928 D w c * n746359 w c ^ 2) := by
          rw [show n746359 w c ^ 3 = n746359 w c ^ 2 * n746359 w c from pow_succ _ 2]; ac_rfl
  set S := f670928 D w c * n746359 w c ^ 2 with hS
  have hpS : ∀ i j, w (derivativeBracket D c i j) ≤ S := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hS0 : S ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.exists_nondegenerate_index 0 1 (by decide)))
      (le_antisymm ((hpS 0 1).trans h0.le) zero_le)
  have hdiag : ∀ i, w (derivativeBracket D c i i) = 0 := fun i => by simp [derivativeBracket]
  have hPair2 : w (derivativeBracket D c 0 1) < S := by
    by_contra hControl4
    replace hControl4 := not_lt.mp hControl4
    have h1 : n746359 w c * S ≤ w (derivativeBracket D c 0 1) * n746359 w c := by
      rw [mul_comm (w (derivativeBracket D c 0 1))]; exact mul_le_mul_right hControl4 _
    have h2 : max (w (c 0)) (w (c 1)) * S ≤ n746359 w c * S :=
      mul_le_mul_left (max_le (hLeading 0) (hLeading 1)) _
    exact absurd (lt_of_lt_of_le hCombo01Scale (h2.trans h1)) (lt_irrefl _)
  have haAux2 : ∀ i, w (derivativeBracket D c i 2) = S ↔ w (derivativeBracket D c i 3) = S := by
    intro i
    have auxiliaryBlockCompatibility : c 3 * derivativeBracket D c i 2 - c 2 * derivativeBracket D c i 3 = c i * derivativeBracket D c 3 2 := by simp only [derivativeBracket]; ring
    have hOff2 : w (c 3 * derivativeBracket D c i 2 - c 2 * derivativeBracket D c i 3) < n746359 w c * S := by
      rw [auxiliaryBlockCompatibility, map_mul, derivation_difference_bound D w c 2 3]
      exact lt_of_le_of_lt (mul_le_mul_left (hLeading i) _)
        (mul_lt_mul_of_pos_left h23 (zero_lt_iff.mpr hN))
    constructor
    · intro h
      have hx : w (c 3 * derivativeBracket D c i 2) = n746359 w c * S := by rw [map_mul, hc3, h]
      have h3 := valuation_eq_of_small_sub w (by rw [hx]; exact hOff2)
      rw [hx, map_mul, hcBound3] at h3
      exact mul_left_cancel₀ hN h3
    · intro h
      have hy : w (c 2 * derivativeBracket D c i 3) = n746359 w c * S := by rw [map_mul, hcBound3, h]
      rw [Valuation.map_sub_swap] at hOff2
      have h3 := valuation_eq_of_small_sub w (by rw [hy]; exact hOff2)
      rw [hy, map_mul, hc3] at h3
      exact mul_left_cancel₀ hN h3
  have hUpper : ∀ j, w (c 1 * derivativeBracket D c 0 j - c 0 * derivativeBracket D c 1 j) <
      max (w (c 0)) (w (c 1)) * S := by
    intro j
    have auxiliaryBlockCompatibility : c 1 * derivativeBracket D c 0 j - c 0 * derivativeBracket D c 1 j = c j * derivativeBracket D c 0 1 := by simp only [derivativeBracket]; ring
    rw [auxiliaryBlockCompatibility, map_mul, mul_comm (w (c j))]
    exact lt_of_le_of_lt (mul_le_mul_right (hLeading j) _) hCombo01Scale
  have hB1 : ∀ j, w (c 0) ≤ w (c 1) → w (derivativeBracket D c 0 j) = S → w (derivativeBracket D c 1 j) = S := by
    intro j hle h
    have hx : w (c 1 * derivativeBracket D c 0 j) = w (c 1) * S := by rw [map_mul, h]
    have hlt := hUpper j
    rw [max_eq_right hle, ← hx] at hlt
    have h3 := valuation_eq_of_small_sub w hlt
    rw [hx, map_mul] at h3
    exact product_bound_of_factor_bounds ((Valuation.ne_zero_iff w).mpr (hs.ne 0)) hle (hpS 1 j) h3
  have hTwoLe : ∀ j, w (c 1) ≤ w (c 0) → w (derivativeBracket D c 1 j) = S → w (derivativeBracket D c 0 j) = S := by
    intro j hle h
    have hy : w (c 0 * derivativeBracket D c 1 j) = w (c 0) * S := by rw [map_mul, h]
    have hlt := hUpper j
    rw [max_eq_left hle, ← hy, Valuation.map_sub_swap] at hlt
    have h3 := valuation_eq_of_small_sub w hlt
    rw [hy, map_mul] at h3
    exact product_bound_of_factor_bounds ((Valuation.ne_zero_iff w).mpr (hs.ne 1)) hle (hpS 0 j) h3
  have H : w (derivativeBracket D c 0 2) = S ∨ w (derivativeBracket D c 1 2) = S := by
    obtain ⟨⟨i, j⟩, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
    have ht : w (derivativeBracket D c i j) = S := by rw [hE]; exact hq.symm
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl ht
      | exact Or.inr ht
      | exact Or.inl ((derivation_difference_bound D w c 0 2).symm.trans ht)
      | exact Or.inr ((derivation_difference_bound D w c 1 2).symm.trans ht)
      | exact Or.inl ((haAux2 0).mpr ht)
      | exact Or.inl ((haAux2 0).mpr ((derivation_difference_bound D w c 0 3).symm.trans ht))
      | exact Or.inr ((haAux2 1).mpr ht)
      | exact Or.inr ((haAux2 1).mpr ((derivation_difference_bound D w c 1 3).symm.trans ht))
      | exact absurd ht (ne_of_lt hPair2)
      | exact absurd ((derivation_difference_bound D w c 0 1).symm.trans ht) (ne_of_lt hPair2)
      | exact absurd ht (ne_of_lt h23)
      | exact absurd ((derivation_difference_bound D w c 2 3).symm.trans ht) (ne_of_lt h23)
      | exact absurd ((hdiag _).symm.trans ht).symm hS0
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rcases H with h | h
    · exact (haAux2 1).mp (hB1 2 hle h)
    · exact (haAux2 1).mp h
  · rcases H with h | h
    · exact h
    · exact hTwoLe 2 hle h

theorem derivation_ratio_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) :
    c 1 * c 2 ^ 7 * derivativeBracket D c 2 3 = c 0 ^ 7 * c 3 * derivativeBracket D c 0 1 + octicDifference c * derivativeBracket D c 1 3 ∧
      c 0 * c 3 ^ 7 * derivativeBracket D c 2 3 = c 1 ^ 7 * c 2 * derivativeBracket D c 0 1 + octicDifference c * derivativeBracket D c 0 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hE := hs.eq
  have hD := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    show (8 : ℕ) - 1 = 7 from rfl] at hD
  have hMulLe33 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination hD
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  simp only [derivativeBracket, octicDifference]
  constructor
  · linear_combination (c 1 * c 3) * hMulLe33 - (c 1 * D (c 3)) * hE
  · linear_combination (c 0 * c 2) * hMulLe33 - (c 0 * D (c 2)) * hE

theorem combine_normalized_scale_bounds {M N em a p b e L P : Γ} (hem : em * N = M) (hN : N ≠ 0)
    (hM : M ≠ 0) (ha : a ≤ M) (hP : P ≤ e * N ^ 2)
    (h : M * N ^ 7 * L ≤ max (a ^ 7 * N * (p * N ^ 2)) (b * N ^ 8 * P)) :
    L ≤ max (em ^ 6 * p) (b * e / em) * N ^ 2 := by
  have hPowNe2 : em ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hem
    exact hM hem.symm
  have hpos : 0 < M * N ^ 7 := mul_pos (zero_lt_iff.mpr hM) (pow_pos (zero_lt_iff.mpr hN) 7)
  refine le_of_mul_le_mul_left (h.trans (max_le ?_ ?_)) hpos
  · calc a ^ 7 * N * (p * N ^ 2) ≤ M ^ 7 * N * (p * N ^ 2) := by
          gcongr
      _ = M * N ^ 7 * (em ^ 6 * p * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_left _ _
  · have hy : b * e / em * em = b * e := div_mul_cancel₀ _ hPowNe2
    calc b * N ^ 8 * P ≤ b * N ^ 8 * (e * N ^ 2) := by
          gcongr
      _ = b * e / em * em * N ^ 10 := by
          rw [hy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = M * N ^ 7 * (b * e / em * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_right _ _

theorem frame_ratio_bound2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hcBound3 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c) :
    w (derivativeBracket D c 2 3) / n746359 w c ^ 2 ≤ max (e721402 w c ^ 6 * normalizedFirstMinor D w c) (o097893 w c * f670928 D w c / e721402 w c) := by
  obtain ⟨e1, e2⟩ := derivation_ratio_bound D c hs
  have hNonzero : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have hNBound : n746359 w c ≠ 0 := by
    rw [← hcBound3]
    exact hNonzero 2
  have hMBound : max (w (c 0)) (w (c 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hNonzero 0)) (le_max_left _ _))
  have hem : e721402 w c * n746359 w c = max (w (c 0)) (w (c 1)) := div_mul_cancel₀ _ hNBound
  have hpn : normalizedFirstMinor D w c * n746359 w c ^ 2 = w (derivativeBracket D c 0 1) := div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)
  have hnb : o097893 w c * n746359 w c ^ 8 = w (octicDifference c) := div_mul_cancel₀ _ (pow_ne_zero 8 hNBound)
  have hep : ∀ i j, w (derivativeBracket D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
    exact this
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.mpr hNBound) 2)]
  rcases le_total (w (c 0)) (w (c 1)) with h | h
  · have hM : max (w (c 0)) (w (c 1)) = w (c 1) := max_eq_right h
    refine combine_normalized_scale_bounds hem hNBound hMBound (le_max_left _ _) (hep 1 3) ?_
    have hWitness := w.map_add (c 0 ^ 7 * c 3 * derivativeBracket D c 0 1) (octicDifference c * derivativeBracket D c 1 3)
    rw [← e1] at hWitness
    simpa only [map_mul, map_pow, hcBound3, hc3, hM, ← hpn, ← hnb] using hWitness
  · have hM : max (w (c 0)) (w (c 1)) = w (c 0) := max_eq_left h
    refine combine_normalized_scale_bounds hem hNBound hMBound (le_max_right _ _) (hep 0 2) ?_
    have hWitness := w.map_add (c 1 ^ 7 * c 2 * derivativeBracket D c 0 1) (octicDifference c * derivativeBracket D c 0 2)
    rw [← e2] at hWitness
    simpa only [map_mul, map_pow, hcBound3, hc3, hM, ← hpn, ← hnb] using hWitness

theorem derivation_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (h2 : c 2 ≠ 0) :
    derivativeBracket D c 0 1 / c 2 ^ 2 * (derivativeBracket D c 1 3 / c 2 ^ 2) * (c 3 / c 2) =
      c 2 * secondChartExpression D δ c - (c 0 / c 2) ^ 7 * (m768693 D δ c 2 / c 2 ^ 3) ^ 2 -
        octicDifference c / c 2 ^ 8 * (c 0 / c 2) * (derivativeBracket D c 1 3 / c 2 ^ 2) ^ 2 := by
  unfold secondChartExpression
  field_simp
  ring

theorem valuation_three_term_bound2 {F : Type} [Field F] (w : Valuation F Γ) (u y z : F) (P : Γ)
    (hu : w u ≤ P) : w (u - y - z) ≤ max P (max (w y) (w z)) := by
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · exact le_trans (Valuation.map_sub w _ _)
      (max_le (le_max_of_le_left hu) (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_right _ _)

theorem frame_product_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hc0 : w (c 0) < n746359 w c) (hcBound3 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hla : w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2) (X : Γ) (hUnit : chartBound5 D w δ c ≤ w 2 * X) :
    normalizedFirstMinor D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 0) / n746359 w c) ^ 7 * normalizedCubicMinor D w δ c 2 ^ 2)
      (o097893 w c * (w (c 0) / n746359 w c) * f670928 D w c ^ 2)) := by
  have hLeftNeZero : c 2 ≠ 0 := hs.ne 2
  have hWeightAux4 : w (c 2) ≠ 0 := (Valuation.ne_zero_iff w).mpr hLeftNeZero
  have hn : n746359 w c = w (c 2) := hcBound3.symm
  have hpn : normalizedFirstMinor D w c = w (derivativeBracket D c 0 1 / c 2 ^ 2) := by
    rw [normalizedFirstMinor, hn, map_div₀, map_pow]
  have hep : f670928 D w c = w (derivativeBracket D c 1 3 / c 2 ^ 2) := by
    rw [map_div₀, map_pow, hla, hn, mul_div_assoc, div_self (pow_ne_zero 2 hWeightAux4), mul_one]
  have ha : w (c 0) / n746359 w c = w (c 0 / c 2) := by rw [hn, map_div₀]
  have hmn : normalizedCubicMinor D w δ c 2 = w (m768693 D δ c 2 / c 2 ^ 3) := by rw [normalizedCubicMinor, hn, map_div₀, map_pow]
  have hnb : o097893 w c = w (octicDifference c / c 2 ^ 8) := by rw [o097893, hn, map_div₀, map_pow]
  have hChartValueEq : chartBound5 D w δ c = w (c 2 * secondChartExpression D δ c) := by
    rw [chartBound5, if_neg (ne_of_lt hc0), if_pos hcBound3, hn, map_mul]
  have h3 : w (c 3 / c 2) = 1 := by rw [map_div₀, hc3, hn, div_self hWeightAux4]
  have key : normalizedFirstMinor D w c * f670928 D w c = w (c 2 * secondChartExpression D δ c - (c 0 / c 2) ^ 7 *
      (m768693 D δ c 2 / c 2 ^ 3) ^ 2 - octicDifference c / c 2 ^ 8 * (c 0 / c 2) * (derivativeBracket D c 1 3 / c 2 ^ 2) ^ 2) := by
    rw [← derivation_product_estimate D δ c hLeftNeZero, map_mul, map_mul, h3, mul_one, hpn, hep]
  have hu : w (c 2 * secondChartExpression D δ c) ≤ w 2 * X := hChartValueEq ▸ hUnit
  have hy : w ((c 0 / c 2) ^ 7 * (m768693 D δ c 2 / c 2 ^ 3) ^ 2) =
      w (c 0 / c 2) ^ 7 * w (m768693 D δ c 2 / c 2 ^ 3) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
  have hz : w (octicDifference c / c 2 ^ 8 * (c 0 / c 2) * (derivativeBracket D c 1 3 / c 2 ^ 2) ^ 2) =
      w (octicDifference c / c 2 ^ 8) * w (c 0 / c 2) * w (derivativeBracket D c 1 3 / c 2 ^ 2) ^ 2 := by
    rw [map_mul, map_mul, map_pow]
  rw [key, ha, hmn, hnb, hep, ← hy, ← hz]
  exact valuation_three_term_bound2 w _ _ _ _ hu

theorem derivation_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (kleinFourPermute 1 c) 2 = -m768693 D δ c 3 := by
  simp only [m768693, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem quad_norm_le_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (kleinFourPermute 1 c) = n746359 w c := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, c j = kleinFourPermute 1 c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, kleinFourPermute 1 c j = c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (kleinFourPermute 1 c i)) (Finset.mem_univ j)

theorem derivation_norm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    secondChartExpression D δ (kleinFourPermute 1 c) = (c 1 ^ 7 * m768693 D δ c 3 ^ 2 + derivativeBracket D c 0 2 *
      (c 3 ^ 8 * c 2 * derivativeBracket D c 1 0 + -octicDifference c * c 1 * derivativeBracket D c 0 2)) / c 3 ^ 14 := by
  rw [secondChartExpression, derivation_coordinate_bound]
  simp only [kleinFourPermute, octicDifference, derivativeBracket, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem frame_coordinate_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hc1 : w (c 1) < n746359 w c) (hcBound3 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hla : w (derivativeBracket D c 0 2) = f670928 D w c * n746359 w c ^ 2) (X : Γ)
    (hUnit : chartBound5 D w δ (kleinFourPermute 1 c) ≤ w 2 * X) :
    normalizedFirstMinor D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 1) / n746359 w c) ^ 7 * normalizedCubicMinor D w δ c 3 ^ 2)
      (o097893 w c * (w (c 1) / n746359 w c) * f670928 D w c ^ 2)) := by
  have hNBound : n746359 w c ≠ 0 := by rw [← hcBound3]; exact (Valuation.ne_zero_iff w).2 (hs.ne 2)
  have hpBound : 0 < n746359 w c ^ 13 := zero_lt_iff.2 (pow_ne_zero _ hNBound)
  set m := m768693 D δ c 3 with hm
  set P := derivativeBracket D c 0 2 with hP
  set Q := derivativeBracket D c 1 0 with hQAux
  set T1 := c 1 ^ 7 * m ^ 2 with hT1
  set hBetaLe5 := P * (-octicDifference c * c 1 * P) with hTCube
  set M := P * (c 3 ^ 8 * c 2 * Q) with hM
  set S := c 1 ^ 7 * m ^ 2 + P * (c 3 ^ 8 * c 2 * Q + -octicDifference c * c 1 * P) with hS
  have hMLe4 : M = S - T1 - hBetaLe5 := by rw [hM, hS, hT1, hTCube]; ring
  have hMAux5 : w M ≤ max (w S) (max (w T1) (w hBetaLe5)) := by
    rw [hMLe4]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans ?_) ?_)
    · exact max_le_max le_rfl (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hNormBound12 : chartBound5 D w δ (kleinFourPermute 1 c) = n746359 w c * (w S / n746359 w c ^ 14) := by
    have e0 : ¬ w (kleinFourPermute 1 c 0) = n746359 w c := ne_of_lt hc1
    have e2 : w (kleinFourPermute 1 c 2) = n746359 w c := hc3
    unfold chartBound5
    rw [quad_norm_le_max, if_neg e0, if_pos e2, derivation_norm_bound, map_div₀, map_pow,
      hc3]
  have hQ : w Q = w (derivativeBracket D c 0 1) := by
    rw [show Q = -derivativeBracket D c 0 1 by rw [hQAux]; simp only [derivativeBracket]; ring, w.map_neg]
  have hBezout3 : normalizedFirstMinor D w c * f670928 D w c * n746359 w c ^ 13 = w M := by
    simp only [hM, map_mul, map_pow, hc3, hcBound3, hQ, hla, normalizedFirstMinor]
    field_simp
  have hEqS : chartBound5 D w δ (kleinFourPermute 1 c) * n746359 w c ^ 13 = w S := by rw [hNormBound12]; field_simp
  have hT1Val : (w (c 1) / n746359 w c) ^ 7 * normalizedCubicMinor D w δ c 3 ^ 2 * n746359 w c ^ 13 = w T1 := by
    simp only [hT1, map_mul, map_pow, normalizedCubicMinor, hm]
    field_simp
  have hTorsionVal : o097893 w c * (w (c 1) / n746359 w c) * f670928 D w c ^ 2 * n746359 w c ^ 13 = w hBetaLe5 := by
    simp only [hTCube, map_mul, Valuation.map_neg, hla, o097893]
    field_simp
  have key : ∀ A : Γ, w M ≤ A * n746359 w c ^ 13 → normalizedFirstMinor D w c * f670928 D w c ≤ A := fun A h =>
    le_of_mul_le_mul_right (hBezout3.symm ▸ h) hpBound
  rcases le_max_iff.1 hMAux5 with h | h
  · exact (key _ (h.trans hEqS.ge)).trans (hUnit.trans (le_max_left _ _))
  rcases le_max_iff.1 h with h | h
  · exact (key _ (h.trans hT1Val.ge)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (key _ (h.trans hTorsionVal.ge)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem derivation_power_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) :
    c 2 ^ 7 * m768693 D δ c 3 = c 3 ^ 7 * m768693 D δ c 2 -
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        derivativeBracket D c 0 1 := by
  have hMulLe33 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have hProduct4 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp hProduct4).resolve_left hMulLe33
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have t0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have t1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have t2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp only [m768693, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, s0, s1,
    s2, t0, t1, t2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  linear_combination (4 : F) * (-(D (c 0) * δ (c 1) - D (c 1) * δ (c 0)) * hs.eq +
    (c 0 * δ (c 1) - c 1 * δ (c 0)) * hD)

theorem frame_power_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hHeightEstimates : DyadicOcticApproximationBounds)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hcBound3 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c) :
    normalizedCubicMinor D w δ c 3 ≤ max (normalizedCubicMinor D w δ c 2) (normalizedFirstMinor D w c) := by
  have hF : ∀ k, w (c k) ≤ n746359 w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : n746359 w c ≠ 0 := by rw [← hcBound3]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have hTwoNe2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hx : ∀ k, w (c k ^ 4) ≤ n746359 w c ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hF k) 4
  have hEqSpec2 := (hHeightEstimates K F w δ h2 hap).1 c hs.eq
  have baseWeight : w (c 0 ^ 4 - c 1 ^ 4) ≤ n746359 w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 1))
  have wR : w (c 0 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 2))
  have hSubstEval : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 :=
    (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (hx 0) (hx 3))) (hx 1))) (hx 2))
  have hIdentity11 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 = 2 * ((c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have auxiliaryBlockCompatibility : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [hIdentity11, mul_div_cancel_left₀ _ hTwoNe2]
  have h4 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ≤ n746359 w c ^ 8 := by
    rw [← add_sub_cancel_right (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2)]
    refine (w.map_sub _ _).trans (max_le (hEqSpec2.trans (mul_le_of_le_one_left zero_le h2.le)) ?_)
    rw [auxiliaryBlockCompatibility]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' baseWeight wR
    · rw [map_mul, show n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' hSubstEval (hx 3)
  have key := derivation_power_bound D δ c hs
  have hle : n746359 w c ^ 7 * w (m768693 D δ c 3) ≤
      n746359 w c ^ 7 * max (w (m768693 D δ c 2)) (n746359 w c * w (derivativeBracket D c 0 1)) := by
    have e1 : n746359 w c ^ 7 * w (m768693 D δ c 3) = w (c 2 ^ 7 * m768693 D δ c 3) := by
      rw [map_mul, map_pow, hcBound3]
    rw [e1, key, mul_max]
    refine (w.map_sub _ _).trans (max_le_max (le_of_eq (by rw [map_mul, map_pow, hc3])) ?_)
    rw [map_mul, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_left h4 _
  have h7 := le_of_mul_le_mul_left hle (pow_pos (zero_lt_iff.mpr hN) 7)
  have e2 : w (derivativeBracket D c 0 1) / n746359 w c ^ 2 = n746359 w c * w (derivativeBracket D c 0 1) / n746359 w c ^ 3 := by
    rw [pow_succ' (n746359 w c) 2, mul_div_mul_left _ _ hN]
  unfold normalizedCubicMinor normalizedFirstMinor
  rw [e2]
  rcases le_max_iff.mp h7 with h | h
  · exact le_max_of_le_left (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)
  · exact le_max_of_le_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)

theorem valuation_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u = N → w v ≤ N → w (u ^ 8 - v ^ 8) < N ^ 8 → w v = N := by
    intro u v hu hWitness hb'
    have h1 : w (u ^ 8) ≤ max (w (v ^ 8)) (w (u ^ 8 - v ^ 8)) := by
      have e : u ^ 8 = v ^ 8 + (u ^ 8 - v ^ 8) := by ring
      conv_lhs => rw [e]
      exact w.map_add _ _
    rw [map_pow, map_pow, hu] at h1
    have hMulLe33 : N ^ 8 ≤ w v ^ 8 := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hb')
    exact le_antisymm hWitness ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hMulLe33)
  rcases le_total (w x) (w y) with h | h
  · have hClosed3 : w y = N := by rw [← hm, max_eq_right h]
    refine ⟨key y x hClosed3 hx ?_, hClosed3⟩
    rwa [Valuation.map_sub_swap]
  · have hxFamily : w x = N := by rw [← hm, max_eq_left h]
    exact ⟨hxFamily, key x y hxFamily hy hb⟩

theorem quad_norm_eq_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (swapPairs3 c) = n746359 w c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 1)

theorem derivation_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hem : ¬ e721402 w c < 1) (hNorm4 : e721402 w (swapPairs3 c) = 1) (hnb : o097893 w c < 1) :
    ∀ k, w (c k) = n746359 w c := by
  have hle : ∀ k, w (c k) ≤ n746359 w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : n746359 w c ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) (hle 0))
  have hNBound : 0 < n746359 w c := zero_lt_iff.mpr hN
  have hbe : w (octicDifference c) < n746359 w c ^ 8 := by
    have h := hnb
    unfold o097893 at h
    rwa [div_lt_iff₀ (pow_pos hNBound 8), one_mul] at h
  have hPair2 : max (w (c 0)) (w (c 1)) = n746359 w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have h := not_lt.mp hem
    unfold e721402 at h
    rwa [le_div_iff₀ hNBound, one_mul] at h
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have h := hNorm4
    unfold e721402 at h
    rw [quad_norm_eq_max, div_eq_one_iff_eq hN] at h
    exact h
  have hBNe5 : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by
      unfold octicDifference
      linear_combination (-1 : F) * hs.eq
    rw [e]
    exact hbe
  obtain ⟨h0, h1⟩ := valuation_pair_bound w (c 0) (c 1) _ (hle 0) (hle 1) hPair2 hbe
  obtain ⟨h2, h3⟩ := valuation_pair_bound w (c 2) (c 3) _ (hle 2) (hle 3) h23 hBNe5
  intro k
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem derivation_normalized_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (swapPairs3 c) 0 = m768693 D δ c 2 := by
  unfold m768693
  congr 1
  simp [deletedRowDerivativeMinor, Matrix.det_fin_three, swapPairs3, Fin.succAbove, Fin.lt_def]
  ring

theorem valuation_scaled_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (N e m X : Γ) (hN : N ≠ 0) (hX : X ≠ 0) (hu : w u = m * N ^ 3) (hWitness : w v = X * N ^ 6)
    (hmError : m < e) (hem : e * m ≤ X) : w (u ^ 2 + v) = X * N ^ 6 := by
  have hHalfBound : m ^ 2 < X := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, pow_two, mul_zero]
      exact zero_lt_iff.mpr hX
    · calc m ^ 2 = m * m := pow_two m
        _ < e * m := mul_lt_mul_of_pos_right hmError (zero_lt_iff.mpr h0)
        _ ≤ X := hem
  have hlt : w (u ^ 2) < w v := by
    rw [map_pow, hu, hWitness, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_right hHalfBound (pow_pos (zero_lt_iff.mpr hN) _)
  rw [Valuation.map_add_eq_of_lt_right w hlt, hWitness]

theorem mul_div_seventh_cancel (N X : Γ) (hN : N ≠ 0) : N * (X * N ^ 6 / N ^ 7) = X := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN), show N ^ 7 = N ^ 6 * N from pow_succ N 6]
  ac_rfl

theorem sixth_power_factorization (N : Γ) : N ^ 6 = N * N * N ^ 2 * N ^ 2 := by
  rw [show (6 : ℕ) = 1 + 1 + 2 + 2 from rfl, pow_add, pow_add, pow_add, pow_one]

theorem frame_normalized_bound2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAC : ∀ c : Fin 4 → F, NondegenerateSolution D c → (∀ k, w (c k) = n746359 w c) → o097893 w c < 1 →
      w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2 →
      (f670928 D w c * normalizedCubicMinor D w δ c 0) ^ 2 ≤
        max (max (w (weightedSymbol D δ c) ^ 2) (p531163 D w c)) ((w 2 * f670928 D w c ^ 2) ^ 2))
    (hAD : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 0) = w (c 1) → w (c 2) = n746359 w c →
      w (c 3) = n746359 w c → o097893 w c < e721402 w c ^ 8 → normalizedFirstMinor D w c ≤ e721402 w c * f670928 D w c →
      w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2 →
      (e721402 w c * f670928 D w c * normalizedCubicMinor D w δ c 2) ^ 2 ≤
        max (max (w (weightedSymbol D δ c) ^ 2) (p531163 D w c)) ((w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2))
    (hAE : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      normalizedFirstMinor D w c < e721402 w c * f670928 D w c → w (derivativeBracket D c 2 3) < f670928 D w c * n746359 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (derivativeBracket D c 0 2) = f670928 D w c * n746359 w c ^ 2))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hem : ¬ e721402 w c < 1)
    (hR : e721402 w (swapPairs3 c) = 1 ∧ o097893 w c < 1 ∧ o153732 D w c < f670928 D w c ∧ normalizedCubicMinorSup D w δ c < f670928 D w c)
    (hz : primaryBoundSquared D w δ c = X ^ 2)
    (hd : ¬ primaryBoundSquared D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2)
    (hKleinLe : chartBoundSup D w δ c ≤ w 2 * X) :
    (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := by
  have imported_bound_spec := derivation_pair_bound D w c hs hem hR.1 hR.2.1
  have hN : n746359 w c ≠ 0 := by
    rw [← imported_bound_spec 0]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hN2 : 0 < n746359 w c ^ 2 := pow_pos (zero_lt_iff.mpr hN) 2
  have hRatioSwapOne : e721402 w c = 1 := by
    unfold e721402
    rw [imported_bound_spec 0, imported_bound_spec 1, max_self, div_self hN]
  have hOLt : o097893 w c < e721402 w c ^ 8 := by
    rw [hRatioSwapOne, one_pow]
    exact hR.2.1
  have hz' := hz
  unfold primaryBoundSquared at hz'
  rw [if_pos hOLt] at hz'
  have hA2 : (o153732 D w c * f670928 D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hP2 : p531163 D w c ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hTwoLeE : w (weightedSymbol D δ c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_max_right _ _
  have hEvent : (w 2 * f670928 D w c ^ 2) ^ 2 < X ^ 2 := by
    have h := not_le.mp hd
    rwa [hz, hRatioSwapOne, one_mul] at h
  have bound : ∀ t : Γ,
      t ≤ max (max (w (weightedSymbol D δ c) ^ 2) (p531163 D w c)) ((w 2 * f670928 D w c ^ 2) ^ 2) → t ≤ X ^ 2 :=
    fun t ht => ht.trans (max_le (max_le hTwoLeE hP2) hEvent.le)
  have le_of_sq_le : ∀ a b : Γ, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  by_contra hlt
  have hX' : o153732 D w c * f670928 D w c = X := le_antisymm (le_of_sq_le _ _ hA2) (le_of_sq_le _ _ (not_lt.mp hlt))
  have hMaxComboLt : max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) < f670928 D w c * n746359 w c ^ 2 := by
    have h := hR.2.2.1
    unfold o153732 at h
    exact (div_lt_iff₀ hN2).mp h
  have hpn : normalizedFirstMinor D w c < e721402 w c * f670928 D w c := by
    rw [hRatioSwapOne, one_mul]
    unfold normalizedFirstMinor
    exact (div_lt_iff₀ hN2).mpr (lt_of_le_of_lt (le_max_left _ _) hMaxComboLt)
  have h23 : w (derivativeBracket D c 2 3) < f670928 D w c * n746359 w c ^ 2 := lt_of_le_of_lt (le_max_right _ _) hMaxComboLt
  have h13 := (hAE c hs (imported_bound_spec 2) (imported_bound_spec 3) hpn h23).1 (le_of_eq ((imported_bound_spec 0).trans (imported_bound_spec 1).symm))
  have hUpper : w 2 * X < X := by
    simpa using mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
  have hmn : ∀ k, normalizedCubicMinor D w δ c k < f670928 D w c := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ k)) hR.2.2.2
  have hmi : ∀ k, w (m768693 D δ c k) = normalizedCubicMinor D w δ c k * n746359 w c ^ 3 := fun k => by
    unfold normalizedCubicMinor
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
  rcases le_total (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) with hle | hle
  ·
    have hQ : w (derivativeBracket D c 2 3) = o153732 D w c * n746359 w c ^ 2 := by
      unfold o153732
      rw [max_eq_right hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hm0 : f670928 D w c * normalizedCubicMinor D w δ c 0 ≤ X := le_of_sq_le _ _ (bound _ (hAC c hs imported_bound_spec hR.2.1 h13))
    have hWitness : w (c 1 * c 2 * derivativeBracket D c 1 3 * derivativeBracket D c 2 3) = X * n746359 w c ^ 6 := by
      simp only [map_mul]
      rw [imported_bound_spec 1, imported_bound_spec 2, h13, hQ, ← hX', sixth_power_factorization]
      ac_rfl
    have hsum := valuation_scaled_pair_bound w _ _ _ _ _ _ hN hX (hmi 0) hWitness (hmn 0) hm0
    have hUnit : chartBound5 D w δ c = X := by
      unfold chartBound5
      rw [if_pos (imported_bound_spec 0)]
      unfold firstChartExpression
      rw [map_div₀, map_pow, hsum, imported_bound_spec 0]
      exact mul_div_seventh_cancel _ _ hN
    have hle' : chartBound5 D w δ (kleinFourPermute 0 c) ≤ chartBoundSup D w δ c :=
      Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k c)) (Finset.mem_univ 0)
    have hk : kleinFourPermute 0 c = c := rfl
    rw [hk, hUnit] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans hKleinLe) hUpper)
  ·
    have hP : w (derivativeBracket D c 0 1) = o153732 D w c * n746359 w c ^ 2 := by
      unfold o153732
      rw [max_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hD := hAD c hs ((imported_bound_spec 0).trans (imported_bound_spec 1).symm) (imported_bound_spec 2) (imported_bound_spec 3) hOLt hpn.le h13
    rw [hRatioSwapOne, one_mul] at hD
    have hHalfBound : f670928 D w c * normalizedCubicMinor D w δ c 2 ≤ X := le_of_sq_le _ _ (bound _ hD)
    have hNonneg : n746359 w (swapPairs3 c) = n746359 w c := quad_norm_eq_max w c
    have h31 : derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 := by
      unfold derivativeBracket
      ring
    have hWitness : w (swapPairs3 c 1 * swapPairs3 c 2 * derivativeBracket D (swapPairs3 c) 1 3 * derivativeBracket D (swapPairs3 c) 2 3) =
        X * n746359 w c ^ 6 := by
      show w (c 3 * c 0 * derivativeBracket D c 3 1 * derivativeBracket D c 0 1) = X * n746359 w c ^ 6
      simp only [map_mul]
      rw [h31, Valuation.map_neg, imported_bound_spec 3, imported_bound_spec 0, h13, hP, ← hX', sixth_power_factorization]
      ac_rfl
    have hsum := valuation_scaled_pair_bound w _ _ _ _ _ _ hN hX (hmi 2) hWitness (hmn 2) hHalfBound
    have hUnit : chartBound5 D w δ (swapPairs3 c) = X := by
      unfold chartBound5
      rw [if_pos (show w (swapPairs3 c 0) = n746359 w (swapPairs3 c) from by rw [hNonneg]; exact imported_bound_spec 2)]
      unfold firstChartExpression
      rw [derivation_normalized_bound, hNonneg, map_div₀, map_pow, hsum,
        show swapPairs3 c 0 = c 2 from rfl, imported_bound_spec 2]
      exact mul_div_seventh_cancel _ _ hN
    have hle' : chartBound5 D w δ (kleinFourPermute 2 c) ≤ chartBoundSup D w δ c :=
      Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k c)) (Finset.mem_univ 2)
    have hk : kleinFourPermute 2 c = swapPairs3 c := rfl
    rw [hk, hUnit] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans hKleinLe) hUpper)

theorem derivation_strict_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hAuxBound15 : w (c 0) < n746359 w c) (hStrict3 : w (c 1) < n746359 w c) :
    w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : n746359 w c = w (c i) := hi
  have hbe : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ?_ ?_) <;> rw [map_pow]
    · exact pow_lt_pow_left₀ hAuxBound15 zero_le (by norm_num)
    · exact pow_lt_pow_left₀ hStrict3 zero_le (by norm_num)
  have h23 : w (c 2) = n746359 w c ∨ w (c 3) = n746359 w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt hAuxBound15)
    · exact absurd hi' (ne_of_gt hStrict3)
    · exact Or.inl hi'.symm
    · exact Or.inr hi'.symm
  rcases h23 with h | h
  · refine ⟨h, ?_⟩
    by_contra hNonzero
    have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 3) hNonzero) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h⟩
    by_contra hNonzero
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 2) hNonzero) zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe

theorem frame_strict_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAD : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 0) = w (c 1) → w (c 2) = n746359 w c →
      w (c 3) = n746359 w c → o097893 w c < e721402 w c ^ 8 → normalizedFirstMinor D w c ≤ e721402 w c * f670928 D w c →
      w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2 →
      (e721402 w c * f670928 D w c * normalizedCubicMinor D w δ c 2) ^ 2 ≤
        max (max (w (weightedSymbol D δ c) ^ 2) (p531163 D w c)) ((w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2))
    (hAE : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      normalizedFirstMinor D w c < e721402 w c * f670928 D w c → w (derivativeBracket D c 2 3) < f670928 D w c * n746359 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (derivativeBracket D c 0 2) = f670928 D w c * n746359 w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (derivativeBracket D c 2 3) / n746359 w c ^ 2 ≤ max (e721402 w c ^ 6 * normalizedFirstMinor D w c) (o097893 w c * f670928 D w c / e721402 w c))
    (hKeyLe : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 0) < n746359 w c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2 → ∀ X : Γ, chartBound5 D w δ c ≤ w 2 * X →
      normalizedFirstMinor D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 0) / n746359 w c) ^ 7 * normalizedCubicMinor D w δ c 2 ^ 2)
        (o097893 w c * (w (c 0) / n746359 w c) * f670928 D w c ^ 2)))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hem : e721402 w c < 1)
    (hR : normalizedFirstMinor D w c < e721402 w c * f670928 D w c ∧ normalizedCubicMinor D w δ c 2 < e721402 w c * f670928 D w c)
    (hPair2 : w (c 0) = w (c 1))
    (hz : primaryBoundSquared D w δ c = X ^ 2)
    (hd : ¬ primaryBoundSquared D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2)
    (hKleinLe : chartBoundSup D w δ c ≤ w 2 * X) :
    (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := by
  have hc0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hNBound : 0 < n746359 w c := lt_of_lt_of_le (zero_lt_iff.mpr hc0) (hle 0)
  have hm : w (c 0) / n746359 w c = e721402 w c := by
    show w (c 0) / n746359 w c = max (w (c 0)) (w (c 1)) / n746359 w c
    rw [← hPair2, max_self]
  have hw0 : w (c 0) = e721402 w c * n746359 w c := by rw [← hm, div_mul_cancel₀ _ hNBound.ne']
  have hm0 : 0 < e721402 w c := by rw [← hm]; exact div_pos (zero_lt_iff.mpr hc0) hNBound
  have hAuxBound15 : w (c 0) < n746359 w c := by rw [hw0]; exact mul_lt_of_lt_one_left hNBound hem
  have hStrict3 : w (c 1) < n746359 w c := hPair2 ▸ hAuxBound15
  obtain ⟨hcBound3, hc3⟩ := derivation_strict_comparison w c hs hAuxBound15 hStrict3
  have hnb : o097893 w c ≤ e721402 w c ^ 8 := by
    show w (c 0 ^ 8 - c 1 ^ 8) / n746359 w c ^ 8 ≤ _
    rw [div_le_iff₀ (pow_pos hNBound 8), ← mul_pow, ← hw0]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [map_pow]
    rw [hPair2]
  have he0 : 0 < f670928 D w c := zero_lt_iff.mpr fun h => by
    have := hR.1
    rw [h, mul_zero] at this
    exact not_lt_zero this
  have h4 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' h2.le h2.le
  have hmLarge : e721402 w c ^ 6 ≤ 1 := pow_le_one₀ zero_le hem.le
  have hF := hAF c hs hcBound3 hc3
  have hmax : max (e721402 w c ^ 6 * normalizedFirstMinor D w c) (o097893 w c * f670928 D w c / e721402 w c) < f670928 D w c := by
    refine max_lt ?_ ?_
    · calc e721402 w c ^ 6 * normalizedFirstMinor D w c ≤ normalizedFirstMinor D w c := mul_le_of_le_one_left zero_le hmLarge
        _ < e721402 w c * f670928 D w c := hR.1
        _ < f670928 D w c := mul_lt_of_lt_one_left he0 hem
    · rw [div_lt_iff₀ hm0]
      calc o097893 w c * f670928 D w c ≤ e721402 w c ^ 8 * f670928 D w c := mul_le_mul_of_nonneg_right hnb zero_le
        _ = e721402 w c ^ 7 * (f670928 D w c * e721402 w c) := by rw [pow_succ]; ac_rfl
        _ < f670928 D w c * e721402 w c :=
          mul_lt_of_lt_one_left (mul_pos he0 hm0) (pow_lt_one₀ zero_le hem (by norm_num))
  have h23 : w (derivativeBracket D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
    rw [← div_lt_iff₀ (pow_pos hNBound 2)]
    exact lt_of_le_of_lt hF hmax
  have hla := (hAE c hs hcBound3 hc3 hR.1 h23).1 hPair2.le
  have hXZero : 0 < X := zero_lt_iff.mpr hX
  have hpos : p531163 D w c ≤ X ^ 2 := by
    rw [← hz]; unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hEvent : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.mp hd
  have hBAux2 : o097893 w c * f670928 D w c ^ 2 ≤ X * e721402 w c ^ 6 := by
    rcases eq_or_ne (o097893 w c) 0 with hb | hb
    · rw [hb, zero_mul]; exact zero_le
    have hProdPos7 : 0 < e721402 w c ^ 4 * max (o097893 w c) (w 4 * e721402 w c ^ 8) :=
      mul_pos (pow_pos hm0 4) (lt_of_lt_of_le (zero_lt_iff.mpr hb) (le_max_left _ _))
    have hMatrixAux : e721402 w c ^ 4 * max (o097893 w c) (w 4 * e721402 w c ^ 8) ≤ e721402 w c ^ 4 * e721402 w c ^ 8 :=
      mul_le_mul_of_nonneg_left (max_le hnb (mul_le_of_le_one_left zero_le h4)) zero_le
    have h1 : f670928 D w c ^ 4 * o097893 w c ^ 2 ≤ X ^ 2 * (e721402 w c ^ 4 * e721402 w c ^ 8) := by
      have h := hpos
      unfold p531163 at h
      rw [div_le_iff₀ hProdPos7] at h
      exact h.trans (mul_le_mul_of_nonneg_left hMatrixAux zero_le)
    have h3 : (o097893 w c * f670928 D w c ^ 2) ^ 2 ≤ (X * e721402 w c ^ 6) ^ 2 := by
      calc (o097893 w c * f670928 D w c ^ 2) ^ 2 = f670928 D w c ^ 4 * o097893 w c ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ac_rfl
        _ ≤ X ^ 2 * (e721402 w c ^ 4 * e721402 w c ^ 8) := h1
        _ = (X * e721402 w c ^ 6) ^ 2 := by simp only [mul_pow, ← pow_mul, ← pow_add]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have hMatchesTorsion : e721402 w c * f670928 D w c * normalizedCubicMinor D w δ c 2 ≤ X := by
    rcases lt_or_eq_of_le hnb with hb | hb
    · have h := hAD c hs hPair2 hcBound3 hc3 hb hR.1.le hla
      have hE : w (weightedSymbol D δ c) ^ 2 ≤ X ^ 2 := by
        rw [← hz]; unfold primaryBoundSquared; rw [if_pos hb]; exact le_max_right _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le
        (h.trans (max_le (max_le hE hpos) hEvent.le))
    · have h1 : (e721402 w c * f670928 D w c) ^ 2 * e721402 w c ^ 6 ≤ X * e721402 w c ^ 6 := by
        calc (e721402 w c * f670928 D w c) ^ 2 * e721402 w c ^ 6 = o097893 w c * f670928 D w c ^ 2 := by
              rw [hb, mul_pow, mul_right_comm, ← pow_add]
          _ ≤ X * e721402 w c ^ 6 := hBAux2
      have h2' := le_of_mul_le_mul_right h1 (pow_pos hm0 6)
      calc e721402 w c * f670928 D w c * normalizedCubicMinor D w δ c 2 ≤ e721402 w c * f670928 D w c * (e721402 w c * f670928 D w c) :=
            mul_le_mul_of_nonneg_left hR.2.le zero_le
        _ = (e721402 w c * f670928 D w c) ^ 2 := (sq _).symm
        _ ≤ X := h2'
  have hM2 : normalizedCubicMinor D w δ c 2 ^ 2 < X := by
    rcases eq_or_ne (normalizedCubicMinor D w δ c 2) 0 with h0 | h0
    · rw [h0, sq, mul_zero]; exact hXZero
    · calc normalizedCubicMinor D w δ c 2 ^ 2 = normalizedCubicMinor D w δ c 2 * normalizedCubicMinor D w δ c 2 := sq _
        _ < e721402 w c * f670928 D w c * normalizedCubicMinor D w δ c 2 :=
          mul_lt_mul_of_pos_right hR.2 (zero_lt_iff.mpr h0)
        _ ≤ X := hMatchesTorsion
  have hUnit : chartBound5 D w δ c ≤ w 2 * X := by
    refine le_trans ?_ hKleinLe
    have h := Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k c)) (Finset.mem_univ 0)
    have hk : kleinFourPermute 0 c = c := by simp [kleinFourPermute]
    simp only [hk] at h
    exact h
  have hG := hKeyLe c hs hAuxBound15 hcBound3 hc3 hla X hUnit
  rw [hm] at hG
  have hRestriction2 : normalizedFirstMinor D w c * f670928 D w c < X := by
    refine lt_of_le_of_lt hG (max_lt (mul_lt_of_lt_one_left hXZero h2) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le)) hM2
    · have h1 : o097893 w c * e721402 w c * f670928 D w c ^ 2 * e721402 w c ^ 6 ≤ e721402 w c ^ 7 * X * e721402 w c ^ 6 := by
        calc o097893 w c * e721402 w c * f670928 D w c ^ 2 * e721402 w c ^ 6
            = e721402 w c ^ 7 * (o097893 w c * f670928 D w c ^ 2) := by rw [pow_succ' (e721402 w c) 6]; ac_rfl
          _ ≤ e721402 w c ^ 7 * (X * e721402 w c ^ 6) := mul_le_mul_of_nonneg_left hBAux2 zero_le
          _ = e721402 w c ^ 7 * X * e721402 w c ^ 6 := (mul_assoc _ _ _).symm
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 (pow_pos hm0 6))
        (mul_lt_of_lt_one_left hXZero (pow_lt_one₀ zero_le hem (by norm_num)))
  have hComboLtX : w (derivativeBracket D c 2 3) / n746359 w c ^ 2 * f670928 D w c < X := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hF zero_le) ?_
    rcases max_choice (e721402 w c ^ 6 * normalizedFirstMinor D w c) (o097893 w c * f670928 D w c / e721402 w c) with h | h <;>
      rw [h]
    · rw [mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hmLarge) hRestriction2
    · have h1 : o097893 w c * f670928 D w c / e721402 w c * f670928 D w c * e721402 w c ≤
          X * e721402 w c ^ 5 * e721402 w c := by
        calc o097893 w c * f670928 D w c / e721402 w c * f670928 D w c * e721402 w c = o097893 w c * f670928 D w c ^ 2 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hm0.ne', sq, mul_assoc]
          _ ≤ X * e721402 w c ^ 6 := hBAux2
          _ = X * e721402 w c ^ 5 * e721402 w c := by rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hm0)
        (mul_lt_of_lt_one_right hXZero (pow_lt_one₀ zero_le hem (by norm_num)))
  have hnn : o153732 D w c * f670928 D w c < X := by
    show max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) / n746359 w c ^ 2 * f670928 D w c < X
    rcases max_choice (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) with h | h <;> rw [h]
    · exact hRestriction2
    · exact hComboLtX
  exact pow_lt_pow_left₀ hnn zero_le two_ne_zero

theorem mul_lt_of_lt_one_of_le {a b X : Γ} (ha : a < 1) (hb : b ≤ X) (hX : X ≠ 0) :
    a * b < X := by
  rcases eq_or_ne b 0 with rfl | hNonneg6
  · rw [mul_zero]; exact zero_lt_iff.mpr hX
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (zero_lt_iff.mpr hNonneg6) ha) hb

theorem valuation_sub_of_ne {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w.map_sub_eq_of_lt_right (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [w.map_sub_eq_of_lt_left (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

theorem small_factor_square_bound {m r e X : Γ} (hm : m < 1) (hr : r ≤ m) (hX : (m * e) ^ 2 ≤ X)
    (hXZero : X ≠ 0) : m ^ 8 * r * e ^ 2 < X := by
  have h : m ^ 8 * r * e ^ 2 ≤ m ^ 7 * (m * e) ^ 2 := by
    calc m ^ 8 * r * e ^ 2 ≤ m ^ 8 * m * e ^ 2 := mul_le_mul_left (mul_le_mul_right hr _) _
      _ = m ^ 7 * (m * e) ^ 2 := by
        rw [mul_pow, sq m, (pow_succ m 7 : m ^ 8 = m ^ 7 * m)]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  exact lt_of_le_of_lt h (mul_lt_of_lt_one_of_le (pow_lt_one₀ zero_le hm (by norm_num)) hX hXZero)

theorem frame_small_factor_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAE : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      normalizedFirstMinor D w c < e721402 w c * f670928 D w c → w (derivativeBracket D c 2 3) < f670928 D w c * n746359 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (derivativeBracket D c 0 2) = f670928 D w c * n746359 w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (derivativeBracket D c 2 3) / n746359 w c ^ 2 ≤ max (e721402 w c ^ 6 * normalizedFirstMinor D w c) (o097893 w c * f670928 D w c / e721402 w c))
    (hKeyLe : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 0) < n746359 w c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2 → ∀ X : Γ, chartBound5 D w δ c ≤ w 2 * X →
      normalizedFirstMinor D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 0) / n746359 w c) ^ 7 * normalizedCubicMinor D w δ c 2 ^ 2)
        (o097893 w c * (w (c 0) / n746359 w c) * f670928 D w c ^ 2)))
    (hLogNonneg3 : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 1) < n746359 w c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (derivativeBracket D c 0 2) = f670928 D w c * n746359 w c ^ 2 → ∀ X : Γ, chartBound5 D w δ (kleinFourPermute 1 c) ≤ w 2 * X →
      normalizedFirstMinor D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 1) / n746359 w c) ^ 7 * normalizedCubicMinor D w δ c 3 ^ 2)
        (o097893 w c * (w (c 1) / n746359 w c) * f670928 D w c ^ 2)))
    (hAI : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      normalizedCubicMinor D w δ c 3 ≤ max (normalizedCubicMinor D w δ c 2) (normalizedFirstMinor D w c))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hem : e721402 w c < 1)
    (hR : normalizedFirstMinor D w c < e721402 w c * f670928 D w c ∧ normalizedCubicMinor D w δ c 2 < e721402 w c * f670928 D w c)
    (hPair2 : w (c 0) ≠ w (c 1))
    (hz : primaryBoundSquared D w δ c = X ^ 2)
    (hd : ¬ primaryBoundSquared D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2)
    (hKleinLe : chartBoundSup D w δ c ≤ w 2 * X) :
    (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := by
  obtain ⟨hpn, hTransBound3⟩ := hR
  have hNonzero : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hN : 0 < n746359 w c := lt_of_lt_of_le (zero_lt_iff.mpr (hNonzero 0)) (hle 0)
  have hNorm4 : max (w (c 0)) (w (c 1)) / n746359 w c < 1 := hem
  have hM : max (w (c 0)) (w (c 1)) < n746359 w c := (div_lt_one₀ hN).mp hNorm4
  have hZero3 : w (c 0) < n746359 w c := lt_of_le_of_lt (le_max_left _ _) hM
  have hOneMemN : w (c 1) < n746359 w c := lt_of_le_of_lt (le_max_right _ _) hM
  have hsub : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination hs.eq
  have hUpper : w (c 1 ^ 8 - c 0 ^ 8) < n746359 w c ^ 8 :=
    w.map_sub_lt (by rw [map_pow]; exact pow_lt_pow_left₀ hOneMemN zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ hZero3 zero_le (by norm_num))
  have hA : w (c 2) = n746359 w c → w (c 3) = n746359 w c := by
    intro he
    by_contra h3
    have hTLe : w (c 3) < n746359 w c := lt_of_le_of_ne (hle 3) h3
    have hWitness : w (c 3 ^ 8 - c 2 ^ 8) = n746359 w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_right (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ hTLe zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at hWitness
    exact absurd hWitness (ne_of_lt hUpper)
  have hB : w (c 3) = n746359 w c → w (c 2) = n746359 w c := by
    intro he
    by_contra h2'
    have hC2Lt : w (c 2) < n746359 w c := lt_of_le_of_ne (hle 2) h2'
    have hWitness : w (c 3 ^ 8 - c 2 ^ 8) = n746359 w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_left (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ hC2Lt zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at hWitness
    exact absurd hWitness (ne_of_lt hUpper)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : n746359 w c = w (c i) := hi
  obtain ⟨hExpBound, hThreePowLe⟩ : w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt hZero3)
    · exact absurd hi' (ne_of_gt hOneMemN)
    · exact ⟨hi'.symm, hA hi'.symm⟩
    · exact ⟨hB hi'.symm, hi'.symm⟩
  have hbe : w (octicDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := valuation_sub_of_ne w _ _ hPair2
  have hnb : o097893 w c = e721402 w c ^ 8 := by
    unfold o097893 e721402; rw [hbe, div_pow]
  have hE : e721402 w c * f670928 D w c ≠ 0 := (lt_of_le_of_lt zero_le hpn).ne'
  have hPowNe2 : e721402 w c ≠ 0 := left_ne_zero_of_mul hE
  have hPos10 : f670928 D w c ≠ 0 := right_ne_zero_of_mul hE
  have hRatioSwapOne : e721402 w c ≤ 1 := hem.le
  have hFourth4 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_of_le h2 h2.le one_ne_zero
  have hpos : p531163 D w c = (e721402 w c * f670928 D w c) ^ 4 := by
    have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = e721402 w c ^ 8 := by
      rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le hFourth4.le)
    unfold p531163
    rw [hmax, hnb, div_eq_iff (mul_ne_zero (pow_ne_zero _ hPowNe2) (pow_ne_zero _ hPowNe2)),
      mul_pow, ← pow_mul, ← pow_add, mul_comm (e721402 w c ^ 4) (f670928 D w c ^ 4), mul_assoc,
      ← pow_add]
  have hXE : (e721402 w c * f670928 D w c) ^ 2 ≤ X := by
    refine le_of_not_gt fun hlt => ?_
    have h1 : X ^ 2 < ((e721402 w c * f670928 D w c) ^ 2) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
    have h2' : p531163 D w c ≤ X ^ 2 := by
      rw [← hz]; unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hpos, (pow_mul _ 2 2 : (e721402 w c * f670928 D w c) ^ 4 = _)] at h2'
    exact absurd h2' (not_le.mpr h1)
  have hDigitBound3 : w (derivativeBracket D c 2 3) / n746359 w c ^ 2 ≤
      max (e721402 w c ^ 6 * normalizedFirstMinor D w c) (e721402 w c ^ 7 * f670928 D w c) := by
    have h := hAF c hs hExpBound hThreePowLe
    rwa [hnb, (pow_succ (e721402 w c) 7 : e721402 w c ^ 8 = e721402 w c ^ 7 * e721402 w c), mul_right_comm,
      mul_div_cancel_right₀ _ hPowNe2] at h
  have hCombo23Lt3 : w (derivativeBracket D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
    have hN2 : 0 < n746359 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN.ne')
    refine (div_lt_iff₀ hN2).mp (lt_of_le_of_lt hDigitBound3 (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hRatioSwapOne))
        (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le hRatioSwapOne))
    · exact mul_lt_of_lt_one_of_le (pow_lt_one₀ zero_le hem (by norm_num)) le_rfl hPos10
  have hr0 : w (c 0) / n746359 w c ≤ e721402 w c := by
    unfold e721402
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_left (w (c 0)) (w (c 1))) (n746359 w c)⁻¹
  have hr1 : w (c 1) / n746359 w c ≤ e721402 w c := by
    unfold e721402
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_right (w (c 0)) (w (c 1))) (n746359 w c)⁻¹
  have hBoundAll3 : ∀ k, chartBound5 D w δ (kleinFourPermute k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k c)) (Finset.mem_univ k)) hKleinLe
  have hT1 : w 2 * X < X := mul_lt_of_lt_one_of_le h2 le_rfl hX
  have hTransferProductBound : normalizedFirstMinor D w c * f670928 D w c < X := by
    rcases lt_or_gt_of_ne hPair2 with h | h
    · have hla := (hAE c hs hExpBound hThreePowLe hpn hCombo23Lt3).1 h.le
      refine lt_of_le_of_lt (hKeyLe c hs hZero3 hExpBound hThreePowLe hla X (hBoundAll3 0)) (max_lt hT1 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr0 hRatioSwapOne)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ hTransBound3 zero_le two_ne_zero) hXE)
      · rw [hnb]; exact small_factor_square_bound hem hr0 hXE hX
    · have hla := (hAE c hs hExpBound hThreePowLe hpn hCombo23Lt3).2 h.le
      have hCubeLe : normalizedCubicMinor D w δ c 3 < e721402 w c * f670928 D w c :=
        lt_of_le_of_lt (hAI c hs hExpBound hThreePowLe) (max_lt hTransBound3 hpn)
      refine lt_of_le_of_lt (hLogNonneg3 c hs hOneMemN hExpBound hThreePowLe hla X (hBoundAll3 1)) (max_lt hT1 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr1 hRatioSwapOne)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ hCubeLe zero_le two_ne_zero) hXE)
      · rw [hnb]; exact small_factor_square_bound hem hr1 hXE hX
  have hDefectProductBound : o153732 D w c * f670928 D w c < X := by
    unfold o153732
    rcases max_choice (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) with h | h <;> rw [h]
    · exact hTransferProductBound
    · refine lt_of_le_of_lt (mul_le_mul_left hDigitBound3 _) ?_
      rcases max_choice (e721402 w c ^ 6 * normalizedFirstMinor D w c) (e721402 w c ^ 7 * f670928 D w c) with h' | h' <;>
        rw [h']
      · rw [mul_assoc]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hRatioSwapOne)) hTransferProductBound
      · have he : e721402 w c ^ 7 * f670928 D w c * f670928 D w c =
            e721402 w c ^ 5 * (e721402 w c * f670928 D w c) ^ 2 := by
          rw [mul_pow, sq (f670928 D w c), (pow_add (e721402 w c) 5 2 : e721402 w c ^ 7 = _)]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [he]
        exact mul_lt_of_lt_one_of_le (pow_lt_one₀ zero_le hem (by norm_num)) hXE hX
  exact pow_lt_pow_left₀ hDefectProductBound zero_le two_ne_zero

end dyadic_frame_reduction

theorem dyadic_frame_reduction (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X) :
    (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hX : X ≠ 0 := ht.1.1
  have hTwoLt : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  by_cases hd : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) *
        f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · rw [derivation_scale_comparison D S.projectedUnitValuation S.δ0 _ hd] at hN
    exact lt_of_le_small_mul hTwoLt hX hN
  ·
    have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have hSolution : NondegenerateSolution D (selectedColumn a (algebraMap K F z) (i, s)) :=
      (hCBound K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hTwoLt S.alpha_grade_zero_projection hζ hs (i, s)).1
    have hKleinLe : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X := by
      unfold secondaryBound at hN
      rwa [if_neg hd] at hN
    have hPowBound2 := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_scale_bound D S.projectedUnitValuation S.δ0 hHeightEstimates hTwoLt S.alpha_grade_zero_projection
    have hAB := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_error_bound D S.projectedUnitValuation S.δ0 S.alpha_grade_zero_projection
    have hAC := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_max_bound D S.projectedUnitValuation S.δ0 hPowBound2 hAB hTwoLt S.alpha_grade_zero_projection
    have hAD := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_dyadic_scale_bound D S.projectedUnitValuation S.δ0 hPowBound2 hAB hTwoLt S.alpha_grade_zero_projection
    have hAE := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_difference_bound D S.projectedUnitValuation
    have hAF := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_ratio_bound2 D S.projectedUnitValuation
    have hKeyLe := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_product_estimate D S.projectedUnitValuation S.δ0
    have hLogNonneg3 := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_coordinate_bound D S.projectedUnitValuation S.δ0
    have hAI := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_power_bound D S.projectedUnitValuation S.δ0 hHeightEstimates hTwoLt S.alpha_grade_zero_projection
    by_cases hem : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < 1
    · have hR' := hR
      rw [IsAdmissibleBlock, if_pos hem] at hR'
      by_cases hPair2 : S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s) 0) = S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s) 1)
      · exact ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_strict_comparison D S.projectedUnitValuation S.δ0 hAD hAE hAF hKeyLe hTwoLt X hX _ hSolution hem hR' hPair2
          h2 hd hKleinLe
      · exact ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_small_factor_bound D S.projectedUnitValuation S.δ0 hAE hAF hKeyLe hLogNonneg3 hAI hTwoLt X hX _ hSolution hem hR'
          hPair2 h2 hd hKleinLe
    · have hR' := hR
      rw [IsAdmissibleBlock, if_neg hem] at hR'
      exact ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_normalized_bound2 D S.projectedUnitValuation S.δ0 hAC hAD hAE hTwoLt X hX _ hSolution hem hR' h2 hd hKleinLe

theorem quad_norm_coordinate_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp [n746359, Fin.univ_succ, max_assoc]

theorem quad_norm_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (swapPairs3 c) = n746359 w c := by
  rw [quad_norm_coordinate_bound, quad_norm_coordinate_bound]
  exact max_comm _ _

theorem valuation_eq_of_close_powers {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  rcases lt_trichotomy (w x) (w y) with hl | he | hl
  · have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w hMulLe33, map_pow,
      max_eq_right hl.le] at h
    exact absurd h (lt_irrefl _)
  · exact he
  · have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hMulLe33, map_pow, max_eq_left hl.le] at h
    exact absurd h (lt_irrefl _)

theorem derivation_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : NondegenerateSolution D b)
    (hn : o097893 w b ≠ pairMaxRatio w b ^ 8) (s : Bool) : o097893 w (homogeneous_vanish_of_generic s b) < e721402 w (homogeneous_vanish_of_generic s b) ^ 8 := by
  have hUnitBDiff : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination hs.eq
  have hnNonneg : n746359 w b ≠ 0 := by
    have : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
    intro h; apply this; apply le_antisymm _ zero_le
    rw [← h, quad_norm_coordinate_bound]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < n746359 w b ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hnNonneg)
  have hle : o097893 w b ≤ pairMaxRatio w b ^ 8 := by
    unfold o097893 pairMaxRatio; rw [div_pow, div_le_div_iff_of_pos_right hpos]
    have hPair2 : w (octicDifference b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    have h23 : w (octicDifference b) ≤ max (w (b 2)) (w (b 3)) ^ 8 := by
      rw [hUnitBDiff]; refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    rcases min_cases (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> assumption
  have hlt : o097893 w b < pairMaxRatio w b ^ 8 := lt_of_le_of_ne hle hn
  have hp : 0 < n746359 w b := zero_lt_iff.mpr hnNonneg
  have hValueOne : pairMaxRatio w b ≤ e721402 w b := by
    unfold pairMaxRatio e721402; exact (div_le_div_iff_of_pos_right hp).mpr (min_le_left _ _)
  have hDegSqLe : pairMaxRatio w b ≤ e721402 w (swapPairs3 b) := by
    unfold pairMaxRatio e721402; rw [quad_norm_pair_bound]
    exact (div_le_div_iff_of_pos_right hp).mpr (min_le_right _ _)
  have hOEq : o097893 w (swapPairs3 b) = o097893 w b := by
    unfold o097893; rw [quad_norm_pair_bound]
    rw [show octicDifference (swapPairs3 b) = octicDifference b from hUnitBDiff.symm]
  cases s
  · show o097893 w b < e721402 w b ^ 8
    exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le hValueOne 8)
  · show o097893 w (swapPairs3 b) < e721402 w (swapPairs3 b) ^ 8
    rw [hOEq]; exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le hDegSqLe 8)

theorem approximation_add_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hm : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    exact_mod_cast hA.mul g h
  have h0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h0), map_mul]
  exact hm

theorem approximation_mul_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have hm : w (δ (1 * 1) - 1 * δ 1 - 1 * δ 1) ≤ w 2 * (w 1 * w 1) := by
    exact_mod_cast hA.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by simp
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at hm
  exact hm

theorem approximation_power_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using approximation_mul_bound hA
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (approximation_add_bound hA (pow_ne_zero _ hh) hh) ih)

theorem derivation_approximation_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {c : Fin 4 → F} (hs : NondegenerateSolution D c) (two : (2 : F) ≠ 0) :
    weightedSymbol D δ c - weightedSymbol D δ (swapPairs3 c) =
      scaledLambdaSquare D c * (δ (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (octicDifference c / c 1 ^ 8) / (octicDifference c / c 1 ^ 8)) -
      (4 * derivationScale D c + 8 * scaledLambdaSquare D c) *
        (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hba : octicDifference (swapPairs3 c) = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hla : lam D (swapPairs3 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp; ring
  have hA7 : swapPairs3 c 1 = c 3 := rfl
  have haLower2 : swapPairs3 c 3 = c 1 := rfl
  unfold weightedSymbol
  rw [hba, hla, hA7, haLower2]
  unfold symbol
  generalize δ (octicDifference c / c 3 ^ 8) = x1
  generalize δ (octicDifference c / c 1 ^ 8) = scaled_C_zero_add_beta_le_C_zero_aux
  generalize δ (c 1 / c 3) = one_le_y
  generalize δ (c 3 / c 1) = y2
  simp only [scaledLambdaSquare, derivationScale, lam, derivativeBracket, octicDifference, Derivation.leibniz_div, Derivation.leibniz_pow, map_sub,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem valuation_two_error_bound {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (s t e1 e2 : F)
    (hWeightAux4 : w 2 < 1) (he1 : w e1 ≤ w 2) (hESq : w e2 ≤ w 2) (hE : w (2 * s) < X)
    (hT : w t < X) : w (s * e1 - (4 * t + 8 * s) * e2) < X := by
  have hTwoLeOne : w 2 ≤ 1 := hWeightAux4.le
  have hFourth4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact le_trans (mul_le_mul' le_rfl hTwoLeOne) (by rw [mul_one]; exact hTwoLeOne)
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w s * w e1 ≤ w s * w 2 := mul_le_mul' le_rfl he1
      _ = w (2 * s) := by rw [map_mul, mul_comm]
      _ < X := hE
  · rw [show 4 * t + 8 * s = 4 * (t + 2 * s) by ring, map_mul, map_mul]
    calc w 4 * w (t + 2 * s) * w e2 ≤ 1 * w (t + 2 * s) * 1 :=
          mul_le_mul' (mul_le_mul' hFourth4 le_rfl) (le_trans hESq hTwoLeOne)
      _ = w (t + 2 * s) := by rw [one_mul, mul_one]
      _ < X := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hT hE)

theorem derivation_two_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hWeightAux4 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (two : (2 : F) ≠ 0) (hs : NondegenerateSolution D c)
    (hE : w (2 * scaledLambdaSquare D c) < X) (hT : w (derivationScale D c) < X) :
    w (weightedSymbol D δ c - weightedSymbol D δ (swapPairs3 c)) < X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hg1 : octicDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hhAux : c 3 / c 1 ≠ 0 := div_ne_zero h3 h1
  have hLower : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : octicDifference c / c 1 ^ 8 = octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8 := by field_simp
  have he1 : w (δ (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
      δ (octicDifference c / c 1 ^ 8) / (octicDifference c / c 1 ^ 8)) ≤ w 2 := by
    rw [key]
    have hm := approximation_add_bound hA hg1 (pow_ne_zero 8 hhAux)
    have hp := approximation_power_bound hA hhAux 8
    push_cast at hp
    have e : δ (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) =
        -((δ (octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) -
          δ (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) - δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8) +
          (δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8 - 8 * (δ (c 3 / c 1) / (c 3 / c 1)))) := by
      ring
    rw [e, Valuation.map_neg]
    exact le_trans (Valuation.map_add _ _ _) (max_le hm hp)
  have hESq : w (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) ≤ w 2 := by
    have hm := approximation_add_bound hA hLower hhAux
    have hEleven : c 1 / c 3 * (c 3 / c 1) = 1 := by field_simp
    rw [hEleven, div_one] at hm
    have e : δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1) =
        δ 1 - (δ 1 - δ (c 1 / c 3) / (c 1 / c 3) - δ (c 3 / c 1) / (c 3 / c 1)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (approximation_mul_bound hA) hm)
  rw [derivation_approximation_error D δ hs two]
  exact valuation_two_error_bound w X _ _ _ _ hWeightAux4 he1 hESq hE hT

theorem derivation_scale_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hWeightAux4 : w 2 < 1) (two : (2 : F) ≠ 0) (hs : NondegenerateSolution D c) (hR : IsAdmissibleBlock D w δ c)
    (h2 : primaryBoundSquared D w δ c = X ^ 2) (hX : X ≠ 0) (hA : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2)
    (hnb : o097893 w c < e721402 w c ^ 8) : w (2 * scaledLambdaSquare D c) < X ∧ w (derivationScale D c) < X := by
  have hc : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hn := quad_norm_coordinate_bound w c
  have hnNonneg : n746359 w c ≠ 0 := by
    intro h; apply hc 0; apply le_antisymm _ zero_le
    rw [← h, hn]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnpos : 0 < n746359 w c := zero_lt_iff.mpr hnNonneg
  have hBNe5 : w (octicDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold o097893 e721402 at hnb
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hnNonneg))] at hnb
  have hPair2 : w (c 0) = w (c 1) := valuation_eq_of_close_powers w hBNe5
  have hcFirst : max (w (c 0)) (w (c 1)) = w (c 1) := by rw [hPair2, max_self]
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · have hlt : max (w (c 0)) (w (c 1)) < n746359 w c := by
        unfold e721402 at hem; rwa [div_lt_iff₀ hnpos, one_mul] at hem
      rw [hn] at hlt ⊢
      rcases max_cases (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.symm
    · have he := hR.1
      unfold e721402 at he
      rw [quad_norm_pair_bound, div_eq_iff hnNonneg, one_mul] at he
      exact he
  have hUnitBDiff : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold octicDifference; linear_combination hs.eq
  have hDiffPowLt : w (c 2 ^ 8 - c 3 ^ 8) < max (w (c 2)) (w (c 3)) ^ 8 := by
    rw [← hUnitBDiff, h23]
    exact hBNe5.trans_le (pow_le_pow_left₀ zero_le (hn ▸ le_max_left _ _) 8)
  have hc3 : w (c 3) = n746359 w c := by rw [← h23, valuation_eq_of_close_powers w hDiffPowLt, max_self]
  have hem : e721402 w c = w (c 1 / c 3) := by unfold e721402; rw [hcFirst, map_div₀, hc3]
  have hUnitRatioEq : o097893 w c = w (octicDifference c / c 3 ^ 8) := by unfold o097893; rw [map_div₀, map_pow, hc3]
  have hRatioLeOne2 : e721402 w c ≤ 1 := by
    unfold e721402; rw [div_le_iff₀ hnpos, one_mul, hn]; exact le_max_left _ _
  have hn2 : 0 < n746359 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hnNonneg)
  have hep : w (derivativeBracket D c 3 1 / c 3 ^ 2) ≤ f670928 D w c := by
    unfold f670928; rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right hn2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hOLe : w (derivativeBracket D c 1 0 / c 3 ^ 2) ≤ o153732 D w c := by
    unfold o153732; rw [map_div₀, map_pow, hc3]
    have : w (derivativeBracket D c 1 0) = w (derivativeBracket D c 0 1) := by
      rw [show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by unfold derivativeBracket; ring, Valuation.map_neg]
    rw [this]; exact (div_le_div_iff_of_pos_right hn2).mpr (le_max_left _ _)
  have hComponentProductLe : o153732 D w c * f670928 D w c < X := lt_of_pow_lt_pow_left' 2 hA
  constructor
  swap
  · have auxiliaryBlockCompatibility : derivationScale D c = (derivativeBracket D c 3 1 / c 3 ^ 2) * (derivativeBracket D c 1 0 / c 3 ^ 2) * (c 1 / c 3) *
        (c 0 / c 1) ^ 7 := by
      unfold derivationScale lam; field_simp
    have hValRatio : w (c 0 / c 1) = 1 := by rw [map_div₀, hPair2, div_self (hc 1)]
    rw [auxiliaryBlockCompatibility, map_mul, map_mul, map_mul, map_pow, hValRatio, one_pow, mul_one, ← hem]
    calc _ ≤ f670928 D w c * o153732 D w c * 1 := mul_le_mul' (mul_le_mul' hep hOLe) hRatioLeOne2
      _ = o153732 D w c * f670928 D w c := by rw [mul_one, mul_comm]
      _ < X := hComponentProductLe
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
    have hPBound3 : w (derivativeBracket D c 3 1) ≤ w (derivativeBracket D c q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (3, 1))
    have hCombo31Ne : w (derivativeBracket D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.exists_nondegenerate_index 3 1 (by decide))
    have hProdPos : 0 < w (derivativeBracket D c q.1 q.2) := lt_of_lt_of_le (zero_lt_iff.mpr hCombo31Ne) hPBound3
    have hPm : derivativeBracket D c q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff w).mp hProdPos.ne'
    have hFEq7 : f670928 D w c = w (derivativeBracket D c q.1 q.2 / c 3 ^ 2) := by
      unfold f670928; rw [hq, map_div₀, map_pow, hc3]
    have hU : w (c 1 / c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (div_ne_zero h1 h3)
    have hFourth4 : w 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hWeightAux4.le) (by rw [mul_one]; exact hWeightAux4)
    have hMf : ∃ Mf : F, Mf ≠ 0 ∧ max (o097893 w c) (w 4 * e721402 w c ^ 8) = w Mf := by
      rcases le_total (o097893 w c) (w 4 * e721402 w c ^ 8) with h | h
      · refine ⟨4 * (c 1 / c 3) ^ 8, ?_, ?_⟩
        · have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
          exact mul_ne_zero h4 (pow_ne_zero _ (div_ne_zero h1 h3))
        · rw [max_eq_right h, hem, map_mul, map_pow]
      · exact ⟨octicDifference c / c 3 ^ 8, div_ne_zero hbe (pow_ne_zero _ h3), by rw [max_eq_left h, hUnitRatioEq]⟩
    obtain ⟨Mf, hMfNonneg, hMove⟩ := hMf
    have hMaxLtN : w Mf < w (c 1 / c 3) ^ 8 := by
      rw [← hMove, ← hem]
      refine max_lt hnb (mul_lt_of_lt_one_left ?_ hFourth4)
      rw [hem]; exact zero_lt_iff.mpr (pow_ne_zero _ hU)
    have hpos : p531163 D w c = w ((derivativeBracket D c q.1 q.2 / c 3 ^ 2) ^ 4 * (octicDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * Mf)) := by
      unfold p531163; rw [hMove, hFEq7, hUnitRatioEq, hem]; simp only [map_div₀, map_mul, map_pow]
    have hPLeXSq : p531163 D w c ≤ X ^ 2 := by
      rw [← h2]; unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hRBound3 : w (derivativeBracket D c 3 1 / derivativeBracket D c q.1 q.2) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ hProdPos, one_mul]; exact hPBound3
    have hIdentity11 : (2 * scaledLambdaSquare D c) ^ 2 * (c 1 / c 3) ^ 8 =
        (derivativeBracket D c q.1 q.2 / c 3 ^ 2) ^ 4 * (octicDifference c / c 3 ^ 8) ^ 2 / ((c 1 / c 3) ^ 4 * Mf) * Mf *
          (derivativeBracket D c 3 1 / derivativeBracket D c q.1 q.2) ^ 4 := by
      unfold scaledLambdaSquare lam; field_simp
    have e : w (2 * scaledLambdaSquare D c) ^ 2 * w (c 1 / c 3) ^ 8 =
        p531163 D w c * w Mf * w (derivativeBracket D c 3 1 / derivativeBracket D c q.1 q.2) ^ 4 := by
      rw [hpos]; simp only [← map_pow, ← map_mul]; exact congrArg w hIdentity11
    have hX2 : 0 < X ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hX)
    have key : w (2 * scaledLambdaSquare D c) ^ 2 * w (c 1 / c 3) ^ 8 < X ^ 2 * w (c 1 / c 3) ^ 8 := by
      rw [e]
      calc p531163 D w c * w Mf * w (derivativeBracket D c 3 1 / derivativeBracket D c q.1 q.2) ^ 4 ≤ X ^ 2 * w Mf * 1 :=
            mul_le_mul' (mul_le_mul' hPLeXSq le_rfl) (pow_le_one₀ zero_le hRBound3)
        _ = X ^ 2 * w Mf := mul_one _
        _ < X ^ 2 * w (c 1 / c 3) ^ 8 := mul_lt_mul_of_pos_left hMaxLtN hX2
    exact lt_of_pow_lt_pow_left' 2 (lt_of_mul_lt_mul_right' key)

theorem frame_reduction_of_error_bounds (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X) :
    o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hWeightAux4 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hzAux6 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have two : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hCAux := hCBound K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hWeightAux4 S.alpha_grade_zero_projection hzAux6 hs (i, s)
  have hSAux2 : NondegenerateSolution D (reorderCoordinates (algebraMap K F z) i a) :=
    (hCBound K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hWeightAux4 S.alpha_grade_zero_projection hzAux6 hs (i, false)).1
  have hSc := hCAux.1
  obtain ⟨hNormBound2, heF⟩ := derivation_scale_bound hDataZ hF
  have hX : X ≠ 0 := ht.1.1
  have hnb : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) <
      e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 := derivation_approximation_bound hSAux2 hNormBound2 s
  refine ⟨hnb, ?_⟩
  have hle : S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 ≤ X ^ 2 := by
    rw [← h2]; unfold primaryBoundSquared; rw [if_pos hnb]; exact le_max_right _ _
  have hle' : S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have hNonzero : S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ≠ X := by
    cases s
    · exact heF
    · have hA := dyadic_frame_reduction hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF true hR h2 hN
      obtain ⟨hE, hT⟩ := derivation_scale_error_bound D S.projectedUnitValuation S.δ0 _ X hWeightAux4 two hSc hR h2 hX hA hnb
      have hd := derivation_two_error_bound D S.projectedUnitValuation S.δ0 _ X hWeightAux4 S.alpha_grade_zero_projection two hSc hE hT
      have hMaxSwap : swapPairs3 (selectedColumn a (algebraMap K F z) (i, true)) = reorderCoordinates (algebraMap K F z) i a := by
        funext k; fin_cases k <;> rfl
      rw [hMaxSwap] at hd
      intro heq
      apply heF
      have e : weightedSymbol D S.δ0 (reorderCoordinates (algebraMap K F z) i a) =
          weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, true)) -
            (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, true)) -
              weightedSymbol D S.δ0 (reorderCoordinates (algebraMap K F z) i a)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [heq]; exact hd)]
      exact heq
  exact pow_lt_pow_left₀ (lt_of_le_of_ne hle' hNonzero) zero_le two_ne_zero

theorem derivation_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hpos : p531163 D w c = X ^ 2) (hem : e721402 w c ≠ 0)
    (hd : X ^ 2 ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    o097893 w c ≤ w 4 * e721402 w c ^ 8 := by
  by_contra hlt
  rw [not_le] at hlt
  have hnb : 0 < o097893 w c := lt_of_le_of_lt zero_le hlt
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, sq]
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hep : f670928 D w c ≠ 0 := by
    intro h0
    apply hX2
    rw [← hpos]
    simp [p531163, h0]
  have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = o097893 w c := max_eq_left hlt.le
  have hden : 0 < e721402 w c ^ 4 * o097893 w c := mul_pos (pow_pos (zero_lt_iff.mpr hem) 4) hnb
  have heq : f670928 D w c ^ 4 * o097893 w c ^ 2 = X ^ 2 * (e721402 w c ^ 4 * o097893 w c) := by
    have h := hpos
    unfold p531163 at h
    rw [hmax, div_eq_iff hden.ne'] at h
    exact h
  have hle : f670928 D w c ^ 4 * o097893 w c ^ 2 ≤
      (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) := by
    rw [heq]
    gcongr
  have hq : 0 < f670928 D w c ^ 4 * o097893 w c := mul_pos (pow_pos (zero_lt_iff.mpr hep) 4) hnb
  have e1 : f670928 D w c ^ 4 * o097893 w c ^ 2 = (f670928 D w c ^ 4 * o097893 w c) * o097893 w c := by
    rw [sq, mul_assoc]
  have e2 : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) =
      (f670928 D w c ^ 4 * o097893 w c) * (w 4 * e721402 w c ^ 8) := by
    rw [h4, show e721402 w c ^ 8 = e721402 w c ^ 4 * e721402 w c ^ 4 by rw [← pow_add]]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [e1, e2, mul_le_mul_iff_right₀ hq] at hle
  exact absurd hle (not_le.mpr hlt)

namespace normalized_frame_reduction

theorem derivation_square_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    deletedRowDerivativeMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      derivativeBracket D g 3 1 * (δ (g 2 / g 3 * g 3) - g 2 / g 3 * δ (g 3) - g 3 * δ (g 2 / g 3)) -
      (δ (g 1 / g 3 * g 3) - g 1 / g 3 * δ (g 3) - g 3 * δ (g 1 / g 3)) * derivativeBracket D g 3 2 := by
  rw [div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h3]
  simp only [deletedRowDerivativeMinor, symbol, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Derivation.leibniz_div, smul_eq_mul, Fin.succAbove_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have e3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [e3]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

theorem derivation_fourth_power_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (hap : IsApproximateDerivation2 2 w δ)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    w (deletedRowDerivativeMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (derivativeBracket D g 3 1) * w (g 2)) (w (g 1) * w (derivativeBracket D g 3 2)) := by
  have hB := hap.mul (g 2 / g 3) (g 3)
  have hb := hap.mul (g 1 / g 3) (g 3)
  rw [show w (g 2 / g 3) * w (g 3) = w (g 2) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hB
  rw [show w (g 1 / g 3) * w (g 3) = w (g 1) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hb
  simp only [Nat.cast_ofNat] at hB hb
  rw [derivation_square_estimate D δ g h1 h2 h3]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (derivativeBracket D g 3 1) * (w 2 * w (g 2)) := by gcongr
      _ = w 2 * (w (derivativeBracket D g 3 1) * w (g 2)) := mul_left_comm _ _ _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ (w 2 * w (g 1)) * w (derivativeBracket D g 3 2) := by gcongr
      _ = w 2 * (w (g 1) * w (derivativeBracket D g 3 2)) := mul_assoc _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem approximation_difference_estimate {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem approximation_product_estimate {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (u v : F) (hu : u ≠ 0) (hWitness : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have hw : w (u * v) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hu hWitness)
  rw [← Valuation.map_mul] at h
  rw [e, map_div₀]
  calc w (δ (u * v) - u * δ v - v * δ u) / w (u * v)
      ≤ w 2 * w (u * v) / w (u * v) := by gcongr; exact zero_le
    _ = w 2 := mul_div_cancel_right₀ _ hw

theorem approximation_square_estimate {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (y : F) (hy : y ≠ 0) :
    ∀ n : ℕ, w (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) ≤ w 2
  | 0 => by simpa using approximation_difference_estimate w δ hap
  | n + 1 => by
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le
      (approximation_product_estimate w δ hap _ _ (pow_ne_zero _ hy) hy)
      (approximation_square_estimate w δ hap y hy n))

theorem approximation_fourth_power_estimate {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have hyBound10 : y ^ 8 ≠ 0 := pow_ne_zero _ hy
    have hq : x / y ^ 8 ≠ 0 := div_ne_zero hx hyBound10
    have h1 := approximation_product_estimate w δ hap (x / y ^ 8) (y ^ 8) hq hyBound10
    rw [div_mul_cancel₀ x hyBound10] at h1
    have h2 := approximation_square_estimate w δ hap y hy 8
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h := approximation_product_estimate w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy, div_one] at h
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 - (δ 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (approximation_difference_estimate w δ hap) h)

theorem dyadic_residual_bound {F : Type} [Field F] (w : Valuation F Γ) (Y a R E P : F)
    (h2 : w 2 < 1) (hY : w (Y - 1) < 1) (hIntBound2 : w 2 < w (Y ^ 4 - 1))
    (hR : w (R - (Y ^ 4 - 1)) ≤ max (w (2 * (Y ^ 2 - 1))) (max (w 4) (w (Y ^ 8 - 1))))
    (hE : w E < w P * w (Y ^ 4 - 1)) (hESpec : E = P * (Y ^ 8 * a + R)) :
    w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1) := by
  set d := w (Y ^ 4 - 1) with hd
  have hYBound : w Y = 1 := by
    have e : Y = 1 + (Y - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hY]
  have hYProp : ∀ n : ℕ, w (Y ^ n) = 1 := fun n => by rw [map_pow, hYBound, one_pow]
  have hdNonneg : 0 < d := lt_of_le_of_lt zero_le' hIntBound2
  have hBasicBound : d < 1 := by
    have e : Y ^ 4 - 1 = (Y - 1) * (Y ^ 3 + Y ^ 2 + Y + 1) := by ring
    have hq : w (Y ^ 3 + Y ^ 2 + Y + 1) ≤ 1 :=
      Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ (hYProp 3).le
        (hYProp 2).le) hYBound.le) (map_one w).le
    rw [hd, e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hY
  have hMulLe33 : w (Y ^ 8 - 1) = d ^ 2 := by
    have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hIntBound2, sq]
  have hDegreeLe : d ^ 2 < d := by rw [sq]; exact mul_lt_of_lt_one_left hdNonneg hBasicBound
  have hDistLe5 : 0 < d ^ 2 := pow_pos hdNonneg 2
  have hRAux : w (R - (Y ^ 4 - 1)) < d := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ (by rw [hMulLe33]; exact hDegreeLe)))
    · have hq : w (Y ^ 2 - 1) ≤ 1 := Valuation.map_sub_le _ (hYProp 2).le (map_one w).le
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hIntBound2
    · have e : (4 : F) = 2 * 2 := by norm_num
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) hIntBound2
  have hP : 0 < w P := by
    rcases eq_or_lt_of_le (zero_le' : (0 : Γ) ≤ w P) with h | h
    · rw [← h, zero_mul] at hE
      exact absurd hE (not_lt.mpr zero_le')
    · exact h
  have hS : w (Y ^ 8 * a + R) < d := by
    rw [hESpec, map_mul, mul_lt_mul_iff_right₀ hP] at hE
    exact hE
  set u := Y ^ 8 * a + (Y ^ 4 - 1) with huDef
  have hu : w u < d := by
    have e : u = (Y ^ 8 * a + R) - (R - (Y ^ 4 - 1)) := by rw [huDef]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hS hRAux
  have key : Y ^ 16 * (a ^ 2 - (Y ^ 8 - 1)) =
      (Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2 := by
    rw [huDef]; ring
  have hw : w (a ^ 2 - (Y ^ 8 - 1)) =
      w ((Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2) := by
    rw [← key, map_mul, hYProp, one_mul]
  rw [hw, hMulLe33]
  have t1 : w ((Y ^ 8 - 1) * (1 - Y ^ 16)) < d ^ 2 := by
    have e : 1 - Y ^ 16 = -((Y ^ 8 - 1) * (Y ^ 8 + 1)) := by ring
    have hq : w (Y ^ 8 + 1) ≤ 1 := Valuation.map_add_le _ (hYProp 8).le (map_one w).le
    have hSixteenLe : w (1 - Y ^ 16) < 1 := by
      rw [e, Valuation.map_neg, map_mul, hMulLe33]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (lt_trans hDegreeLe hBasicBound)
    rw [map_mul, hMulLe33]
    exact mul_lt_of_lt_one_right hDistLe5 hSixteenLe
  have t2 : w (2 * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, ← hd, sq]
    exact mul_lt_mul_of_pos_right hIntBound2 hdNonneg
  have hEstimate13 : w (2 * u * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, map_mul, ← hd, sq]
    refine mul_lt_mul_of_pos_right ?_ hdNonneg
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hu
  have zilber_pink_of_orthogonal_to_both : w (u ^ 2) < d ^ 2 := by
    rw [map_pow, sq, sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le zero_le')
      (mul_lt_mul_of_pos_right hu hdNonneg)
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) hEstimate13) zilber_pink_of_orthogonal_to_both

theorem valuation_pair_of_common_bound {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hb : w (x ^ 8 - y ^ 8) < N ^ 8) (hm : max (w x) (w y) = N) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hMulLe33, map_pow, ← hm, max_eq_right h.le] at hb
    exact absurd hb (lt_irrefl _)
  · rw [← h, max_self] at hm
    exact ⟨hm, h ▸ hm⟩
  · have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow, ← hm, max_eq_left h.le] at hb
    exact absurd hb (lt_irrefl _)

theorem quad_norm_le_of_coordinate_bounds {F : Type} [Field F] (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ)
    (h : ∀ k, w (g k) = N) : n746359 w g = N := by
  unfold n746359
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem dyadic_square_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) = 1) : w (x ^ 2 - 1) = 1 := by
  have hp : w (x + 1) = 1 := by
    rw [show x + 1 = (x - 1) + 2 by ring,
      Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact h2), hx]
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul, hx, hp, one_mul]

theorem dyadic_fourth_power_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hle : w (x - 1) ≤ 1) (hMulLe33 : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine lt_of_le_of_ne hle fun h => ?_
  have a := dyadic_square_bound w h2 x h
  have b := dyadic_square_bound w h2 (x ^ 2) a
  have c := dyadic_square_bound w h2 ((x ^ 2) ^ 2) b
  rw [show x ^ 8 = ((x ^ 2) ^ 2) ^ 2 by ring, c] at hMulLe33
  exact lt_irrefl _ hMulLe33

theorem derivation_residual_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ) (h2 : w 2 < 1)
    (hg : ∀ k, g k ≠ 0) (hN : ∀ k, w (g k) = N) (hb : w (g 2 ^ 8 - g 3 ^ 8) < N ^ 8)
    (hPair2 : w (derivativeBracket D g 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D g q.1 q.2))
    (h23 : w (derivativeBracket D g 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D g q.1 q.2)) :
    (∀ k, w (g k) = n746359 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧ w (lam D g) = f670928 D w g := by
  have hnA := quad_norm_le_of_coordinate_bounds w g N hN
  have hNBound : N ≠ 0 := by rw [← hN 0]; exact (map_ne_zero w).mpr (hg 0)
  have hpBound : 0 < N := zero_lt_iff.mpr hNBound
  refine ⟨fun k => by rw [hnA, hN], ?_, ?_⟩
  · apply dyadic_fourth_power_bound w h2
    · rw [show g 2 / g 3 - 1 = (g 2 - g 3) / g 3 by field_simp [hg 3], map_div₀, hN 3,
        div_le_one₀ hpBound]
      exact Valuation.map_sub_le _ (hN 2).le (hN 3).le
    · rw [show (g 2 / g 3) ^ 8 - 1 = (g 2 ^ 8 - g 3 ^ 8) / g 3 ^ 8 by field_simp [hg 3],
        map_div₀, map_pow, hN 3, div_lt_one₀ (pow_pos hpBound 8)]
      exact hb
  · set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D g q.1 q.2) with hM
    set u : Fin 4 → F := fun k => g 1 * g 3 * (D (g k) / g k) with hu
    have hNN : N * N ≠ 0 := mul_ne_zero hNBound hNBound
    have key : ∀ i j, w (derivativeBracket D g i j) = w (u j - u i) := by
      intro i j
      have e : derivativeBracket D g i j * (g 1 * g 3) = g i * g j * (u j - u i) := by
        simp only [derivativeBracket, hu]
        field_simp [hg i, hg j]
      have e' := congrArg w e
      rw [map_mul, map_mul, map_mul, map_mul, hN, hN, hN, hN] at e'
      exact mul_right_cancel₀ hNN (by rw [e', mul_comm])
    have hMBound : 0 < M := lt_of_le_of_lt zero_le hPair2
    have h31 : w (derivativeBracket D g 3 1) = M := by
      refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D g q.1 q.2))
        (Finset.mem_univ (3, 1))) (not_lt.mp fun hlt => ?_)
      have hd : ∀ k, w (u k - u 1) < M := by
        intro k
        fin_cases k
        · show w (u 0 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hPair2
        · show w (u 1 - u 1) < M
          simp [hMBound]
        · show w (u 2 - u 1) < M
          rw [show u 2 - u 1 = (u 3 - u 1) - (u 3 - u 2) by ring]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_sub_swap, ← key]; exact hlt
          · rw [← key]; exact h23
        · show w (u 3 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hlt
      have imported_bound_spec : M < M := by
        rw [Finset.sup_lt_iff (by simpa using hMBound)]
        intro q _
        rw [key, show u q.2 - u q.1 = (u q.2 - u 1) - (u q.1 - u 1) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd _) (hd _))
      exact lt_irrefl _ imported_bound_spec
    rw [lam, map_div₀, map_mul, h31, hN, hN, f670928, hnA, sq]

theorem derivation_residual_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : ¬ e721402 w c < 1)
    (hR : e721402 w (swapPairs3 c) = 1 ∧ o097893 w c < 1 ∧ o153732 D w c < f670928 D w c ∧ normalizedCubicMinorSup D w δ c < f670928 D w c) :
    ∀ g ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)), (∀ k, w (g k) = n746359 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = f670928 D w g := by
  have hNonzero := hs.ne
  set N := n746359 w c with hNSpec
  have hc0 : 0 < w (c 0) := (Valuation.pos_iff w).mpr (hNonzero 0)
  have hle : ∀ k, w (c k) ≤ N := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hpBound : 0 < N := lt_of_lt_of_le hc0 (hle 0)
  have hNBound : N ≠ 0 := hpBound.ne'
  have hbe : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold octicDifference
    linear_combination hs.eq
  have hb : w (octicDifference c) < N ^ 8 := by
    have h := hR.2.1
    unfold o097893 at h
    rwa [div_lt_one₀ (pow_pos hpBound 8)] at h
  have hMEq5 : max (w (c 0)) (w (c 1)) = N := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => hem ?_)
    unfold e721402
    rw [div_lt_one₀ hpBound]
    exact hlt
  obtain ⟨h0, h1⟩ := valuation_pair_of_common_bound w (c 0) (c 1) N (by unfold octicDifference at hb; exact hb) hMEq5
  have hac : ∀ i, swapPairs3 c (i + 2) = c i := by
    intro i
    fin_cases i <;> rfl
  have hMaxLast : max (w (c 2)) (w (c 3)) = N := by
    have h := hR.1
    unfold e721402 at h
    have haAux3 : 0 < n746359 w (swapPairs3 c) := lt_of_lt_of_le hc0
      (by rw [← hac 0]; exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ _))
    rw [div_eq_one_iff_eq haAux3.ne'] at h
    change max (w (c 2)) (w (c 3)) = n746359 w (swapPairs3 c) at h
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    rw [h, ← h0, ← hac 0]
    exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ _)
  obtain ⟨h2', h3⟩ := valuation_pair_of_common_bound w (c 2) (c 3) N (by rw [← hbe]; exact hb) hMaxLast
  have hN : ∀ k, w (c k) = N := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2'
    · exact h3
  have hnn := hR.2.2.1
  unfold o153732 f670928 at hnn
  rw [div_lt_div_iff_of_pos_right (pow_pos hpBound 2)] at hnn
  have hpa : ∀ i j, derivativeBracket D (swapPairs3 c) (i + 2) (j + 2) = derivativeBracket D c i j := by
    intro i j
    simp only [derivativeBracket, hac]
  have hMSq : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 c) q.1 q.2) := by
    refine Finset.sup_le fun q _ => ?_
    rw [← hpa]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  intro g hg
  rcases hg with rfl | rfl
  · exact derivation_residual_bound D w g N h2 hNonzero hN (by rw [← hbe]; exact hb)
      (lt_of_le_of_lt (le_max_left _ _) hnn) (lt_of_le_of_lt (le_max_right _ _) hnn)
  · have hEntry01 : derivativeBracket D (swapPairs3 c) 0 1 = derivativeBracket D c 2 3 := hpa 2 3
    have hPP23Eq : derivativeBracket D (swapPairs3 c) 2 3 = derivativeBracket D c 0 1 := hpa 0 1
    refine derivation_residual_bound D w (swapPairs3 c) N h2 (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · fin_cases k <;> exact hNonzero _
    · fin_cases k
      · exact h2'
      · exact h3
      · exact h0
      · exact h1
    · show w (c 0 ^ 8 - c 1 ^ 8) < N ^ 8
      unfold octicDifference at hb
      exact hb
    · rw [hEntry01]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hnn hMSq)
    · rw [hPP23Eq]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnn hMSq)

theorem valuation_of_four_lt_value {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (h : w 4 < w (Y ^ 8 - 1)) : w 2 < w (Y ^ 4 - 1) ∧ w (Y ^ 8 - 1) = w (Y ^ 4 - 1) ^ 2 := by
  have h4 : w 4 = w 2 * w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
  have hlt : w 2 < w (Y ^ 4 - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : w ((Y ^ 4 - 1) + 2) ≤ w 2 := Valuation.map_add_le w hle le_rfl
    have hMulLe33 : w (Y ^ 8 - 1) ≤ w 4 := by
      rw [e, map_mul, h4]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr hMulLe33)
  refine ⟨hlt, ?_⟩
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hlt, sq]

theorem valuation_of_close_difference {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (hY : w (Y - 1) < 1) : w (Y ^ 4 - 1) < 1 := by
  have hYBound : w Y ≤ 1 := by
    have e : Y = (Y - 1) + 1 := by ring
    rw [e]
    exact Valuation.map_add_le w hY.le (by rw [map_one])
  have hk : ∀ k : ℕ, w (Y ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' hYBound k
  have hs : w (((Y ^ 3 + Y ^ 2) + Y) + 1) ≤ 1 :=
    Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w (hk 3) (hk 2)) hYBound)
      (by rw [map_one])
  have e : Y ^ 4 - 1 = (Y - 1) * (((Y ^ 3 + Y ^ 2) + Y) + 1) := by ring
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hY

theorem derivation_leading_term_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : ¬ e721402 w c < 1)
    (hu : ∀ g ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)), (∀ k, w (g k) = n746359 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = f670928 D w g)
    (hpos : p531163 D w c = X ^ 2) (hlt : w 4 * e721402 w c ^ 8 < o097893 w c)
    (hTwoLe : w (weightedSymbol D δ c) ^ 2 < X ^ 2)
    (hcc : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) ≤ w 2 * max (w (scaledLambdaSquare D c))
      (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) -
        8 * scaledLambdaSquare D c))) :
    ∀ g ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)), w 2 < w ((g 2 / g 3) ^ 4 - 1) ∧
      X = f670928 D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1) ∧
      w (weightedSymbol D δ g) < w ((g 3 / g 1) ^ 4 * lam D g ^ 2) * w ((g 2 / g 3) ^ 4 - 1) := by
  have hNonzero := hs.ne
  obtain ⟨hu0, hYProperty, hLowerBound⟩ := hu c (Set.mem_insert _ _)
  obtain ⟨-, -, hlAux⟩ := hu (swapPairs3 c) (Set.mem_insert_of_mem _ rfl)
  have hnA : n746359 w c ≠ 0 := by rw [← hu0 0]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hMaxNe2 : 0 < n746359 w c := zero_lt_iff.mpr hnA
  have hRatioSwapOne : e721402 w c = 1 := by
    unfold e721402
    rw [hu0 0, hu0 1, max_self, div_self hnA]
  rw [hRatioSwapOne, one_pow, mul_one] at hlt
  have hUnitBEq2 : octicDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    have h3 := hNonzero 3
    unfold octicDifference
    rw [div_pow]
    field_simp
    linear_combination hs.eq
  have hUnitB2 : octicDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have h1 := hNonzero 1
    unfold octicDifference
    rw [div_pow]
    field_simp
  have hOEq2 : o097893 w c = w ((c 2 / c 3) ^ 8 - 1) := by
    unfold o097893
    rw [hUnitBEq2, map_mul, map_pow, hu0 3, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  have hOEq : o097893 w c = w ((c 0 / c 1) ^ 8 - 1) := by
    unfold o097893
    rw [hUnitB2, map_mul, map_pow, hu0 1, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  obtain ⟨hBSq, hRatioPowEight⟩ := valuation_of_four_lt_value w (c 2 / c 3) (hOEq2 ▸ hlt)
  obtain ⟨hAFour, hEighthPower2⟩ := valuation_of_four_lt_value w (c 0 / c 1) (hOEq ▸ hlt)
  have hFourthPowEq : w ((c 0 / c 1) ^ 4 - 1) = w ((c 2 / c 3) ^ 4 - 1) := by
    rw [← pow_left_inj₀ zero_le zero_le two_ne_zero, ← hEighthPower2, ← hOEq, hOEq2, hRatioPowEight]
  have hBasicBound : w ((c 2 / c 3) ^ 4 - 1) < 1 := valuation_of_close_difference w _ hYProperty
  have hdNonneg : 0 < w ((c 2 / c 3) ^ 4 - 1) := lt_of_le_of_lt zero_le hBSq
  have hONe : o097893 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have hLamNonneg : lam D c ≠ 0 :=
    div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hPos10 : 0 < f670928 D w c := by
    rw [← hLowerBound]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hLamNonneg)
  have hEVal : 0 < f670928 D w c ^ 2 := pow_pos hPos10 2
  have hLogDerivEq3 : lam D (swapPairs3 c) = - lam D c := by
    unfold lam derivativeBracket swapPairs3
    simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero]
    ring
  have hECompare : f670928 D w (swapPairs3 c) = f670928 D w c := by
    rw [← hlAux, hLogDerivEq3, Valuation.map_neg, hLowerBound]
  have hX : X = f670928 D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1) := by
    have hp : p531163 D w c = f670928 D w c ^ 4 * o097893 w c := by
      unfold p531163
      simp only [hRatioSwapOne, one_pow, one_mul, mul_one]
      rw [max_eq_left hlt.le, sq, mul_div_assoc, mul_div_cancel_right₀ _ hONe]
    rw [hp, hOEq2, hRatioPowEight] at hpos
    have e : X ^ 2 = (f670928 D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1)) ^ 2 := by
      rw [← hpos]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp e
  have hXZero : 0 < X := by rw [hX]; exact mul_pos hEVal hdNonneg
  have hComponent : w (weightedSymbol D δ c) < X := (sq_lt_sq₀ zero_le zero_le).mp hTwoLe
  have hEighthPower : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * (2 * 2) by norm_num, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)
  have hEightLe5 : w 8 ≤ 1 := le_trans hEighthPower h2.le
  have hdiff : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) < X := by
    by_cases hTwoNe2 : (2 : F) = 0
    · rw [hTwoNe2, map_zero, zero_mul] at hcc
      exact lt_of_le_of_lt hcc hXZero
    have h1 := hNonzero 1
    have h3 := hNonzero 3
    have hOffNe : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
    have hUnitBVal3 : w (octicDifference c) = o097893 w c * n746359 w c ^ 8 := by
      unfold o097893
      rw [div_mul_cancel₀ _ (pow_ne_zero 8 hnA)]
    have cyclotomic_pair_admissible : w 2 * w (scaledLambdaSquare D c) = f670928 D w c ^ 2 * o097893 w c := by
      have e : scaledLambdaSquare D c * (2 * c 1 ^ 4 * c 3 ^ 4) = lam D c ^ 2 * octicDifference c := by
        unfold scaledLambdaSquare
        field_simp
      have e1 := congrArg w e
      simp only [map_mul, map_pow, hu0 1, hu0 3, hLowerBound, hUnitBVal3] at e1
      apply mul_right_cancel₀ (pow_ne_zero 8 hnA)
      calc w 2 * w (scaledLambdaSquare D c) * n746359 w c ^ 8 = w (scaledLambdaSquare D c) * (w 2 * n746359 w c ^ 4 * n746359 w c ^ 4) := by
            rw [show w 2 * n746359 w c ^ 4 * n746359 w c ^ 4 = w 2 * n746359 w c ^ 8 by
              rw [mul_assoc, ← pow_add]]
            ac_rfl
        _ = f670928 D w c ^ 2 * (o097893 w c * n746359 w c ^ 8) := e1
        _ = f670928 D w c ^ 2 * o097893 w c * n746359 w c ^ 8 := by rw [mul_assoc]
    have hG : octicDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [hUnitBEq2]
      field_simp
    have hHeightSum : D (c 2 / c 3) * c 3 ^ 2 = derivativeBracket D c 3 2 := by
      unfold derivativeBracket
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have hGEq3 : D (octicDifference c / c 3 ^ 8) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [hG, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hwB : w (c 2 / c 3) = 1 := by
      rw [map_div₀, hu0 2, hu0 3, div_self hnA]
    have hDerivLe : w (D (c 2 / c 3)) ≤ f670928 D w c := by
      have e := congrArg w hHeightSum
      rw [map_mul, map_pow, hu0 3] at e
      have hle : w (derivativeBracket D c 3 2) ≤ f670928 D w c * n746359 w c ^ 2 := by
        unfold f670928
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
        exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
          (Finset.mem_univ (3, 2))
      rw [← e] at hle
      exact (mul_le_mul_iff_left₀ (pow_pos hMaxNe2 2)).mp hle
    set T := octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))
      with hTDef
    have eT : T * (2 * c 1 ^ 4) = lam D c * c 3 ^ 4 * D (octicDifference c / c 3 ^ 8) := by
      rw [hTDef]
      field_simp
    have hT : w 2 * w T ≤ w 8 * f670928 D w c ^ 2 := by
      have e1 := congrArg w eT
      simp only [map_mul, map_pow, hu0 1, hu0 3, hLowerBound] at e1
      have e2 : w 2 * w T = f670928 D w c * w (D (octicDifference c / c 3 ^ 8)) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hnA)
        calc w 2 * w T * n746359 w c ^ 4 = w T * (w 2 * n746359 w c ^ 4) := by ac_rfl
          _ = f670928 D w c * n746359 w c ^ 4 * w (D (octicDifference c / c 3 ^ 8)) := e1
          _ = _ := by ac_rfl
      rw [e2, hGEq3, map_mul, map_mul, map_pow, hwB, one_pow, mul_one, sq]
      calc f670928 D w c * (w 8 * w (D (c 2 / c 3))) ≤ f670928 D w c * (w 8 * f670928 D w c) := by
            gcongr
        _ = w 8 * (f670928 D w c * f670928 D w c) := by ac_rfl
    have hMul3 : w 2 * w (scaledLambdaSquare D c) < X := by
      rw [cyclotomic_pair_admissible, hX, hOEq2, hRatioPowEight]
      apply mul_lt_mul_of_pos_left _ hEVal
      calc w ((c 2 / c 3) ^ 4 - 1) ^ 2 < w ((c 2 / c 3) ^ 4 - 1) * 1 := by
            rw [sq]
            exact mul_lt_mul_of_pos_left hBasicBound hdNonneg
        _ = _ := mul_one _
    have hBetaT2 : w 2 * w T < X := by
      refine lt_of_le_of_lt hT ?_
      rw [hX, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hEighthPower hBSq) hEVal
    have hL : w (T - 8 * scaledLambdaSquare D c) ≤ max (w T) (w (scaledLambdaSquare D c)) :=
      Valuation.map_sub_le w (le_max_left _ _)
        (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hEightLe5) (le_max_right _ _))
    have hmax : ∀ a b : Γ, w 2 * a < X → w 2 * b < X → w 2 * max a b < X := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    refine lt_of_le_of_lt hcc (hmax _ _ hMul3 ?_)
    exact lt_of_le_of_lt (by gcongr) (hmax _ _ hBetaT2 hMul3)
  have hEA : w (weightedSymbol D δ (swapPairs3 c)) < X := by
    have e : weightedSymbol D δ (swapPairs3 c) = (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) + weightedSymbol D δ c := by ring
    rw [e]
    exact Valuation.map_add_lt w hdiff hComponent
  have hRatio31Unit : w ((c 3 / c 1) ^ 4 * lam D c ^ 2) = f670928 D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, hLowerBound]
  have hVal13 : w ((c 1 / c 3) ^ 4 * lam D (swapPairs3 c) ^ 2) = f670928 D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, hlAux,
      hECompare]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro g (rfl | rfl)
  · refine ⟨hBSq, hX, ?_⟩
    rw [hRatio31Unit, ← hX]
    exact hComponent
  · show w 2 < w ((c 0 / c 1) ^ 4 - 1) ∧ X = f670928 D w (swapPairs3 c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ∧
      w (weightedSymbol D δ (swapPairs3 c)) < w ((c 1 / c 3) ^ 4 * lam D (swapPairs3 c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1)
    rw [hECompare, hVal13, hFourthPowEq, ← hX]
    exact ⟨hBSq, rfl, hEA⟩

theorem derivation_linear_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0) :
    firstChartExpression D δ g = (g 1 * g 2 * g 3) ^ 2 * ((4 * deletedRowDerivativeMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) / g 0 ^ 7 := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  unfold firstChartExpression m768693 lam derivativeBracket
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem derivation_quadratic_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = n746359 w g) :
    chartBound5 D w δ g = w ((4 * deletedRowDerivativeMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) := by
  have hN : n746359 w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  unfold chartBound5
  rw [if_pos (hu 0), derivation_linear_error_bound D δ g hg, map_div₀, map_mul, map_pow, map_pow,
    map_mul, map_mul, hu 0, hu 1, hu 2, hu 3, mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN)]
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem derivation_combined_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = n746359 w g)
    (hm : w (deletedRowDerivativeMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (derivativeBracket D g 3 1) * w (g 2)) (w (g 1) * w (derivativeBracket D g 3 2))) :
    w (4 * deletedRowDerivativeMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * w 2 * w 2 * f670928 D w g := by
  have hN : n746359 w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  have hP : g 1 * g 2 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hg 1) (hg 2)) (hg 3)
  have hsup : ∀ i j, w (derivativeBracket D g i j) ≤ f670928 D w g * n746359 w g ^ 2 := by
    intro i j
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D g q.1 q.2)) (Finset.mem_univ (i, j))
  have e1 : 4 * deletedRowDerivativeMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      2 * 2 * (deletedRowDerivativeMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) /
        (g 1 * g 2 * g 3) := by
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    field_simp
    ring
  have hmax : max (w (derivativeBracket D g 3 1) * w (g 2)) (w (g 1) * w (derivativeBracket D g 3 2)) ≤
      f670928 D w g * n746359 w g ^ 2 * n746359 w g := by
    rw [hu 1, hu 2]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hsup 3 1) zero_le'
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup 3 2) zero_le'
  have hpos : 0 < n746359 w g * n746359 w g * n746359 w g := by
    have := zero_lt_iff.mpr hN
    positivity
  rw [e1, map_div₀, map_mul, map_mul, map_mul, map_mul, hu 1, hu 2, hu 3, div_le_iff₀ hpos]
  calc w 2 * w 2 * w (deletedRowDerivativeMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3))
      ≤ w 2 * w 2 * (w 2 * (f670928 D w g * n746359 w g ^ 2 * n746359 w g)) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmax zero_le'))
          zero_le'
    _ = w 2 * w 2 * w 2 * f670928 D w g * (n746359 w g * n746359 w g * n746359 w g) := by
        simp only [sq]; ac_rfl

theorem valuation_linear_residual_bound {F : Type} [Field F] (w : Valuation F Γ) (Y L μ m a : F)
    (e : Γ) (h2 : w 2 < 1) (hL : w L = e) (he : e ≠ 0) (hd : w 2 < w (Y ^ 4 - 1))
    (hQ : w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * w (Y ^ 4 - 1)))
    (hε : w (m - a * L) ≤ w 2 * w 2 * w 2 * e)
    (ha : w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1)) :
    w (μ + (Y ^ 8 - 1) * L) < w ((Y ^ 8 - 1) * L) := by
  set d := w (Y ^ 4 - 1) with hdDef
  have hdNonneg : 0 < d := lt_of_le_of_lt zero_le' hd
  have he0 : 0 < e := zero_lt_iff.mpr he
  have hV : w (Y ^ 8 - 1) = d * d := by
    have e1 : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e1, map_mul, Valuation.map_add_eq_of_lt_left _ hd]
  have hwa : w a ≤ d := by
    have h := Valuation.map_eq_of_sub_lt w ha
    rw [map_pow, hV, sq] at h
    by_contra hc
    rw [not_le] at hc
    have h' := mul_self_lt_mul_self (zero_le') hc
    rw [h] at h'
    exact lt_irrefl _ h'
  have hMulLe33 : w 2 * w 2 * w 2 < d := by
    have h1 : w 2 * w 2 ≤ 1 := mul_le_one' h2.le h2.le
    calc w 2 * w 2 * w 2 ≤ 1 * w 2 := mul_le_mul_of_nonneg_right h1 zero_le'
      _ = w 2 := one_mul _
      _ < d := hd
  have hR : w (L * ((Y ^ 8 - 1) * L)) = d * d * (e * e) := by
    rw [map_mul, map_mul, hV, hL]; ac_rfl
  have hT : L * (μ + (Y ^ 8 - 1) * L) = (m ^ 2 + L * μ) - (a ^ 2 - (Y ^ 8 - 1)) * L ^ 2 -
      2 * a * L * (m - a * L) - (m - a * L) ^ 2 := by ring
  have hee : 0 < e * e := mul_pos he0 he0
  have t1 : w (m ^ 2 + L * μ) < d * d * (e * e) := by
    calc w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * d) := hQ
      _ < d * (e ^ 2 * d) := mul_lt_mul_of_pos_right hd (mul_pos (pow_pos he0 2) hdNonneg)
      _ = d * d * (e * e) := by simp only [sq]; ac_rfl
  have t2 : w ((a ^ 2 - (Y ^ 8 - 1)) * L ^ 2) < d * d * (e * e) := by
    rw [map_mul, map_pow, hL, ← hV, ← sq e]
    exact mul_lt_mul_of_pos_right ha (pow_pos he0 2)
  have hEstimate13 : w (2 * a * L * (m - a * L)) < d * d * (e * e) := by
    rw [map_mul, map_mul, map_mul, hL]
    calc w 2 * w a * e * w (m - a * L) ≤ w 2 * d * e * (w 2 * w 2 * w 2 * e) := by gcongr
      _ = (w 2 * w 2 * w 2 * w 2) * (d * (e * e)) := by ac_rfl
      _ ≤ (w 2 * w 2 * w 2) * (d * (e * e)) := by
          gcongr
          exact mul_le_of_le_one_right' h2.le
      _ < d * (d * (e * e)) := mul_lt_mul_of_pos_right hMulLe33 (mul_pos hdNonneg hee)
      _ = d * d * (e * e) := by ac_rfl
  have zilber_pink_of_orthogonal_to_both : w ((m - a * L) ^ 2) < d * d * (e * e) := by
    rw [map_pow, sq]
    calc w (m - a * L) * w (m - a * L) ≤ (w 2 * w 2 * w 2 * e) * (w 2 * w 2 * w 2 * e) :=
          mul_le_mul' hε hε
      _ = ((w 2 * w 2 * w 2) * (w 2 * w 2 * w 2)) * (e * e) := by ac_rfl
      _ < (d * d) * (e * e) :=
          mul_lt_mul_of_pos_right (mul_self_lt_mul_self zero_le' hMulLe33) hee
  have hlt : w (L * (μ + (Y ^ 8 - 1) * L)) < w (L * ((Y ^ 8 - 1) * L)) := by
    rw [hR, hT]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ zilber_pink_of_orthogonal_to_both)
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ hEstimate13)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt t1 t2)
  rw [map_mul, map_mul w L ((Y ^ 8 - 1) * L), hL] at hlt
  exact (mul_lt_mul_iff_right₀ he0).mp hlt

theorem derivation_linear_residual_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (X : Γ)
    (h2 : w 2 < 1) (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = n746359 w g)
    (hla : w (lam D g) = f670928 D w g) (hLowerBound : lam D g ≠ 0) (hIntBound2 : w 2 < w ((g 2 / g 3) ^ 4 - 1))
    (hX : X = f670928 D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1)) (hUnit : chartBound5 D w δ g ≤ w 2 * X)
    (hm : w (deletedRowDerivativeMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (derivativeBracket D g 3 1) * w (g 2)) (w (g 1) * w (derivativeBracket D g 3 2)))
    (ha : w ((4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) ^ 2 - ((g 2 / g 3) ^ 8 - 1)) <
      w ((g 2 / g 3) ^ 8 - 1)) :
    w (D (g 2 / g 3) / (g 2 / g 3) + ((g 2 / g 3) ^ 8 - 1) * lam D g) <
      w (((g 2 / g 3) ^ 8 - 1) * lam D g) := by
  have hQ := derivation_quadratic_error_bound D w δ g hg hu
  rw [hQ, hX] at hUnit
  have hε := derivation_combined_error_bound D w δ g hg hu hm
  have hL : 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g * lam D g =
      4 * symbol D δ (g 2 / g 3) (g 1 / g 3) := div_mul_cancel₀ _ hLowerBound
  refine valuation_linear_residual_bound w (g 2 / g 3) (lam D g) (D (g 2 / g 3) / (g 2 / g 3))
    (4 * deletedRowDerivativeMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3))
    (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) (f670928 D w g) h2 hla ?_ hIntBound2 hUnit ?_ ha
  · rw [← hla]; exact (Valuation.ne_zero_iff w).mpr hLowerBound
  · rw [hL]; exact hε

theorem derivation_residual_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem valuation_of_small_difference {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : w (x - 1) < 1) : w x = 1 ∧ w (x ^ 8 - 1) < 1 := by
  have h1 : w x = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  refine ⟨h1, ?_⟩
  rw [← geom_sum_mul x 8, map_mul]
  have hs : w (∑ i ∈ Finset.range 8, x ^ i) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [map_pow, h1, one_pow]
  calc w (∑ i ∈ Finset.range 8, x ^ i) * w (x - 1) ≤ 1 * w (x - 1) := by gcongr
    _ < 1 := by rwa [one_mul]

theorem four_coordinate_linear_identity {F : Type} [Field F] (c0 c1 c2 finiteness_branch_of_auxiliary_results hNonneg2 L1 L2 hCoordBounds : F)
    (h : c0 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8 = c1 ^ 8 + c2 ^ 8)
    (hD : c0 ^ 8 * hNonneg2 + finiteness_branch_of_auxiliary_results ^ 8 * hCoordBounds = c1 ^ 8 * L1 + c2 ^ 8 * L2) :
    c2 ^ 8 * (L2 - hCoordBounds) - c0 ^ 8 * (hNonneg2 - L1) = (c0 ^ 8 - c1 ^ 8) * (L1 - hCoordBounds) := by
  linear_combination (-1 : F) * hD + hCoordBounds * h

theorem four_coordinate_pair_identity2 {F : Type} [Field F] (c0 c1 c2 finiteness_branch_of_auxiliary_results d0 d1 d2 d3 : F)
    (h2 : (2 : F) = 0) (hc3 : finiteness_branch_of_auxiliary_results = -(c0 + c1 + c2)) (hCubeLe2 : d3 = -(d0 + d1 + d2)) :
    (finiteness_branch_of_auxiliary_results * d1 - c1 * d3) * (c2 - finiteness_branch_of_auxiliary_results) * (c0 - c1) - c1 * (finiteness_branch_of_auxiliary_results * d2 - c2 * d3) * (c0 - c1) +
      finiteness_branch_of_auxiliary_results * (c1 * d0 - c0 * d1) * (c2 - finiteness_branch_of_auxiliary_results) = 0 := by
  subst hc3 hCubeLe2
  linear_combination
    c1 * (c0 + c1 + c2) * (c0 * d1 + c0 * d2 - c1 * d0 - c1 * d2 - c2 * d0 + c2 * d1) * h2

theorem derivation_coordinate_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (h2 : w 2 < 1)
    (hB : w (c 2 / c 3 - 1) < 1) (hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1)
    (hRatio7 : w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) <
      w (((c 2 / c 3) ^ 8 - 1) * lam D c))
    (hrAux3 : w (D (swapPairs3 c 2 / swapPairs3 c 3) / (swapPairs3 c 2 / swapPairs3 c 3) +
        ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1) * lam D (swapPairs3 c)) <
      w (((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1) * lam D (swapPairs3 c))) :
    False := by
  have hNonzero := hs.ne
  have hc0 := hNonzero 0
  have hc1 := hNonzero 1
  have hcBound3 := hNonzero 2
  have hc3 := hNonzero 3
  have hac : swapPairs3 c 2 / swapPairs3 c 3 = c 0 / c 1 := by simp [swapPairs3]
  have hLamNeg : lam D (swapPairs3 c) = - lam D c := by
    simp only [lam, derivativeBracket, swapPairs3]
    simp
    ring
  rw [hac, hLamNeg] at hrAux3
  rw [hac] at hA
  have hLamBound : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam derivativeBracket
    field_simp
  obtain ⟨hB1, hRatioPowEight⟩ := valuation_of_small_difference w (c 2 / c 3) hB
  obtain ⟨hA1, hEighthPower2⟩ := valuation_of_small_difference w (c 0 / c 1) hA
  by_cases hzAux7 : (2 : F) = 0
  · have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination x * y * hzAux7
    have hInvPow8 : ∀ x y : F, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
      have e : (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
      rw [e, hsq, hsq, hsq]
      ring
    have hEightLe4 : (c 0 + c 1 + c 2 + c 3) ^ 8 = 0 := by
      rw [hInvPow8, hInvPow8, hInvPow8]
      linear_combination hs.eq + (c 1 ^ 8 + c 2 ^ 8) * hzAux7
    have hs0 : c 0 + c 1 + c 2 + c 3 = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.1 hEightLe4
    have hC3Eq : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hs0
    have hDs : D (c 3) = -(D (c 0) + D (c 1) + D (c 2)) := by
      have h := congrArg D hs0
      simp only [map_add, map_zero] at h
      linear_combination h
    have hP := four_coordinate_pair_identity2 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
      (D (c 3)) hzAux7 hC3Eq hDs
    have auxiliaryBlockCompatibility : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) =
        D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
          -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) := by
      have e : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) -
          (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
            -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1))) =
          ((c 3 * D (c 1) - c 1 * D (c 3)) * (c 2 - c 3) * (c 0 - c 1) -
            c 1 * (c 3 * D (c 2) - c 2 * D (c 3)) * (c 0 - c 1) +
            c 3 * (c 1 * D (c 0) - c 0 * D (c 1)) * (c 2 - c 3)) / (c 1 * c 3) ^ 2 := by
        rw [hLamBound, derivation_residual_scale_bound D _ _ hcBound3 hc3, derivation_residual_scale_bound D _ _ hc0 hc1]
        field_simp
        ring
      rw [hP, zero_div] at e
      exact sub_eq_zero.mp e
    have hPow8Sub23 : (c 2 / c 3) ^ 8 - 1 = (c 2 / c 3 - 1) ^ 8 := by
      have h := hInvPow8 (c 2 / c 3) (-1)
      linear_combination (-1 : F) * h - hzAux7
    have hPow8Sub01 : (c 0 / c 1) ^ 8 - 1 = (c 0 / c 1 - 1) ^ 8 := by
      have h := hInvPow8 (c 0 / c 1) (-1)
      linear_combination (-1 : F) * h - hzAux7
    rw [hPow8Sub23] at hRatio7
    rw [hPow8Sub01] at hrAux3
    have hmAux : w (D (c 2 / c 3) / (c 2 / c 3)) = w ((c 2 / c 3 - 1) ^ 8 * lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 2 / c 3 - 1) ^ 8 * lam D c))
        (y := D (c 2 / c 3) / (c 2 / c 3)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hRatio7)
      rwa [Valuation.map_neg] at h
    have hUnit : w (D (c 0 / c 1) / (c 0 / c 1)) = w ((c 0 / c 1 - 1) ^ 8 * -lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 0 / c 1 - 1) ^ 8 * -lam D c))
        (y := D (c 0 / c 1) / (c 0 / c 1)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hrAux3)
      rwa [Valuation.map_neg] at h
    have hFamily2 : (c 2 / c 3 - 1) ^ 8 * lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' hRatio7)
    have hPointNondeg : (c 0 / c 1 - 1) ^ 8 * -lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' hrAux3)
    have hYNonneg : c 2 / c 3 - 1 ≠ 0 := fun h => hFamily2 (by rw [h]; ring)
    have hXZero : c 0 / c 1 - 1 ≠ 0 := fun h => hPointNondeg (by rw [h]; ring)
    have hLowerBound : lam D c ≠ 0 := fun h => hFamily2 (by rw [h]; ring)
    have hDataZ : 0 < w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) :=
      (Valuation.pos_iff w).2 (mul_ne_zero (mul_ne_zero hLowerBound hYNonneg) hXZero)
    have hScaleLower4 : w (c 2 / c 3 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hB (by norm_num)
    have hXSevenLower : w (c 0 / c 1 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hA (by norm_num)
    have t1 : w (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1)) =
        w (c 2 / c 3 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, hmAux, hB1, map_mul, map_pow, map_mul, map_mul, pow_succ, mul_one]
      ac_rfl
    have t2 : w (D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) =
        w (c 0 / c 1 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, hUnit, hA1, map_mul, map_pow, Valuation.map_neg, map_mul, map_mul,
        pow_succ, mul_one]
      ac_rfl
    have hlt : w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) <
        w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      conv_lhs => rw [auxiliaryBlockCompatibility]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [t1]
        exact mul_lt_of_lt_one_left hDataZ hScaleLower4
      · rw [Valuation.map_neg, t2]
        exact mul_lt_of_lt_one_left hDataZ hXSevenLower
    exact lt_irrefl _ hlt
  have hMulLe33 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 hzAux7
  have hI : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) - c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1)) =
      octicDifference c * lam D c := by
    rw [derivation_residual_scale_bound D _ _ (hNonzero 2) (hNonzero 3),
      derivation_residual_scale_bound D _ _ (hNonzero 0) (hNonzero 1), hLamBound]
    unfold octicDifference
    apply four_coordinate_linear_identity _ _ _ _ _ _ _ _ hs.eq
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    have e : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := fun i => by
      field_simp [hNonzero i]
    rw [e, e, e, e]
    apply mul_left_cancel₀ hMulLe33
    norm_num at hD
    linear_combination hD
  have hbe : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold octicDifference
    linear_combination hs.eq
  have hB3 : c 2 ^ 8 * ((c 2 / c 3) ^ 8 - 1) = (c 2 / c 3) ^ 8 * octicDifference c := by
    rw [hbe]
    field_simp
  have hMemA : c 0 ^ 8 * ((c 0 / c 1) ^ 8 - 1) = (c 0 / c 1) ^ 8 * octicDifference c := by
    unfold octicDifference
    field_simp
  have eB : c 2 ^ 8 * (((c 2 / c 3) ^ 8 - 1) * lam D c) = (c 2 / c 3) ^ 8 * (octicDifference c * lam D c) := by
    linear_combination lam D c * hB3
  have eA : c 0 ^ 8 * (((c 0 / c 1) ^ 8 - 1) * -lam D c) =
      -((c 0 / c 1) ^ 8 * (octicDifference c * lam D c)) := by
    linear_combination -lam D c * hMemA
  have hp2 : 0 < w (c 2 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (hNonzero 2))
  have hp0 : 0 < w (c 0 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (hNonzero 0))
  have hw1 : w (c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c)) <
      w (octicDifference c * lam D c) := by
    calc _ = w (c 2 ^ 8) * w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) :=
          map_mul _ _ _
      _ < w (c 2 ^ 8) * w (((c 2 / c 3) ^ 8 - 1) * lam D c) := mul_lt_mul_of_pos_left hRatio7 hp2
      _ = w (octicDifference c * lam D c) := by
          rw [← map_mul, eB, map_mul, map_pow, hB1, one_pow, one_mul]
  have hWeightAux4 : w (c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) <
      w (octicDifference c * lam D c) := by
    calc _ = w (c 0 ^ 8) * w (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c) :=
          map_mul _ _ _
      _ < w (c 0 ^ 8) * w (((c 0 / c 1) ^ 8 - 1) * -lam D c) := mul_lt_mul_of_pos_left hrAux3 hp0
      _ = w (octicDifference c * lam D c) := by
          rw [← map_mul, eA, Valuation.map_neg, map_mul, map_pow, hA1, one_pow, one_mul]
  have key : octicDifference c * lam D c =
      c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) +
      -(c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) +
      -((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (octicDifference c * lam D c)) := by
    linear_combination (-1 : F) * hI - lam D c * hB3 - lam D c * hMemA
  have hpos : 0 < w (octicDifference c * lam D c) := lt_of_le_of_lt zero_le' hw1
  have hsum : w (2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) < 1 :=
    Valuation.map_add_lt w (Valuation.map_add_lt w h2 hEighthPower2) hRatioPowEight
  have h3 : w ((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (octicDifference c * lam D c)) <
      w (octicDifference c * lam D c) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hpos hsum
  have hlt : w (octicDifference c * lam D c) < w (octicDifference c * lam D c) := by
    conv_lhs => rw [key]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w hw1 ?_) ?_
    · rwa [Valuation.map_neg]
    · rwa [Valuation.map_neg]
  exact lt_irrefl _ hlt

theorem valuation_pair_max_bound2 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (M : Γ)
    (hx : w x = M) (hy : w y ≤ M) (h : w (x ^ 8 - y ^ 8) < M ^ 8) : w y = M := by
  by_contra hNonzero
  have hlt : w y < M := lt_of_le_of_ne hy hNonzero
  have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
    rw [map_pow, map_pow, hx]
    exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  rw [Valuation.map_sub_eq_of_lt_left w hMulLe33, map_pow, hx] at h
  exact lt_irrefl _ h

theorem valuation_pair_of_one_le {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (hx : 1 ≤ w x) (hy : w y < 1) : 1 ≤ w (x + y) := by
  rw [Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le hy hx)]
  exact hx

theorem dyadic_bound_for_a {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h2 : w 2 < 1) (hA : w A = 1) (hMulLe33 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have t2 : ∀ k : ℕ, w (-(2 * A ^ k)) < 1 := by
    intro k
    rw [Valuation.map_neg, map_mul, map_pow, hA, one_pow, mul_one]
    exact h2
  have h1 : 1 ≤ w (A + 1) := by
    have := valuation_pair_of_one_le w (A - 1) 2 hc h2
    rwa [show A - 1 + 2 = A + 1 by ring] at this
  have hFirst : 1 ≤ w ((A + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  have hq : 1 ≤ w (A ^ 2 + 1) := by
    have := valuation_pair_of_one_le w _ _ hFirst (t2 1)
    rwa [show (A + 1) ^ 2 + -(2 * A ^ 1) = A ^ 2 + 1 by ring] at this
  have hq' : 1 ≤ w ((A ^ 2 + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ hq
  have ho : 1 ≤ w (A ^ 4 + 1) := by
    have := valuation_pair_of_one_le w _ _ hq' (t2 2)
    rwa [show (A ^ 2 + 1) ^ 2 + -(2 * A ^ 2) = A ^ 4 + 1 by ring] at this
  have e : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) * (A ^ 4 + 1) := by ring
  rw [e, map_mul, map_mul, map_mul] at hMulLe33
  exact absurd hMulLe33 (not_lt.mpr (one_le_mul (one_le_mul (one_le_mul hc h1) hq) ho))

theorem valuation_pair_error_estimate {F : Type} [Field F] (w : Valuation F Γ) (m e : Γ) (x y : F)
    (hx : w x * m < e) (hy : w y * m < e) : w (x + y) * m < e := by
  rcases le_total (w x) (w y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w h le_rfl) zero_le) hy
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w le_rfl h) zero_le) hx


theorem derivation_identity_of_two_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (hMulLe33 : (2 : F) ≠ 0)
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (h2 : w 2 < 1)
    (hem : e721402 w c < 1) (hpn : normalizedFirstMinor D w c < e721402 w c * f670928 D w c) (hB1 : o097893 w c < e721402 w c ^ 8) :
    w (c 0) = e721402 w c * n746359 w c ∧ w (c 1) = e721402 w c * n746359 w c ∧ w (c 2) = n746359 w c ∧
      w (c 3) = n746359 w c ∧ w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1 ∧
      w (lam D c) * e721402 w c = f670928 D w c ∧
      w (D (c 2 / c 3) / (c 2 / c 3)) < e721402 w c ^ 7 * f670928 D w c := by
  have hNonzero := hs.ne
  have hpos : ∀ i, 0 < w (c i) := fun i =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero i))
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hNBound : 0 < n746359 w c := lt_of_lt_of_le (hpos 2) (hle 2)
  have hMN : max (w (c 0)) (w (c 1)) = e721402 w c * n746359 w c := by
    unfold e721402
    rw [div_mul_cancel₀ _ hNBound.ne']
  have hMaxLtN : max (w (c 0)) (w (c 1)) < n746359 w c := by
    have h := hem
    unfold e721402 at h
    have := (div_lt_iff₀ hNBound).mp h
    rwa [one_mul] at this
  have hbe : w (octicDifference c) < (e721402 w c * n746359 w c) ^ 8 := by
    have h := hB1
    unfold o097893 at h
    rw [mul_pow]
    exact (div_lt_iff₀ (pow_pos hNBound 8)).mp h
  have hUnitBDiff : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold octicDifference
    linear_combination hs.eq
  have hUnitBVal : w (octicDifference c) < n746359 w c ^ 8 := by
    refine lt_trans hbe (pow_lt_pow_left₀ ?_ zero_le (by norm_num))
    rw [← hMN]
    exact hMaxLtN
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (c i))
  have hk' : n746359 w c = w (c k) := hk
  have h23 : w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hMaxLtN))
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hMaxLtN))
    · refine ⟨hk'.symm, valuation_pair_max_bound2 w (c 2) (c 3) _ hk'.symm (hle 3) ?_⟩
      rw [← hUnitBDiff]
      exact hUnitBVal
    · refine ⟨valuation_pair_max_bound2 w (c 3) (c 2) _ hk'.symm (hle 2) ?_, hk'.symm⟩
      rw [Valuation.map_sub_swap, ← hUnitBDiff]
      exact hUnitBVal
  have hPair2 : w (c 0) = e721402 w c * n746359 w c ∧ w (c 1) = e721402 w c * n746359 w c := by
    have hb' : w (c 0 ^ 8 - c 1 ^ 8) < (e721402 w c * n746359 w c) ^ 8 := hbe
    rcases le_total (w (c 0)) (w (c 1)) with h | h
    · have e1 : w (c 1) = e721402 w c * n746359 w c := by rw [← hMN, max_eq_right h]
      refine ⟨valuation_pair_max_bound2 w (c 1) (c 0)                        _ e1 (by rw [← e1]; exact h) ?_, e1⟩
      rw [Valuation.map_sub_swap]
      exact hb'
    · have e0 : w (c 0) = e721402 w c * n746359 w c := by rw [← hMN, max_eq_left h]
      exact ⟨e0, valuation_pair_max_bound2 w (c 0) (c                        1) _ e0 (by rw [← e0]; exact h) hb'⟩
  have hMBound : 0 < e721402 w c * n746359 w c := by
    rw [← hPair2.1]
    exact hpos 0
  have hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1 := by
    have hac : swapPairs3 c 2 / swapPairs3 c 3 = c 0 / c 1 := rfl
    rw [hac]
    apply dyadic_bound_for_a w _ h2
    · rw [map_div₀, hPair2.1, hPair2.2, div_self hMBound.ne']
    · have hProduct4 : (c 0 / c 1) ^ 8 - 1 = octicDifference c / c 1 ^ 8 := by
        unfold octicDifference
        have := hNonzero 1
        field_simp
      rw [hProduct4, map_div₀, map_pow, hPair2.2, div_lt_iff₀ (pow_pos hMBound 8), one_mul]
      exact hbe
  have hLabelBound : ∀ i j, derivativeBracket D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
    intro i j
    have := hNonzero i
    have := hNonzero j
    unfold derivativeBracket
    field_simp
  have hLamBound : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam
    rw [hLabelBound]
    have := hNonzero 1
    have := hNonzero 3
    field_simp
  have hmAux : D (c 2 / c 3) / (c 2 / c 3) = D (c 2) / c 2 - D (c 3) / c 3 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    have := hNonzero 2
    have := hNonzero 3
    field_simp
  have hInvPow8 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero hMulLe33 hMulLe33) hMulLe33
  have hClosed4 : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := by
    intro i
    have := hNonzero i
    field_simp
  have hI : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    norm_num at hD
    rw [hClosed4, hClosed4, hClosed4, hClosed4]
    apply mul_left_cancel₀ hInvPow8
    linear_combination hD
  have hI2 : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) =
      c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1) + octicDifference c * lam D c := by
    rw [hmAux, hLamBound]
    unfold octicDifference
    linear_combination (-1 : F) * hI + (D (c 3) / c 3) * hs.eq
  obtain ⟨hcBound3, hc3⟩ := h23
  obtain ⟨hc0, hc1⟩ := hPair2
  have hN2 : 0 < n746359 w c ^ 2 := pow_pos hNBound 2
  have hm0 : 0 < e721402 w c := by
    refine zero_lt_iff.mpr (fun h0 => ?_)
    rw [h0, zero_mul] at hMBound
    exact lt_irrefl _ hMBound
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) =
      f670928 D w c * n746359 w c ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ hN2.ne']
  have hComboLe2 : ∀ i j, w (derivativeBracket D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := fun i j => by
    rw [← hS]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hLamEq : w (lam D c) * e721402 w c * n746359 w c ^ 2 = w (derivativeBracket D c 3 1) := by
    rw [hLabelBound, map_mul, map_mul, hc3, hc1, ← hLamBound, sq]
    ac_rfl
  have hLProperty : w (lam D c) * e721402 w c ≤ f670928 D w c := by
    have := hComboLe2 3 1
    rw [← hLamEq, mul_le_mul_iff_left₀ hN2] at this
    exact this
  have hLBound : 0 < w (lam D c) := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ?_)
    unfold lam
    exact div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hUnit : w (D (c 0) / c 0 - D (c 1) / c 1) * e721402 w c < f670928 D w c := by
    have h := hpn
    unfold normalizedFirstMinor at h
    rw [div_lt_iff₀ hN2, hLabelBound, map_mul, map_mul, hc0, hc1, Valuation.map_sub_swap] at h
    have e1 : e721402 w c * n746359 w c * (e721402 w c * n746359 w c) * w (D (c 0) / c 0 - D (c 1) / c 1) =
        (w (D (c 0) / c 0 - D (c 1) / c 1) * e721402 w c) * (e721402 w c * n746359 w c ^ 2) := by
      rw [sq]
      ac_rfl
    have e2 : e721402 w c * f670928 D w c * n746359 w c ^ 2 = f670928 D w c * (e721402 w c * n746359 w c ^ 2) := by ac_rfl
    rw [e1, e2, mul_lt_mul_iff_left₀ (mul_pos hm0 hN2)] at h
    exact h
  have hpLarge : ∀ x : Γ, x ^ 8 = x * x ^ 7 := fun x => pow_succ' x 7
  have hLogDerivLt : w (D (c 2 / c 3) / (c 2 / c 3)) < e721402 w c ^ 7 * f670928 D w c := by
    have T1 : w (c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1)) <
        e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 := by
      rw [map_mul, map_pow, hc0]
      have e1 : (e721402 w c * n746359 w c) ^ 8 * w (D (c 0) / c 0 - D (c 1) / c 1) =
          (w (D (c 0) / c 0 - D (c 1) / c 1) * e721402 w c) * (e721402 w c ^ 7 * n746359 w c ^ 8) := by
        rw [mul_pow, hpLarge (e721402 w c)]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      have e2 : e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 =
          f670928 D w c * (e721402 w c ^ 7 * n746359 w c ^ 8) := by ac_rfl
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right hUnit (mul_pos (pow_pos hm0 7) (pow_pos hNBound 8))
    have hMulLe17 : w (octicDifference c * lam D c) < e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 := by
      rw [map_mul]
      calc w (octicDifference c) * w (lam D c) < (e721402 w c * n746359 w c) ^ 8 * w (lam D c) :=
            mul_lt_mul_of_pos_right hbe hLBound
        _ = (w (lam D c) * e721402 w c) * (e721402 w c ^ 7 * n746359 w c ^ 8) := by
            rw [mul_pow, hpLarge (e721402 w c)]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ f670928 D w c * (e721402 w c ^ 7 * n746359 w c ^ 8) := mul_le_mul_of_nonneg_right hLProperty zero_le
        _ = e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 := by ac_rfl
    have h := Valuation.map_add_lt w T1 hMulLe17
    rw [← hI2, map_mul, map_pow, hcBound3] at h
    have e3 : e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 = n746359 w c ^ 8 * (e721402 w c ^ 7 * f670928 D w c) := by
      ac_rfl
    rw [e3, mul_lt_mul_iff_right₀ (pow_pos hNBound 8)] at h
    exact h
  have hla : w (lam D c) * e721402 w c = f670928 D w c := by
    refine le_antisymm hLProperty (not_lt.mp fun hlt => ?_)
    have he0 : 0 < f670928 D w c := lt_of_le_of_lt zero_le hlt
    have hValUpper : w (D (c 2 / c 3) / (c 2 / c 3)) < f670928 D w c :=
      lt_of_lt_of_le hLogDerivLt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le))
    have hrep : ∀ i, ∃ x, D (c i) / c i = D (c 3) / c 3 + x ∧ w x * e721402 w c < f670928 D w c := by
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨lam D c + (D (c 0) / c 0 - D (c 1) / c 1), by rw [hLamBound]; ring, ?_⟩
        exact valuation_pair_error_estimate w _ _ _ _ hlt hUnit
      · exact ⟨lam D c, by rw [hLamBound]; ring, hlt⟩
      · refine ⟨D (c 2 / c 3) / (c 2 / c 3), by rw [hmAux]; ring, ?_⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hem.le) hValUpper
      · refine ⟨0, by ring, ?_⟩
        rw [map_zero, zero_mul]
        exact he0
    have hd : ∀ i j, w (D (c j) / c j - D (c i) / c i) * e721402 w c < f670928 D w c := by
      intro i j
      obtain ⟨x, hx, hxw⟩ := hrep i
      obtain ⟨y, hy, hyw⟩ := hrep j
      rw [hx, hy, show D (c 3) / c 3 + y - (D (c 3) / c 3 + x) = y + -x by ring]
      exact valuation_pair_error_estimate w _ _ _ _ hyw (by rwa [Valuation.map_neg])
    have hA1 : ∀ i j, (i = 0 ∨ i = 1) → w (derivativeBracket D c i j) < f670928 D w c * n746359 w c ^ 2 := by
      intro i j hi
      have hci : w (c i) = e721402 w c * n746359 w c := by
        rcases hi with rfl | rfl <;> assumption
      rw [hLabelBound, map_mul, map_mul, hci]
      calc e721402 w c * n746359 w c * w (c j) * w (D (c j) / c j - D (c i) / c i)
          ≤ e721402 w c * n746359 w c * n746359 w c * w (D (c j) / c j - D (c i) / c i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle j) zero_le) zero_le
        _ = (w (D (c j) / c j - D (c i) / c i) * e721402 w c) * n746359 w c ^ 2 := by
            rw [sq]
            ac_rfl
        _ < f670928 D w c * n746359 w c ^ 2 := mul_lt_mul_of_pos_right (hd i j) hN2
    have hSwap : ∀ i j, w (derivativeBracket D c i j) = w (derivativeBracket D c j i) := by
      intro i j
      rw [show derivativeBracket D c i j = -derivativeBracket D c j i by unfold derivativeBracket; ring, Valuation.map_neg]
    have hDiffPowLt : w (derivativeBracket D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
      rw [hLabelBound, map_mul, map_mul, hcBound3, hc3, Valuation.map_sub_swap, ← hmAux]
      have hEstimate12 : n746359 w c * n746359 w c * w (D (c 2 / c 3) / (c 2 / c 3)) =
          w (D (c 2 / c 3) / (c 2 / c 3)) * n746359 w c ^ 2 := by
        rw [sq]
        ac_rfl
      rw [hEstimate12]
      exact mul_lt_mul_of_pos_right hValUpper hN2
    have hz : ∀ i, w (derivativeBracket D c i i) < f670928 D w c * n746359 w c ^ 2 := by
      intro i
      rw [show derivativeBracket D c i i = 0 by unfold derivativeBracket; ring, map_zero]
      exact mul_pos he0 hN2
    have key : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w (derivativeBracket D c q.1 q.2) < f670928 D w c * n746359 w c ^ 2 := by
      rintro ⟨i, j⟩ -
      show w (derivativeBracket D c i j) < _
      rcases h4 i with rfl | rfl | rfl | rfl
      · exact hA1 0 j (Or.inl rfl)
      · exact hA1 1 j (Or.inr rfl)
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hSwap]
          exact hA1 0 2 (Or.inl rfl)
        · rw [hSwap]
          exact hA1 1 2 (Or.inr rfl)
        · exact hz 2
        · exact hDiffPowLt
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hSwap]
          exact hA1 0 3 (Or.inl rfl)
        · rw [hSwap]
          exact hA1 1 3 (Or.inr rfl)
        · rw [hSwap]
          exact hDiffPowLt
        · exact hz 3
    have hStrict := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (mul_pos he0 hN2))).mpr key
    rw [hS] at hStrict
    exact lt_irrefl _ hStrict
  exact ⟨hc0, hc1, hcBound3, hc3, hA, hla, hLogDerivLt⟩

theorem derivation_pair_error_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) : lam D (swapPairs3 c) = -lam D c := by
  have h1 : swapPairs3 c 1 = c 3 := rfl
  have h3 : swapPairs3 c 3 = c 1 := rfl
  simp only [lam, derivativeBracket, h1, h3]
  ring

theorem sq_le_sq_iff {x y : Γ} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y :=
  pow_le_pow_iff_left₀ (zero_le ..) (zero_le ..) two_ne_zero

theorem sq_lt_sq_iff {x y : Γ} : x ^ 2 < y ^ 2 ↔ x < y := by
  simp only [lt_iff_not_ge, sq_le_sq_iff]

theorem valuation_bound_of_four_lt {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h : w 4 < w (A ^ 8 - 1)) : w 2 < w (A ^ 4 - 1) ∧ w (A ^ 8 - 1) = w (A ^ 4 - 1) ^ 2 := by
  have hProduct4 : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  have hEstimate12 : (4 : F) = 2 * 2 := by norm_num
  have hd : w 2 < w (A ^ 4 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 : w ((A ^ 4 - 1) + 2) ≤ w 2 := w.map_add_le hle le_rfl
    have h2 : w (A ^ 8 - 1) ≤ w 4 := by
      rw [hProduct4, map_mul, hEstimate12, map_mul]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h2)
  refine ⟨hd, ?_⟩
  rw [hProduct4, map_mul, w.map_add_eq_of_lt_left hd, sq]


theorem derivation_square_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : e721402 w c < 1) (hc0 : w (c 0) = e721402 w c * n746359 w c)
    (hc1 : w (c 1) = e721402 w c * n746359 w c) (hcBound3 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1) (hla : w (lam D c) * e721402 w c = f670928 D w c)
    (hmAux : w (D (c 2 / c 3) / (c 2 / c 3)) < e721402 w c ^ 7 * f670928 D w c)
    (hpos : p531163 D w c = X ^ 2) (hlt : w 4 * e721402 w c ^ 8 < o097893 w c)
    (hTwoLe : w (weightedSymbol D δ c) ^ 2 < X ^ 2)
    (hcc : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) ≤ w 2 * max (w (scaledLambdaSquare D c))
      (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) -
        8 * scaledLambdaSquare D c))) :
    w 2 < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) ∧
      X = (f670928 D w c * e721402 w c) ^ 2 * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) ∧
      w (weightedSymbol D δ (swapPairs3 c)) < w ((swapPairs3 c 3 / swapPairs3 c 1) ^ 4 * lam D (swapPairs3 c) ^ 2) *
        w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) := by
  have hNonzero := hs.ne
  have hcLower2 := hNonzero 0
  have hCLe2 := hNonzero 1
  have hcBound2 := hNonzero 2
  have hC3Ne := hNonzero 3
  have e2 : swapPairs3 c 2 = c 0 := rfl
  have e3 : swapPairs3 c 3 = c 1 := rfl
  have e1 : swapPairs3 c 1 = c 3 := rfl
  rw [e2, e3] at hA
  rw [e2, e3, e1, derivation_pair_error_estimate]
  have hnA : n746359 w c ≠ 0 := by rw [← hc3]; exact (Valuation.ne_zero_iff w).mpr hC3Ne
  have hPowNe2 : e721402 w c ≠ 0 := by
    intro h
    apply (Valuation.ne_zero_iff w).mpr hCLe2
    rw [hc1, h, zero_mul]
  have hNorm4 : 0 < e721402 w c := lt_of_le_of_ne (zero_le ..) (Ne.symm hPowNe2)
  have hVal13 : w (c 1 / c 3) = e721402 w c := by
    rw [map_div₀, hc1, hc3, mul_div_cancel_right₀ _ hnA]
  have hRatio31Unit : w (c 3 / c 1) * e721402 w c = 1 := by
    rw [← hVal13, ← map_mul, div_mul_div_comm, mul_comm (c 3) (c 1),
      div_self (mul_ne_zero hCLe2 hC3Ne), map_one]
  have hwB : w (c 2 / c 3) = 1 := by rw [map_div₀, hcBound3, hc3, div_self hnA]
  have hbe : octicDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [octicDifference, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 8 hCLe2), mul_one]
  have hnb : o097893 w c = e721402 w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    rw [o097893, hbe, map_mul, map_pow, hc1, mul_pow, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 8 hnA)]
  have hMulLe33 : w 4 < w ((c 0 / c 1) ^ 8 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h := mul_le_mul_right hle (e721402 w c ^ 8)
    rw [← hnb, mul_comm] at h
    exact absurd hlt (not_lt.mpr h)
  obtain ⟨hd, hsq⟩ := valuation_bound_of_four_lt w (c 0 / c 1) hMulLe33
  have hBasicBound : w ((c 0 / c 1) ^ 4 - 1) < 1 := by
    have hA1 : w (c 0 / c 1) ≤ 1 := by
      have e : c 0 / c 1 = (c 0 / c 1 - 1) + 1 := by ring
      rw [e]
      exact w.map_add_le hA.le (le_of_eq w.map_one)
    have hP : w ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) ≤ 1 := by
      refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) hA1) (le_of_eq w.map_one) <;>
        rw [map_pow] <;> exact pow_le_one' hA1 _
    have e : (c 0 / c 1) ^ 4 - 1 =
        (c 0 / c 1 - 1) * ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) := by ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hA
  have hLamNonneg : lam D c ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero hCLe2 hC3Ne)
  have hwl : 0 < w (lam D c) := (Valuation.pos_iff w).mpr hLamNonneg
  have hep : f670928 D w c = w (lam D c) * e721402 w c := hla.symm
  have hX : X = (f670928 D w c * e721402 w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    have hONe : o097893 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le ..) hlt)
    have hP : p531163 D w c = ((f670928 D w c * e721402 w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) ^ 2 := by
      rw [p531163, max_eq_left hlt.le, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hPowNe2) hONe), hnb,
        hsq]
      simp only [pow_succ, pow_zero, one_mul, mul_pow]
      ac_rfl
    rw [hP] at hpos
    exact le_antisymm (sq_le_sq_iff.mp hpos.ge) (sq_le_sq_iff.mp hpos.le)
  have hdNonneg : 0 < w ((c 0 / c 1) ^ 4 - 1) := lt_of_le_of_lt (zero_le ..) hd
  have hDataZ : 0 < w (lam D c) ^ 2 * e721402 w c ^ 4 := mul_pos (pow_pos hwl 2) (pow_pos hNorm4 4)
  have hXZ : X = w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * e721402 w c ^ 4) := by
    rw [hX, hep]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  have hXZero : 0 < X := by rw [hXZ]; exact mul_pos hdNonneg hDataZ
  refine ⟨hd, hX, ?_⟩
  have hR : w ((c 1 / c 3) ^ 4 * (-lam D c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1) = X := by
    rw [hXZ, map_mul, map_pow, map_pow, Valuation.map_neg, hVal13]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  rw [hR]
  have hE : w (weightedSymbol D δ c) < X := sq_lt_sq_iff.mp hTwoLe
  have hdiff : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) < X := by
    by_cases hPow20 : (2 : F) = 0
    · have hWeightAux4 : w 2 = 0 := by rw [hPow20, map_zero]
      rw [hWeightAux4, zero_mul] at hcc
      exact lt_of_le_of_lt hcc hXZero
    have hEightLt : w 8 < w ((c 0 / c 1) ^ 4 - 1) := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow, pow_succ']
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h2.le _)) hd
    have hEighthPower : w 8 ≤ 1 := (hEightLt.trans hBasicBound).le
    have cyclotomic_pair_admissible : w 2 * w (scaledLambdaSquare D c) < X := by
      have e : 2 * scaledLambdaSquare D c = lam D c ^ 2 * (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [scaledLambdaSquare, octicDifference]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_pow, map_pow, hVal13, hsq]
      have e' : w (lam D c) ^ 2 * e721402 w c ^ 4 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 =
          X * w ((c 0 / c 1) ^ 4 - 1) := by
        rw [hXZ]
        simp only [pow_succ, pow_zero, one_mul, mul_pow]
        ac_rfl
      rw [e']
      exact mul_lt_of_lt_one_right hXZero hBasicBound
    have hUnitBDiff : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by rw [octicDifference]; linear_combination hs.eq
    have hGOne : c 2 ^ 8 - c 3 ^ 8 ≠ 0 := hUnitBDiff ▸ sub_ne_zero.mpr hs.off.1
    have hG : octicDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [hUnitBDiff, div_pow, sub_div, div_self (pow_ne_zero 8 hC3Ne)]
    have hGNonneg : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
      rw [← hG]
      exact div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero 8 hC3Ne)
    have hGEq3 : D ((c 2 / c 3) ^ 8 - 1) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
      ring
    have hT : w 2 * w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) < X := by
      have hBNe5 : octicDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
        rw [← hG, mul_div_cancel₀ _ (pow_ne_zero 8 hC3Ne)]
      have e : 2 * (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) =
          8 * lam D c * (c 3 / c 1) ^ 4 * (c 2 / c 3) ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) := by
        rw [hG, hGEq3, hBNe5]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hwB, one_pow,
        mul_one]
      calc w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * w (D (c 2 / c 3) / (c 2 / c 3))
          ≤ w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * (e721402 w c ^ 7 * f670928 D w c) :=
            mul_le_mul_right hmAux.le _
        _ = w 8 * (w (lam D c) ^ 2 * e721402 w c ^ 4) * (w (c 3 / c 1) * e721402 w c) ^ 4 := by
            rw [hep]
            simp only [pow_succ, pow_zero, one_mul, mul_pow]
            ac_rfl
        _ = w 8 * (w (lam D c) ^ 2 * e721402 w c ^ 4) := by rw [hRatio31Unit, one_pow, mul_one]
        _ < w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * e721402 w c ^ 4) :=
            mul_lt_mul_of_pos_right hEightLt hDataZ
        _ = X := hXZ.symm
    have hTNegEight : w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) - 8 * scaledLambdaSquare D c) ≤
        max (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)))) (w (scaledLambdaSquare D c)) := by
      refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left' hEighthPower
    calc w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c)
        ≤ w 2 * max (w (scaledLambdaSquare D c)) (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) - 8 * scaledLambdaSquare D c)) := hcc
      _ ≤ w 2 * max (w (scaledLambdaSquare D c)) (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)))) :=
          mul_le_mul_right (max_le (le_max_left _ _)
            (hTNegEight.trans (max_le (le_max_right _ _) (le_max_left _ _)))) _
      _ < X := by
          rcases max_choice (w (scaledLambdaSquare D c)) (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)))) with hm | hm <;> rw [hm]
          exacts [cyclotomic_pair_admissible, hT]
  have e : weightedSymbol D δ (swapPairs3 c) = weightedSymbol D δ c + (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hE hdiff)

theorem combine_ratio_bounds (n e p q d t z : Γ) (hn : n ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (he1 : e < 1) (hd : t < d)
    (hTwoLeE : z ^ 2 ≤ max (t * (e ^ 2 * p ^ 2 * d) * n ^ 6) (e * p * n ^ 4 * q))
    (hEBound : p * n ^ 11 * q ≤ max (max (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) (e ^ 7 * n ^ 7 * z ^ 2))
      (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13)) :
    z < e * p * d * n ^ 3 := by
  by_contra hc
  rw [not_lt] at hc
  have hdNonneg : d ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hM : 0 < e ^ 2 * p ^ 2 * d * n ^ 6 := zero_lt_iff.mpr (by simp [he, hp, hdNonneg, hn])
  have hG : 0 < e * p * d * n ^ 3 := zero_lt_iff.mpr (by simp [he, hp, hdNonneg, hn])
  have hGSq : (e * p * d * n ^ 3) ^ 2 = d * (e ^ 2 * p ^ 2 * d * n ^ 6) := by
    simp only [mul_pow, ← pow_mul]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have ha : t * (e ^ 2 * p ^ 2 * d) * n ^ 6 < (e * p * d * n ^ 3) ^ 2 := by
    rw [hGSq, mul_assoc t]
    exact (mul_lt_mul_iff_left₀ hM).mpr hd
  have hz2 : (e * p * d * n ^ 3) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ zero_le hc 2
  have hZero : 0 < z ^ 2 := lt_of_lt_of_le (pow_pos hG 2) hz2
  have hSeventhNonzero : 0 < n ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  have hq : z ^ 2 ≤ e * p * n ^ 4 * q := by
    rcases le_max_iff.mp hTwoLeE with h | h
    · exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le ha hz2)) (lt_irrefl _)
    · exact h
  have hLow4 : z ^ 2 * n ^ 7 ≤ e * (p * n ^ 11 * q) := by
    calc z ^ 2 * n ^ 7 ≤ e * p * n ^ 4 * q * n ^ 7 := by gcongr
      _ = e * (p * n ^ 11 * q) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
  have hInd2 : e * (p * n ^ 11 * q) < z ^ 2 * n ^ 7 := by
    rcases le_max_iff.mp hEBound with h | h
    · rcases le_max_iff.mp h with h | h
      · calc e * (p * n ^ 11 * q) ≤ e * (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) := by gcongr
          _ ≤ t * (e ^ 2 * p ^ 2 * d) * n ^ 13 := mul_le_of_le_one_left' he1.le
          _ = t * (e ^ 2 * p ^ 2 * d) * n ^ 6 * n ^ 7 := by rw [mul_assoc _ (n ^ 6), ← pow_add]
          _ < z ^ 2 * n ^ 7 := (mul_lt_mul_iff_left₀ hSeventhNonzero).mpr (lt_of_lt_of_le ha hz2)
      · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 7 * n ^ 7 * z ^ 2) := by gcongr
          _ = e ^ 8 * (z ^ 2 * n ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
          _ < z ^ 2 * n ^ 7 :=
            mul_lt_of_lt_one_left (mul_pos hZero hSeventhNonzero) (pow_lt_one₀ zero_le he1 (by norm_num))
    · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13) := by gcongr
        _ = e ^ 8 * ((e * p * d * n ^ 3) ^ 2 * n ^ 7) := by
          simp only [mul_pow, ← pow_mul]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
        _ < (e * p * d * n ^ 3) ^ 2 * n ^ 7 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hG 2) hSeventhNonzero)
            (pow_lt_one₀ zero_le he1 (by norm_num))
        _ ≤ z ^ 2 * n ^ 7 := by gcongr
  exact absurd (lt_of_le_of_lt hLow4 hInd2) (lt_irrefl _)

theorem derivation_ratio_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (swapPairs3 c) 0 = m768693 D δ c 2 := by
  unfold m768693 deletedRowDerivativeMinor
  congr 1
  simp [Matrix.det_fin_three, swapPairs3, Fin.succAbove]
  ring

theorem derivation_normalized_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : e721402 w c < 1) (hc0 : w (c 0) = e721402 w c * n746359 w c)
    (hc1 : w (c 1) = e721402 w c * n746359 w c) (hcBound3 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1) (hla : w (lam D c) * e721402 w c = f670928 D w c)
    (hAFour : w 2 < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1))
    (hX : X = (f670928 D w c * e721402 w c) ^ 2 * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1))
    (hBoundC2 : chartBound5 D w δ c ≤ w 2 * X) (hBoundSwap : chartBound5 D w δ (swapPairs3 c) ≤ w 2 * X) :
    w (m768693 D δ c 2) < e721402 w c * f670928 D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
  have hProdLe : swapPairs3 c 2 / swapPairs3 c 3 = c 0 / c 1 := rfl
  rw [hProdLe] at hAFour hX ⊢
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have hnNonneg : n746359 w c ≠ 0 := by rw [← hcBound3]; exact (Valuation.ne_zero_iff w).mpr h2'
  have he0 : e721402 w c ≠ 0 := by
    intro h; apply (Valuation.ne_zero_iff w).mpr h0; rw [hc0, h, zero_mul]
  have hnpos : 0 < n746359 w c := zero_lt_iff.mpr hnNonneg
  have hC0NeMax : w (c 0) ≠ n746359 w c := by rw [hc0]; exact ne_of_lt (mul_lt_of_lt_one_left hnpos hem)
  have hnA : n746359 w (swapPairs3 c) = n746359 w c := by
    have hle : e721402 w c * n746359 w c ≤ n746359 w c := mul_le_of_le_one_left' hem.le
    have imported_bound_spec : ∀ i, w (swapPairs3 c i) ≤ n746359 w c := by
      intro i; fin_cases i <;> simp [swapPairs3, hc0, hc1, hcBound3, hc3, hle]
    apply le_antisymm (Finset.sup_le fun i _ => imported_bound_spec i)
    rw [← hcBound3]; exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 0)
  have hMaxBound6 : n746359 w c * w (secondChartExpression D δ c) ≤ w 2 * X := by
    have e : chartBound5 D w δ c = n746359 w c * w (secondChartExpression D δ c) := by
      unfold chartBound5; rw [if_neg hC0NeMax, if_pos hcBound3]
    rwa [e] at hBoundC2
  have hPermBound : n746359 w c * w (firstChartExpression D δ (swapPairs3 c)) ≤ w 2 * X := by
    have e : chartBound5 D w δ (swapPairs3 c) = n746359 w c * w (firstChartExpression D δ (swapPairs3 c)) := by
      unfold chartBound5; rw [hnA, if_pos (show w (swapPairs3 c 0) = n746359 w c from hcBound3)]
    rwa [e] at hBoundSwap
  have hmi := derivation_ratio_comparison D δ c
  have hComboSwap13 : derivativeBracket D (swapPairs3 c) 1 3 = derivativeBracket D c 3 1 := rfl
  have hPair23 : derivativeBracket D (swapPairs3 c) 2 3 = derivativeBracket D c 0 1 := rfl
  have hT : firstChartExpression D δ (swapPairs3 c) * c 2 ^ 7 =
      m768693 D δ c 2 ^ 2 + c 3 * c 0 * derivativeBracket D c 3 1 * derivativeBracket D c 0 1 := by
    unfold firstChartExpression
    rw [hmi, hComboSwap13, hPair23]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 h2')
  have hU : secondChartExpression D δ c * c 2 ^ 14 = c 0 ^ 7 * m768693 D δ c 2 ^ 2 +
      derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1 + octicDifference c * c 0 * derivativeBracket D c 1 3) := by
    unfold secondChartExpression
    exact div_mul_cancel₀ _ (pow_ne_zero 14 h2')
  have hLabelBound : w (derivativeBracket D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    have e : derivativeBracket D c 3 1 = lam D c * (c 1 * c 3) := by
      unfold lam; field_simp
    rw [e, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hCombo13Eq2 : w (derivativeBracket D c 1 3) = f670928 D w c * n746359 w c ^ 2 := by
    rw [← hLabelBound, show derivativeBracket D c 1 3 = - derivativeBracket D c 3 1 by unfold derivativeBracket; ring, Valuation.map_neg]
  have hbe : w (octicDifference c) = e721402 w c ^ 8 * n746359 w c ^ 8 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    have e : octicDifference c = c 1 ^ 8 * (((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2)) := by
      unfold octicDifference; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_add_eq_of_lt_left w hAFour, map_pow, hc1, mul_pow, sq]
  have hX' : X = e721402 w c ^ 2 * f670928 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    rw [hX, mul_pow, mul_comm (f670928 D w c ^ 2)]
  have hp0 : f670928 D w c ≠ 0 := by
    rw [← hla]
    refine mul_ne_zero ((Valuation.ne_zero_iff w).mpr ?_) he0
    unfold lam
    exact div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero h1 h3)
  have hTwoLeE : w (m768693 D δ c 2) ^ 2 ≤ max (w 2 * (e721402 w c ^ 2 * f670928 D w c ^ 2 *
      w ((c 0 / c 1) ^ 4 - 1)) * n746359 w c ^ 6) (e721402 w c * f670928 D w c * n746359 w c ^ 4 * w (derivativeBracket D c 0 1)) := by
    have e : m768693 D δ c 2 ^ 2 = (m768693 D δ c 2 ^ 2 + c 3 * c 0 * derivativeBracket D c 3 1 * derivativeBracket D c 0 1) -
        c 3 * c 0 * derivativeBracket D c 3 1 * derivativeBracket D c 0 1 := by ring
    rw [← map_pow, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ (le_of_eq ?_))
    · rw [← hT, map_mul, map_pow, hcBound3, ← hX']
      calc w (firstChartExpression D δ (swapPairs3 c)) * n746359 w c ^ 7 =
          n746359 w c * w (firstChartExpression D δ (swapPairs3 c)) * n746359 w c ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * n746359 w c ^ 6 := by gcongr
    · rw [map_mul, map_mul, map_mul, hc3, hc0, hLabelBound]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  have hEBound : f670928 D w c * n746359 w c ^ 11 * w (derivativeBracket D c 0 1) ≤
      max (max (w 2 * (e721402 w c ^ 2 * f670928 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) * n746359 w c ^ 13)
        (e721402 w c ^ 7 * n746359 w c ^ 7 * w (m768693 D δ c 2) ^ 2))
        (e721402 w c ^ 9 * f670928 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 * n746359 w c ^ 13) := by
    have e : derivativeBracket D c 1 3 * c 2 ^ 8 * c 3 * derivativeBracket D c 0 1 = (secondChartExpression D δ c * c 2 ^ 14 -
        c 0 ^ 7 * m768693 D δ c 2 ^ 2) - octicDifference c * c 0 * derivativeBracket D c 1 3 ^ 2 := by
      rw [hU]
      ring
    have lhs : w (derivativeBracket D c 1 3 * c 2 ^ 8 * c 3 * derivativeBracket D c 0 1) =
        f670928 D w c * n746359 w c ^ 11 * w (derivativeBracket D c 0 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, hCombo13Eq2, hcBound3, hc3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [← lhs, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max (le_trans (Valuation.map_sub _ _ _)
      (max_le_max ?_ (le_of_eq ?_))) (le_of_eq ?_))
    · rw [map_mul, map_pow, hcBound3, ← hX']
      calc w (secondChartExpression D δ c) * n746359 w c ^ 14 = n746359 w c * w (secondChartExpression D δ c) * n746359 w c ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * n746359 w c ^ 13 := by gcongr
    · rw [map_mul, map_pow, map_pow, hc0, mul_pow]
    · rw [map_mul, map_mul, map_pow, hbe, hc0, hCombo13Eq2]
      simp only [mul_pow, ← pow_mul]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  exact combine_ratio_bounds (n746359 w c) (e721402 w c) (f670928 D w c) (w (derivativeBracket D c 0 1))
    (w ((c 0 / c 1) ^ 4 - 1)) (w 2) (w (m768693 D δ c 2)) hnNonneg he0 hp0 hem hAFour hTwoLeE hEBound

theorem derivation_normalized_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ c 2 = 4 * deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 := by
  unfold m768693
  congr 1
  unfold deletedRowDerivativeMinor swapPairs3
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem derivation_upper_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : e721402 w c < 1) (hc0 : w (c 0) = e721402 w c * n746359 w c)
    (hc1 : w (c 1) = e721402 w c * n746359 w c) (hcBound3 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hla : w (lam D c) * e721402 w c = f670928 D w c) (hpn : normalizedFirstMinor D w c < e721402 w c * f670928 D w c)
    (hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1) (hAFour : w 2 < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1))
    (hmi : w (m768693 D δ c 2) < e721402 w c * f670928 D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * n746359 w c ^ 3)
    (hm : w (deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 - swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
        symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) ≤
      w 2 * max (w (derivativeBracket D (swapPairs3 c) 3 1) * w (swapPairs3 c 2)) (w (swapPairs3 c 1) * w (derivativeBracket D (swapPairs3 c) 3 2)))
    (ha : w ((4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) / lam D (swapPairs3 c)) ^ 2 -
        ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1)) < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1)) :
    False := by
  have hNonzero := hs.ne
  have hw1 : w (swapPairs3 c 1) = n746359 w c := hc3
  have hWeightAux4 : w (swapPairs3 c 2) = e721402 w c * n746359 w c := hc0
  have hPowBound : w (swapPairs3 c 3) = e721402 w c * n746359 w c := hc1
  have hNBound : n746359 w c ≠ 0 := by rw [← hcBound3]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 2)
  have hl : lam D c * (c 1 * c 3) = derivativeBracket D c 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hC31Ne : w (derivativeBracket D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    rw [← hl, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have hComboNe2 : derivativeBracket D c 3 1 ≠ 0 := hs.exists_nondegenerate_index 3 1 (by decide)
  have hP0 : f670928 D w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hC31Ne; exact hComboNe2 ((Valuation.zero_iff w).mp hC31Ne)
  have hENonneg : e721402 w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact hNonzero 0 ((Valuation.zero_iff w).mp hc0)
  have hComboSwap31 : derivativeBracket D (swapPairs3 c) 3 1 = -(derivativeBracket D c 3 1) := by simp [derivativeBracket, swapPairs3] <;> ring
  have hqLower : w (derivativeBracket D (swapPairs3 c) 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    rw [hComboSwap31, Valuation.map_neg, hC31Ne]
  have hTwoLe7 : w (derivativeBracket D (swapPairs3 c) 3 2) < e721402 w c * f670928 D w c * n746359 w c ^ 2 := by
    have e1 : derivativeBracket D (swapPairs3 c) 3 2 = -(derivativeBracket D c 0 1) := by simp [derivativeBracket, swapPairs3] <;> ring
    have e2 : w (derivativeBracket D c 0 1) = normalizedFirstMinor D w c * n746359 w c ^ 2 := by
      unfold normalizedFirstMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
    rw [e1, Valuation.map_neg, e2]
    exact mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 2 hNBound))
  have hmax : max (w (derivativeBracket D (swapPairs3 c) 3 1) * w (swapPairs3 c 2))
      (w (swapPairs3 c 1) * w (derivativeBracket D (swapPairs3 c) 3 2)) ≤
      e721402 w c * f670928 D w c * n746359 w c ^ 3 := by
    apply max_le
    · rw [hqLower, hWeightAux4]; apply le_of_eq
      simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
    · rw [hw1]
      calc n746359 w c * w (derivativeBracket D (swapPairs3 c) 3 2) ≤ n746359 w c * (e721402 w c * f670928 D w c * n746359 w c ^ 2) :=
            mul_le_mul_right hTwoLe7.le _
        _ = e721402 w c * f670928 D w c * n746359 w c ^ 3 := by
            simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
  have hm' := hm.trans (mul_le_mul_right hmax (w 2))
  have hXZero : e721402 w c * f670928 D w c * n746359 w c ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hENonneg hP0) (pow_ne_zero 3 hNBound)
  have hMaxZeroOne : w (4 * deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0) <
      e721402 w c * f670928 D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
    rw [← derivation_normalized_comparison]; exact hmi
  have h4 : w (4 : F) ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' h2.le h2.le
  have hT : w (4 * (swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
      symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3))) <
      e721402 w c * f670928 D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
    have e : 4 * (swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
        symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) =
        4 * deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 - 4 * (deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 -
          swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
            symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt hMaxZeroOne ?_)
    rw [map_mul]
    calc w 4 * w (deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 - swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
            symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) ≤
          1 * (w 2 * (e721402 w c * f670928 D w c * n746359 w c ^ 3)) := mul_le_mul' h4 hm'
      _ = w 2 * (e721402 w c * f670928 D w c * n746359 w c ^ 3) := one_mul _
      _ < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * (e721402 w c * f670928 D w c * n746359 w c ^ 3) :=
          mul_lt_mul_of_pos_right hAFour (zero_lt_iff.mpr hXZero)
      _ = e721402 w c * f670928 D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hl' : lam D (swapPairs3 c) * (swapPairs3 c 1 * swapPairs3 c 3) = derivativeBracket D (swapPairs3 c) 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (hNonzero 3) (hNonzero 1))
  have hLBound : lam D (swapPairs3 c) ≠ 0 := by
    intro h; rw [h, zero_mul, hComboSwap31, eq_comm, neg_eq_zero] at hl'; exact hComboNe2 hl'
  have hMulLe24 : w (lam D (swapPairs3 c)) * e721402 w c = f670928 D w c := by
    have e := congrArg w hl'
    rw [map_mul, map_mul, hw1, hPowBound, hqLower] at e
    refine mul_right_cancel₀ (pow_ne_zero 2 hNBound) ?_
    rw [← e]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have eT : 4 * (swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
      symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) =
      swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
        (4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) / lam D (swapPairs3 c)) *
        lam D (swapPairs3 c) := by
    rw [mul_assoc _ (4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) /
      lam D (swapPairs3 c)), div_mul_cancel₀ _ hLBound]
    ring
  rw [eT, map_mul, map_mul, map_mul, map_mul, hw1, hWeightAux4, hPowBound] at hT
  have hwa : w (4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) /
      lam D (swapPairs3 c)) < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) := by
    by_contra hle
    push_neg at hle
    refine absurd hT (not_lt.mpr ?_)
    rw [← hMulLe24]
    calc e721402 w c * (w (lam D (swapPairs3 c)) * e721402 w c) * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) *
          n746359 w c ^ 3 = (e721402 w c * (w (lam D (swapPairs3 c)) * e721402 w c) * n746359 w c ^ 3) *
          w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) := by
            simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (e721402 w c * (w (lam D (swapPairs3 c)) * e721402 w c) * n746359 w c ^ 3) *
          w (4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) /
            lam D (swapPairs3 c)) := mul_le_mul_right hle _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have hRatioSwapVal : w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1) =
      w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) := by
    have e : (swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1 =
        ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * (((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hAFour]
  have haAux6 : w ((4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) /
      lam D (swapPairs3 c)) ^ 2) < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1) := by
    rw [map_pow, hRatioSwapVal, ← pow_two]
    exact pow_lt_pow_left₀ hwa zero_le' two_ne_zero
  rw [Valuation.map_sub_eq_of_lt_right w haAux6] at ha
  exact lt_irrefl _ ha

theorem derivation_lower_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (h2 : (2 : F) ≠ 0) :
    weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c =
      scaledLambdaSquare D c * (δ (octicDifference c / c 1 ^ 8) / (octicDifference c / c 1 ^ 8) - δ (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) -
        8 * scaledLambdaSquare D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold weightedSymbol symbol scaledLambdaSquare lam derivativeBracket octicDifference swapPairs3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem derivation_scale_comparison_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0)
    (heq : g 0 ^ 8 + g 3 ^ 8 = g 1 ^ 8 + g 2 ^ 8) (hY : (g 2 / g 3) ^ 8 ≠ 1) (hl : lam D g ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    weightedSymbol D δ g = (g 3 / g 1) ^ 4 * lam D g ^ 2 * ((g 2 / g 3) ^ 8 *
      (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) +
      (δ ((g 2 / g 3) ^ 8 - 1) / 2 - 4 * (g 2 / g 3) ^ 7 * δ (g 2 / g 3))) := by
  have h1 := hg 1
  have h3 := hg 3
  have e : octicDifference g / g 3 ^ 8 = (g 2 / g 3) ^ 8 - 1 := by
    unfold octicDifference
    rw [div_pow]
    field_simp
    linear_combination heq
  have hYBound : (g 2 / g 3) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hbe : octicDifference g = g 3 ^ 8 * ((g 2 / g 3) ^ 8 - 1) := by
    rw [← e]
    field_simp
  have hD : D (g 1 / g 3) = lam D g * (g 1 / g 3) := by
    unfold lam derivativeBracket
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hB0 : g 2 / g 3 ≠ 0 := div_ne_zero (hg 2) h3
  have hNonneg6 : g 1 / g 3 ≠ 0 := div_ne_zero h1 h3
  unfold weightedSymbol
  rw [e, hbe]
  unfold symbol
  rw [hD, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ ((g 2 / g 3) ^ 8 - 1) = sg
  generalize δ (g 2 / g 3) = hBEstimate2
  generalize δ (g 1 / g 3) = hbStep
  generalize D (g 2 / g 3) = hMAux
  generalize g 2 / g 3 = Y at hYBound hB0 ⊢
  generalize lam D g = la at hl ⊢
  field_simp
  ring

theorem derivation_final_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hTwoNe2 : (2 : F) ≠ 0) (hap : IsApproximateDerivation2 2 w δ) :
    w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) ≤ w 2 * max (w (scaledLambdaSquare D c))
      (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) -
        8 * scaledLambdaSquare D c)) := by
  have hx : octicDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨hOneLe2, hCTwoLe⟩ := approximation_fourth_power_estimate w δ hap _ _ hx hy
  have e1 : octicDifference c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = octicDifference c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at hOneLe2
  rw [inv_div] at hCTwoLe
  rw [derivation_lower_estimate D δ c hs hTwoNe2]
  set L := octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) -
    8 * scaledLambdaSquare D c with hL
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (scaledLambdaSquare D c) * w 2 := by gcongr
      _ = w 2 * w (scaledLambdaSquare D c) := mul_comm _ _
      _ ≤ w 2 * max (w (scaledLambdaSquare D c)) (w L) := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w L * w 2 := by gcongr
      _ = w 2 * w L := mul_comm _ _
      _ ≤ w 2 * max (w (scaledLambdaSquare D c)) (w L) := by gcongr; exact le_max_right _ _

end normalized_frame_reduction

theorem frame_reduction_of_ratio_bounds (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 < o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)))
    (hnd : (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (hKleinLe : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hem : ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < 1)
    (hR' : e721402 S.projectedUnitValuation (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) = 1 ∧ o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)) < 1 ∧
      o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ∧ normalizedCubicMinorSup D
        S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) < f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hWeightAux4 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hap : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.alpha_grade_zero_projection
  have hFourK : NondegenerateSolution D (selectedColumn a (algebraMap K F z) (i, s)) :=
    (hCBound K F D S.projectedUnitValuation S.δ0 a _ hWeightAux4 hap hz' hs (i, s)).1
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize selectedColumn a (algebraMap K F z) (i, s) = c at *
  have hNonzero : ∀ k, c k ≠ 0 := hFourK.ne
  have hSwapNe : ∀ k, swapPairs3 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [swapPairs3, hFourK.ne]
  have hSwapSum2 : swapPairs3 c 0 ^ 8 + swapPairs3 c 3 ^ 8 = swapPairs3 c 1 ^ 8 + swapPairs3 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * hFourK.eq
  have hSwapRatioNe : (swapPairs3 c 2 / swapPairs3 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNonzero 1))]
    exact hFourK.off.1
  have hlAux : lam D (swapPairs3 c) ≠ 0 :=
    div_ne_zero (hFourK.exists_nondegenerate_index 1 3 (by decide)) (mul_ne_zero (hNonzero 3) (hNonzero 1))
  have hcc := normalized_frame_reduction.derivation_final_error_bound D S.projectedUnitValuation S.δ0 c hFourK hTwoNe2 hap
  have hBoundC2 : chartBound5 D S.projectedUnitValuation S.δ0 c ≤ S.projectedUnitValuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (Finset.mem_univ 0)) hKleinLe
  have hBoundSwap : chartBound5 D S.projectedUnitValuation S.δ0 (swapPairs3 c) ≤ S.projectedUnitValuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (Finset.mem_univ 2)) hKleinLe
  have hQuot5 := normalized_frame_reduction.derivation_scale_comparison_bound D S.δ0 (swapPairs3 c) hSwapNe hSwapSum2 hSwapRatioNe hlAux hTwoNe2
  have rho_inv_mul_rho := normalized_frame_reduction.derivation_fourth_power_estimate D S.projectedUnitValuation S.δ0 (swapPairs3 c) hap (hSwapNe 1) (hSwapNe 2) (hSwapNe 3)
  have hRatioNe : (c 2 / c 3) ^ 8 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNonzero 3))]
    intro h
    apply hFourK.off.1
    linear_combination hFourK.eq + h
  have hl : lam D c ≠ 0 := div_ne_zero (hFourK.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hu := normalized_frame_reduction.derivation_residual_comparison D S.projectedUnitValuation S.δ0 c hFourK hWeightAux4 hem hR'
  have hf := normalized_frame_reduction.derivation_leading_term_bound D S.projectedUnitValuation S.δ0 c X hFourK hWeightAux4 hem hu hpos hlt hB.2 hcc
  have aut_preserves_and_inverse : c ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)) := Set.mem_insert _ _
  have hLe4 : swapPairs3 c ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hu1, hYBound, hLogBound16⟩ := hu c aut_preserves_and_inverse
  obtain ⟨hu2, hYAux, hUSpec19⟩ := hu (swapPairs3 c) hLe4
  obtain ⟨hPowFortyOne, hX1, hEBound⟩ := hf c aut_preserves_and_inverse
  obtain ⟨h42, hX2, hTwoLeE⟩ := hf (swapPairs3 c) hLe4
  have hBSubOne := normalized_frame_reduction.derivation_scale_comparison_bound D S.δ0 c hNonzero hFourK.eq hRatioNe hl hTwoNe2
  have a1 := normalized_frame_reduction.dyadic_residual_bound S.projectedUnitValuation _ _ _ _ _ hWeightAux4 hYBound hPowFortyOne
    ((hHeightEstimates K F S.projectedUnitValuation S.δ0 hWeightAux4 hap).2 _ hYBound) hEBound hBSubOne
  have a2 := normalized_frame_reduction.dyadic_residual_bound S.projectedUnitValuation _ _ _ _ _ hWeightAux4 hYAux h42
    ((hHeightEstimates K F S.projectedUnitValuation S.δ0 hWeightAux4 hap).2 _ hYAux) hTwoLeE hQuot5
  have m1 := normalized_frame_reduction.derivation_fourth_power_estimate D S.projectedUnitValuation S.δ0 c hap (hNonzero 1) (hNonzero 2) (hNonzero 3)
  have r1 := normalized_frame_reduction.derivation_linear_residual_bound D S.projectedUnitValuation S.δ0 c X hWeightAux4 hNonzero hu1 hLogBound16 hl hPowFortyOne hX1 hBoundC2 m1 a1
  have r2 := normalized_frame_reduction.derivation_linear_residual_bound D S.projectedUnitValuation S.δ0 (swapPairs3 c) X hWeightAux4 hSwapNe hu2 hUSpec19 hlAux h42 hX2
    hBoundSwap rho_inv_mul_rho a2
  exact normalized_frame_reduction.derivation_coordinate_identity D S.projectedUnitValuation c hFourK hWeightAux4 hYBound hYAux r1 r2

theorem frame_reduction_of_scale_bounds (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 < o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)))
    (hnd : (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (hKleinLe : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hem : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < 1)
    (hR' : normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) *
      f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ∧
      normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) 2 < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) *
        f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hWeightAux4 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hap : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.alpha_grade_zero_projection
  have hFourK : NondegenerateSolution D (selectedColumn a (algebraMap K F z) (i, s)) :=
    (hCBound K F D S.projectedUnitValuation S.δ0 a _ hWeightAux4 hap hz' hs (i, s)).1
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize selectedColumn a (algebraMap K F z) (i, s) = c at *
  have hNonzero : ∀ k, c k ≠ 0 := hFourK.ne
  have hSwapNe : ∀ k, swapPairs3 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [swapPairs3, hFourK.ne]
  have hSwapSum2 : swapPairs3 c 0 ^ 8 + swapPairs3 c 3 ^ 8 = swapPairs3 c 1 ^ 8 + swapPairs3 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * hFourK.eq
  have hSwapRatioNe : (swapPairs3 c 2 / swapPairs3 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNonzero 1))]
    exact hFourK.off.1
  have hlAux : lam D (swapPairs3 c) ≠ 0 :=
    div_ne_zero (hFourK.exists_nondegenerate_index 1 3 (by decide)) (mul_ne_zero (hNonzero 3) (hNonzero 1))
  have hcc := normalized_frame_reduction.derivation_final_error_bound D S.projectedUnitValuation S.δ0 c hFourK hTwoNe2 hap
  have hBoundC2 : chartBound5 D S.projectedUnitValuation S.δ0 c ≤ S.projectedUnitValuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (Finset.mem_univ 0)) hKleinLe
  have hBoundSwap : chartBound5 D S.projectedUnitValuation S.δ0 (swapPairs3 c) ≤ S.projectedUnitValuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (Finset.mem_univ 2)) hKleinLe
  have hQuot5 := normalized_frame_reduction.derivation_scale_comparison_bound D S.δ0 (swapPairs3 c) hSwapNe hSwapSum2 hSwapRatioNe hlAux hTwoNe2
  have rho_inv_mul_rho := normalized_frame_reduction.derivation_fourth_power_estimate D S.projectedUnitValuation S.δ0 (swapPairs3 c) hap (hSwapNe 1) (hSwapNe 2) (hSwapNe 3)
  obtain ⟨hc0, hc1, hcBound3, hc3, hA', hla, hmAux⟩ :=
    normalized_frame_reduction.derivation_identity_of_two_ne_zero hTwoNe2 D S.projectedUnitValuation c hFourK hWeightAux4 hem hR'.1 hB.1
  obtain ⟨hAFour, hX, hE⟩ := normalized_frame_reduction.derivation_square_comparison D S.projectedUnitValuation S.δ0 c X hFourK hWeightAux4 hem hc0 hc1 hcBound3 hc3
    hA' hla hmAux hpos hlt hB.2 hcc
  have a2 := normalized_frame_reduction.dyadic_residual_bound S.projectedUnitValuation _ _ _ _ _ hWeightAux4 hA' hAFour
    ((hHeightEstimates K F S.projectedUnitValuation S.δ0 hWeightAux4 hap).2 _ hA') hE hQuot5
  have hmi := normalized_frame_reduction.derivation_normalized_error D S.projectedUnitValuation S.δ0 c X hFourK hWeightAux4 hem hc0 hc1 hcBound3 hc3 hA' hla
    hAFour hX hBoundC2 hBoundSwap
  exact normalized_frame_reduction.derivation_upper_estimate D S.projectedUnitValuation S.δ0 c hFourK hWeightAux4 hem hc0 hc1 hcBound3 hc3 hla hR'.1 hA' hAFour
    hmi rho_inv_mul_rho a2

theorem normalized_frame_reduction (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) :
    o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8
      := by
  have hX : X ≠ 0 := by
    rintro rfl
    exact absurd hB.2 (by simp)
  have hem : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≠ 0 := by
    intro h0
    have := hB.1
    rw [h0] at this
    simp at this
  by_cases hd : X ^ 2 ≤ (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a
    (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · exact derivation_ratio_estimate D S.projectedUnitValuation _ X hX hpos hem hd
  by_contra hlt
  rw [not_le] at hlt hd
  have hKleinLe : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X := by
    have e : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap
      K F z) (i, s)) := by
      unfold secondaryBound
      rw [h2, if_neg (not_le.mpr hd)]
    rw [← e]
    exact hN
  have hRBound := hR
  unfold IsAdmissibleBlock at hRBound
  split_ifs at hRBound with h1
  · exact frame_reduction_of_scale_bounds hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hlt hd
      hKleinLe h1 hRBound
  · exact frame_reduction_of_ratio_bounds hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hlt hd
      hKleinLe h1 hRBound

theorem quad_norm_max_formula {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  simp [n746359, Finset.sup, Fin.univ_succ, max_assoc]

theorem valuation_compare_of_close_powers {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra hNonzero
  have hm : StrictMonoOn (fun g : Γ => g ^ 8) {g | 0 ≤ g} := pow_left_strictMonoOn₀ (by norm_num)
  rcases lt_or_gt_of_ne hNonzero with hl | hl
  · have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w x from zero_le) (show (0:Γ) ≤ w y from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_right _ hMulLe33, map_pow, max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w y from zero_le) (show (0:Γ) ≤ w x from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem derivation_power_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j k : Fin 4) : b k * derivativeBracket D b i j = b j * derivativeBracket D b i k - b i * derivativeBracket D b j k := by
  unfold derivativeBracket; ring

theorem derivation_power_estimate_char_zero {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hs : NondegenerateSolution D b) :
    b 0 * b 1 * b 2 ^ 8 * derivativeBracket D b 3 2 =
      b 2 * b 3 * b 0 ^ 8 * derivativeBracket D b 1 0 + b 0 * b 2 * octicDifference b * derivativeBracket D b 3 1 := by
  have hMulLe33 := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hMulLe33
  have hR : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h80 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h80
    push_cast at hMulLe33
    linear_combination hMulLe33
  unfold derivativeBracket octicDifference
  linear_combination (-(b 0 * b 1 * b 2 * b 3)) * hR + (b 0 * b 1 * b 2 * D (b 3)) * hs.eq

theorem derivation_value_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} (hWeightAux4 : w 2 < 1) (hs : NondegenerateSolution D b)
    (hR : IsAdmissibleBlock D w δ b) (hEvent : o097893 w b ≤ w 4 * e721402 w b ^ 8) :
    w (b 0) = w (b 1) ∧ w (b 2) = n746359 w b ∧ w (b 3) = n746359 w b ∧ w (b 1) ≤ n746359 w b ∧
      w (octicDifference b) ≤ w 4 * w (b 1) ^ 8 ∧ w (derivativeBracket D b 0 1) * n746359 w b <
        w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hN := quad_norm_max_formula w b
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) with hE
  set N := n746359 w b with hNSpec
  have hNCast : 0 < N := by
    rw [hN]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hFourth4 : w 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left hWeightAux4.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := hWeightAux4
  have hMaxLeN : max (w (b 0)) (w (b 1)) ≤ N := by rw [hN]; exact le_max_left _ _
  have hMNonzero : 0 < max (w (b 0)) (w (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_max_left _ _)
  have hbe : w (octicDifference b) ≤ w 4 * max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold o097893 e721402 at hEvent
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hNCast 8)] at hEvent
    exact hEvent
  have hUnitLt2 : w (b 0 ^ 8 - b 1 ^ 8) < max (w (b 0)) (w (b 1)) ^ 8 :=
    lt_of_le_of_lt hbe (mul_lt_of_lt_one_left (pow_pos hMNonzero 8) hFourth4)
  have hPair2 := valuation_compare_of_close_powers w hUnitLt2
  rw [hPair2, max_self] at hbe hMaxLeN hMNonzero
  have hENonneg : 0 < E := by
    have hNonzero : w (derivativeBracket D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.exists_nondegenerate_index 0 1 (by decide))
    exact lt_of_lt_of_le (zero_lt_iff.mpr hNonzero)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (0, 1)))
  have key : max (w (b 2)) (w (b 3)) = N ∧ w (derivativeBracket D b 0 1) * N < w (b 1) * E := by
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · unfold e721402 at hem
      rw [hPair2, max_self] at hem
      have hlt : w (b 1) < N := by
        rw [← div_lt_div_iff_of_pos_right hNCast, div_self hNCast.ne']; exact hem
      refine ⟨?_, ?_⟩
      · rw [hN, hPair2, max_self] at *
        rcases le_total (w (b 1)) (max (w (b 2)) (w (b 3))) with h | h
        · exact (max_eq_right h).symm ▸ rfl
        · exact absurd (max_eq_left h ▸ hlt) (lt_irrefl _)
      · have h1 := hR.1
        unfold normalizedFirstMinor e721402 f670928 at h1
        rw [hPair2, max_self] at h1
        have h3 := mul_lt_mul_of_pos_right h1 (pow_pos hNCast 3)
        have e1 : w (derivativeBracket D b 0 1) / N ^ 2 * N ^ 3 = w (derivativeBracket D b 0 1) * N := by field_simp
        have e2 : w (b 1) / N * (E / N ^ 2) * N ^ 3 = w (b 1) * E := by field_simp
        rw [e1, e2] at h3
        exact h3
    · have hOneMemN : w (b 1) = N := by
        apply le_antisymm hMaxLeN
        unfold e721402 at hem
        rw [hPair2, max_self, ← hNSpec, not_lt, le_div_iff₀ hNCast, one_mul] at hem
        exact hem
      refine ⟨?_, ?_⟩
      · have h1 := hR.1
        unfold e721402 at h1
        rw [quad_norm_max_formula] at h1
        simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
        have hden : max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hb 0))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [div_eq_one_iff_eq hden] at h1
        have hle : w (b 1) ≤ max (w (b 2)) (w (b 3)) := by
          rw [h1, ← hPair2]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hN, hPair2, max_self, max_eq_right hle]
      · have h1 := hR.2.2.1
        unfold o153732 f670928 at h1
        rw [div_lt_div_iff_of_pos_right (pow_pos hNCast 2)] at h1
        have h2 : w (derivativeBracket D b 0 1) < E := lt_of_le_of_lt (le_max_left _ _) h1
        rw [hOneMemN, mul_comm N E]
        exact mul_lt_mul_of_pos_right h2 hNCast
  obtain ⟨hmax, hLabelBound⟩ := key
  have hUnitBEq : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination hs.eq
  have hDiffPowLtB : w (b 2 ^ 8 - b 3 ^ 8) < max (w (b 2)) (w (b 3)) ^ 8 := by
    rw [← hUnitBEq, hmax]
    calc w (octicDifference b) ≤ w 4 * w (b 1) ^ 8 := hbe
      _ < w (b 1) ^ 8 := mul_lt_of_lt_one_left (pow_pos hMNonzero 8) hFourth4
      _ ≤ N ^ 8 := pow_le_pow_left₀ zero_le hMaxLeN 8
  have h23 := valuation_compare_of_close_powers w hDiffPowLtB
  rw [h23, max_self] at hmax
  exact ⟨hPair2, h23.trans hmax, hmax, hMaxLeN, hbe, hLabelBound⟩

theorem derivation_order_bound_char_zero {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : NondegenerateSolution D b) (hFourth4 : w 4 < 1)
    (hPair2 : w (b 0) = w (b 1)) (h2 : w (b 2) = w (b 3)) (hMN : w (b 1) ≤ w (b 3))
    (hbe : w (octicDifference b) ≤ w 4 * w (b 1) ^ 8)
    (hLabelBound : w (derivativeBracket D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) :
    w (derivativeBracket D b 3 1) = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) := by
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) with hE
  set M := w (b 1) with hM
  set N := w (b 3) with hNBound2
  have hb : ∀ i, 0 < w (b i) := fun i => zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne i))
  have hMBound : 0 < M := hb 1
  have hNBound : 0 < N := hb 3
  have hle : ∀ i j, w (derivativeBracket D b i j) ≤ E := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hSwap : ∀ i j, w (derivativeBracket D b i j) = w (derivativeBracket D b j i) := by
    intro i j; rw [show derivativeBracket D b i j = -derivativeBracket D b j i by unfold derivativeBracket; ring, Valuation.map_neg]
  have hENonneg : 0 < E := lt_of_lt_of_le (zero_lt_iff.mpr
    ((Valuation.ne_zero_iff w).mpr (hs.exists_nondegenerate_index 0 1 (by decide)))) (hle 0 1)
  by_contra hNonzero
  have h31 : w (derivativeBracket D b 3 1) < E := lt_of_le_of_ne (hle 3 1) hNonzero
  have hSeventhPower : M ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ zero_le hMN 7
  have hC01Lt : w (derivativeBracket D b 0 1) < E := by
    apply lt_of_mul_lt_mul_right (a := N) _ zero_le
    calc w (derivativeBracket D b 0 1) * N < M * E := hLabelBound
      _ ≤ N * E := mul_le_mul_of_nonneg_right hMN zero_le
      _ = E * N := mul_comm _ _
  have hCombo32Lt : w (derivativeBracket D b 3 2) < E := by
    have auxiliaryBlockCompatibility := derivation_power_estimate_char_zero D hs
    have hlhs : w (b 0 * b 1 * b 2 ^ 8 * derivativeBracket D b 3 2) = M * M * N ^ 8 * w (derivativeBracket D b 3 2) := by
      simp only [map_mul, map_pow]; rw [hPair2, h2]
    have htLower : w (b 2 * b 3 * b 0 ^ 8 * derivativeBracket D b 1 0) < M * M * N ^ 8 * E := by
      simp only [map_mul, map_pow]; rw [hPair2, h2, hSwap 1 0]
      calc N * N * M ^ 8 * w (derivativeBracket D b 0 1) = N * M ^ 8 * (w (derivativeBracket D b 0 1) * N) := by field_simp
        _ < N * M ^ 8 * (M * E) := mul_lt_mul_of_pos_left hLabelBound (mul_pos hNBound (pow_pos   hMBound 8))
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left hSeventhPower zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have hSq : w (b 0 * b 2 * octicDifference b * derivativeBracket D b 3 1) < M * M * N ^ 8 * E := by
      simp only [map_mul]; rw [hPair2, h2]
      calc M * N * w (octicDifference b) * w (derivativeBracket D b 3 1) ≤ M * N * w (octicDifference b) * E :=
            mul_le_mul_of_nonneg_left (hle 3 1) zero_le
        _ ≤ M * N * (w 4 * M ^ 8) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe zero_le) zero_le
        _ < M * N * M ^ 8 * E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
            (mul_lt_of_lt_one_left (pow_pos hMBound 8) hFourth4) (mul_pos hMBound hNBound)) hENonneg
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left hSeventhPower zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have h := lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt htLower hSq)
    rw [← auxiliaryBlockCompatibility, hlhs] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hC23Lt : w (derivativeBracket D b 2 3) < E := by rw [hSwap]; exact hCombo32Lt
  have hCombo30Lt : w (derivativeBracket D b 3 0) < E := by
    have hc := congrArg w (derivation_power_comparison D b 3 0 1)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * derivativeBracket D b 3 1) < M * E by
        rw [map_mul, hPair2]; exact mul_lt_mul_of_pos_left h31 hMBound)
      (show w (b 3 * derivativeBracket D b 0 1) < M * E by
        rw [map_mul, mul_comm]; exact hLabelBound))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hCombo21Lt : w (derivativeBracket D b 2 1) < E := by
    have hc := congrArg w (derivation_power_comparison D b 2 1 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 1 * derivativeBracket D b 2 3) < N * E by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left hC23Lt hNBound))
      (show w (b 2 * derivativeBracket D b 1 3) < N * E by
        rw [map_mul, h2, hSwap]; exact mul_lt_mul_of_pos_left h31 hNBound))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hCombo20Lt : w (derivativeBracket D b 2 0) < E := by
    have hc := congrArg w (derivation_power_comparison D b 2 0 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * derivativeBracket D b 2 3) < N * E by
        rw [map_mul, hPair2]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left hC23Lt hNBound))
      (show w (b 2 * derivativeBracket D b 0 3) < N * E by
        rw [map_mul, h2, hSwap]; exact mul_lt_mul_of_pos_left hCombo30Lt hNBound))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have imported_bound_spec : ∀ i j, w (derivativeBracket D b i j) < E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact hC01Lt | exact hC23Lt | exact hCombo32Lt | exact hCombo30Lt | exact hCombo21Lt | exact hCombo20Lt
      | (rw [hSwap]; first | exact hC01Lt | exact hCombo30Lt | exact hCombo21Lt | exact hCombo20Lt | exact h31)
      | (simp [derivativeBracket]; exact hENonneg)
      | exact h31
  have hbot : (⊥ : Γ) < E := lt_of_le_of_lt bot_le hENonneg
  exact lt_irrefl E ((Finset.sup_lt_iff hbot).mpr fun q _ => imported_bound_spec q.1 q.2)

theorem derivation_scale_bound_char_zero {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ}
    (hWeightAux4 : w 2 < 1) (hs : NondegenerateSolution D b) (hR : IsAdmissibleBlock D w δ b) (hpos : p531163 D w b = X ^ 2)
    (hEvent : o097893 w b ≤ w 4 * e721402 w b ^ 8) : w (scaledLambdaSquare D b) = X := by
  obtain ⟨hPair2, hTwoPowBound, hThreePow, hMN, hbe, hLabelBound⟩ := derivation_value_bound hWeightAux4 hs hR hEvent
  have hEstimate12 : w 4 = w 2 * w 2 := by rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have hFourth4 : w 4 < 1 := by
    rw [hEstimate12]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left hWeightAux4.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := hWeightAux4
  have hMNAux : w (b 1) ≤ w (b 3) := by rw [hThreePow]; exact hMN
  have hCombo13Eq2 : w (derivativeBracket D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) := by
    rw [hThreePow]; exact hLabelBound
  have hE := derivation_order_bound_char_zero hs hFourth4 hPair2 (hTwoPowBound.trans hThreePow.symm) hMNAux hbe hCombo13Eq2
  have hPos4 := hpos
  unfold p531163 at hPos4
  rw [max_eq_right hEvent] at hPos4
  unfold f670928 e721402 o097893 at hPos4
  rw [← hE, hPair2, max_self, ← hThreePow, hEstimate12] at hPos4
  have hMBound : w (b 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hNBound : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 3)
  have hPos12 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hsq : w (scaledLambdaSquare D b) ^ 2 = X ^ 2 := by
    rw [← hPos4]
    unfold scaledLambdaSquare lam
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  exact (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn
    (show (0 : Γ) ≤ w (scaledLambdaSquare D b) from zero_le) (show (0 : Γ) ≤ X from zero_le) hsq

theorem frame_reduction_of_power_bounds (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hEvent : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8) :
    S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hWeightAux4 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hSolution := (hCBound K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hWeightAux4 S.alpha_grade_zero_projection hz' hs (i, s)).1
  exact derivation_scale_bound_char_zero hWeightAux4 hSolution hR hpos hEvent


theorem le_iff_dim_lt_or_order_le {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ size2 γ < size2 γ' ∨ (size2 γ = size2 γ' ∧ secondaryOrder γ' ≤ secondaryOrder γ) := by
  have e : γ ≤ γ' ↔ toLex (size2 γ, -secondaryOrder γ) ≤ toLex (size2 γ', -secondaryOrder γ') := by
    conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order h, eq_coe_of_add_dim_neg_valuation_order h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem lt_of_dim_lt_right_ne_zero2 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') : γ < γ' := by
  by_contra hn
  have hle : γ' ≤ γ := le_of_not_gt hn
  have h0 : γ ≠ 0 := fun e => h' (le_antisymm (e ▸ hle) zero_le)
  rcases (le_iff_dim_lt_or_order_le h' h0).mp hle with h1 | ⟨h1, -⟩ <;> linarith

theorem dim_lt_of_lt_of_order_eq4 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : secondaryOrder γ = secondaryOrder γ') :
    size2 γ < size2 γ' := by
  have h' : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  rcases (le_iff_dim_lt_or_order_le h h').mp hlt.le with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd (eq_of_dim_eq_of_valuation_order_eq7 h h' h1 ho) (ne_of_lt hlt)

theorem derivation_dim_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {γ : Γ} (ho : secondaryOrder γ = 0) (g : F)
    (h : γ < S.projectedUnitValuation g) : γ < S.w d g := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_iff.mpr hd
  apply lt_of_dim_lt_right_ne_zero2 hd
  rw [S.size d g]
  exact dim_lt_of_lt_of_order_eq4 h0 h (by rw [ho, S.real2])

theorem derivation_order_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F}
    (hlt : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hlt
  have hd : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hd
  apply lt_of_dim_lt_right_ne_zero2 hd
  rw [S.size d g, S.size d h]
  exact dim_lt_of_lt_of_order_eq4 ((Valuation.ne_zero_iff _).mpr hg) hlt (by rw [S.real2, S.real2])

theorem valuation_of_power_difference {F : Type} [Field F] {w : Valuation F Γ} {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with hl | hl
  · have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow,
      max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem quad_norm_coordinate_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ _)

theorem derivation_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, derivation_order_at_prime S d]

theorem div_le_div_right4 {a b : Γ} (c : Γ) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem swap_pairs_coordinates {F : Type} (c : Fin 4 → F) :
    swapPairs3 c 0 = c 2 ∧ swapPairs3 c 1 = c 3 ∧ swapPairs3 c 2 = c 0 ∧ swapPairs3 c 3 = c 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem swap_pairs_involutive6 {F : Type} (c : Fin 4 → F) : swapPairs3 (swapPairs3 c) = c := by
  funext j; fin_cases j <;> rfl

theorem orient_eq_of_swap_pairs {F : Type} (s s' : Bool) (x : Fin 4 → F) :
    homogeneous_vanish_of_generic s' x = homogeneous_vanish_of_generic s x ∨ homogeneous_vanish_of_generic s' x = swapPairs3 (homogeneous_vanish_of_generic s x) := by
  cases s <;> cases s' <;> simp [homogeneous_vanish_of_generic, swap_pairs_involutive6]

theorem quad_norm_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (swapPairs3 c) = n746359 w c := by
  rw [quad_norm_coordinate_max, quad_norm_coordinate_max]; exact max_comm _ _

theorem derivation_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (k l : Fin 4) :
    w (derivativeBracket D c k l) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 c) q.1 q.2) := by
  have h : ∀ j : Fin 4, swapPairs3 c (j + 2) = c j := by intro j; fin_cases j <;> rfl
  have e : derivativeBracket D (swapPairs3 c) (k + 2) (l + 2) = derivativeBracket D c k l := by simp only [derivativeBracket, h]
  exact Finset.le_sup_of_le (Finset.mem_univ (k + 2, l + 2)) (le_of_eq (by rw [← e]))

theorem derivation_swap_pairs_char_zero {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : NondegenerateSolution D b) :
    normalizedDerivationScale D b = derivationScale D b + 2 * scaledLambdaSquare D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  have hD := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have hGDivSub :
      b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3) = 0 := by
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    linear_combination (-1 : F) * hD
  have hRatioLe5 : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hb.eq
  have e1 : normalizedDerivationScale D b - derivationScale D b - 2 * scaledLambdaSquare D b = lam D b / (b 1 ^ 4 * b 3 ^ 4) *
      ((b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3)) +
        D (b 3) / b 3 * (b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8)) := by
    unfold normalizedDerivationScale derivationScale scaledLambdaSquare octicDifference lam derivativeBracket
    field_simp
    ring
  rw [hGDivSub, hRatioLe5] at e1
  linear_combination e1

theorem derivation_orientation_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : NondegenerateSolution D b) : scaledLambdaSquare D (swapPairs3 b) = scaledLambdaSquare D b := by
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  have hbe : octicDifference (swapPairs3 b) = octicDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * hb.eq
  have hLamBound : lam D (swapPairs3 b) = - lam D b := by
    show derivativeBracket D (swapPairs3 b) 3 1 / (b 3 * b 1) = -(derivativeBracket D b 3 1 / (b 1 * b 3))
    simp only [derivativeBracket, swap_pairs_coordinates]
    field_simp
    ring
  unfold scaledLambdaSquare
  rw [hLamBound, hbe]
  show (-lam D b) ^ 2 * octicDifference b / (2 * b 3 ^ 4 * b 1 ^ 4) =
    lam D b ^ 2 * octicDifference b / (2 * b 1 ^ 4 * b 3 ^ 4)
  ring

theorem derivation_orientation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : NondegenerateSolution D b) : derivationScale D (swapPairs3 b) = -normalizedDerivationScale D b := by
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  unfold derivationScale normalizedDerivationScale lam
  simp only [derivativeBracket, swap_pairs_coordinates]
  field_simp
  ring

theorem derivation_swap_pairs_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : NondegenerateSolution D b) : normalizedDerivationScale D (swapPairs3 b) = -derivationScale D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  unfold derivationScale normalizedDerivationScale lam
  simp only [derivativeBracket, swap_pairs_coordinates]
  field_simp
  ring

theorem derivation_oriented_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb1 : b 1 ≠ 0)
    (hPair2 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hR : IsAdmissibleBlock D w δ b) :
    w (b 1) ≤ w (b 3) := by
  by_contra hlt
  push_neg at hlt
  have hP : w (b 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb1
  have hN : n746359 w b = w (b 1) := by
    rw [quad_norm_coordinate_max, hPair2, h23, max_self, max_self, max_eq_left hlt.le]
  have hem : e721402 w b = 1 := by rw [e721402, hPair2, max_self, hN, div_self hP]
  unfold IsAdmissibleBlock at hR
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)] at hR
  have he := hR.1
  rw [e721402, quad_norm_swap_pairs, hN, div_eq_one_iff_eq hP] at he
  have heBound2 : max (w (b 2)) (w (b 3)) = w (b 1) := he
  rw [h23, max_self] at heBound2
  exact absurd heBound2 (ne_of_lt hlt)

theorem derivation_oriented_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ) (g : F)
    (hb : NondegenerateSolution D b) (hX : X ≠ 0)
    (hPair2 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hPQ : w (b 1) ≤ w (b 3))
    (hEvent : w (octicDifference b) < w (4 * b 1 ^ 8))
    (hg : w g ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
    (hG : X ^ 2 < w ((2 * (b 1 / b 3 * (g / b 3 ^ 2)) ^ 2) ^ 2))
    (hx : primaryBoundSquared D w δ b ≤ X ^ 2) (hN : secondaryBound D w δ b ≤ w 2 * X) :
    w (scaledLambdaSquare D b) ≤ X ∧ w (derivationScale D b) ≤ w 2 * X ∧ w (normalizedDerivationScale D b) ≤ w 2 * X ∧
      (w (b 1) < w (b 3) → w (derivationScale D b) < w 2 * X) := by
  have hNonneg6 := hb.ne 0
  have hb1 := hb.ne 1
  have hBBound := hb.ne 3
  have hQ : w (b 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hBBound
  have hLeftNeZero : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN' : n746359 w b = w (b 3) := by
    rw [quad_norm_coordinate_max, hPair2, h23, max_self, max_self, max_eq_right hPQ]
  have hem : e721402 w b = w (b 1 / b 3) := by
    rw [e721402, hPair2, max_self, hN', map_div₀]
  have hep : f670928 D w b = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) /
      w (b 3) ^ 2 := by rw [f670928, hN']
  have hSupBound5 : ∀ x : F, w x ≤ (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) →
      w (x / b 3 ^ 2) ≤ f670928 D w b := by
    intro x hx'
    rw [hep, map_div₀, map_pow]
    exact div_le_div_right4 _ hx'
  have hMaxLeDeg : w (derivativeBracket D b 3 1 / b 3 ^ 2) ≤ f670928 D w b :=
    hSupBound5 _ (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (3, 1)))
  have hnb : o097893 w b = w (octicDifference b / b 3 ^ 8) := by rw [o097893, hN', map_div₀, map_pow]
  have hFourScaled : w 4 * e721402 w b ^ 8 = w (4 * (b 1 / b 3) ^ 8) := by rw [hem, map_mul, map_pow]
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hr : w (octicDifference b / (4 * b 1 ^ 8)) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hEvent)).mpr hEvent
  have hOLtFour : o097893 w b < w 4 * e721402 w b ^ 8 := by
    have e : octicDifference b / b 3 ^ 8 = 4 * (b 1 / b 3) ^ 8 * (octicDifference b / (4 * b 1 ^ 8)) := by
      field_simp
    rw [hnb, hFourScaled, e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ?_) hr
    exact (Valuation.ne_zero_iff _).mpr (by simp [hb1, hBBound, h4])
  have hSqLeP : w (scaledLambdaSquare D b) ^ 2 ≤ p531163 D w b := by
    rw [p531163, max_eq_right hOLtFour.le]
    have hE5 : scaledLambdaSquare D b ^ 2 = (derivativeBracket D b 3 1 / b 3 ^ 2) ^ 4 * (octicDifference b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8)) := by
      unfold scaledLambdaSquare lam
      field_simp
      ring
    have hWEq4 : w ((derivativeBracket D b 3 1 / b 3 ^ 2) ^ 4 * (octicDifference b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8))) = w (derivativeBracket D b 3 1 / b 3 ^ 2) ^ 4 * o097893 w b ^ 2 /
        (e721402 w b ^ 4 * (w 4 * e721402 w b ^ 8)) := by
      rw [hnb, hem]
      simp only [map_mul, map_div₀, map_pow]
    rw [← map_pow, hE5, hWEq4]
    exact div_le_div_right4 _ (mul_le_mul_left (pow_le_pow_left' hMaxLeDeg 4) _)
  have hFAux6 : p531163 D w b ≤ primaryBoundSquared D w δ b := le_max_of_le_left (le_max_right _ _)
  have cyclotomic_pair_admissible : w (scaledLambdaSquare D b) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ((hSqLeP.trans hFAux6).trans hx)
  have hSumBound : primaryBoundSquared D w δ b ≤ (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 := by
    refine hx.trans (hG.le.trans ?_)
    rw [map_pow, map_mul, map_pow, map_mul, ← hem]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
      (mul_le_mul_right (hSupBound5 g hg) _) 2) _) 2
  have hNonzero : o153732 D w b * f670928 D w b ≤ w 2 * X := by
    have e : secondaryBound D w δ b = o153732 D w b * f670928 D w b := by rw [secondaryBound, if_pos hSumBound]
    exact e ▸ hN
  have hCombo01Le : w (derivativeBracket D b 0 1 / b 3 ^ 2) ≤ o153732 D w b := by
    rw [o153732, hN', map_div₀, map_pow]
    exact div_le_div_right4 _ (le_max_left _ _)
  have eT : derivationScale D b = derivativeBracket D b 0 1 / b 3 ^ 2 * (derivativeBracket D b 3 1 / b 3 ^ 2) * (b 0 / b 1) ^ 7 *
      (b 1 / b 3) * (-1) := by
    unfold derivationScale lam derivativeBracket
    field_simp
    ring
  have hT : w (derivationScale D b) ≤ w 2 * X * w (b 1 / b 3) := by
    have hb01 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, hPair2, div_self ((Valuation.ne_zero_iff _).mpr hb1)]
    rw [eT, Valuation.map_mul, Valuation.map_neg, map_one, mul_one, Valuation.map_mul,
      Valuation.map_mul, map_pow, hb01, one_pow, mul_one, Valuation.map_mul]
    exact mul_le_mul_left ((mul_le_mul' hCombo01Le hMaxLeDeg).trans hNonzero) _
  have hqLower : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hQ)).mpr hPQ
  have hTwoXPos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero hLeftNeZero hX)
  have h12 : w (derivationScale D b) ≤ w 2 * X := hT.trans (mul_le_of_le_one_right' hqLower)
  refine ⟨cyclotomic_pair_admissible, h12, ?_, fun hlt => hT.trans_lt (mul_lt_of_lt_one_right hTwoXPos ?_)⟩
  · rw [derivation_swap_pairs_char_zero D b hb]
    refine (Valuation.map_add _ _ _).trans (max_le h12 ?_)
    rw [map_mul]
    exact mul_le_mul_right cyclotomic_pair_admissible _
  · rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.mpr hQ)).mpr hlt

theorem frame_reduction_of_orientation (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hEvent : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (hlt : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (e721402 (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (e721402 (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set ζ := algebraMap K F z with hζ
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  set c := selectedColumn a ζ (i, s) with hc
  have hPow20 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hFourK : NondegenerateSolution D c := (hCBound K F D S.projectedUnitValuation S.δ0 a ζ hPow20 S.alpha_grade_zero_projection hz' hs (i, s)).1
  have hc0 := hFourK.ne 0
  have hc1 := hFourK.ne 1
  have hc3 := hFourK.ne 3
  have hX : X ≠ 0 := ht.1.1
  have hbe : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hFourK.eq
  have h4 : ∀ w : Valuation F Γ, w 2 < 1 → w 4 ≤ 1 := by
    intro w hw
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  have hMaxNe2 := quad_norm_coordinate_max S.projectedUnitValuation c
  have hNNeZero : n746359 S.projectedUnitValuation c ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr hc0)) ?_)
    rw [hMaxNe2]; exact le_max_of_le_left (le_max_left _ _)
  have hlt' : S.projectedUnitValuation (octicDifference c) < S.projectedUnitValuation 4 * max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 := by
    have h := hlt
    unfold o097893 e721402 at h
    rwa [div_pow, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 8 hNNeZero))] at h
  have hEntry01 : S.projectedUnitValuation (c 0) = S.projectedUnitValuation (c 1) :=
    valuation_of_power_difference (lt_of_lt_of_le hlt' (mul_le_of_le_one_left' (h4 _ hPow20)))
  have hMBound : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = S.projectedUnitValuation (c 1) := by rw [hEntry01, max_self]
  have hMax23Eq2 : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = n746359 S.projectedUnitValuation c := by
    have hR' := hR
    unfold IsAdmissibleBlock at hR'
    split_ifs at hR' with hem
    · unfold e721402 at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hNNeZero)] at hem
      rw [hMaxNe2] at hem ⊢
      rcases le_total (max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1))) (max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hem; exact absurd hem (lt_irrefl _)
    · have he := hR'.1
      rw [e721402, quad_norm_swap_pairs, div_eq_one_iff_eq hNNeZero] at he
      exact he
  have hPP23Eq : S.projectedUnitValuation (c 2) = S.projectedUnitValuation (c 3) := by
    apply valuation_of_power_difference
    rw [hbe, hMax23Eq2]
    refine lt_of_lt_of_le hlt' ((mul_le_of_le_one_left' (h4 _ hPow20)).trans
      (pow_le_pow_left' ?_ 8))
    rw [hMaxNe2]; exact le_max_left _ _
  have hNBound : n746359 S.projectedUnitValuation c = S.projectedUnitValuation (c 3) := by rw [← hMax23Eq2, hPP23Eq, max_self]
  have h13 : S.projectedUnitValuation (c 1) ≤ S.projectedUnitValuation (c 3) := by
    rw [← hNBound, hMaxNe2]; exact le_max_of_le_left (le_max_right _ _)
  have hBasicBound : S.projectedUnitValuation (octicDifference c) < S.projectedUnitValuation (4 * c 1 ^ 8) := by rw [map_mul, map_pow, ← hMBound]; exact hlt'
  have hCubeLe2 : S.projectedUnitValuation (octicDifference c) < S.projectedUnitValuation (4 * c 3 ^ 8) := lt_of_lt_of_le hBasicBound (by
    rw [map_mul, map_pow, map_mul, map_pow]; exact mul_le_mul_right (pow_le_pow_left' h13 8) _)
  obtain ⟨q0, -, hqPos2⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
  have hg0 : S.projectedUnitValuation (derivativeBracket D c q0.1 q0.2) ≠ 0 := by
    rw [← hqPos2]
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr
      (hFourK.exists_nondegenerate_index 0 1 (by decide)))) ?_)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hgne : derivativeBracket D c q0.1 q0.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hg0
  have hXG : X ^ 2 < S.projectedUnitValuation ((2 * (c 1 / c 3 * (derivativeBracket D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2) := by
    have hPowNe2 : e721402 S.projectedUnitValuation c = S.projectedUnitValuation (c 1 / c 3) := by rw [e721402, hMBound, hNBound, map_div₀]
    have hPos10 : f670928 D S.projectedUnitValuation c = S.projectedUnitValuation (derivativeBracket D c q0.1 q0.2 / c 3 ^ 2) := by
      rw [f670928, hqPos2, hNBound, map_div₀, map_pow]
    have hONe : o097893 S.projectedUnitValuation c = S.projectedUnitValuation (octicDifference c / c 3 ^ 8) := by rw [o097893, hNBound, map_div₀, map_pow]
    rw [← hpos, p531163, max_eq_right hlt.le, hPowNe2, hPos10, hONe]
    have e : (derivativeBracket D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (octicDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8)) =
        (2 * (c 1 / c 3 * (derivativeBracket D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (octicDifference c / (4 * c 1 ^ 8)) ^ 2 := by
      field_simp
      ring
    have e' : S.projectedUnitValuation (derivativeBracket D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * S.projectedUnitValuation (octicDifference c / c 3 ^ 8) ^ 2 /
        (S.projectedUnitValuation (c 1 / c 3) ^ 4 * (S.projectedUnitValuation 4 * S.projectedUnitValuation (c 1 / c 3) ^ 8)) =
        S.projectedUnitValuation ((derivativeBracket D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (octicDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8))) := by
      simp only [map_mul, map_div₀, map_pow]
    rw [e', e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      (by simp [hc1, hc3, hgne]))) ?_
    rw [map_pow]
    refine pow_lt_one₀ zero_le ?_ two_ne_zero
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hBasicBound)).mpr hBasicBound
  have hXSqLt : X ^ 2 < S.projectedUnitValuation ((2 * (c 3 / c 1 * (derivativeBracket D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2) := by
    refine lt_of_lt_of_le hXG ?_
    have e : (2 * (c 3 / c 1 * (derivativeBracket D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2 =
        (2 * (c 1 / c 3 * (derivativeBracket D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (c 3 / c 1) ^ 16 := by
      field_simp
    rw [e, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow]
    refine one_le_pow₀ ?_
    rw [map_div₀]
    exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc1))).mpr h13
  have hXAux2 : secondaryOrder (X ^ 2) = 0 := by rw [← hS0, ← map_pow]; exact S.real2 _
  intro d
  have hWeightAux4 := derivation_dim_bound S d
  have hTwoPow : S.w d 2 < 1 := hWeightAux4 ▸ hPow20
  have hTranslatedDist := derivation_order_comparison S d hBasicBound
  have hCubeBound15 := derivation_order_comparison S d hCubeLe2
  have zmod2_eq_zero_or_one : S.w d (c 0) = S.w d (c 1) := by
    apply valuation_of_power_difference
    refine lt_of_lt_of_le hTranslatedDist ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ hTwoPow)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have hCombo23Lt : S.w d (c 2) = S.w d (c 3) := by
    apply valuation_of_power_difference
    rw [hbe]
    refine lt_of_lt_of_le hCubeBound15 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ hTwoPow)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have hCoordNorm : n746359 (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
    rw [quad_norm_coordinate_max, zmod2_eq_zero_or_one, hCombo23Lt, max_self, max_self]
  obtain ⟨s', hR'⟩ := ((hCAux7 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hch := exists_frame_of_choice hCBound S a ζ hz' hs d (i, s')
  have hSwapAux := hch.1
  obtain ⟨hx', hN', -⟩ := hch.2 hR'
  have hxd : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a ζ (i, s')) ≤ X ^ 2 := hx' ▸ ht.1.2.2.2 d
  have hNBound2 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a ζ (i, s')) ≤ S.w d 2 * X := hN' ▸ ht.2.2.2 d
  have hP : S.w d (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have hQ : S.w d (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc3
  rcases orient_eq_of_swap_pairs s s' (reorderCoordinates ζ i a) with hs' | hs'
  ·
    have hcc : selectedColumn a ζ (i, s') = c := hs'
    rw [hcc] at hR' hxd hNBound2
    have hPQ := derivation_oriented_comparison D (S.w d) (S.δ d) c hc1 zmod2_eq_zero_or_one hCombo23Lt hR'
    obtain ⟨h1, h2, h3, hFour2⟩ := derivation_oriented_power_bound D (S.w d) (S.δ d) c X (derivativeBracket D c q0.1 q0.2) hFourK
      hX zmod2_eq_zero_or_one hCombo23Lt hPQ hTranslatedDist (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ q0)) (derivation_dim_comparison S d hXAux2 _ hXG) hxd hNBound2
    rw [hWeightAux4] at h2 h3 hFour2
    refine ⟨h1, h2, h3, fun hem => hFour2 ?_, fun hem => ?_⟩
    · by_contra hn
      have hle : S.w d (c 3) ≤ S.w d (c 1) := le_of_not_gt hn
      rw [e721402, zmod2_eq_zero_or_one, max_self, hCoordNorm, max_eq_left hle, div_self hP] at hem
      exact lt_irrefl _ hem
    · rw [e721402, quad_norm_swap_pairs, hCoordNorm, max_eq_right hPQ] at hem
      have hNorm4 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [hCombo23Lt, max_self, div_self hQ] at hNorm4
      exact absurd hNorm4 (lt_irrefl _)
  ·
    have hcc : selectedColumn a ζ (i, s') = swapPairs3 c := hs'
    rw [hcc] at hR' hxd hNBound2 hSwapAux
    have hPQ := derivation_oriented_comparison D (S.w d) (S.δ d) (swapPairs3 c) hc3 hCombo23Lt zmod2_eq_zero_or_one hR'
    have hPQ' : S.w d (c 3) ≤ S.w d (c 1) := hPQ
    have hbx : octicDifference (swapPairs3 c) = octicDifference c := by rw [← hbe]; rfl
    obtain ⟨h1, h2, h3, hFour2⟩ := derivation_oriented_power_bound D (S.w d) (S.δ d) (swapPairs3 c) X
      (derivativeBracket D c q0.1 q0.2) hSwapAux hX hCombo23Lt zmod2_eq_zero_or_one hPQ (by rw [hbx]; exact hCubeBound15)
      (derivation_swap_pairs D (S.w d) c q0.1 q0.2)
      (derivation_dim_comparison S d hXAux2 _ hXSqLt) hxd hNBound2
    rw [hWeightAux4, derivation_orientation_bound D c hFourK, Valuation.map_neg] at h2 hFour2
    rw [hWeightAux4, derivation_swap_pairs_bound D c hFourK, Valuation.map_neg] at h3
    rw [derivation_orientation_eq D c hFourK] at h1
    refine ⟨h1, h3, h2, fun hem => ?_, fun hem => hFour2 ?_⟩
    · rw [e721402, zmod2_eq_zero_or_one, max_self, hCoordNorm, max_eq_left hPQ', div_self hP] at hem
      exact absurd hem (lt_irrefl _)
    · by_contra hn
      have hle : S.w d (c 1) ≤ S.w d (c 3) := le_of_not_gt hn
      rw [e721402, quad_norm_swap_pairs, hCoordNorm, max_eq_right hle] at hem
      have hNorm4 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [hCombo23Lt, max_self, div_self hQ] at hNorm4
      exact lt_irrefl _ hNorm4

theorem eighth_power_mul_ratio_cancel {F : Type} [Field F] {x y : F} (hx : x ≠ 0) :
    x ^ 8 * (y / x) = x ^ 7 * y := by
  field_simp

theorem derivation_eighth_power_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j : Fin 4) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    derivativeBracket D c i j / (c i * c j) = D (c j) / c j - D (c i) / c i := by
  unfold derivativeBracket
  field_simp

theorem derivation_eighth_power_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F)
    (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 8 * (derivativeBracket D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (derivativeBracket D c 1 0 / (c 1 * c 0)) =
      derivativeBracket D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8) := by
  have hMulLe33 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at hMulLe33
  have hD : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    rw [eighth_power_mul_ratio_cancel (hNonzero 0), eighth_power_mul_ratio_cancel (hNonzero 1), eighth_power_mul_ratio_cancel (hNonzero 2),
      eighth_power_mul_ratio_cancel (hNonzero 3)]
    have hInvPow8 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1)
        - c 2 ^ 7 * D (c 2)) = 0 := by
      norm_num at hMulLe33
      linear_combination hMulLe33
    rcases mul_eq_zero.mp hInvPow8 with h | h
    · exact absurd h (by norm_num)
    · linear_combination h
  rw [derivation_eighth_power_identity D c 3 2 (hNonzero 3) (hNonzero 2), derivation_eighth_power_identity D c 1 0 (hNonzero 1) (hNonzero 0),
    derivation_eighth_power_identity D c 3 1 (hNonzero 3) (hNonzero 1)]
  linear_combination (-1 : F) * hD + (D (c 3) / c 3) * heq

theorem derivation_eighth_power_comparison {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    normalizedDerivationScale D c - derivationScale D c = 2 * scaledLambdaSquare D c := by
  have hk := derivation_eighth_power_bound D c hNonzero heq
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  calc normalizedDerivationScale D c - derivationScale D c = lam D c / (c 1 ^ 4 * c 3 ^ 4) *
        (c 2 ^ 8 * (derivativeBracket D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (derivativeBracket D c 1 0 / (c 1 * c 0))) := by
        unfold normalizedDerivationScale derivationScale
        field_simp
    _ = lam D c / (c 1 ^ 4 * c 3 ^ 4) * (derivativeBracket D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8)) := by
        rw [hk]
    _ = 2 * scaledLambdaSquare D c := by
        unfold scaledLambdaSquare octicDifference lam
        field_simp

theorem derivation_eighth_power_order {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (X : Γ)
    (hNonzero : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h12 : S.w d (derivationScale D c) ≤ S.projectedUnitValuation 2 * X) (hThreeLtFour : S.w d (normalizedDerivationScale D c) ≤ S.projectedUnitValuation 2 * X) :
    S.w d (scaledLambdaSquare D c) ≤ X := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hWeightAux4 : S.w d 2 = S.projectedUnitValuation 2 := by
    by_cases h2 : (2 : F) = 0
    · exact absurd h2 two_ne_zero
    have hK : (2 : K) ≠ 0 := by
      intro h
      apply h2
      rw [e, h, map_zero]
    have h0 : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr hK
    rw [e]
    exact eq_of_dim_eq_of_valuation_order_eq7 (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d 2, S.real2])
  have hz : S.w d 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hm : S.w d 2 * S.w d (scaledLambdaSquare D c) ≤ S.w d 2 * X := by
    rw [← map_mul, ← derivation_eighth_power_comparison D c hNonzero heq, hWeightAux4]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hThreeLtFour h12)
  calc S.w d (scaledLambdaSquare D c) = (S.w d 2)⁻¹ * (S.w d 2 * S.w d (scaledLambdaSquare D c)) := by
        rw [inv_mul_cancel_left₀ hz]
    _ ≤ (S.w d 2)⁻¹ * (S.w d 2 * X) := by gcongr
    _ = X := inv_mul_cancel_left₀ hz _

theorem derivation_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    derivationScale D (swapPairs3 c) = - normalizedDerivationScale D c := by
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  simp only [derivationScale, normalizedDerivationScale, lam, derivativeBracket, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem derivation_ratio_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    normalizedDerivationScale D (swapPairs3 c) = - derivationScale D c := by
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  simp only [derivationScale, normalizedDerivationScale, lam, derivativeBracket, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem derivation_ratio_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    scaledLambdaSquare D (swapPairs3 c) = scaledLambdaSquare D c := by
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -heq
  simp only [scaledLambdaSquare, octicDifference, lam, derivativeBracket, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hb]
  field_simp
  ring

def projectToDim : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem project_to_dim_monotone : Monotone projectToDim := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem project_to_dim_of_ne_zero {γ : Γ} (h : γ ≠ 0) :
    projectToDim γ =
      ((Multiplicative.ofAdd (toLex (size2 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order h]
  unfold projectToDim
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem project_to_dim_of_order_zero {γ : Γ} (h : secondaryOrder γ = 0) : projectToDim γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [project_to_dim_of_ne_zero h0]
  conv_rhs => rw [eq_coe_of_add_dim_neg_valuation_order h0, h, neg_zero]

theorem derivation_projected_value {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    projectToDim (S.w d g) = S.projectedUnitValuation g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [project_to_dim_of_ne_zero h1, S.size d g]
  conv_rhs => rw [eq_coe_of_add_dim_neg_valuation_order h0, S.real2 g, neg_zero]

theorem derivation_projected_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    projectToDim (n746359 (S.w d) b) = n746359 S.projectedUnitValuation b := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ project_to_dim_monotone (map_zero _)]
  simp only [Function.comp_def, derivation_projected_value]

theorem derivation_projected_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    projectToDim (e721402 (S.w d) b) = e721402 S.projectedUnitValuation b := by
  unfold e721402
  rw [map_div₀, project_to_dim_monotone.map_max, derivation_projected_value, derivation_projected_value,
    derivation_projected_bound]

theorem derivation_projected_norm {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) {Y : Γ} (hY : secondaryOrder Y = 0)
    (h : S.projectedUnitValuation g < Y) : S.w d g < Y := by
  by_contra hc
  have h1 := project_to_dim_monotone (not_lt.mp hc)
  rw [project_to_dim_of_order_zero hY, derivation_projected_value] at h1
  exact absurd h (not_lt.mpr h1)

theorem derivation_projected_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, derivation_order_at_prime S d]

theorem derivation_projected_error {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) := by
  have hp := fun x => derivation_projected_value S d x
  obtain ⟨hAdd2, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := project_to_dim_monotone (hAdd2 g h)
    rwa [map_mul, project_to_dim_monotone.map_max, hp, hp, hp, hp] at this
  · have := project_to_dim_monotone (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := project_to_dim_monotone hpr
    rwa [map_mul, hp, hp] at this

theorem swap_pairs_twice {F : Type} (b : Fin 4 → F) : swapPairs3 (swapPairs3 b) = b := by
  funext j
  fin_cases j <;> rfl

theorem selected_quad_orientation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    selectedColumn a ζ (i, !s) = swapPairs3 (selectedColumn a ζ (i, s)) := by
  cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, swap_pairs_twice]

theorem quad_norm_swap_invariant {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (swapPairs3 b) = n746359 w b := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (swapPairs3 b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 b i)) (Finset.mem_univ 1)

theorem derivation_selection_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F)
    (h : e721402 (S.w d) b = 1) : e721402 S.projectedUnitValuation b = 1 := by
  rw [← derivation_projected_comparison S d, h, map_one]

theorem derivation_selected_quad_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 = deletedRowDerivativeMinor D c (δ ∘ c) 2 := by
  unfold deletedRowDerivativeMinor
  simp [Matrix.det_fin_three, swapPairs3, Fin.succAbove]
  ring

def coordinateDerivationRatio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) : F :=
  2 * (c 1 / c 3) ^ 4 * lam D c ^ 2

def fourthPowerRatioDefect {F : Type} [Field F] (c : Fin 4 → F) : F := ((c 0 / c 1) ^ 4 - 1) / 2

def derivationRatioDefect {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  2 * symbol D δ (c 0 / c 1) (c 1 / c 3) / lam D c

def normalizedRatioDefect {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  c 2 * firstChartExpression D δ (swapPairs3 c) / 2 - coordinateDerivationRatio D c * derivationRatioDefect D δ c ^ 2 - derivationScale D c / 2

def ratioDefectCondition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ) : Prop :=
  NondegenerateSolution D c ∧ X ≠ 0 ∧ secondaryOrder X = 0 ∧ IsAdmissibleBlock D S.projectedUnitValuation S.δ0 c ∧ S.projectedUnitValuation (c 0) = S.projectedUnitValuation (c 1) ∧
    S.projectedUnitValuation (c 2) = n746359 S.projectedUnitValuation c ∧ S.projectedUnitValuation (c 3) = n746359 S.projectedUnitValuation c ∧ o097893 S.projectedUnitValuation c = S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation c ^ 8 ∧
    X = S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 ∧ S.projectedUnitValuation (scaledLambdaSquare D c) = X ∧
    o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c ≤ S.projectedUnitValuation 2 * X ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 c) < X

namespace ratio_defect_frame_reduction

theorem quad_norm_of_max_coordinate {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hmax : max (w (c 2)) (w (c 3)) = n746359 w c) (hlt : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8) :
    w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
  have h2 : w (c 2) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  rcases lt_or_eq_of_le h2 with routing_lower_bound | e2
  · exfalso
    have e3 : w (c 3) = n746359 w c := by
      rcases max_choice (w (c 2)) (w (c 3)) with h | h <;> rw [h] at hmax
      · exact absurd hmax (ne_of_lt routing_lower_bound)
      · exact hmax
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, e3]
      exact pow_lt_pow_left₀ routing_lower_bound zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hl, map_pow, e3] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨e2, ?_⟩
    rcases lt_or_eq_of_le h3 with routing_index_count_le_two_pow_T | e3
    · exfalso
      have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
        rw [map_pow, map_pow, e2]
        exact pow_lt_pow_left₀ routing_index_count_le_two_pow_T zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, e2] at hlt
      exact lt_irrefl _ hlt
    · exact e3


theorem derivation_ratio_defect_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hR : IsAdmissibleBlock D w δ c) :
    w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c ∧ e721402 w (swapPairs3 c) = 1 ∧ e721402 w c ≤ 1 := by
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hs.eq
  have h0 : w (c 0) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  have h2 : w (c 2) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  have hN : 0 < n746359 w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) h0
  have hAux : max (w (c 2)) (w (c 3)) = n746359 w c ∧ w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · unfold e721402 at hem
      rw [div_lt_one₀ hN] at hem
      have relativeMass : w (c 0) < n746359 w c := lt_of_le_of_lt (le_max_left _ _) hem
      have l1 : w (c 1) < n746359 w c := lt_of_le_of_lt (le_max_right _ _) hem
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (n746359 w c) (max (w (c 2)) (w (c 3))) with h | h
        · exact le_antisymm (max_le h2 h3) h
        · exfalso
          have hs' : n746359 w c < n746359 w c := by
            refine (Finset.sup_lt_iff hN).mpr fun j _ => ?_
            fin_cases j
            · exact relativeMass
            · exact l1
            · exact lt_of_le_of_lt (le_max_left _ _) h
            · exact lt_of_le_of_lt (le_max_right _ _) h
          exact lt_irrefl _ hs'
      · rw [hb]
        apply Valuation.map_sub_lt
        · rw [map_pow]
          exact pow_lt_pow_left₀ relativeMass zero_le (by norm_num)
        · rw [map_pow]
          exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · obtain ⟨hA, hnb, -, -⟩ := hR
      unfold e721402 at hA
      rw [quad_norm_swap_invariant, div_eq_one_iff_eq hN.ne'] at hA
      refine ⟨hA, ?_⟩
      unfold o097893 octicDifference at hnb
      rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hN.ne'))] at hnb
      rw [hb]
      exact hnb
  obtain ⟨e2, e3⟩ := quad_norm_of_max_coordinate w c hAux.1 hAux.2
  refine ⟨e2, e3, ?_, ?_⟩
  · unfold e721402
    rw [quad_norm_swap_invariant]
    show max (w (c 2)) (w (c 3)) / n746359 w c = 1
    rw [hAux.1, div_self hN.ne']
  · unfold e721402
    rw [div_le_one₀ hN]
    exact max_le h0 h1

theorem swap_pairs_apply4 {F : Type} (c : Fin 4 → F) (i : Fin 4) :
    swapPairs3 c i = c (i + 2) := by
  fin_cases i <;> rfl

theorem derivation_swap_pairs_apply {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j : Fin 4) :
    derivativeBracket D (swapPairs3 c) i j = derivativeBracket D c (i + 2) (j + 2) := by
  simp only [derivativeBracket, swap_pairs_apply4]

theorem fin_four_add_two_twice2 (i : Fin 4) : i + 2 + 2 = i := by
  rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

theorem derivation_swap_pairs_twice {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    f670928 D w (swapPairs3 c) = f670928 D w c := by
  unfold f670928
  rw [quad_norm_swap_invariant]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [derivation_swap_pairs_apply]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    have hq : derivativeBracket D c q.1 q.2 = derivativeBracket D (swapPairs3 c) (q.1 + 2) (q.2 + 2) := by
      rw [derivation_swap_pairs_apply, fin_four_add_two_twice2, fin_four_add_two_twice2]
    rw [hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem derivation_ratio_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    o153732 D w (swapPairs3 c) = o153732 D w c := by
  unfold o153732
  rw [quad_norm_swap_invariant]
  show max (w (derivativeBracket D c 2 3)) (w (derivativeBracket D c 0 1)) / _ = _
  rw [max_comm]

theorem derivation_defect_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) :
    o097893 w (swapPairs3 c) = o097893 w c := by
  unfold o097893
  rw [quad_norm_swap_invariant]
  have hb : octicDifference (swapPairs3 c) = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  rw [hb]

theorem normalized_defect_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) k = deletedRowDerivativeMinor D c (δ ∘ c) (k + 2) := by
  fin_cases k <;>
  · unfold deletedRowDerivativeMinor
    simp [Matrix.det_fin_three, swapPairs3, Fin.succAbove]
    ring

theorem ratio_defect_condition_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    normalizedCubicMinor D w δ (swapPairs3 c) k = normalizedCubicMinor D w δ c (k + 2) := by
  unfold normalizedCubicMinor m768693
  rw [normalized_defect_swap_pairs, quad_norm_swap_invariant]

theorem derivation_ratio_defect_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    normalizedCubicMinorSup D w δ (swapPairs3 c) = normalizedCubicMinorSup D w δ c := by
  unfold normalizedCubicMinorSup
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    rw [ratio_defect_condition_swap_pairs]
    exact Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    rw [← fin_four_add_two_twice2 k, ← ratio_defect_condition_swap_pairs]
    exact Finset.le_sup (f := normalizedCubicMinor D w δ (swapPairs3 c)) (Finset.mem_univ _)

theorem normalized_ratio_defect_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hR : IsAdmissibleBlock D w δ c) (h1 : e721402 w c = 1) :
    IsAdmissibleBlock D w δ (swapPairs3 c) ∧ f670928 D w (swapPairs3 c) = f670928 D w c := by
  have hep := derivation_swap_pairs_twice D w c
  have hn1 : ¬ e721402 w c < 1 := by rw [h1]; exact lt_irrefl 1
  unfold IsAdmissibleBlock at hR
  rw [if_neg hn1] at hR
  obtain ⟨ha, hb, hnn, hj⟩ := hR
  refine ⟨?_, hep⟩
  unfold IsAdmissibleBlock
  rw [if_neg (by rw [ha]; exact lt_irrefl 1), swap_pairs_twice, hep,
    derivation_defect_swap_pairs D w c hs, derivation_ratio_swap_pairs, derivation_ratio_defect_bound]
  exact ⟨h1, hb, hnn, hj⟩

theorem derivation_defect_char_zero {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : NondegenerateSolution D c) (h2 : w 2 < 1) (hX : X ≠ 0) (hR : IsAdmissibleBlock D w δ c)
    (hDataZ : primaryBoundSquared D w δ c ≤ X ^ 2) (hN : secondaryBound D w δ c ≤ w 2 * X)
    (hEvent : primaryBoundSquared D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    w (derivationScale D c) ≤ w 2 * X ∧ w (normalizedDerivationScale D c) ≤ w 2 * X ∧
      (e721402 w c < 1 → w (derivationScale D c) < w 2 * X) := by
  obtain ⟨hcBound3, hc3, -, hLeOne2⟩ := derivation_ratio_defect_eq D w δ c hs hR
  have hNonzero := hs.ne
  have hw : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNonzero i)
  have hNonneg : n746359 w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hWeightAux4 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hFourth4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hem : e721402 w c ≠ 0 := by
    unfold e721402
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (le_max_left _ _))) hNonneg
  have hP : ∀ i j, w (derivativeBracket D c i j) / n746359 w c ^ 2 ≤ f670928 D w c := fun i j => by
    unfold f670928
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j)))
      le_rfl
  have hep : f670928 D w c ≠ 0 := by
    have hPair2 : w (derivativeBracket D c 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.exists_nondegenerate_index 0 1 (by decide))
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (div_ne_zero hPair2 (pow_ne_zero _ hNonneg))) (hP 0 1))
  have hpd : p531163 D w c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hEvent
  have hnb : o097893 w c ≤ w 4 * e721402 w c ^ 8 := by
    by_contra h
    rw [not_le] at h
    have hONe : o097893 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    unfold p531163 at hpd
    rw [max_eq_left h.le] at hpd
    rw [hFourth4] at h
    have e1 : f670928 D w c ^ 4 * o097893 w c ^ 2 / (e721402 w c ^ 4 * o097893 w c) =
        f670928 D w c ^ 4 * o097893 w c / e721402 w c ^ 4 := by
      field_simp
    have e2 : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * e721402 w c ^ 4 =
        f670928 D w c ^ 4 * (w 2 ^ 2 * e721402 w c ^ 8) := by
      field_simp
    rw [e1, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hem)), e2] at hpd
    have := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (pow_ne_zero 4 hep))
    exact absurd (lt_of_le_of_lt hpd this) (lt_irrefl _)
  have hEighthDiffLt : o097893 w c < e721402 w c ^ 8 := by
    refine lt_of_le_of_lt hnb (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hem)) ?_)
    rw [hFourth4]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hPair2 : w (c 0) = w (c 1) := by
    by_contra h
    have hb : w (octicDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold octicDifference
      rcases lt_or_gt_of_ne h with h' | h'
      · rw [max_eq_right h'.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
      · rw [max_eq_left h'.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
    have : o097893 w c = e721402 w c ^ 8 := by
      unfold o097893 e721402
      rw [hb, div_pow]
    exact absurd this (ne_of_lt hEighthDiffLt)
  have hc1 : w (c 1) = e721402 w c * n746359 w c := by
    unfold e721402
    rw [hPair2, max_self, div_mul_cancel₀ _ hNonneg]
  have hc0 : w (c 0) = e721402 w c * n746359 w c := hPair2.trans hc1
  have hZBound2 : o153732 D w c * f670928 D w c ≤ w 2 * X := by
    have e : secondaryBound D w δ c = o153732 D w c * f670928 D w c := by
      unfold secondaryBound
      simp only [hEvent, ite_true]
    rw [← e]
    exact hN
  have hC10Eq : w (derivativeBracket D c 1 0) / n746359 w c ^ 2 ≤ o153732 D w c := by
    have e : derivativeBracket D c 1 0 = -(derivativeBracket D c 0 1) := by
      unfold derivativeBracket
      ring
    unfold o153732
    rw [e, Valuation.map_neg, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h12 : w (derivationScale D c) ≤ w 2 * X * e721402 w c := by
    have e : w (derivationScale D c) =
        w (derivativeBracket D c 3 1) / n746359 w c ^ 2 * (w (derivativeBracket D c 1 0) / n746359 w c ^ 2) * e721402 w c := by
      simp only [derivationScale, lam, map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hc3]
      field_simp
    rw [e]
    refine mul_le_mul' (le_trans ?_ hZBound2) le_rfl
    rw [mul_comm (o153732 D w c)]
    exact mul_le_mul' (hP 3 1) hC10Eq
  have hpos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero hWeightAux4 hX)
  have hProductEq6 : w (derivationScale D c) ≤ w 2 * X :=
    le_trans h12 (mul_le_of_le_one_right zero_le hLeOne2)
  have cyclotomic_pair_admissible : w (scaledLambdaSquare D c) ≤ X := by
    have hbe : w (octicDifference c) = o097893 w c * n746359 w c ^ 8 := by
      unfold o097893
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hNonneg)]
    have e : w (scaledLambdaSquare D c) =
        (w (derivativeBracket D c 3 1) / n746359 w c ^ 2) ^ 2 * (o097893 w c / (w 2 * e721402 w c ^ 6)) := by
      simp only [scaledLambdaSquare, lam, map_mul, map_div₀, map_pow]
      rw [hbe, hc1, hc3]
      field_simp
    have hq : w (scaledLambdaSquare D c) ≤ f670928 D w c ^ 2 * (o097893 w c / (w 2 * e721402 w c ^ 6)) := by
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (hP 3 1) 2) le_rfl
    have flip_conjugate_holds : p531163 D w c = (f670928 D w c ^ 2 * (o097893 w c / (w 2 * e721402 w c ^ 6))) ^ 2 := by
      unfold p531163
      rw [max_eq_right hnb, hFourth4]
      field_simp
    have hz : p531163 D w c ≤ X ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDataZ
    rw [flip_conjugate_holds] at hz
    exact le_trans hq ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hz)
  refine ⟨hProductEq6, ?_, fun hlt => lt_of_le_of_lt h12 (mul_lt_of_lt_one_right hpos hlt)⟩
  have hsub := derivation_eighth_power_comparison D c hNonzero hs.eq
  have e : normalizedDerivationScale D c = 2 * scaledLambdaSquare D c + derivationScale D c := sub_eq_iff_eq_add.mp hsub
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hProductEq6)
  rw [map_mul]
  exact mul_le_mul' le_rfl cyclotomic_pair_admissible

theorem derivation_defect_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    coordinateDerivationRatio D c * fourthPowerRatioDefect c =
      (c 1 / c 3 * (derivativeBracket D c 3 1 / c 3 ^ 2)) ^ 2 * ((c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4) := by
  unfold coordinateDerivationRatio fourthPowerRatioDefect lam
  field_simp

theorem ratio_defect_clear_denominators {F : Type} [Field F] (c : Fin 4 → F) (h1 : c 1 ≠ 0)
    (h3 : c 3 ≠ 0) :
    octicDifference c / c 3 ^ 8 =
      (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 * ((c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4) * (c 1 / c 3) ^ 8 := by
  unfold octicDifference
  field_simp
  ring

theorem derivation_ratio_defect_identity {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : NondegenerateSolution D c) (h2 : w 2 < 1) (hR : IsAdmissibleBlock D w δ c) (hb : o097893 w c < e721402 w c ^ 8)
    (hDataZ : primaryBoundSquared D w δ c ≤ X ^ 2)
    (hnd : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 < primaryBoundSquared D w δ c) :
    w (coordinateDerivationRatio D c * fourthPowerRatioDefect c) ≤ X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hTwoNe2 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨-, hc3, -, -⟩ := derivation_ratio_defect_eq D w δ c hs hR
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  have hb' : o097893 w c = w (octicDifference c) / w (c 3) ^ 8 := by unfold o097893; rw [← hc3]
  have hNorm4 : e721402 w c = max (w (c 0)) (w (c 1)) / w (c 3) := by unfold e721402; rw [← hc3]
  have hPair2 : w (c 0) = w (c 1) := by
    by_contra hNonzero
    refine lt_irrefl (o097893 w c) (lt_of_lt_of_le hb (le_of_eq ?_))
    rw [hb', hNorm4, div_pow]
    congr 1
    unfold octicDifference
    rcases lt_or_gt_of_ne hNonzero with h | h
    · have hlt : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right w hlt, map_pow]
    · have hlt : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left w hlt, map_pow]
  have hem : e721402 w c = w (c 1 / c 3) := by rw [hNorm4, hPair2, max_self, map_div₀]
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨Z, hZProp2⟩ : ∃ Z : F, Z = (c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  have hnb : o097893 w c = w Y * w Z * e721402 w c ^ 8 := by
    have e := congrArg w (ratio_defect_clear_denominators c h1 h3)
    rw [← hY, ← hZProp2] at e
    rw [hb', hem]
    simpa only [map_mul, map_div₀, map_pow] using e
  have hE : w (derivativeBracket D c 3 1 / c 3 ^ 2) ≤ f670928 D w c := by
    unfold f670928
    rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 (hc3 ▸ hN)))).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hL : w (coordinateDerivationRatio D c * fourthPowerRatioDefect c) =
      (e721402 w c * w (derivativeBracket D c 3 1 / c 3 ^ 2)) ^ 2 * w Y := by
    rw [derivation_defect_comparison D c h1 h3 hTwoNe2, ← hY, hem]
    simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero]
  refine le_trans ?_ hDataZ
  rcases le_or_gt (w Y) (w 2) with hy | hy
  ·
    have hle : w (coordinateDerivationRatio D c * fourthPowerRatioDefect c) ≤
        w 2 * (e721402 w c * f670928 D w c) ^ 2 := by
      rw [hL, mul_comm (w 2)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hE) 2) hy
    exact (lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 2) hnd).le
  ·
    have hz : w Z = w Y := by
      have e : Z = Y + 2 := by rw [hZProp2, hY]; field_simp; ring
      rw [e, Valuation.map_add_eq_of_lt_left w hy]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow w 2 2]; norm_num
    have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = o097893 w c := by
      apply max_eq_left
      rw [hnb, hz, h4, ← sq]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hy.le 2) le_rfl
    have hYNonneg : Y ≠ 0 := (Valuation.ne_zero_iff w).mp (ne_of_gt (lt_of_le_of_lt zero_le hy))
    have he0 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    have hOFactor : o097893 w c = w (Y * Y * (c 1 / c 3) ^ 8) := by
      rw [hnb, hz, hem]; simp only [map_mul, map_pow]
    have hpos : p531163 D w c = f670928 D w c ^ 4 * (w Y * w Y * e721402 w c ^ 4) := by
      unfold p531163
      rw [hmax, mul_div_assoc, hOFactor, hem]
      congr 1
      simp only [← map_pow, ← map_mul, ← map_div₀]
      congr 1
      field_simp
    have hsq : w (coordinateDerivationRatio D c * fourthPowerRatioDefect c) ^ 2 =
        w (derivativeBracket D c 3 1 / c 3 ^ 2) ^ 4 * (w Y * w Y * e721402 w c ^ 4) := by
      rw [hL, hem]
      simp only [← map_pow, ← map_mul]
      congr 1
      ring
    unfold primaryBoundSquared
    refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, hsq]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hE 4) le_rfl

theorem derivation_defect_norm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    deletedRowDerivativeMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -((δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * derivativeBracket D c 3 1) +
        c 3 / c 1 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          derivativeBracket D c 1 0 := by
  unfold deletedRowDerivativeMinor symbol derivativeBracket
  simp only [Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div,
    smul_eq_mul]
  simp [Fin.succAbove]
  field_simp
  ring

theorem derivation_defect_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hap : IsApproximateDerivation2 2 w δ)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    w (deletedRowDerivativeMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 2 * max (w (c 0) * w (derivativeBracket D c 3 1)) (w (c 3) * w (derivativeBracket D c 1 0)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hA := hap.mul (c 0 / c 1) (c 1)
  have hB := hap.mul (c 1 / c 3) (c 3)
  rw [e2, ← map_mul, div_mul_cancel₀ _ h1] at hA
  rw [e2, ← map_mul, div_mul_cancel₀ _ h3] at hB
  rw [derivation_defect_norm_bound D δ c h0 h1 h3]
  have hw1 : w (c 1) ≠ 0 := by simpa using h1
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_right (le_max_left _ _) _)
    rw [Valuation.map_neg, map_mul, ← mul_assoc]
    exact mul_le_mul_left hA _
  · refine le_trans ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [map_mul, map_mul, map_div₀]
    calc w (c 3) / w (c 1) * w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          w (derivativeBracket D c 1 0) ≤ w (c 3) / w (c 1) * (w 2 * w (c 1)) * w (derivativeBracket D c 1 0) := by
          gcongr
      _ = w 2 * (w (c 3) * w (derivativeBracket D c 1 0)) := by
          rw [div_eq_mul_inv]
          calc w (c 3) * (w (c 1))⁻¹ * (w 2 * w (c 1)) * w (derivativeBracket D c 1 0)
              = w 2 * (w (c 3) * w (derivativeBracket D c 1 0)) * ((w (c 1))⁻¹ * w (c 1)) := by
                simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = _ := by rw [inv_mul_cancel₀ hw1, mul_one]

theorem fourth_eighth_power_regroup {M : Type} [CommMonoid M] (e t m : M) :
    e ^ 4 * (t * t * m ^ 8) ^ 2 = (t * (m * e) ^ 2) ^ 2 * (m ^ 4 * (t * t * m ^ 8)) := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem frame_reduction_of_ratio_defect (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hEvent : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (heq : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8) :
    ratioDefectCondition S (selectedColumn a (algebraMap K F z) (i, s)) X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hWeightAux4 : S.projectedUnitValuation 2 < 1 := by
    have e : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [e]; exact S.small
  obtain ⟨⟨hXZero, reduction_main2, -⟩, -⟩ := ht
  set c := selectedColumn a (algebraMap K F z) (i, s) with hc
  have hFourK : NondegenerateSolution D c := (hCBound K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hWeightAux4 S.alpha_grade_zero_projection hz' hs (i, s)).1
  obtain ⟨hcBound3, hc3, -, -⟩ := derivation_ratio_defect_eq D S.projectedUnitValuation S.δ0 c hFourK hR
  have hp0 : 0 < S.projectedUnitValuation (c 0) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((Valuation.ne_zero_iff _).mpr (hFourK.ne 0)))
  have hnA : n746359 S.projectedUnitValuation c ≠ 0 := by
    refine (lt_of_lt_of_le hp0 ?_).ne'
    exact Finset.le_sup (f := fun j => S.projectedUnitValuation (c j)) (Finset.mem_univ 0)
  have hem : e721402 S.projectedUnitValuation c ≠ 0 := by
    unfold e721402
    exact div_ne_zero (lt_of_lt_of_le hp0 (le_max_left _ _)).ne' hnA
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hLeftNeZero : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hONe : o097893 S.projectedUnitValuation c ≠ 0 := by
    rw [heq, h4]; exact mul_ne_zero (mul_ne_zero hLeftNeZero hLeftNeZero) (pow_ne_zero _ hem)
  have hPair2 : S.projectedUnitValuation (c 0) = S.projectedUnitValuation (c 1) := by
    by_contra hNonzero
    have hProduct4 : o097893 S.projectedUnitValuation c = e721402 S.projectedUnitValuation c ^ 8 := by
      unfold o097893 e721402 octicDifference
      rw [div_pow]
      congr 1
      rcases lt_or_gt_of_ne hNonzero with h | h
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      · rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    exact absurd hB.1 (by rw [hProduct4]; exact lt_irrefl _)
  have hX : X = S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 := by
    have hp := hpos
    unfold p531163 at hp
    rw [← heq, max_self, div_eq_iff (mul_ne_zero (pow_ne_zero _ hem) hONe), heq, h4,
      fourth_eighth_power_regroup] at hp
    have hZPos : e721402 S.projectedUnitValuation c ^ 4 * (S.projectedUnitValuation 2 * S.projectedUnitValuation 2 * e721402 S.projectedUnitValuation c ^ 8) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hem) (mul_ne_zero (mul_ne_zero hLeftNeZero hLeftNeZero) (pow_ne_zero _ hem))
    exact ((pow_left_inj₀ zero_le' zero_le' two_ne_zero).mp (mul_right_cancel₀ hZPos hp)).symm
  have hN' : o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c ≤ S.projectedUnitValuation 2 * X := by
    unfold secondaryBound at hN
    rwa [if_pos (le_of_eq (by rw [h2, hX]))] at hN
  exact ⟨hFourK, hXZero, reduction_main2, hR, hPair2, hcBound3, hc3, heq, hX, hS0, hN',
    lt_of_pow_lt_pow_left₀ 2 zero_le' hB.2⟩

theorem valuation_nat_cast_le_one8 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one w)))

theorem approximation_constant_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem approximation_sum_estimate {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) * (x * y)⁻¹ := by
    field_simp
    ring
  have hxy : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_mul, map_inv₀]
  calc w (δ (x * y) - x * δ y - y * δ x) * (w (x * y))⁻¹
      ≤ w 2 * (w x * w y) * (w (x * y))⁻¹ := mul_le_mul_left h _
    _ = w 2 := by rw [← map_mul, mul_assoc, mul_inv_cancel₀ hxy, mul_one]

theorem approximation_mul_estimate {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h := approximation_sum_estimate hap hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, div_one] at h
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x / x - δ x⁻¹ / x⁻¹) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (approximation_constant_bound hap) h)

theorem approximation_pow_estimate {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) {x : F} (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ n) / x ^ n - n * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simpa using approximation_constant_bound hap
  | succ n ih =>
    have h := approximation_sum_estimate hap (pow_ne_zero n hx) hx
    have e : δ (x ^ (n + 1)) / x ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ n * x) / (x ^ n * x) - δ (x ^ n) / x ^ n - δ x / x) +
          (δ (x ^ n) / x ^ n - n * (δ x / x)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem derivation_constant_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * (D h / h) - δ h / h * (D g / g) := by
  unfold symbol
  field_simp

theorem derivation_sum_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {h : F} (hh : h ≠ 0) : D h⁻¹ / h⁻¹ = -(D h / h) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem derivation_product_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    D (g * k ^ 8) / (g * k ^ 8) = D g / g + 8 * (D k / k) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  field_simp
  push_cast
  ring

theorem derivation_power_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hap : IsApproximateDerivation2 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h) ≤
      w 2 * max (w (D h / h)) (w (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have hPowEight : h⁻¹ ^ 8 ≠ 0 := pow_ne_zero 8 hk
  have hg' : g * h⁻¹ ^ 8 ≠ 0 := mul_ne_zero hg hPowEight
  have hTwoLeE := approximation_mul_estimate hap hh
  have hEBound : w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
    have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
        (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
          (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹)) +
          ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹ + δ h / h) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (approximation_sum_estimate hap hg hPowEight) (approximation_pow_estimate hap hk 8))) ?_)
    rw [map_mul]
    calc w ((8 : ℕ) : F) * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 :=
          mul_le_mul' (valuation_nat_cast_le_one8 w 8) hTwoLeE
      _ = w 2 := one_mul _
  have key : symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h =
      -((δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h) +
        (δ h⁻¹ / h⁻¹ + δ h / h) * (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
    rw [derivation_constant_estimate D δ hg' hk, derivation_constant_estimate D δ hg hh,
      derivation_product_error D hg hk, derivation_sum_estimate D hh]
    ring
  rw [key, Valuation.map_neg]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
  · exact le_trans (mul_le_mul_left hEBound _) (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans (mul_le_mul_left hTwoLeE _) (mul_le_mul_right (le_max_right _ _) _)

theorem derivation_defect_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c = -(octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
      (symbol D δ (octicDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
        symbol D δ (octicDifference c / c 3 ^ 8) (c 1 / c 3)) := by
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  have hRelBound : swapPairs3 c 1 = c 3 := rfl
  have hSix2 : swapPairs3 c 3 = c 1 := rfl
  have e3 : octicDifference (swapPairs3 c) = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * heq
  have e1 : octicDifference (swapPairs3 c) / swapPairs3 c 3 ^ 8 = octicDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 := by
    rw [e3, hSix2]
    field_simp
  have e2 : swapPairs3 c 1 / swapPairs3 c 3 = (c 1 / c 3)⁻¹ := by
    rw [hRelBound, hSix2, inv_div]
  have hEstimate12 : lam D (swapPairs3 c) = - lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp
    ring
  unfold weightedSymbol
  rw [e1, e2, e3, hEstimate12, hRelBound, hSix2]
  field_simp
  ring

theorem derivation_defect_upper_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold lam derivativeBracket
  field_simp

theorem derivation_defect_lower_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) (hb : c 0 ^ 8 ≠ c 1 ^ 8) :
    D (octicDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) / (octicDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) =
      8 * c 0 ^ 7 * derivativeBracket D c 1 0 / (c 1 * octicDifference c) := by
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  have hb' : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hb
  have eg : octicDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
    unfold octicDifference
    field_simp
  rw [eg, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  unfold derivativeBracket octicDifference
  field_simp
  push_cast
  ring

theorem derivation_defect_estimate_char_zero {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1)
    (c : Fin 4 → F) (X N : Γ) (hNonzero : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hb : c 0 ^ 8 ≠ c 1 ^ 8) (hc : ∀ i, w (c i) = N) (hnA : n746359 w c = N)
    (hbe : w (octicDifference c) = w 4 * N ^ 8) (hXZero : X ≠ 0) (hX : X = w 2 * f670928 D w c ^ 2)
    (cyclotomic_pair_admissible : w (scaledLambdaSquare D c) = X) (hnn : o153732 D w c * f670928 D w c ≤ w 2 * X)
    (hSymbolBound : w (weightedSymbol D δ c) < X) :
    w (weightedSymbol D δ (swapPairs3 c)) < X := by
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  have hPos12 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hNBound : N ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 0)
  have hFourth4 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hEighthPower : w 8 = w 2 * w 2 * w 2 := by rw [← map_mul, ← map_mul]; norm_num
  have hLamBound : w (lam D c) ^ 2 * w 2 = X := by
    have e : scaledLambdaSquare D c = lam D c ^ 2 * (octicDifference c / (2 * c 1 ^ 4 * c 3 ^ 4)) := by
      unfold scaledLambdaSquare
      ring
    rw [← cyclotomic_pair_admissible, e, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow, map_pow, hc 1, hc 3,
      hbe, hFourth4]
    congr 1
    field_simp
  have hep : w (lam D c) = f670928 D w c := by
    have e : w (lam D c) ^ 2 * w 2 = f670928 D w c ^ 2 * w 2 := by rw [hLamBound, hX, mul_comm]
    exact pow_left_injective two_ne_zero (mul_right_cancel₀ hPos12 e)
  have hPos10 : f670928 D w c ≠ 0 := by
    intro h
    apply hXZero
    rw [hX, h]
    simp
  have hQ : w (8 * c 0 ^ 7 * derivativeBracket D c 1 0 / (c 1 * octicDifference c)) = w 2 * (w (derivativeBracket D c 1 0) / N ^ 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, hEighthPower, hc 0, hc 1, hbe, hFourth4]
    field_simp
  have hLabelBound : w (derivativeBracket D c 1 0) ≤ max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) := by
    have e : derivativeBracket D c 1 0 = - derivativeBracket D c 0 1 := by
      unfold derivativeBracket
      ring
    rw [e, Valuation.map_neg]
    exact le_max_left _ _
  have hOppositeEq : w (derivativeBracket D c 1 0) / N ^ 2 ≤ o153732 D w c := by
    unfold o153732
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left hLabelBound _
  have hOLe : o153732 D w c ≤ w 2 * w 2 * f670928 D w c := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr hPos10)
    calc o153732 D w c * f670928 D w c ≤ w 2 * X := hnn
      _ = w 2 * w 2 * f670928 D w c * f670928 D w c := by rw [hX]; simp only [sq, mul_assoc]
  have htLower : w 2 ≤ 1 := le_of_lt h2
  have hQBound3 : w (8 * c 0 ^ 7 * derivativeBracket D c 1 0 / (c 1 * octicDifference c)) ≤ w (lam D c) := by
    rw [hQ, hep]
    calc w 2 * (w (derivativeBracket D c 1 0) / N ^ 2) ≤ w 2 * (w 2 * w 2 * f670928 D w c) :=
          mul_le_mul_right (le_trans hOppositeEq hOLe) _
      _ ≤ 1 * (1 * 1 * f670928 D w c) :=
          mul_le_mul' htLower (mul_le_mul_left (mul_le_mul' htLower htLower) _)
      _ = f670928 D w c := by simp
  have hg : octicDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero 8 h3)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hSwap := derivation_power_error D hap hg hh
  rw [derivation_defect_upper_bound D c hNonzero, derivation_defect_lower_bound D c hNonzero hb, max_eq_left hQBound3] at hSwap
  have hEssEq : scaledLambdaSquare D c = octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * lam D c := by
    unfold scaledLambdaSquare
    ring
  have hdiff : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) ≤ w 2 * X := by
    rw [derivation_defect_error D δ c hNonzero heq, map_mul, Valuation.map_neg]
    calc w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
          w (symbol D δ (octicDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
            symbol D δ (octicDifference c / c 3 ^ 8) (c 1 / c 3))
        ≤ w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) * (w 2 * w (lam D c)) :=
          mul_le_mul_right hSwap _
      _ = w 2 * w (scaledLambdaSquare D c) := by rw [hEssEq, map_mul, mul_left_comm]
      _ = w 2 * X := by rw [cyclotomic_pair_admissible]
  have hlt : w 2 * X < X := by
    calc w 2 * X < 1 * X := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hXZero)
      _ = X := one_mul X
  have e : weightedSymbol D δ (swapPairs3 c) = (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) + weightedSymbol D δ c := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hdiff hlt) hSymbolBound)

theorem translation_defect_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X) (h1 : e721402 S.projectedUnitValuation c = 1)
    (hs' : NondegenerateSolution D (swapPairs3 c)) :
    ratioDefectCondition S (swapPairs3 c) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, reduction_main2, hR, hPair2, h2n, hTriple5, hnb, hXe, cyclotomic_pair_admissible, hnn, hSymbolBound⟩ := hC
  obtain ⟨-, -, heProp, -⟩ := derivation_ratio_defect_eq D S.projectedUnitValuation S.δ0 c hs hR
  obtain ⟨hBallMem, hep⟩ := normalized_ratio_defect_bound D S.projectedUnitValuation S.δ0 c hs hR h1
  have hNonzero := hs.ne
  have hControl := quad_norm_swap_invariant S.projectedUnitValuation c
  have hNBound : n746359 S.projectedUnitValuation c ≠ 0 := by rw [← h2n]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 2)
  have hmax : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = n746359 S.projectedUnitValuation c := by
    have e := h1
    unfold e721402 at e
    exact (div_eq_one_iff_eq hNBound).mp e
  have hc0 : S.projectedUnitValuation (c 0) = n746359 S.projectedUnitValuation c := by rw [← hmax, ← hPair2, max_self]
  have hc1 : S.projectedUnitValuation (c 1) = n746359 S.projectedUnitValuation c := by rw [← hPair2, hc0]
  have e3 : octicDifference (swapPairs3 c) = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hOSwap : o097893 S.projectedUnitValuation (swapPairs3 c) = o097893 S.projectedUnitValuation c := by unfold o097893; rw [e3, hControl]
  have hOSwapEq : o153732 D S.projectedUnitValuation (swapPairs3 c) = o153732 D S.projectedUnitValuation c := by
    show max (S.projectedUnitValuation (derivativeBracket D c 2 3)) (S.projectedUnitValuation (derivativeBracket D c 0 1)) / n746359 S.projectedUnitValuation (swapPairs3 c) ^ 2 = _
    rw [max_comm, hControl]
    rfl
  have hbe : S.projectedUnitValuation (octicDifference c) = S.projectedUnitValuation 4 * n746359 S.projectedUnitValuation c ^ 8 := by
    have e := hnb
    rw [h1, one_pow, mul_one] at e
    unfold o097893 at e
    exact (div_eq_iff (pow_ne_zero 8 hNBound)).mp e
  have hci : ∀ i, S.projectedUnitValuation (c i) = n746359 S.projectedUnitValuation c := by
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2n
    · exact hTriple5
  refine ⟨hs', hX, reduction_main2, hBallMem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.projectedUnitValuation (c 2) = S.projectedUnitValuation (c 3)
    rw [h2n, hTriple5]
  · show S.projectedUnitValuation (c 0) = _
    rw [hControl, hc0]
  · show S.projectedUnitValuation (c 1) = _
    rw [hControl, hc1]
  · rw [hOSwap, hnb, heProp, h1]
  · rw [hXe, heProp, h1, hep]
  · rw [derivation_ratio_error D c hNonzero hs.eq, cyclotomic_pair_admissible]
  · rw [hOSwapEq, hep]
    exact hnn
  · refine derivation_defect_estimate_char_zero D S.projectedUnitValuation S.δ0 S.alpha_grade_zero_projection S.small c X (n746359 S.projectedUnitValuation c) hNonzero hs.eq hs.off.1
      hci rfl hbe hX ?_ cyclotomic_pair_admissible hnn hSymbolBound
    rw [hXe, h1, one_mul]

theorem approximation_ratio_estimate {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsApproximateDerivation2 2 w δ) (g : F) (n : ℕ) :
    w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) ≤ w 2 * w g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul (g ^ (n + 1)) g
    simp only [Nat.cast_ofNat] at hm
    have e : δ (g ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * g ^ (n + 1) * δ g =
        (δ (g ^ (n + 1) * g) - g ^ (n + 1) * δ g - g * δ (g ^ (n + 1))) +
          g * (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ (w g) (n + 1)]
    · rw [map_mul]
      calc w g * w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g)
          ≤ w g * (w 2 * w g ^ (n + 1)) := mul_le_mul' le_rfl ih
        _ = w 2 * w g ^ (n + 1 + 1) := by rw [pow_succ (w g) (n + 1)]; ac_rfl

theorem valuation_div_of_ne_zero {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x < w y) : w (x / y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ ((Valuation.pos_iff w).mpr hy)).mpr h

theorem translation_ratio_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0) (hDBound6 : D b ≠ 0)
    (hA1 : w (A - 1) < 1) (hA2 : w (A ^ 2 - 1) < 1) (hE : w (A ^ 8 - 1) = w 4) :
    w ((A ^ 8 - 1) * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2)) < 1 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hPow20 : (2 : F) ≠ 0 := two_ne_zero
  have hForty : (4 : F) ≠ 0 := by norm_num
  have hValTwoPos : 0 < w 2 := (Valuation.pos_iff w).mpr hPow20
  have hFourth4 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hFourPos2 : 0 < w 4 := (Valuation.pos_iff w).mpr hForty
  have hENonneg : A ^ 8 - 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hE
    exact absurd hE.symm (ne_of_gt hFourPos2)
  have hP0 : b ^ 8 ≠ 0 := pow_ne_zero _ hb
  set E := A ^ 8 - 1 with hEEq
  set P := b ^ 8 with hPEq
  have hDE : D E = 8 * A ^ 7 * D A := by
    rw [hEEq, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hDBound3 : D P = 8 * b ^ 7 * D b := by
    rw [hPEq, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hDerivProd2 : D (P * E) = P * (8 * A ^ 7 * D A) + E * (8 * b ^ 7 * D b) := by
    rw [Derivation.leibniz, hDE, hDBound3, smul_eq_mul, smul_eq_mul]
  have key : E * symbol D δ (P * E) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2) =
      (δ E / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) / 2 +
        (δ (P * E) - P * δ E - E * δ P) / (4 * P) +
        E * (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) / (4 * P) := by
    unfold symbol
    rw [hDerivProd2]
    rw [hPEq]
    field_simp
    push_cast
    ring
  rw [key]
  have hr := (hHeightEstimates K F w δ h2 hap).2 A hA1
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · apply valuation_div_of_ne_zero w hPow20
    refine lt_of_le_of_lt hr (max_lt ?_ (max_lt ?_ ?_))
    · rw [map_mul]; exact mul_lt_of_lt_one_right hValTwoPos hA2
    · rw [hFourth4]; exact mul_lt_of_lt_one_right hValTwoPos h2
    · rw [hE, hFourth4]; exact mul_lt_of_lt_one_right hValTwoPos h2
  · apply valuation_div_of_ne_zero w (mul_ne_zero hForty hP0)
    have hm := hap.mul P E
    simp only [Nat.cast_ofNat] at hm
    refine lt_of_le_of_lt hm ?_
    rw [map_mul, hE]
    have hpos : 0 < w P * w 4 := mul_pos ((Valuation.pos_iff w).mpr hP0) hFourPos2
    calc w 2 * (w P * w 4) < w P * w 4 := mul_lt_of_lt_one_left hpos h2
      _ = w 4 * w P := mul_comm _ _
  · apply valuation_div_of_ne_zero w (mul_ne_zero hForty hP0)
    have hp : w (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 :=
      approximation_ratio_estimate hap b 7
    rw [map_mul, map_mul, hE]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hp ?_) hFourPos2
    have hpos : 0 < w P := (Valuation.pos_iff w).mpr hP0
    rw [hPEq, map_pow] at hpos ⊢
    exact mul_lt_of_lt_one_left hpos h2

theorem derivation_translation_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0)
    (hDBound6 : D b ≠ 0) (hμ : w (D A / A) ≤ w 4 * w (D b / b)) :
    w (2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b)) < 1 := by
  have hLowerBound : D b / b ≠ 0 := div_ne_zero hDBound6 hb
  have hLogHeight2 : 0 < w (D b / b) := (Valuation.pos_iff w).mpr hLowerBound
  have hFourth4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  have e : 2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b) =
      2 * ((δ' A - δ A - φ * D A) / A) -
        2 * ((D A / A) / (D b / b)) * ((δ' b - δ b - φ * D b) / b) := by
    unfold symbol
    field_simp
    ring
  rw [e]
  have hq : ∀ g, g ≠ 0 → w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := fun g hg => by
    rw [map_div₀]
    exact (div_le_iff₀ ((Valuation.pos_iff w).mpr hg)).mpr (hc g)
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul]
    exact mul_lt_one' h2 (lt_of_le_of_lt (hq A hA) h2)
  · rw [map_mul, map_mul]
    have hy : w ((D A / A) / (D b / b)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ hLogHeight2).mpr (le_trans hμ (mul_le_of_le_one_left (zero_le') hFourth4))
    refine mul_lt_one' ?_ (lt_of_le_of_lt (hq b hb) h2)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') hy) h2

theorem translation_error_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X) (d : S.Dir) :
    S.projectedUnitValuation (coordinateDerivationRatio D c * (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c)) < X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, hPair2, -, hThreeBound, hnb, -, cyclotomic_pair_admissible, hnn, hSymbolBound⟩ := hC
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hPow20 : (2 : F) ≠ 0 := two_ne_zero
  have hForty : (4 : F) ≠ 0 := by norm_num
  have hWeightAux4 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hValTwoPos : 0 < S.projectedUnitValuation 2 := (Valuation.pos_iff _).mpr hPow20
  have hFourth4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hFourPos2 : 0 < S.projectedUnitValuation 4 := (Valuation.pos_iff _).mpr hForty
  have hFourLt2 : S.projectedUnitValuation 4 < 1 := by rw [hFourth4]; exact mul_lt_one' hWeightAux4 hWeightAux4
  have hPowAux2 : 0 < X := zero_lt_iff.mpr hX
  have hPathApprox4 : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.alpha_grade_zero_projection
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have h := hφ g
    simp only [Nat.cast_ofNat] at h
    exact h
  have hnA : n746359 S.projectedUnitValuation c = S.projectedUnitValuation (c 3) := hThreeBound.symm
  have hC1Pos : 0 < S.projectedUnitValuation (c 1) := (Valuation.pos_iff _).mpr h1
  have hC3Pos : 0 < S.projectedUnitValuation (c 3) := (Valuation.pos_iff _).mpr h3
  have hC1LeC3 : S.projectedUnitValuation (c 1) ≤ S.projectedUnitValuation (c 3) := by
    rw [← hnA]
    exact Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ 1)
  set A := c 0 / c 1 with hADef
  set b := c 1 / c 3 with hbDef
  have hNonneg : A ≠ 0 := div_ne_zero h0 h1
  have hNonneg6 : b ≠ 0 := div_ne_zero h1 h3
  have hwAux5 : S.projectedUnitValuation A = 1 := by rw [hADef, map_div₀, hPair2, div_self (ne_of_gt hC1Pos)]
  have hwb : S.projectedUnitValuation b ≤ 1 := by
    rw [hbDef, map_div₀]
    exact (div_le_one₀ hC3Pos).mpr hC1LeC3
  have hcLower2 : c 0 = A * c 1 := by rw [hADef]; field_simp
  have hCLe2 : c 1 = b * c 3 := by rw [hbDef]; field_simp
  have haAux2 : coordinateDerivationRatio D c = 2 * b ^ 4 * lam D c ^ 2 := rfl
  have hat : ∀ δ, derivationRatioDefect D δ c = 2 * symbol D δ A b / lam D c := fun δ => rfl
  have hA7 : fourthPowerRatioDefect c = (A ^ 4 - 1) / 2 := rfl
  have hbe : octicDifference c / c 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    unfold octicDifference
    rw [hADef, hbDef]
    field_simp
  have hSymbolBound2 : weightedSymbol D S.δ0 c =
      octicDifference c * lam D c * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (2 * c 1 ^ 4 * c 3 ^ 4) := by
    unfold weightedSymbol
    rw [hbe]
  clear_value A b
  have hC31Ne : derivativeBracket D c 3 1 = c 3 ^ 2 * D b := by
    unfold derivativeBracket
    rw [hCLe2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hComboSymm : derivativeBracket D c 1 0 = c 1 ^ 2 * D A := by
    unfold derivativeBracket
    rw [hcLower2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hDbNe : D b ≠ 0 := by
    intro h
    apply hs.exists_nondegenerate_index 3 1 (by decide)
    rw [hC31Ne, h, mul_zero]
  have hDANe : D A ≠ 0 := by
    intro h
    apply hs.exists_nondegenerate_index 1 0 (by decide)
    rw [hComboSymm, h, mul_zero]
  have hLamBound : lam D c = D b / b := by
    unfold lam
    rw [hC31Ne, hCLe2]
    field_simp
  rw [hLamBound] at haAux2 hat hSymbolBound2
  have hE : S.projectedUnitValuation (A ^ 8 - 1) = S.projectedUnitValuation 4 := by
    have h := hnb
    unfold o097893 e721402 at h
    rw [hPair2, max_self, hnA] at h
    have h' : S.projectedUnitValuation (b ^ 8 * (A ^ 8 - 1)) = S.projectedUnitValuation 4 * S.projectedUnitValuation (b ^ 8) := by
      rw [← hbe, map_div₀, map_pow, h, hbDef, map_pow, map_div₀]
    rw [map_mul, mul_comm (S.projectedUnitValuation 4)] at h'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 8 hNonneg6)) h'
  have hWlEq : ∀ x : F, S.projectedUnitValuation x ≤ 1 → S.projectedUnitValuation (x - 1) ≤ 1 := fun x hx =>
    le_trans (Valuation.map_sub _ _ _) (max_le hx (le_of_eq (map_one _)))
  have hAdapted5 : ∀ x : F, S.projectedUnitValuation 2 < S.projectedUnitValuation x → S.projectedUnitValuation (x + 2) = S.projectedUnitValuation x := fun x hx =>
    Valuation.map_add_eq_of_lt_left _ hx
  have hA1 : S.projectedUnitValuation (A - 1) < 1 := by
    by_contra hNonzero
    have e1 : S.projectedUnitValuation (A - 1) = 1 := le_antisymm (hWlEq A (le_of_eq hwAux5)) (not_lt.mp hNonzero)
    have g : ∀ y : F, S.projectedUnitValuation y = 1 → S.projectedUnitValuation (y + 2) = 1 := fun y hy => by
      rw [hAdapted5 y (by rw [hy]; exact hWeightAux4), hy]
    have e2 : S.projectedUnitValuation (A ^ 2 - 1) = 1 := by
      rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul, e1, g _ e1, one_mul]
    have hEstimate12 : S.projectedUnitValuation (A ^ 4 - 1) = 1 := by
      rw [show A ^ 4 - 1 = (A ^ 2 - 1) * ((A ^ 2 - 1) + 2) by ring, map_mul, e2, g _ e2, one_mul]
    have hProduct4 : S.projectedUnitValuation (A ^ 8 - 1) = 1 := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, hEstimate12, g _ hEstimate12, one_mul]
    rw [hE] at hProduct4
    exact absurd hProduct4 (ne_of_lt hFourLt2)
  have hA2 : S.projectedUnitValuation (A ^ 2 - 1) < 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul]
    exact mul_lt_one' hA1 (Valuation.map_add_lt _ hA1 hWeightAux4)
  have hAFour : S.projectedUnitValuation (A ^ 4 - 1) ≤ S.projectedUnitValuation 2 := by
    by_contra hNonzero
    have hgt := not_le.mp hNonzero
    have e : S.projectedUnitValuation (A ^ 8 - 1) = S.projectedUnitValuation (A ^ 4 - 1) * S.projectedUnitValuation (A ^ 4 - 1) := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, hAdapted5 _ hgt]
    rw [hE, hFourth4] at e
    have hlt : S.projectedUnitValuation 2 * S.projectedUnitValuation 2 < S.projectedUnitValuation (A ^ 4 - 1) * S.projectedUnitValuation (A ^ 4 - 1) :=
      mul_lt_mul'' hgt hgt zero_le' zero_le'
    exact absurd e (ne_of_lt hlt)
  have hValLeOne12 : S.projectedUnitValuation (fourthPowerRatioDefect c) ≤ 1 := by
    rw [hA7, map_div₀]
    exact (div_le_one₀ hValTwoPos).mpr hAFour
  have hμ : S.projectedUnitValuation (D A / A) ≤ S.projectedUnitValuation 4 * S.projectedUnitValuation (D b / b) := by
    have hn1 : S.projectedUnitValuation (derivativeBracket D c 0 1) / n746359 S.projectedUnitValuation c ^ 2 ≤ o153732 D S.projectedUnitValuation c := by
      unfold o153732
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have he1 : S.projectedUnitValuation (derivativeBracket D c 3 1) / n746359 S.projectedUnitValuation c ^ 2 ≤ f670928 D S.projectedUnitValuation c := by
      unfold f670928
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    have hProdBound := le_trans (mul_le_mul' hn1 he1) hnn
    rw [hnA, ← cyclotomic_pair_admissible] at hProdBound
    have hP : S.projectedUnitValuation (derivativeBracket D c 0 1 / c 3 ^ 2 * (derivativeBracket D c 3 1 / c 3 ^ 2)) ≤ S.projectedUnitValuation (2 * scaledLambdaSquare D c) := by
      rw [map_mul, map_mul, map_div₀, map_div₀, map_pow]
      exact hProdBound
    have hPair01 : derivativeBracket D c 0 1 = - (c 1 ^ 2 * D A) := by
      rw [← hComboSymm]
      unfold derivativeBracket
      ring
    have auxiliaryBlockCompatibility : 2 * scaledLambdaSquare D c = -(derivativeBracket D c 0 1 / c 3 ^ 2 * (derivativeBracket D c 3 1 / c 3 ^ 2)) *
        (D b / b * (A ^ 8 - 1) * b / (A * (D A / A))) := by
      rw [hPair01, hC31Ne]
      unfold scaledLambdaSquare octicDifference
      rw [hLamBound, hcLower2, hCLe2]
      field_simp
    have hP0 : 0 < S.projectedUnitValuation (derivativeBracket D c 0 1 / c 3 ^ 2 * (derivativeBracket D c 3 1 / c 3 ^ 2)) := by
      rw [Valuation.pos_iff, hPair01, hC31Ne]
      have n1 : c 1 ^ 2 * D A ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) hDANe
      have hFirstBound4 : c 3 ^ 2 * D b ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) hDbNe
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n1) (pow_ne_zero _ h3))
        (div_ne_zero hFirstBound4 (pow_ne_zero _ h3))
    generalize hQ : derivativeBracket D c 0 1 / c 3 ^ 2 * (derivativeBracket D c 3 1 / c 3 ^ 2) = Q at hP auxiliaryBlockCompatibility hP0
    generalize hDataZ : D b / b * (A ^ 8 - 1) * b / (A * (D A / A)) = Z at auxiliaryBlockCompatibility
    rw [auxiliaryBlockCompatibility, map_mul, Valuation.map_neg] at hP
    have hOneLeZ7 : 1 ≤ S.projectedUnitValuation Z := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      exact hP
    rw [← hDataZ, map_div₀, map_mul, map_mul, map_mul, hwAux5, one_mul, hE] at hOneLeZ7
    have hμp : 0 < S.projectedUnitValuation (D A / A) := (Valuation.pos_iff _).mpr (div_ne_zero hDANe hNonneg)
    rw [le_div_iff₀ hμp, one_mul] at hOneLeZ7
    calc S.projectedUnitValuation (D A / A) ≤ S.projectedUnitValuation (D b / b) * S.projectedUnitValuation 4 * S.projectedUnitValuation b := hOneLeZ7
      _ ≤ S.projectedUnitValuation (D b / b) * S.projectedUnitValuation 4 := mul_le_of_le_one_right zero_le' hwb
      _ = S.projectedUnitValuation 4 * S.projectedUnitValuation (D b / b) := mul_comm _ _
  have hValEqX2 : S.projectedUnitValuation (coordinateDerivationRatio D c) = X := by
    have e : coordinateDerivationRatio D c * (A ^ 8 - 1) = 4 * scaledLambdaSquare D c := by
      rw [haAux2]
      unfold scaledLambdaSquare octicDifference
      rw [hLamBound, hcLower2, hCLe2]
      field_simp
      ring
    have e' := congrArg S.projectedUnitValuation e
    rw [map_mul, map_mul, hE, cyclotomic_pair_admissible, mul_comm] at e'
    exact mul_left_cancel₀ (ne_of_gt hFourPos2) e'
  have hm := translation_ratio_bound hHeightEstimates D S.projectedUnitValuation S.δ0 hWeightAux4 hPathApprox4 A b hNonneg hNonneg6 hDbNe hA1 hA2 hE
  have hY : S.projectedUnitValuation ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) < 1 := by
    have e : weightedSymbol D S.δ0 c = coordinateDerivationRatio D c *
        ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) := by
      rw [hSymbolBound2, haAux2]
      generalize symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b = s
      unfold octicDifference
      rw [hcLower2, hCLe2]
      field_simp
      ring
    have h := hSymbolBound
    rw [e, map_mul, hValEqX2] at h
    exact (mul_lt_mul_iff_right₀ hPowAux2).mp (by rw [mul_one]; exact h)
  rw [← hat S.δ0] at hm
  rw [← hA7] at hm
  have hZPos : S.projectedUnitValuation (A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) < 1 := by
    have e : A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c =
        (A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
          ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
            (A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hY hm
  have hValLeOneD : S.projectedUnitValuation (derivationRatioDefect D S.δ0 c) ≤ 1 := by
    have e : A ^ 8 * derivationRatioDefect D S.δ0 c =
        (A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) - fourthPowerRatioDefect c := by ring
    have h := le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hZPos) hValLeOne12)
    rw [← e, map_mul, map_pow, hwAux5, one_pow, one_mul] at h
    exact h
  have hs0 : S.projectedUnitValuation (derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) < 1 := by
    have e : derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c =
        (A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) -
          (A ^ 8 - 1) * derivationRatioDefect D S.δ0 c := by ring
    rw [e]
    refine Valuation.map_sub_lt _ hZPos ?_
    rw [map_mul, hE]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' hValLeOneD) hFourLt2
  have hdir := derivation_translation_error D S.projectedUnitValuation S.δ0 (S.δ d) φ hWeightAux4 hc A b hNonneg hNonneg6 hDbNe hμ
  rw [← hat S.δ0, ← hat (S.δ d)] at hdir
  have hs2 : S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) < 1 := by
    have e : derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c =
        (derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) +
          (derivationRatioDefect D (S.δ d) c - derivationRatioDefect D S.δ0 c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hs0 hdir
  rw [map_mul, hValEqX2]
  exact mul_lt_of_lt_one_right hPowAux2 hs2

theorem dyadic_near_unit_square {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  have h1 : w (x - 1) ≤ 1 := Valuation.map_sub_le w hx (by rw [Valuation.map_one])
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hs : w ((x - 1) ^ 2) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt w h ?_
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  push_neg at hc
  rw [Valuation.map_pow, sq] at hs
  exact absurd hs (not_lt.mpr (one_le_mul hc hc))

theorem dyadic_near_unit_fourth_power {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  have hp : ∀ n : ℕ, w (x ^ n) ≤ 1 := fun n => by
    rw [Valuation.map_pow]; exact pow_le_one' hx n
  have h4 : w (x ^ 4 - 1) < 1 :=
    dyadic_near_unit_square w h2 (hp 4) (by rw [← pow_mul]; exact h)
  have h2' : w (x ^ 2 - 1) < 1 :=
    dyadic_near_unit_square w h2 (hp 2) (by rw [← pow_mul]; exact h4)
  exact dyadic_near_unit_square w h2 hx h2'

theorem valuation_eq_one_of_sub_one_small {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (h : w (x - 1) < 1) : w x = 1 := by
  have e : x = 1 - (1 - x) := by ring
  have h' : w (1 - x) < w 1 := by rw [Valuation.map_sub_swap, Valuation.map_one]; exact h
  rw [e, Valuation.map_sub_eq_of_lt_left w h', Valuation.map_one]

theorem valuation_near_unit_product {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w (x - 1) < 1) (hy : w (y - 1) < 1) : w (x * y - 1) < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt w ?_ hx
  rw [Valuation.map_mul, valuation_eq_one_of_sub_one_small w hx, one_mul]
  exact hy

theorem valuation_near_unit_square {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) : w (x⁻¹ - 1) < 1 := by
  have h1 := valuation_eq_one_of_sub_one_small w hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h1
    exact zero_ne_one h1
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_inv, h1, inv_one, mul_one]
  exact hx

theorem valuation_near_unit_power {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) (n : ℕ) : w (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact valuation_near_unit_product w ih hx

theorem lt_of_le_mul_small {X y z : Γ} (hX : X ≠ 0) (hz : z ≤ X * y) (hy : y < 1) : z < X :=
  lt_of_le_of_lt hz (mul_lt_of_lt_one_right (zero_lt_iff.mpr hX) hy)

theorem translation_near_unit_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X) (d : S.Dir) :
    S.projectedUnitValuation (normalizedRatioDefect D (S.δ d) c) < X := by
  have hH := translation_error_bound hHeightEstimates D S c X hC d
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, hPair2, hHalf3, hThreeBound, hnb, hXe, cyclotomic_pair_admissible, hnn, -⟩ := hC
  have hap : IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) := derivation_projected_error S d
  have hE := derivation_defect_scale_bound D S.projectedUnitValuation (S.δ d) c hap (hs.ne 0) (hs.ne 1) (hs.ne 3)
  have ht : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hC31Ne : derivativeBracket D c 3 1 ≠ 0 := hs.exists_nondegenerate_index 3 1 (by decide)
  have hl : lam D c ≠ 0 := div_ne_zero hC31Ne (mul_ne_zero h1 h3)
  have key : normalizedRatioDefect D (S.δ d) c =
      coordinateDerivationRatio D c * derivationRatioDefect D (S.δ d) c ^ 2 *
          ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) +
        8 * (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6 -
        4 * (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          (2 * c 0 * derivativeBracket D c 3 1 * derivationRatioDefect D (S.δ d) c) / c 2 ^ 6 -
        derivationScale D c / 2 * (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) := by
    have hm : m768693 D (S.δ d) (swapPairs3 c) 0 = 4 * deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 := by
      unfold m768693
      rw [derivation_selected_quad_bound]
    have hBound13_2 : derivativeBracket D (swapPairs3 c) 1 3 = derivativeBracket D c 3 1 := rfl
    have hBlock23Prod : derivativeBracket D (swapPairs3 c) 2 3 = derivativeBracket D c 0 1 := rfl
    have hQPowLe : derivativeBracket D c 1 0 = - derivativeBracket D c 0 1 := by unfold derivativeBracket; ring
    have a0 : swapPairs3 c 0 = c 2 := rfl
    have a1 : swapPairs3 c 1 = c 3 := rfl
    have a2 : swapPairs3 c 2 = c 0 := rfl
    unfold normalizedRatioDefect firstChartExpression
    rw [hm, hBound13_2, hBlock23Prod, a0, a1, a2]
    simp only [coordinateDerivationRatio, derivationRatioDefect, derivationScale, lam, hQPowLe]
    generalize deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 = normalizedCubicMinor
    generalize symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) = hyPolar
    generalize derivativeBracket D c 0 1 = Q
    generalize derivativeBracket D c 3 1 = P at hC31Ne ⊢
    field_simp
    ring
  have hNBound : n746359 S.projectedUnitValuation c ≠ 0 := by rw [← hThreeBound]; exact (Valuation.ne_zero_iff _).mpr h3
  have hN : 0 < n746359 S.projectedUnitValuation c := zero_lt_iff.mpr hNBound
  have ha0 : S.projectedUnitValuation (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hem : e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c = S.projectedUnitValuation (c 1) := by
    unfold e721402
    rw [hPair2, max_self, div_mul_cancel₀ _ hNBound]
  have hep : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := by
    intro i j
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hnn' : S.projectedUnitValuation (derivativeBracket D c 1 0) ≤ o153732 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := by
    have hQPowLe : derivativeBracket D c 1 0 = - derivativeBracket D c 0 1 := by unfold derivativeBracket; ring
    rw [hQPowLe, Valuation.map_neg]
    unfold o153732
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
    exact le_max_left _ _
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, Valuation.map_pow]
  have hMulLe33 : S.projectedUnitValuation 8 = S.projectedUnitValuation 2 ^ 3 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, Valuation.map_pow]
  have hFourLtOne : S.projectedUnitValuation 4 < 1 := by
    rw [h4, sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ht.le) ht
  have hFourNe : S.projectedUnitValuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hbe : S.projectedUnitValuation (octicDifference c) = S.projectedUnitValuation 4 * S.projectedUnitValuation (c 1) ^ 8 := by
    have h := hnb
    unfold o097893 at h
    rw [div_eq_iff (pow_ne_zero 8 hNBound)] at h
    rw [h, ← hem, mul_pow, mul_assoc]
  have hOneMemN : S.projectedUnitValuation (c 1) ≤ n746359 S.projectedUnitValuation c :=
    Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ 1)
  have he1 : e721402 S.projectedUnitValuation c ≤ 1 := by
    unfold e721402
    rw [hPair2, max_self, div_le_one₀ hN]
    exact hOneMemN
  have hp0 : f670928 D S.projectedUnitValuation c ≠ 0 := by
    intro h
    apply hX
    rw [hXe, h]
    simp
  have hOLeProd : o153732 D S.projectedUnitValuation c ≤ e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c := by
    have h := mul_le_mul' hnn (le_refl (f670928 D S.projectedUnitValuation c)⁻¹)
    rw [mul_inv_cancel_right₀ hp0, hXe] at h
    refine le_trans h ?_
    have e : S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2) * (f670928 D S.projectedUnitValuation c)⁻¹ =
        (S.projectedUnitValuation 2 * S.projectedUnitValuation 2 * e721402 S.projectedUnitValuation c) * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) *
          (f670928 D S.projectedUnitValuation c * (f670928 D S.projectedUnitValuation c)⁻¹) := by
      rw [sq]; ac_rfl
    rw [e, mul_inv_cancel₀ hp0, mul_one]
    exact mul_le_of_le_one_left' (mul_le_one' (mul_le_one' ht.le ht.le) he1)
  have hEssFactor : scaledLambdaSquare D c = coordinateDerivationRatio D c *
      (fourthPowerRatioDefect c ^ 2 + fourthPowerRatioDefect c) := by
    unfold scaledLambdaSquare coordinateDerivationRatio fourthPowerRatioDefect octicDifference
    field_simp
    ring
  have haI : fourthPowerRatioDefect c ^ 2 + fourthPowerRatioDefect c = octicDifference c / (4 * c 1 ^ 8) := by
    unfold fourthPowerRatioDefect octicDifference
    field_simp
    ring
  have hA7 : S.projectedUnitValuation (fourthPowerRatioDefect c ^ 2 + fourthPowerRatioDefect c) = 1 := by
    rw [haI, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, hbe]
    exact div_self (mul_ne_zero hFourNe (pow_ne_zero 8 ha0))
  have haAux2 : S.projectedUnitValuation (coordinateDerivationRatio D c) = X := by
    rw [← cyclotomic_pair_admissible, hEssFactor, Valuation.map_mul, hA7, mul_one]
  have hRatioValLe : S.projectedUnitValuation (fourthPowerRatioDefect c) ≤ 1 := by
    by_contra hc
    push_neg at hc
    have e : fourthPowerRatioDefect c ^ 2 + fourthPowerRatioDefect c =
        fourthPowerRatioDefect c * (fourthPowerRatioDefect c + 1) := by ring
    have hAdd2 : S.projectedUnitValuation (fourthPowerRatioDefect c + 1) = S.projectedUnitValuation (fourthPowerRatioDefect c) :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hc)
    rw [e, Valuation.map_mul, hAdd2] at hA7
    exact absurd hA7 (ne_of_gt (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)))
  have hat_eq_pow_mul : S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) < 1 := by
    rw [Valuation.map_mul, haAux2] at hH
    by_contra hc
    push_neg at hc
    exact absurd hH (not_lt.mpr (le_mul_of_one_le_right' hc))
  have hat : S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ≤ 1 := by
    have e : derivationRatioDefect D (S.δ d) c =
        (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) - fourthPowerRatioDefect c := by ring
    rw [e]
    exact Valuation.map_sub_le _ hat_eq_pow_mul.le hRatioValLe
  have hAv : S.projectedUnitValuation (c 0 / c 1) = 1 := by rw [Valuation.map_div, hPair2, div_self ha0]
  have hEighthPower2 : S.projectedUnitValuation ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = octicDifference c / c 1 ^ 8 := by unfold octicDifference; field_simp
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, mul_div_assoc,
      div_self (pow_ne_zero 8 ha0), mul_one]
    exact hFourLtOne
  have hA : S.projectedUnitValuation (c 0 / c 1 - 1) < 1 := dyadic_near_unit_fourth_power S.projectedUnitValuation ht hAv.le hEighthPower2
  have hMatVec : S.projectedUnitValuation (c 2 / c 3) = 1 := by
    rw [Valuation.map_div, hHalf3, hThreeBound, div_self hNBound]
  have hRatioPowEight : S.projectedUnitValuation ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = octicDifference c / c 3 ^ 8 := by
      unfold octicDifference
      field_simp
      linear_combination -hs.eq
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, hThreeBound, div_lt_one₀ (pow_pos hN 8)]
    calc S.projectedUnitValuation 4 * S.projectedUnitValuation (c 1) ^ 8 ≤ S.projectedUnitValuation 4 * n746359 S.projectedUnitValuation c ^ 8 := by gcongr
      _ < n746359 S.projectedUnitValuation c ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) hFourLtOne
  have hB : S.projectedUnitValuation (c 2 / c 3 - 1) < 1 := dyadic_near_unit_fourth_power S.projectedUnitValuation ht hMatVec.le hRatioPowEight
  have hR : S.projectedUnitValuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) < 1 :=
    valuation_near_unit_product S.projectedUnitValuation (valuation_near_unit_power S.projectedUnitValuation hA 2)
      (valuation_near_unit_power S.projectedUnitValuation (valuation_near_unit_square S.projectedUnitValuation hB) 6)
  have hQ : S.projectedUnitValuation (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < 1 :=
    Valuation.map_add_lt _ ht (valuation_near_unit_product S.projectedUnitValuation
      (valuation_near_unit_power S.projectedUnitValuation (valuation_near_unit_square S.projectedUnitValuation hA) 6)
      (valuation_near_unit_power S.projectedUnitValuation (valuation_near_unit_square S.projectedUnitValuation hB) 6))
  have htp : ∀ n : ℕ, S.projectedUnitValuation 2 ^ (n + 1) < 1 := fun n => by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ht.le n)) ht
  have htPos : 0 < S.projectedUnitValuation 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hK : S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) ^ 2 = X * n746359 S.projectedUnitValuation c ^ 6 := by
    rw [hXe]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have hEstimateAux : S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
      S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) := by
    refine le_trans hE (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [hPair2]
      calc S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 3 1) ≤ S.projectedUnitValuation (c 1) * (f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) := by
            gcongr
            exact hep 3 1
        _ = e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3 := by
            rw [← hem]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [hThreeBound]
      calc n746359 S.projectedUnitValuation c * S.projectedUnitValuation (derivativeBracket D c 1 0) ≤ n746359 S.projectedUnitValuation c * (o153732 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) := by
            gcongr
        _ ≤ n746359 S.projectedUnitValuation c * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) := by gcongr
        _ = e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have hUpperBound7 : S.projectedUnitValuation (2 * c 0 * derivativeBracket D c 3 1 * derivationRatioDefect D (S.δ d) c) ≤
      S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, hPair2]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 3 1) * S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ≤
          S.projectedUnitValuation 2 * S.projectedUnitValuation (c 1) * (f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) * 1 := by
          gcongr
          exact hep 3 1
      _ = S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul, mul_one]
          ac_rfl
  have hT1 : S.projectedUnitValuation (coordinateDerivationRatio D c * derivationRatioDefect D (S.δ d) c ^ 2 *
      ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < X := by
    refine lt_of_le_mul_small hX ?_ hR
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, haAux2]
    calc X * S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ^ 2 *
          S.projectedUnitValuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) ≤
          X * 1 * S.projectedUnitValuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by
          gcongr
          exact pow_le_one' hat 2
      _ = X * S.projectedUnitValuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by rw [mul_one]
  have hUpperBound : S.projectedUnitValuation (8 * (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hMulLe33, hHalf3,
      div_lt_iff₀ (pow_pos hN 6)]
    refine lt_of_le_mul_small (mul_ne_zero hX (pow_ne_zero 6 hNBound)) ?_ (htp 3)
    calc S.projectedUnitValuation 2 ^ 3 * S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 ≤
          S.projectedUnitValuation 2 ^ 3 * (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3)) ^ 2 := by
          gcongr
      _ = S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) ^ 2 * S.projectedUnitValuation 2 ^ (3 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * n746359 S.projectedUnitValuation c ^ 6 * S.projectedUnitValuation 2 ^ (3 + 1) := by rw [hK]
  have hTCube : S.projectedUnitValuation (4 * (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
      (2 * c 0 * derivativeBracket D c 3 1 * derivationRatioDefect D (S.δ d) c) / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h4, hHalf3,
      div_lt_iff₀ (pow_pos hN 6)]
    refine lt_of_le_mul_small (mul_ne_zero hX (pow_ne_zero 6 hNBound)) ?_ (htp 2)
    calc S.projectedUnitValuation 2 ^ 2 * S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          S.projectedUnitValuation (2 * c 0 * derivativeBracket D c 3 1 * derivationRatioDefect D (S.δ d) c) ≤
          S.projectedUnitValuation 2 ^ 2 * (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3)) *
          (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3)) := by
          gcongr
      _ = S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) ^ 2 * S.projectedUnitValuation 2 ^ (2 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * n746359 S.projectedUnitValuation c ^ 6 * S.projectedUnitValuation 2 ^ (2 + 1) := by rw [hK]
  have hFourLe : S.projectedUnitValuation (derivationScale D c / 2 *
      (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1))) < X := by
    refine lt_of_le_mul_small hX ?_ hQ
    rw [Valuation.map_mul]
    refine mul_le_mul' ?_ le_rfl
    have e : derivationScale D c = derivativeBracket D c 3 1 * derivativeBracket D c 1 0 * c 0 ^ 7 / (c 1 ^ 6 * c 3 ^ 5) := by
      unfold derivationScale lam
      field_simp
    rw [Valuation.map_div, div_le_iff₀ htPos, e, Valuation.map_div, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, hPair2, hThreeBound, div_le_iff₀ (mul_pos (pow_pos (zero_lt_iff.mpr ha0) 6)
        (pow_pos hN 5))]
    calc S.projectedUnitValuation (derivativeBracket D c 3 1) * S.projectedUnitValuation (derivativeBracket D c 1 0) * S.projectedUnitValuation (c 1) ^ 7 ≤
          (f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) * (o153732 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) * S.projectedUnitValuation (c 1) ^ 7 := by
          gcongr
          exact hep 3 1
      _ = o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * S.projectedUnitValuation (c 1) * (S.projectedUnitValuation (c 1) ^ 6 * n746359 S.projectedUnitValuation c ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ S.projectedUnitValuation 2 * X * n746359 S.projectedUnitValuation c * (S.projectedUnitValuation (c 1) ^ 6 * n746359 S.projectedUnitValuation c ^ 4) := by gcongr
      _ = X * S.projectedUnitValuation 2 * (S.projectedUnitValuation (c 1) ^ 6 * n746359 S.projectedUnitValuation c ^ 5) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
  rw [key]
  exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _ hT1 hUpperBound) hTCube) hFourLe

theorem ratio_defect_field_identity {F : Type} [Field F] [CharZero F] (base13 hChain1 s intLattice a1 tt e1 zeroOneInfinity : F)
    (haAux2 : intLattice ≠ 0) (hsub : base13 - hChain1 = 2 * s) (hs : s = intLattice * (a1 ^ 2 + a1))
    (he : e1 = zeroOneInfinity / 2 - intLattice * tt ^ 2 - hChain1 / 2) :
    base13 = 2 * (zeroOneInfinity / 2 + intLattice * a1 + 2 * a1 * (intLattice * (tt + a1)) - (intLattice * (tt + a1)) ^ 2 / intLattice - e1) := by
  have h : (intLattice * (tt + a1)) ^ 2 / intLattice = intLattice * (tt + a1) ^ 2 := by
    field_simp
  rw [h, he]
  linear_combination (norm := skip) hsub + 2 * hs
  field_simp
  ring

theorem derivation_defect_field_identity {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    scaledLambdaSquare D c = coordinateDerivationRatio D c * (fourthPowerRatioDefect c ^ 2 + fourthPowerRatioDefect c) := by
  unfold scaledLambdaSquare octicDifference coordinateDerivationRatio fourthPowerRatioDefect
  field_simp
  ring

theorem ratio_defect_denominator_identity {F : Type} [Field F] [CharZero F] (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) :
    fourthPowerRatioDefect c ^ 2 + fourthPowerRatioDefect c = octicDifference c / (4 * c 1 ^ 8) := by
  unfold fourthPowerRatioDefect octicDifference
  field_simp
  ring

theorem twice_fourth_power_ratio_defect {F : Type} [Field F] [CharZero F] (c : Fin 4 → F) :
    2 * fourthPowerRatioDefect c = (c 0 / c 1) ^ 4 - 1 := by
  unfold fourthPowerRatioDefect
  field_simp


theorem translation_ratio_defect_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X)
    (d : S.Dir) (hR : IsAdmissibleBlock D (S.w d) (S.δ d) c)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : secondaryBound D (S.w d) (S.δ d) c ≤ S.projectedUnitValuation 2 * X)
    (hnd : (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2 < primaryBoundSquared D (S.w d) (S.δ d) c) :
    S.w d (normalizedDerivationScale D c) ≤ S.projectedUnitValuation 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hH := translation_error_bound hHeightEstimates D S c X hC d
  have hI := translation_near_unit_bound hHeightEstimates D S c X hC d
  obtain ⟨hs, hX, reduction_main2, -, hPair2, h2n, -, hnb, -, cyclotomic_pair_admissible, -, -⟩ := hC
  have hWeightAux4 : S.w d 2 = S.projectedUnitValuation 2 := derivation_projected_scale S d
  have hTwoLt : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hLeftNeZero : S.projectedUnitValuation (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hBaseTwoPos : 0 < S.projectedUnitValuation (2 : F) := lt_of_le_of_ne zero_le (Ne.symm hLeftNeZero)
  have hPos3 : 0 < X := lt_of_le_of_ne zero_le (Ne.symm hX)
  have hc : ∀ i, S.projectedUnitValuation (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hs.ne i)
  have hnA : n746359 S.projectedUnitValuation c ≠ 0 := by rw [← h2n]; exact hc 2
  have hmax : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = S.projectedUnitValuation (c 1) := by rw [hPair2, max_self]
  have hbe : S.projectedUnitValuation (octicDifference c) = S.projectedUnitValuation 4 * S.projectedUnitValuation (c 1) ^ 8 := by
    have h := hnb
    unfold o097893 e721402 at h
    rw [hmax, div_pow, mul_div_assoc', div_left_inj' (pow_ne_zero 8 hnA)] at h
    exact h
  have hFourNe : S.projectedUnitValuation (4 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have haAux2 : coordinateDerivationRatio D c ≠ 0 := by
    simp [coordinateDerivationRatio, lam, hs.ne, hs.exists_nondegenerate_index 3 1 (by decide)]
  have hValX2 : S.projectedUnitValuation (coordinateDerivationRatio D c) = X := by
    have h := cyclotomic_pair_admissible
    rw [derivation_defect_field_identity D c (hs.ne 1) (hs.ne 3), map_mul,
      ratio_defect_denominator_identity c (hs.ne 1), map_div₀, map_mul, map_pow, hbe,
      div_self (mul_ne_zero hFourNe (pow_ne_zero 8 (hc 1))), mul_one] at h
    exact h
  have auxiliaryBlockCompatibility := ratio_defect_field_identity (normalizedDerivationScale D c) (derivationScale D c) (scaledLambdaSquare D c) (coordinateDerivationRatio D c)
    (fourthPowerRatioDefect c) (derivationRatioDefect D (S.δ d) c) (normalizedRatioDefect D (S.δ d) c)
    (c 2 * firstChartExpression D (S.δ d) (swapPairs3 c)) haAux2 (derivation_eighth_power_comparison D c hs.ne hs.eq)
    (derivation_defect_field_identity D c (hs.ne 1) (hs.ne 3)) rfl
  have hNCubeLe : S.w d (c 2 * firstChartExpression D (S.δ d) (swapPairs3 c)) ≤ S.projectedUnitValuation 2 * X := by
    have hA := (derivation_ratio_defect_eq D (S.w d) (S.δ d) c hs hR).1
    have hz : secondaryBound D (S.w d) (S.δ d) c = chartBoundSup D (S.w d) (S.δ d) c := by
      unfold secondaryBound
      rw [if_neg (not_le.mpr hnd)]
    have hle : chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 2 c) ≤ chartBoundSup D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (Finset.mem_univ 2)
    have hk : kleinFourPermute 2 c = swapPairs3 c := rfl
    have e0 : swapPairs3 c 0 = c 2 := rfl
    have hUnit : chartBound5 D (S.w d) (S.δ d) (swapPairs3 c) = S.w d (c 2 * firstChartExpression D (S.δ d) (swapPairs3 c)) := by
      unfold chartBound5
      rw [quad_norm_swap_invariant, e0, if_pos hA, map_mul, hA]
    rw [← hUnit, ← hk]
    exact le_trans hle (hz ▸ hN)
  have hStrictAtPlace : o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := by
    by_contra hcon
    have h1 := project_to_dim_monotone (not_lt.mp hcon)
    have hpr : projectToDim (o097893 (S.w d) c) = o097893 S.projectedUnitValuation c := by
      unfold o097893
      rw [map_div₀, map_pow, derivation_projected_value, derivation_projected_bound]
    rw [map_pow, derivation_projected_comparison, hpr, hnb] at h1
    have hem : e721402 S.projectedUnitValuation c ≠ 0 := by
      unfold e721402
      rw [hmax]
      exact div_ne_zero (hc 1) hnA
    have h4 : S.projectedUnitValuation 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_lt_one' hTwoLt hTwoLt
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left
      (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hem)) 8) h4))
  have hD := derivation_ratio_defect_identity D (S.w d) (S.δ d) c X hs (derivation_value_comparison S d) hR hStrictAtPlace hDataZ hnd
  have h3 : S.projectedUnitValuation (2 * fourthPowerRatioDefect c * (coordinateDerivationRatio D c *
      (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c))) < X := by
    have h1 : S.projectedUnitValuation ((c 0 / c 1) ^ 4 - 1) ≤ 1 := Valuation.map_sub_le _
      (by rw [map_pow, map_div₀, hPair2, div_self (hc 1), one_pow]) (by rw [map_one])
    rw [map_mul, twice_fourth_power_ratio_defect]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hH
  have h4 : S.projectedUnitValuation ((coordinateDerivationRatio D c *
      (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c)) ^ 2 / coordinateDerivationRatio D c) < X := by
    rw [map_div₀, map_pow, hValX2, div_lt_iff₀ hPos3, pow_two]
    exact mul_lt_mul'' hH hH zero_le zero_le
  have hN2 : S.w d (c 2 * firstChartExpression D (S.δ d) (swapPairs3 c) / 2) ≤ X := by
    rw [map_div₀, hWeightAux4, div_le_iff₀ hBaseTwoPos, mul_comm X]
    exact hNCubeLe
  rw [auxiliaryBlockCompatibility, map_mul, hWeightAux4]
  gcongr
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ hN2 hD) (derivation_projected_norm S d _ reduction_main2 h3).le)
    (derivation_projected_norm S d _ reduction_main2 h4).le) (derivation_projected_norm S d _ reduction_main2 hI).le

theorem derivation_defect_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) {X : Γ} (hX : secondaryOrder X = 0)
    (h : S.projectedUnitValuation g < S.projectedUnitValuation 2 * X) : S.w d g < S.projectedUnitValuation 2 * X := by
  by_contra hc
  have h1 := project_to_dim_monotone (not_lt.mp hc)
  rw [map_mul, project_to_dim_of_order_zero hX, project_to_dim_of_order_zero (S.real2 2),
    derivation_projected_value] at h1
  exact absurd h (not_lt.mpr h1)

theorem derivation_defect_order_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    projectToDim (o097893 (S.w d) b) = o097893 S.projectedUnitValuation b := by
  unfold o097893
  rw [map_div₀, map_pow, derivation_projected_value, derivation_projected_bound]

theorem derivation_defect_power_identity {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    c 0 * secondChartExpression D δ c / 2 = c 0 ^ 8 * m768693 D δ c 2 ^ 2 / (2 * c 2 ^ 14) +
      derivationScale D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) +
      scaledLambdaSquare D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) := by
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  unfold secondChartExpression derivationScale scaledLambdaSquare lam octicDifference derivativeBracket
  field_simp
  ring

theorem derivation_defect_power_estimate {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0)
    (hl : lam D c ≠ 0) :
    c 0 ^ 8 * m768693 D δ c 2 ^ 2 / (2 * c 2 ^ 14) + scaledLambdaSquare D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) =
      c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 * (coordinateDerivationRatio D c * fourthPowerRatioDefect c) +
      c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (coordinateDerivationRatio D c * (derivationRatioDefect D δ c + fourthPowerRatioDefect c) *
            (derivationRatioDefect D δ c + fourthPowerRatioDefect c) -
          2 * fourthPowerRatioDefect c *
            (coordinateDerivationRatio D c * (derivationRatioDefect D δ c + fourthPowerRatioDefect c)) +
          ((c 0 / c 1) ^ 8 - 1) * (coordinateDerivationRatio D c * derivationRatioDefect D δ c) *
            derivationRatioDefect D δ c) +
      8 * c 0 ^ 8 * (deletedRowDerivativeMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) *
        (deletedRowDerivativeMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * derivationRatioDefect D δ c) / c 2 ^ 14 := by
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  unfold m768693 scaledLambdaSquare octicDifference coordinateDerivationRatio fourthPowerRatioDefect derivationRatioDefect
  generalize deletedRowDerivativeMinor D c (δ ∘ c) 2 = m
  generalize symbol D δ (c 0 / c 1) (c 1 / c 3) = y
  generalize hL : lam D c = L at hl ⊢
  field_simp
  ring

theorem translation_power_estimate (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X)
    (d : S.Dir) (hR : IsAdmissibleBlock D (S.w d) (S.δ d) c)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : secondaryBound D (S.w d) (S.δ d) c ≤ S.projectedUnitValuation 2 * X)
    (hnd : (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2 < primaryBoundSquared D (S.w d) (S.δ d) c) (hV : e721402 (S.w d) c < 1) :
    S.w d (derivationScale D c) < S.projectedUnitValuation 2 * X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hCNonneg := hC
  obtain ⟨hs, hX, hOrderX, hRBound, hPair2, hTwoPow3, hPowLe7, hONe, hXe, cyclotomic_pair_admissible, hnn, hSymbolBound⟩ := hC
  have hNonzero := hs.ne
  have hControl : n746359 S.projectedUnitValuation c ≠ 0 := by rw [← hPowLe7]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 3)
  have hWeightAux4 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hTwoLt2 : S.projectedUnitValuation 2 < 1 := by rw [← derivation_projected_scale S d]; exact derivation_value_comparison S d
  have hPowAux2 : 0 < X := zero_lt_iff.mpr hX
  have hep : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold f670928
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hControl)]
  obtain ⟨-, -, -, hPowNe2⟩ := derivation_ratio_defect_eq D S.projectedUnitValuation S.δ0 c hs hRBound
  have hc0 : S.projectedUnitValuation (c 0) = e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c := by
    unfold e721402; rw [← hPair2, max_self, div_mul_cancel₀ _ hControl]
  have hc1 : S.projectedUnitValuation (c 1) = e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c := hPair2 ▸ hc0
  rcases lt_or_eq_of_le hPowNe2 with hlt | heq1
  ·
    apply derivation_defect_dim_bound S d _ hOrderX
    have hem : e721402 S.projectedUnitValuation c ≠ 0 := by
      intro h; rw [h, zero_mul] at hc0; exact (hNonzero 0) ((Valuation.zero_iff _).mp hc0)
    have hPowAux4 : S.projectedUnitValuation (derivationScale D c) = e721402 S.projectedUnitValuation c * (S.projectedUnitValuation (derivativeBracket D c 3 1) / n746359 S.projectedUnitValuation c ^ 2) *
        (S.projectedUnitValuation (derivativeBracket D c 1 0) / n746359 S.projectedUnitValuation c ^ 2) := by
      unfold derivationScale lam
      simp only [map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hPowLe7]
      field_simp
    have h31 : S.projectedUnitValuation (derivativeBracket D c 3 1) / n746359 S.projectedUnitValuation c ^ 2 ≤ f670928 D S.projectedUnitValuation c := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hControl))]; exact hep 3 1
    have hAux2 : S.projectedUnitValuation (derivativeBracket D c 1 0) / n746359 S.projectedUnitValuation c ^ 2 ≤ o153732 D S.projectedUnitValuation c := by
      have e : derivativeBracket D c 1 0 = - derivativeBracket D c 0 1 := by unfold derivativeBracket; ring
      unfold o153732
      rw [e, Valuation.map_neg, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 hControl))]
      exact le_max_left _ _
    calc S.projectedUnitValuation (derivationScale D c) ≤ e721402 S.projectedUnitValuation c * (o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) := by
          rw [hPowAux4, mul_assoc]
          exact mul_le_mul_right (by rw [mul_comm (o153732 D S.projectedUnitValuation c)]; exact mul_le_mul' h31 hAux2) _
      _ ≤ e721402 S.projectedUnitValuation c * (S.projectedUnitValuation 2 * X) := mul_le_mul_right hnn _
      _ < S.projectedUnitValuation 2 * X := mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hWeightAux4 hX)) hlt
  ·
    have hH := translation_error_bound hHeightEstimates D S c X hCNonneg d
    rw [heq1, one_mul] at hc0 hc1
    rw [heq1, one_pow, mul_one] at hONe
    rw [heq1, one_mul] at hXe
    have hFourth4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
    have hFourLt2 : S.projectedUnitValuation 4 < 1 := by
      rw [hFourth4]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hTwoLt2.le) hTwoLt2
    have hFourNe2 : S.projectedUnitValuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
    have hEightLtOne2 : S.projectedUnitValuation 8 < 1 := by
      rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hFourLt2.le) hTwoLt2
    have hbe : S.projectedUnitValuation (octicDifference c) = S.projectedUnitValuation 4 * n746359 S.projectedUnitValuation c ^ 8 := by
      unfold o097893 at hONe; rwa [div_eq_iff (pow_ne_zero 8 hControl)] at hONe
    have hEighthPower2 : S.projectedUnitValuation ((c 0 / c 1) ^ 8 - 1) = S.projectedUnitValuation 4 := by
      have e : (c 0 / c 1) ^ 8 - 1 = octicDifference c / c 1 ^ 8 := by
        have := hNonzero 1
        unfold octicDifference; field_simp
      rw [e, map_div₀, map_pow, hbe, hc1]
      field_simp
    have haAux2 : S.projectedUnitValuation (coordinateDerivationRatio D c) = X := by
      have e : scaledLambdaSquare D c = coordinateDerivationRatio D c * (((c 0 / c 1) ^ 8 - 1) / 4) := by
        have := hNonzero 1
        have := hNonzero 3
        unfold scaledLambdaSquare octicDifference coordinateDerivationRatio; field_simp; ring
      rw [e, map_mul, map_div₀, hEighthPower2, div_self hFourNe2, mul_one] at cyclotomic_pair_admissible
      exact cyclotomic_pair_admissible
    have hA7 : S.projectedUnitValuation (fourthPowerRatioDefect c) ≤ 1 := by
      have e : fourthPowerRatioDefect c * (fourthPowerRatioDefect c + 1) = ((c 0 / c 1) ^ 8 - 1) / 4 := by
        unfold fourthPowerRatioDefect; ring
      have h1 : S.projectedUnitValuation (fourthPowerRatioDefect c * (fourthPowerRatioDefect c + 1)) = 1 := by
        rw [e, map_div₀, hEighthPower2, div_self hFourNe2]
      by_contra hc
      have hc' := not_le.mp hc
      have h2 : S.projectedUnitValuation (fourthPowerRatioDefect c + 1) = S.projectedUnitValuation (fourthPowerRatioDefect c) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc')
      rw [map_mul, h2] at h1
      have h3 : S.projectedUnitValuation (fourthPowerRatioDefect c) ≤
          S.projectedUnitValuation (fourthPowerRatioDefect c) * S.projectedUnitValuation (fourthPowerRatioDefect c) :=
        le_mul_of_one_le_left' hc'.le
      exact (lt_of_lt_of_le hc' h3).ne' h1
    have hk : S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) < 1 := by
      have h := hH
      rw [map_mul, haAux2] at h
      exact (mul_lt_mul_iff_right₀ hPowAux2).mp (by rwa [mul_one])
    have htA : S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ≤ 1 := by
      have e : derivationRatioDefect D (S.δ d) c =
          (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) - fourthPowerRatioDefect c := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hk.le hA7)
    have hT : S.projectedUnitValuation (coordinateDerivationRatio D c * (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) *
            (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) -
          2 * fourthPowerRatioDefect c *
            (coordinateDerivationRatio D c * (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c)) +
          ((c 0 / c 1) ^ 8 - 1) * (coordinateDerivationRatio D c * derivationRatioDefect D (S.δ d) c) *
            derivationRatioDefect D (S.δ d) c) < X := by
      apply Valuation.map_add_lt
      · apply Valuation.map_sub_lt
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hk.le) hH
        · rw [map_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' hTwoLt2.le hA7)) hH
      · rw [map_mul, map_mul, hEighthPower2, map_mul, haAux2]
        calc S.projectedUnitValuation 4 * (X * S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c)) *
              S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ≤ S.projectedUnitValuation 4 * X := by
              rw [mul_assoc]
              exact mul_le_mul_right (le_trans (mul_le_of_le_one_right' htA)
                (mul_le_of_le_one_right' htA)) _
          _ < X := mul_lt_of_lt_one_left hPowAux2 hFourLt2
    have hP0 : S.projectedUnitValuation (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hc0, hc1, hTwoPow3, hPowLe7]
      field_simp
    have hPLe := derivation_projected_norm S d (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (coordinateDerivationRatio D c * (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) *
            (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) -
          2 * fourthPowerRatioDefect c *
            (coordinateDerivationRatio D c * (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c)) +
          ((c 0 / c 1) ^ 8 - 1) * (coordinateDerivationRatio D c * derivationRatioDefect D (S.δ d) c) *
            derivationRatioDefect D (S.δ d) c)) hOrderX (by rw [map_mul, hP0, one_mul]; exact hT)
    have hENonneg := derivation_defect_scale_bound D S.projectedUnitValuation (S.δ d) c (derivation_projected_error S d) (hNonzero 0) (hNonzero 1)
      (hNonzero 3)
    have hM : n746359 S.projectedUnitValuation c * (f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) =
        n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c := by
      rw [pow_two]; ac_rfl
    have hε : S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
        S.projectedUnitValuation 2 * (n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) := by
      rw [← hM]
      refine le_trans hENonneg (mul_le_mul_right (max_le ?_ ?_) _)
      · rw [hc0]; exact mul_le_mul_right (hep 3 1) _
      · rw [hPowLe7]; exact mul_le_mul_right (hep 1 0) _
    have hLamBound : S.projectedUnitValuation (lam D c) ≤ f670928 D S.projectedUnitValuation c := by
      unfold lam
      rw [map_div₀, map_mul, hc1, hPowLe7, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hControl hControl)),
        ← pow_two]
      exact hep 3 1
    have hSqrtLe4 : S.projectedUnitValuation (c 0 * c 1 * c 3 * lam D c * derivationRatioDefect D (S.δ d) c) ≤
        n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c := by
      simp only [map_mul]
      rw [hc0, hc1, hPowLe7]
      exact le_trans (mul_le_mul' (mul_le_mul_right hLamBound _) htA) (le_of_eq (mul_one _))
    have hε2 : S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
        c 0 * c 1 * c 3 * lam D c * derivationRatioDefect D (S.δ d) c) ≤
        n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hε (mul_le_of_le_one_left' hTwoLt2.le)) hSqrtLe4)
    have hESpec2 : S.projectedUnitValuation (8 * c 0 ^ 8 * (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
        (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 + c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * derivationRatioDefect D (S.δ d) c) / c 2 ^ 14) < X := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hc0, hTwoPow3]
      calc _ ≤ S.projectedUnitValuation 8 * n746359 S.projectedUnitValuation c ^ 8 *
            (S.projectedUnitValuation 2 * (n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c)) *
            (n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) / n746359 S.projectedUnitValuation c ^ 14 := by
            rw [div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 14 hControl))]
            exact mul_le_mul' (mul_le_mul_right hε _) hε2
        _ = S.projectedUnitValuation 8 * X := by rw [hXe]; field_simp
        _ < X := mul_lt_of_lt_one_left hPowAux2 hEightLtOne2
    have hDiff2 := derivation_projected_norm S d _ hOrderX hESpec2
    obtain ⟨hTwoPow, hThree2, -, -⟩ := derivation_ratio_defect_eq D (S.w d) (S.δ d) c hs hR
    have hn : n746359 (S.w d) c ≠ 0 := by rw [← hThree2]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 3)
    have hStrictAtPlace : o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := by
      by_contra hc
      have h := project_to_dim_monotone (not_lt.mp hc)
      rw [map_pow, derivation_projected_comparison, heq1, one_pow, derivation_defect_order_bound, hONe] at h
      exact absurd h (not_le.mpr hFourLt2)
    have hcd : S.w d (c 0) = S.w d (c 1) := by
      by_contra hc
      have h : o097893 (S.w d) c = e721402 (S.w d) c ^ 8 := by
        unfold o097893 e721402 octicDifference
        rw [div_pow]
        congr 1
        rcases lt_or_gt_of_ne hc with hl | hl
        · rw [Valuation.map_sub_eq_of_lt_right _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_right hl.le]
        · rw [Valuation.map_sub_eq_of_lt_left _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_left hl.le]
      exact absurd h (ne_of_lt hStrictAtPlace)
    have hC0Val : S.w d (c 0) = e721402 (S.w d) c * n746359 (S.w d) c := by
      unfold e721402; rw [← hcd, max_self, div_mul_cancel₀ _ hn]
    have hC1Val : S.w d (c 1) = e721402 (S.w d) c * n746359 (S.w d) c := hcd ▸ hC0Val
    have he : e721402 (S.w d) c ≠ 0 := by
      intro h; rw [h, zero_mul] at hC0Val; exact (hNonzero 0) ((Valuation.zero_iff _).mp hC0Val)
    have hC0NeMax : S.w d (c 0) ≠ n746359 (S.w d) c := by
      rw [hC0Val]; exact ne_of_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr hn) hV)
    have hUnit : n746359 (S.w d) c * S.w d (secondChartExpression D (S.δ d) c) ≤ S.projectedUnitValuation 2 * X := by
      have hz : secondaryBound D (S.w d) (S.δ d) c = chartBoundSup D (S.w d) (S.δ d) c := by
        unfold secondaryBound; rw [if_neg (not_le.mpr hnd)]
      have h1 : chartBound5 D (S.w d) (S.δ d) c ≤ chartBoundSup D (S.w d) (S.δ d) c := by
        unfold chartBoundSup
        exact Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (Finset.mem_univ 0)
      unfold chartBound5 at h1
      rw [if_neg hC0NeMax, if_pos hTwoPow] at h1
      exact le_trans h1 (hz ▸ hN)
    have hDStep := derivation_ratio_defect_identity D (S.w d) (S.δ d) c X hs (derivation_value_comparison S d) hR hStrictAtPlace hDataZ hnd
    have htLower : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 *
        (coordinateDerivationRatio D c * fourthPowerRatioDefect c)) < X := by
      have hA3 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14) = e721402 (S.w d) c ^ 8 := by
        simp only [map_div₀, map_mul, map_pow]
        rw [hC0Val, hC1Val, hTwoPow, hThree2]
        field_simp
      rw [map_mul, hA3]
      exact lt_of_le_of_lt (mul_le_mul_right hDStep _)
        (mul_lt_of_lt_one_left hPowAux2 (pow_lt_one₀ zero_le' hV (by norm_num)))
    have hSumLe2 : S.w d (c 0 * secondChartExpression D (S.δ d) c / 2) < X := by
      rw [map_div₀, map_mul, hC0Val, derivation_projected_scale, mul_assoc]
      calc e721402 (S.w d) c * (n746359 (S.w d) c * S.w d (secondChartExpression D (S.δ d) c)) / S.projectedUnitValuation 2 ≤
            e721402 (S.w d) c * (S.projectedUnitValuation 2 * X) / S.projectedUnitValuation 2 :=
            (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hWeightAux4)).mpr (mul_le_mul_right hUnit _)
        _ = e721402 (S.w d) c * X := by field_simp
        _ < X := mul_lt_of_lt_one_left hPowAux2 hV
    have hRAux : S.w d (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hC0Val, hC1Val, hTwoPow, hThree2]
      field_simp
    have hl : lam D c ≠ 0 := div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
    have auxiliaryBlockCompatibility := derivation_defect_power_identity D (S.δ d) c hNonzero
    have homogeneous_eq_span_variable_pow := derivation_defect_power_estimate D (S.δ d) c hNonzero hl
    have e1 : derivationScale D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) =
        c 0 * secondChartExpression D (S.δ d) c / 2 - (c 0 ^ 8 * m768693 D (S.δ d) c 2 ^ 2 / (2 * c 2 ^ 14) +
          scaledLambdaSquare D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14)) := by
      rw [auxiliaryBlockCompatibility]; ring
    have hlt : S.w d (derivationScale D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6))) < X := by
      rw [e1, homogeneous_eq_span_variable_pow]
      exact Valuation.map_sub_lt _ hSumLe2 (Valuation.map_add_lt _ (Valuation.map_add_lt _ htLower hPLe) hDiff2)
    rw [map_mul, hRAux, mul_one] at hlt
    have e2 : derivationScale D c = 2 * (derivationScale D c / 2) := by ring
    rw [e2, map_mul, derivation_projected_scale]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hWeightAux4)

end ratio_defect_frame_reduction

theorem translation_defect_comparison (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X)
    (hCSpec : e721402 S.projectedUnitValuation c = 1 → ratioDefectCondition S (swapPairs3 c) X)
    (d : S.Dir) (hR : IsAdmissibleBlock D (S.w d) (S.δ d) c) (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) c ≤ X ^ 2)
    (hN : secondaryBound D (S.w d) (S.δ d) c ≤ S.projectedUnitValuation 2 * X)
    (hBallMem : e721402 (S.w d) c = 1 → primaryBoundSquared D (S.w d) (S.δ d) (swapPairs3 c) = primaryBoundSquared D (S.w d) (S.δ d) c ∧
      secondaryBound D (S.w d) (S.δ d) (swapPairs3 c) = secondaryBound D (S.w d) (S.δ d) c) :
    S.w d (derivationScale D c) ≤ S.projectedUnitValuation 2 * X ∧ S.w d (normalizedDerivationScale D c) ≤ S.projectedUnitValuation 2 * X ∧
      (e721402 (S.w d) c < 1 → S.w d (derivationScale D c) < S.projectedUnitValuation 2 * X) ∧
      (e721402 (S.w d) (swapPairs3 c) < 1 → S.w d (normalizedDerivationScale D c) < S.projectedUnitValuation 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : NondegenerateSolution D c := hC.1
  have hX : X ≠ 0 := hC.2.1
  have hWeightAux4 := derivation_projected_scale S d
  obtain ⟨-, -, heProp, hem⟩ := ratio_defect_frame_reduction.derivation_ratio_defect_eq D (S.w d) (S.δ d) c hs hR
  have hna : ¬ e721402 (S.w d) (swapPairs3 c) < 1 := by rw [heProp]; exact lt_irrefl 1
  by_cases hEvent : primaryBoundSquared D (S.w d) (S.δ d) c ≤ (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2
  · obtain ⟨t1, t2, hEstimate13⟩ := ratio_defect_frame_reduction.derivation_defect_char_zero D (S.w d) (S.δ d) c X hs
      (derivation_value_comparison S d) hX hR hDataZ (by rw [hWeightAux4]; exact hN) hEvent
    rw [hWeightAux4] at t1 t2 hEstimate13
    exact ⟨t1, t2, hEstimate13, fun h => absurd h hna⟩
  · push_neg at hEvent
    have t2 := ratio_defect_frame_reduction.translation_ratio_defect_bound hHeightEstimates D S c X hC d hR hDataZ hN hEvent
    have hEstimate13 := fun h => ratio_defect_frame_reduction.translation_power_estimate hHeightEstimates D S c X hC d hR hDataZ hN hEvent h
    refine ⟨?_, t2, hEstimate13, fun h => absurd h hna⟩
    rcases lt_or_eq_of_le hem with h | h
    · exact le_of_lt (hEstimate13 h)
    · have hCSpecApp := hCSpec (derivation_selection_comparison S d c h)
      obtain ⟨hBoxMem4, hep⟩ := ratio_defect_frame_reduction.normalized_ratio_defect_bound D (S.w d) (S.δ d) c hs hR h
      obtain ⟨hz2, hZBound2⟩ := hBallMem h
      have hNodup : (S.w d 2 * (e721402 (S.w d) (swapPairs3 c) * f670928 D (S.w d) (swapPairs3 c)) ^ 2) ^ 2 <
          primaryBoundSquared D (S.w d) (S.δ d) (swapPairs3 c) := by
        rw [heProp, hep, hz2, ← h]
        exact hEvent
      have := ratio_defect_frame_reduction.translation_ratio_defect_bound hHeightEstimates D S (swapPairs3 c) X hCSpecApp d hBoxMem4
        (by rw [hz2]; exact hDataZ) (by rw [hZBound2]; exact hN) hNodup
      rwa [derivation_ratio_scale D c hs.ne, Valuation.map_neg] at this

theorem derivation_defect_final_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : NondegenerateSolution D (swapPairs3 c))
    (hR : IsAdmissibleBlock D (S.w d) (S.δ d) (swapPairs3 c)) : e721402 S.projectedUnitValuation c = 1 := by
  obtain ⟨h2, -, -, -⟩ := ratio_defect_frame_reduction.derivation_ratio_defect_eq D (S.w d) (S.δ d) (swapPairs3 c) hs hR
  have h0 : S.projectedUnitValuation (c 0) = n746359 S.projectedUnitValuation c := by
    rw [← derivation_projected_value S d, ← derivation_projected_bound S d, ← quad_norm_swap_invariant]
    exact congrArg projectToDim h2
  have hNonzero : n746359 S.projectedUnitValuation c ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 2)
  have hm : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = n746359 S.projectedUnitValuation c := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun j => S.projectedUnitValuation (c j)) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun j => S.projectedUnitValuation (c j)) (Finset.mem_univ 1))
    · rw [← h0]; exact le_max_left _ _
  unfold e721402
  rw [hm, div_self hNonzero]

theorem ratio_defect_frame_reduction (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hEvent : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (heq : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (e721402 (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (e721402 (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hC := ratio_defect_frame_reduction.frame_reduction_of_ratio_defect hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA
    hB hpos hEvent hS0 heq
  intro d
  have hSolution : ∀ q, NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := fun q =>
    (exists_frame_of_choice hCBound S a (algebraMap K F z) hz' hs d q).1
  have hWeightAux4 := derivation_projected_scale S d
  have hcd : ∀ s', IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) →
      primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) ≤ X ^ 2 ∧
      secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) ≤ S.projectedUnitValuation 2 * X := by
    intro s' h
    obtain ⟨hx2, hxFamily, -⟩ := (exists_frame_of_choice hCBound S a (algebraMap K F z) hz' hs d (i, s')).2 h
    refine ⟨by rw [← hx2]; exact ht.1.2.2.2 d, ?_⟩
    rw [← hxFamily, ← hWeightAux4]
    exact ht.2.2.2 d
  have hBallMem : ∀ s', IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) →
      e721402 (S.w d) (selectedColumn a (algebraMap K F z) (i, s')) = 1 →
      primaryBoundSquared D (S.w d) (S.δ d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s'))) =
        primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) ∧
      secondaryBound D (S.w d) (S.δ d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s'))) =
        secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) := by
    intro s' h h1
    have hR' := (ratio_defect_frame_reduction.normalized_ratio_defect_bound D (S.w d) (S.δ d) _ (hSolution _) h h1).1
    rw [← selected_quad_orientation] at hR' ⊢
    obtain ⟨e1, e2, -⟩ := (exists_frame_of_choice hCBound S a (algebraMap K F z) hz' hs d (i, !s')).2 hR'
    obtain ⟨f1, f2, -⟩ := (exists_frame_of_choice hCBound S a (algebraMap K F z) hz' hs d (i, s')).2 h
    exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have hCSpec : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = 1 →
      ratioDefectCondition S (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) X := fun h1 =>
    ratio_defect_frame_reduction.translation_defect_bound hHeightEstimates D S _ X hC h1
      (by rw [← selected_quad_orientation]; exact hSolution _)
  obtain ⟨s', hR'⟩ := ((hCAux7 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hNonzero := (hSolution (i, s)).ne
  have heqs := (hSolution (i, s)).eq
  rcases Bool.eq_or_eq_not s' s with e | e
  · subst e
    obtain ⟨t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := translation_defect_comparison hHeightEstimates D S _ X hC hCSpec d hR' (hcd _ hR').1
      (hcd _ hR').2 (hBallMem _ hR')
    exact ⟨derivation_eighth_power_order S d _ X hNonzero heqs t1 t2, t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both⟩
  · subst e
    rw [selected_quad_orientation] at hR'
    have hcNe := hcd _ (by rw [selected_quad_orientation]; exact hR')
    rw [selected_quad_orientation] at hcNe
    have h1 : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = 1 :=
      derivation_defect_final_bound S d _ (by rw [← selected_quad_orientation]; exact hSolution _) hR'
    have hBoxMem4 := hBallMem (!s) (by rw [selected_quad_orientation]; exact hR')
    rw [selected_quad_orientation] at hBoxMem4
    obtain ⟨t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := translation_defect_comparison hHeightEstimates D S _ X (hCSpec h1)
      (fun _ => by rw [swap_pairs_twice]; exact hC) d hR' hcNe.1 hcNe.2 hBoxMem4
    rw [derivation_ratio_identity D _ hNonzero, Valuation.map_neg] at t1 hEstimate13
    rw [derivation_ratio_scale D _ hNonzero, Valuation.map_neg] at t2 zilber_pink_of_orthogonal_to_both
    rw [swap_pairs_twice] at zilber_pink_of_orthogonal_to_both
    exact ⟨derivation_eighth_power_order S d _ X hNonzero heqs t2 t1, t2, t1, zilber_pink_of_orthogonal_to_both, hEstimate13⟩

theorem lt_iff_dim_lt_or_order_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ size2 γ < size2 γ' ∨ (size2 γ = size2 γ' ∧ secondaryOrder γ' < secondaryOrder γ) := by
  have e : γ < γ' ↔ toLex (size2 γ, -secondaryOrder γ) < toLex (size2 γ', -secondaryOrder γ') := by
    conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order h, eq_coe_of_add_dim_neg_valuation_order h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem dim_one9 : size2 (1 : Γ) = 0 := by
  simp [size2]
  rfl

theorem valuation_order_one12 : secondaryOrder (1 : Γ) = 0 := by
  simp [secondaryOrder]
  rfl

theorem valuation_order_mul18 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    secondaryOrder (γ * γ') = secondaryOrder γ + secondaryOrder γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  have e : ∀ t : Multiplicative (ℝ ×ₗ ℤ), secondaryOrder (t : Γ) = -(ofLex (Multiplicative.toAdd t)).2 :=
    fun t => by simp [secondaryOrder]
  rw [← WithZero.coe_mul, e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem derivation_dim_at_prime {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (g : F) {B : Γ} (hB : B ≠ 0) (hOrdZero : secondaryOrder B = 0)
    (hle : ∀ d, S.w d g ≤ B) (d0 : S.Dir) (hlt : S.w d0 g < B) : S.projectedUnitValuation g < B := by
  by_contra hControl4
  push_neg at hControl4
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hControl4
    exact hB (le_antisymm hControl4 zero_le')
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  rcases lt_trichotomy (size2 B) (size2 (S.projectedUnitValuation g)) with h1 | h1 | h1
  · have : B < S.w d0 g :=
      (lt_iff_dim_lt_or_order_lt hB (hd d0)).mpr (Or.inl (by rw [S.size]; exact h1))
    exact absurd (hle d0) (not_le.mpr this)
  · have reduction_main2 : ∀ d, 0 ≤ secondaryOrder (S.w d g) := fun d => by
      have := (le_iff_valuation_order_ge_of_dim_eq (hd d) hB (by rw [S.size]; exact h1.symm)).mp (hle d)
      omega
    have h2 := derivation_bound_at_prime S g reduction_main2 d0
    have heq : S.w d0 g = B :=
      eq_of_dim_eq_of_valuation_order_eq7 (hd d0) hB (by rw [S.size]; exact h1.symm) (by rw [h2, hOrdZero])
    exact absurd heq (ne_of_lt hlt)
  · have : S.projectedUnitValuation g < B := (lt_iff_dim_lt_or_order_lt h0 hB).mpr (Or.inl h1)
    exact absurd hControl4 (not_le.mpr this)

theorem derivation_comparison_at_prime {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g : F} (h : S.projectedUnitValuation g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_one
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rcases (lt_iff_dim_lt_or_order_lt h0 one_ne_zero).mp h with h1 | ⟨-, h2⟩
  · exact (lt_iff_dim_lt_or_order_lt hd one_ne_zero).mpr (Or.inl (by rw [S.size]; exact h1))
  · rw [S.real2, valuation_order_one12] at h2
    exact absurd h2 (lt_irrefl 0)

theorem valuation_pair_comparison {F : Type} [Field F] (w : Valuation F Γ) {u v : F} (hWitness : v ≠ 0)
    (h : w (u / v - 1) < 1) : w u = w v := by
  have h1 : w (u / v) = 1 := by
    have := w.map_eq_of_sub_lt (x := 1) (y := u / v) (by rwa [map_one])
    rwa [map_one] at this
  have e : u = u / v * v := by field_simp
  rw [e, map_mul, h1, one_mul]

theorem dyadic_power_comparison {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  push_neg at hx
  have hAdd2 : ∀ A : F, 1 ≤ w A → w (A + 2) = w A := fun A hA =>
    w.map_add_eq_of_lt_left (lt_of_lt_of_le h2 hA)
  have hm : ∀ A B : F, 1 ≤ w A → 1 ≤ w B → 1 ≤ w (A * B) := fun A B hA hB => by
    rw [map_mul]
    exact one_le_mul hA hB
  have a1 : 1 ≤ w (x - 1 + 2) := by rw [hAdd2 _ hx]; exact hx
  have a2 := hm _ _ hx a1
  have a3 : 1 ≤ w ((x - 1) * (x - 1 + 2) + 2) := by rw [hAdd2 _ a2]; exact a2
  have hMulLeftLe := hm _ _ a2 a3
  have hMulRightLe : 1 ≤ w ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by
    rw [hAdd2 _ hMulLeftLe]; exact hMulLeftLe
  have hGrowth10 := hm _ _ hMulLeftLe hMulRightLe
  have e : x ^ 8 - 1 = (x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) *
      ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by ring
  rw [e] at h
  exact absurd h (not_lt.mpr hGrowth10)

theorem dyadic_pair_comparison {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {u v : F}
    (hWitness : v ≠ 0) (h : w (u ^ 8 - v ^ 8) < max (w u) (w v) ^ 8) : w (u / v - 1) < 1 := by
  rcases le_or_gt (w u) (w v) with huv | huv
  · rw [max_eq_right huv] at h
    apply dyadic_power_comparison w h2
    have e : (u / v) ^ 8 - 1 = (u ^ 8 - v ^ 8) / v ^ 8 := by field_simp
    have hp : 0 < w v ^ 8 := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hWitness)) 8
    rw [e, map_div₀, map_pow, div_lt_one₀ hp]
    exact h
  · rw [max_eq_left huv.le] at h
    have e : w (u ^ 8 - v ^ 8) = w u ^ 8 := by
      rw [w.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ huv zero_le' (by norm_num)
    rw [e] at h
    exact absurd h (lt_irrefl _)

theorem algebra_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x y : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1)
    (hy : ∃ κ : K, w (y - algebraMap K F κ) < 1) (hxl : w x ≤ 1) (general_type_specialization_of_inputs : w y ≤ 1) :
    ∃ κ : K, w (x * y - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨κ * l, ?_⟩
  have hL : w (algebraMap K F l) ≤ 1 := by
    have e : algebraMap K F l = y - (y - algebraMap K F l) := by ring
    rw [e]
    exact w.map_sub_le general_type_specialization_of_inputs hl.le
  have e : x * y - algebraMap K F (κ * l) =
      x * (y - algebraMap K F l) + algebraMap K F l * (x - algebraMap K F κ) := by
    rw [map_mul]
    ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hxl) hl
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hL) hk

theorem algebra_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1) (h1 : w x = 1) :
    ∃ κ : K, w (x⁻¹ - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  have hK : w (algebraMap K F κ) = 1 := by
    have := w.map_eq_of_sub_lt (x := x) (y := algebraMap K F κ)
      (by rw [w.map_sub_swap, h1]; exact hk)
    rwa [h1] at this
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hkReal : algebraMap K F κ ≠ 0 := by
    intro h
    rw [h, map_zero] at hK
    exact zero_ne_one hK
  refine ⟨κ⁻¹, ?_⟩
  have e : x⁻¹ - algebraMap K F κ⁻¹ =
      (algebraMap K F κ - x) * x⁻¹ * (algebraMap K F κ)⁻¹ := by
    rw [map_inv₀]
    field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, h1, hK, inv_one, mul_one, mul_one,
    w.map_sub_swap]
  exact hk

theorem quad_norm_pair_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem algebra_valuation_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) (h3 : w (c 3) = n746359 w c)
    (hR : ∀ j, ∃ κ : K, w (c j / c 3 - algebraMap K F κ) < 1) :
    ∀ i j, w (c i) = n746359 w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1 := by
  have hn : n746359 w c ≠ 0 := by
    rw [← h3]
    exact (Valuation.ne_zero_iff _).mpr (hNonzero 3)
  have hle : ∀ j, w (c j / c 3) ≤ 1 := fun j => by
    rw [map_div₀, h3, div_le_one₀ (zero_lt_iff.mpr hn)]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  intro i j hi
  have hi1 : w (c i / c 3) = 1 := by rw [map_div₀, hi, h3, div_self hn]
  have e : c j / c i = c j / c 3 * (c i / c 3)⁻¹ := by
    have := hNonzero i
    have := hNonzero 3
    field_simp
  rw [e]
  apply algebra_valuation_bound w (hR j) (algebra_valuation_comparison w (hR i) hi1) (hle j)
  rw [map_inv₀, hi1, inv_one]

theorem algebra_valuation_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a c : Fin 4 → F)
    (hac : ∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧ a k = algebraMap K F u * c k')
    (hca : ∀ k', ∃ k, w (c k') = w (a k))
    (hc : ∀ i j, w (c i) = n746359 w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1) :
    ∀ i j, w (a i) = n746359 w a → ∃ κ : K, w (a j / a i - algebraMap K F κ) < 1 := by
  intro i j hi
  obtain ⟨i', u, hu, chartData4⟩ := hac i
  obtain ⟨j', u', hu', basisVec2⟩ := hac j
  have hci : w (c i') = w (a i) := by rw [chartData4, map_mul, hu, one_mul]
  have htop : w (c i') = n746359 w c := by
    apply le_antisymm (Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ i'))
    apply Finset.sup_le
    intro k _
    obtain ⟨hK6, hkReal⟩ := hca k
    show w (c k) ≤ w (c i')
    rw [hkReal, hci, hi]
    exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ hK6)
  obtain ⟨κ, hk⟩ := hc i' j' htop
  refine ⟨u' / u * κ, ?_⟩
  have e : a j / a i - algebraMap K F (u' / u * κ) =
      algebraMap K F (u' / u) * (c j' / c i' - algebraMap K F κ) := by
    rw [chartData4, basisVec2, map_mul, map_div₀]
    ring
  rw [e, map_mul, map_div₀ (algebraMap K F), map_div₀ w, hu, hu', div_one, one_mul]
  exact hk

theorem algebra_valuation_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (hZero : z ≠ 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧
      a k = algebraMap K F u * selectedColumn a (algebraMap K F z) q k') ∧
    ∀ k', ∃ k, w (selectedColumn a (algebraMap K F z) q k') = w (a k) := by
  have h1 : w (algebraMap K F 1) = 1 := by simp
  have hi : w (algebraMap K F z⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hz, inv_one]
  have hZeta : algebraMap K F z ≠ 0 := (map_ne_zero _).mpr hZero
  obtain ⟨i, s⟩ := q
  constructor
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, 1, h1, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; done)
      | (refine ⟨1, 1, h1, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; done)
      | (refine ⟨2, 1, h1, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; done)
      | (refine ⟨3, 1, h1, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; done)
      | (refine ⟨1, z⁻¹, hi, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hZeta]; done)
      | (refine ⟨3, z⁻¹, hi, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hZeta]; done)
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hz]; done)
      | (refine ⟨1, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hz]; done)
      | (refine ⟨2, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hz]; done)
      | (refine ⟨3, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hz]; done)

theorem derivation_algebra_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : NondegenerateSolution D c) (h2 : (2 : F) ≠ 0) :
    normalizedDerivationScale D c - derivationScale D c = 2 * scaledLambdaSquare D c := by
  have h0 := hc.ne 0
  have h1 := hc.ne 1
  have h3 := hc.ne 3
  have hMulLe33 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hE : c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8 = 0 := by rw [hc.eq]; ring
  have hS : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub,
      Nat.cast_ofNat] at h
    apply mul_left_cancel₀ hMulLe33
    linear_combination h
  have key : normalizedDerivationScale D c - derivationScale D c - 2 * scaledLambdaSquare D c =
      lam D c / (c 1 ^ 4 * c 3 ^ 5) * (D (c 3) * (c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8) -
        c 3 * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
          c 2 ^ 7 * D (c 2))) := by
    have h2' := hc.ne 2
    unfold normalizedDerivationScale derivationScale scaledLambdaSquare octicDifference lam derivativeBracket
    field_simp
    ring
  rw [hE, hS] at key
  linear_combination key

theorem frame_reduction_of_pair_comparison (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hEvent : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (e721402 (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (e721402 (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X)) :
    ¬ HasNonconstantReduction S a := by
  set c := selectedColumn a (algebraMap K F z) (i, s) with hc
  have hWeightAux4 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hZetaPowEight : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hFourK : NondegenerateSolution D c := (hCBound K F D S.projectedUnitValuation S.δ0 a _ hWeightAux4 S.alpha_grade_zero_projection hZetaPowEight hs (i, s)).1
  have hNonzero := hFourK.ne
  have hPow20 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have hZero : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hζ1 : S.projectedUnitValuation (algebraMap K F z) = 1 := by
    have hMulLe33 : S.projectedUnitValuation (algebraMap K F z) ^ 8 = 1 := by
      rw [← map_pow, hZetaPowEight, Valuation.map_neg, map_one]
    rcases lt_trichotomy (S.projectedUnitValuation (algebraMap K F z)) 1 with h | h | h
    · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
    · exact h
    · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  suffices hP : ∀ i j, S.projectedUnitValuation (c i) = n746359 S.projectedUnitValuation c →
      ∃ κ : K, S.projectedUnitValuation (c j / c i - algebraMap K F κ) < 1 by
    obtain ⟨hac, hca⟩ := algebra_valuation_scale_bound S.projectedUnitValuation a z hζ1 hZero (i, s)
    have hPa := algebra_valuation_power_bound S.projectedUnitValuation a c hac hca hP
    rintro ⟨i0, hInvJNonneg, hiBound3, hno⟩
    obtain ⟨κ, hk⟩ := hPa i0 hInvJNonneg hiBound3
    exact hno κ hk
  have hWitness : ∀ k, S.projectedUnitValuation (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hNonzero k)
  have hnA := quad_norm_pair_max S.projectedUnitValuation c
  have hnpos : 0 < n746359 S.projectedUnitValuation c := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hWitness 3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hnNonneg : n746359 S.projectedUnitValuation c ≠ 0 := ne_of_gt hnpos
  have heq : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hFourK.eq
  have hb01 : S.projectedUnitValuation (c 0 ^ 8 - c 1 ^ 8) ≤ max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 := by
    apply S.projectedUnitValuation.map_sub_le <;> rw [map_pow] <;>
      exact pow_le_pow_left₀ zero_le' (by simp) 8
  by_cases hem : e721402 S.projectedUnitValuation c < 1
  · have hPair2 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < n746359 S.projectedUnitValuation c := (div_lt_one₀ hnpos).mp hem
    have h23 : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = n746359 S.projectedUnitValuation c := by
      rw [hnA] at hPair2 ⊢
      rcases le_total (max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1))) (max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3))) with
        h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hPair2
        exact absurd hPair2 (lt_irrefl _)
    have hEighthDiffLt : S.projectedUnitValuation (c 2 ^ 8 - c 3 ^ 8) < max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) ^ 8 := by
      rw [heq, h23]
      exact lt_of_le_of_lt hb01 (pow_lt_pow_left₀ hPair2 zero_le' (by norm_num))
    have hProdBound10 := dyadic_pair_comparison S.projectedUnitValuation hWeightAux4 (hNonzero 3) hEighthDiffLt
    have hValIneq := valuation_pair_comparison S.projectedUnitValuation (hNonzero 3) hProdBound10
    have h3 : S.projectedUnitValuation (c 3) = n746359 S.projectedUnitValuation c := by rw [← h23, hValIneq, max_self]
    apply algebra_valuation_pair_bound S.projectedUnitValuation c hNonzero h3
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      show S.projectedUnitValuation (c 0 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_left _ _) hPair2
    · refine ⟨0, ?_⟩
      show S.projectedUnitValuation (c 1 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_right _ _) hPair2
    · refine ⟨1, ?_⟩
      show S.projectedUnitValuation (c 2 / c 3 - algebraMap K F 1) < 1
      rw [map_one]
      exact hProdBound10
    · refine ⟨1, ?_⟩
      show S.projectedUnitValuation (c 3 / c 3 - algebraMap K F 1) < 1
      rw [div_self (hNonzero 3), map_one, sub_self, map_zero]
      exact zero_lt_one
  · have hR' := hR
    unfold IsAdmissibleBlock at hR'
    rw [if_neg hem] at hR'
    obtain ⟨hRatioOne, hnb, -, -⟩ := hR'
    have hPair2 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = n746359 S.projectedUnitValuation c := by
      have hle : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ≤ n746359 S.projectedUnitValuation c := by
        rw [hnA]
        exact le_max_left _ _
      exact le_antisymm hle (not_lt.mp fun h => hem ((div_lt_one₀ hnpos).mpr h))
    have hA : n746359 S.projectedUnitValuation (swapPairs3 c) = n746359 S.projectedUnitValuation c := by
      rw [quad_norm_pair_max, quad_norm_pair_max]
      exact max_comm _ _
    have h23 : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = n746359 S.projectedUnitValuation c := by
      unfold e721402 at hRatioOne
      rw [hA, div_eq_one_iff_eq hnNonneg] at hRatioOne
      exact hRatioOne
    have hb : S.projectedUnitValuation (c 0 ^ 8 - c 1 ^ 8) < n746359 S.projectedUnitValuation c ^ 8 := by
      unfold o097893 octicDifference at hnb
      rwa [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    have hMinorBound := dyadic_pair_comparison S.projectedUnitValuation hWeightAux4 (hNonzero 1) (by rw [hPair2]; exact hb)
    have hProdBound10 := dyadic_pair_comparison S.projectedUnitValuation hWeightAux4 (hNonzero 3) (by rw [h23, heq]; exact hb)
    have hVal01Eq := valuation_pair_comparison S.projectedUnitValuation (hNonzero 1) hMinorBound
    have hValIneq := valuation_pair_comparison S.projectedUnitValuation (hNonzero 3) hProdBound10
    have h1 : S.projectedUnitValuation (c 1) = n746359 S.projectedUnitValuation c := by rw [← hPair2, hVal01Eq, max_self]
    have h3 : S.projectedUnitValuation (c 3) = n746359 S.projectedUnitValuation c := by rw [← h23, hValIneq, max_self]
    have hg1 : S.projectedUnitValuation (c 1 / c 3) = 1 := by rw [map_div₀, h1, h3, div_self hnNonneg]
    by_cases hReductionBound : ∃ κ : K, S.projectedUnitValuation (c 1 / c 3 - algebraMap K F κ) < 1
    · apply algebra_valuation_pair_bound S.projectedUnitValuation c hNonzero h3
      intro j
      fin_cases j
      · show ∃ κ : K, S.projectedUnitValuation (c 0 / c 3 - algebraMap K F κ) < 1
        have e : c 0 / c 3 = c 0 / c 1 * (c 1 / c 3) := by
          have := hNonzero 1
          have := hNonzero 3
          field_simp
        rw [e]
        refine algebra_valuation_bound S.projectedUnitValuation ⟨1, by rw [map_one]; exact hMinorBound⟩ hReductionBound ?_ hg1.le
        rw [map_div₀, hVal01Eq, div_self (hWitness 1)]
      · exact hReductionBound
      · refine ⟨1, ?_⟩
        show S.projectedUnitValuation (c 2 / c 3 - algebraMap K F 1) < 1
        rw [map_one]
        exact hProdBound10
      · refine ⟨1, ?_⟩
        show S.projectedUnitValuation (c 3 / c 3 - algebraMap K F 1) < 1
        rw [div_self (hNonzero 3), map_one, sub_self, map_zero]
        exact zero_lt_one
    · exfalso
      have hReduction26 : ¬ ∃ κ : K, S.projectedUnitValuation (c 3 / c 1 - algebraMap K F κ) < 1 := by
        intro h
        apply hReductionBound
        have := algebra_valuation_comparison S.projectedUnitValuation h (by rw [map_div₀, h1, h3, div_self hnNonneg])
        rwa [inv_div] at this
      obtain ⟨d1, hBasicBound⟩ : ∃ d, 1 < S.w d (c 1 / c 3) := by
        by_contra hn
        push_neg at hn
        exact hReductionBound (S.regular _ hn)
      obtain ⟨d2, hDistLe5⟩ : ∃ d, 1 < S.w d (c 3 / c 1) := by
        by_contra hn
        push_neg at hn
        exact hReduction26 (S.regular _ hn)
      have hpos : ∀ d k, 0 < S.w d (c k) := fun d k =>
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero k))
      have hEqCoord : ∀ d, S.w d (c 0) = S.w d (c 1) := fun d =>
        valuation_pair_comparison (S.w d) (hNonzero 1) (derivation_comparison_at_prime S hMinorBound d)
      have hC23LtC02 : ∀ d, S.w d (c 2) = S.w d (c 3) := fun d =>
        valuation_pair_comparison (S.w d) (hNonzero 3) (derivation_comparison_at_prime S hProdBound10 d)
      have l1 : S.w d1 (c 3) < S.w d1 (c 1) := by
        rwa [map_div₀, one_lt_div₀ (hpos d1 3)] at hBasicBound
      have routing_lower_bound : S.w d2 (c 1) < S.w d2 (c 3) := by
        rwa [map_div₀, one_lt_div₀ (hpos d2 1)] at hDistLe5
      have hSecondEstimate5 : e721402 (S.w d2) c < 1 := by
        have hStepLe9 : S.w d2 (c 3) ≤ n746359 (S.w d2) c :=
          Finset.le_sup (f := fun k => S.w d2 (c k)) (Finset.mem_univ 3)
        unfold e721402
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d2 3) hStepLe9), hEqCoord, max_self]
        exact lt_of_lt_of_le routing_lower_bound hStepLe9
      have hNegOne4 : e721402 (S.w d1) (swapPairs3 c) < 1 := by
        have hLeOne2 : S.w d1 (c 1) ≤ n746359 (S.w d1) (swapPairs3 c) :=
          Finset.le_sup (f := fun k => S.w d1 (swapPairs3 c k)) (Finset.mem_univ 3)
        unfold e721402
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d1 1) hLeOne2)]
        show max (S.w d1 (c 2)) (S.w d1 (c 3)) < n746359 (S.w d1) (swapPairs3 c)
        rw [hC23LtC02, max_self]
        exact lt_of_lt_of_le l1 hLeOne2
      have hB : S.projectedUnitValuation 2 * X ≠ 0 := mul_ne_zero ((Valuation.ne_zero_iff _).mpr hPow20) ht.1.1
      have hOrdZero : secondaryOrder (S.projectedUnitValuation 2 * X) = 0 := by
        rw [valuation_order_mul18 ((Valuation.ne_zero_iff _).mpr hPow20) ht.1.1, S.real2, ht.1.2.1]
        rfl
      have hWeightLe4 := derivation_dim_at_prime S (derivationScale D c) hB hOrdZero (fun d => (hreg d).2.1) d2
        ((hreg d2).2.2.2.1 hSecondEstimate5)
      have hThirtyFour := derivation_dim_at_prime S (normalizedDerivationScale D c) hB hOrdZero (fun d => (hreg d).2.2.1) d1
        ((hreg d1).2.2.2.2 hNegOne4)
      have hlt : S.projectedUnitValuation (2 * scaledLambdaSquare D c) < S.projectedUnitValuation 2 * X := by
        rw [← derivation_algebra_valuation_bound D c hFourK hPow20]
        exact S.projectedUnitValuation.map_sub_lt hThirtyFour hWeightLe4
      rw [map_mul, hS0] at hlt
      exact lt_irrefl _ hlt

def eraseValuationOrder2 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem erase_valuation_order_monotone : Monotone eraseValuationOrder2 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem erase_valuation_order_of_ne_zero2 {γ : Γ} (h : γ ≠ 0) :
    eraseValuationOrder2 γ =
      ((Multiplicative.ofAdd (toLex (size2 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order h]
  unfold eraseValuationOrder2
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem erase_valuation_order_eq_self {γ : Γ} (h : secondaryOrder γ = 0) : eraseValuationOrder2 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [erase_valuation_order_of_ne_zero2 h0]
  conv_rhs => rw [eq_coe_of_add_dim_neg_valuation_order h0, h, neg_zero]

theorem derivation_erase_order_value {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    eraseValuationOrder2 (S.w d g) = S.projectedUnitValuation g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [erase_valuation_order_of_ne_zero2 h1, S.size d g]
  conv_rhs => rw [eq_coe_of_add_dim_neg_valuation_order h0, S.real2 g, neg_zero]

theorem derivation_erase_order_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    eraseValuationOrder2 (n746359 (S.w d) b) = n746359 S.projectedUnitValuation b := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ erase_valuation_order_monotone (map_zero _)]
  simp only [Function.comp_def, derivation_erase_order_value]

theorem derivation_erase_order_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    eraseValuationOrder2 (o097893 (S.w d) b) = o097893 S.projectedUnitValuation b := by
  unfold o097893
  rw [map_div₀, map_pow, derivation_erase_order_value, derivation_erase_order_bound]

theorem derivation_erase_order_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    eraseValuationOrder2 (pairMaxRatio (S.w d) b) = pairMaxRatio S.projectedUnitValuation b := by
  unfold pairMaxRatio
  rw [map_div₀, erase_valuation_order_monotone.map_min, erase_valuation_order_monotone.map_max,
    erase_valuation_order_monotone.map_max, derivation_erase_order_value, derivation_erase_order_value, derivation_erase_order_value,
    derivation_erase_order_value, derivation_erase_order_bound]

theorem derivation_coarse_norm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hb : octicDifference b ≠ 0) (h2 : (2 : F) ≠ 0) :
    weightedSymbol D δ' b - weightedSymbol D δ b =
      scaledLambdaSquare D b * ((δ' (octicDifference b / b 3 ^ 8) - δ (octicDifference b / b 3 ^ 8) - φ * D (octicDifference b / b 3 ^ 8)) /
        (octicDifference b / b 3 ^ 8)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8))) := by
  unfold weightedSymbol symbol scaledLambdaSquare lam derivativeBracket
  rw [Derivation.leibniz_div D (b 1) (b 3)]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem derivation_coarse_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (s : Bool) : scaledLambdaSquare D (homogeneous_vanish_of_generic s b) = scaledLambdaSquare D b := by
  cases s
  · simp [homogeneous_vanish_of_generic]
  · show scaledLambdaSquare D (swapPairs3 b) = scaledLambdaSquare D b
    unfold scaledLambdaSquare lam octicDifference derivativeBracket swapPairs3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination (-1 : F) * hb
    rw [e]
    ring

theorem derivation_coarse_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (X : Γ)
    (hSolution : NondegenerateSolution D b) (hTwoNe2 : (2 : F) ≠ 0) (cyclotomic_pair_admissible : S.projectedUnitValuation (scaledLambdaSquare D b) = X)
    (hT : S.projectedUnitValuation 2 * S.projectedUnitValuation (octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
      (D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8))) < X)
    (hX : S.projectedUnitValuation (weightedSymbol D (S.δ d) b) = X) : S.projectedUnitValuation (weightedSymbol D S.δ0 b) = X := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hbe : octicDifference b ≠ 0 := sub_ne_zero.mpr hSolution.off.1
  have hd := derivation_coarse_norm_bound D S.δ0 (S.δ d) φ b (hSolution.ne 1) (hSolution.ne 3) hbe hTwoNe2
  have hXZero : 0 < X := lt_of_le_of_lt zero_le hT
  have hg : S.projectedUnitValuation (octicDifference b / b 3 ^ 8) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero hbe (pow_ne_zero _ (hSolution.ne 3)))
  have hh : S.projectedUnitValuation (b 1 / b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero (hSolution.ne 1) (hSolution.ne 3))
  have e1 := div_le_of_le_mul₀ zero_le zero_le (hφ (octicDifference b / b 3 ^ 8))
  have e2 := div_le_of_le_mul₀ zero_le zero_le (hφ (b 1 / b 3))
  simp only [Nat.cast_ofNat] at e1 e2
  have t1 : S.projectedUnitValuation (scaledLambdaSquare D b * ((S.δ d (octicDifference b / b 3 ^ 8) - S.δ0 (octicDifference b / b 3 ^ 8) -
      φ * D (octicDifference b / b 3 ^ 8)) / (octicDifference b / b 3 ^ 8))) < X := by
    rw [map_mul, map_div₀, cyclotomic_pair_admissible]
    calc X * (S.projectedUnitValuation (S.δ d (octicDifference b / b 3 ^ 8) - S.δ0 (octicDifference b / b 3 ^ 8) - φ * D (octicDifference b / b 3 ^ 8)) /
          S.projectedUnitValuation (octicDifference b / b 3 ^ 8)) ≤ X * S.projectedUnitValuation 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right hXZero S.small
  have t2 : S.projectedUnitValuation ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
      (octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8)))) < X := by
    rw [map_mul, map_div₀]
    refine lt_of_le_of_lt ?_ hT
    gcongr
  have hdiff : S.projectedUnitValuation (weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b) < X := by
    rw [hd]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt t1 t2)
  have := S.projectedUnitValuation.map_sub_eq_of_lt_left (x := weightedSymbol D (S.δ d) b)
    (y := weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b) (by rw [hX]; exact hdiff)
  rwa [sub_sub_cancel, hX] at this

namespace coarse_valuation_frame_reduction

theorem quad_norm_coarse_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [le_max_iff]
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem valuation_difference_of_ne {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hMulLe33, map_pow, max_eq_right h.le]
  · have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow, max_eq_left h.le]

theorem derivation_coarse_difference {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hB : o097893 w c < e721402 w c ^ 8) (hR : IsAdmissibleBlock D w δ c) :
    w (c 0) = w (c 1) ∧ w (c 3) = n746359 w c := by
  have hnA := quad_norm_coarse_bound w c
  have h0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hRankBound : w (c 0) ≤ n746359 w c := by rw [hnA]; exact le_max_of_le_left (le_max_left _ _)
  have hMaxNe2 : n746359 w c ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) hRankBound).ne'
  have hM : max (w (c 0)) (w (c 1)) ≤ n746359 w c := by rw [hnA]; exact le_max_left _ _
  have hbe : w (octicDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    by_contra hc
    replace hc := not_lt.mp hc
    refine absurd hB (not_lt.mpr ?_)
    simp only [o097893, e721402, div_eq_mul_inv, mul_pow, inv_pow]
    exact mul_le_mul_left hc _
  have hUnitB2 : w (octicDifference c) < n746359 w c ^ 8 :=
    lt_of_lt_of_le hbe (pow_le_pow_left' hM 8)
  have hPP23Eq : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold octicDifference; linear_combination hs.eq
  refine ⟨?_, ?_⟩
  · by_contra h
    have := valuation_difference_of_ne w (c 0) (c 1) h
    rw [← octicDifference] at this
    exact absurd hbe (by rw [this]; exact lt_irrefl _)
  ·
    have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
      unfold IsAdmissibleBlock at hR
      split_ifs at hR with hem
      · have hlt : max (w (c 0)) (w (c 1)) < n746359 w c := by
          by_contra hc
          replace hc := not_lt.mp hc
          refine absurd hem (not_lt.mpr ?_)
          unfold e721402
          rw [← div_self hMaxNe2]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left hc _
        rw [hnA] at hlt ⊢
        rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
      · have hx := hR.1
        have hMaxSwap : n746359 w (swapPairs3 c) = n746359 w c := by
          rw [quad_norm_coarse_bound, hnA]; simp [swapPairs3, max_comm]
        unfold e721402 at hx
        rw [hMaxSwap, div_eq_one_iff_eq hMaxNe2] at hx
        simpa [swapPairs3] using hx
    by_contra h3
    have hThreeLt : w (c 3) < n746359 w c := lt_of_le_of_ne (h23 ▸ le_max_right _ _) h3
    have h2 : w (c 2) = n746359 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rwa [max_eq_left h] at h23
    have hNonzero : w (c 2) ≠ w (c 3) := by rw [h2]; exact hThreeLt.ne'
    have := valuation_difference_of_ne w (c 2) (c 3) hNonzero
    rw [← hPP23Eq, h23] at this
    exact absurd hUnitB2 (by rw [this]; exact lt_irrefl _)

theorem derivation_coarse_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hTwoNe2 : (2 : F) ≠ 0) :
    2 * (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) =
      8 * (c 1 / c 3) * (derivativeBracket D c 1 0 / c 3 ^ 2) * (derivativeBracket D c 3 1 / c 3 ^ 2) * (c 0 / c 1) ^ 7 +
        2 ^ 4 * scaledLambdaSquare D c := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  rw [Derivation.leibniz_div D (octicDifference c) (c 3 ^ 8)]
  unfold scaledLambdaSquare lam derivativeBracket octicDifference at *
  simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem derivation_coarse_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hA : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2) (hPair2 : w (c 0) = w (c 1))
    (h3 : w (c 3) = n746359 w c) (cyclotomic_pair_admissible : w (scaledLambdaSquare D c) = X) :
    w 2 * w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) < X := by
  have hXZero : 0 < X := by
    have h := lt_of_le_of_lt zero_le hA
    exact zero_lt_iff.mpr (fun h0 => by simp [h0] at h)
  by_cases hTwoNe2 : (2 : F) = 0
  · rw [hTwoNe2, map_zero, zero_mul]
    exact hXZero
  have hNonzero : o153732 D w c * f670928 D w c < X := by
    by_contra hc
    exact absurd hA (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 3)
  have hOneMemN : w (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 1)
  rw [← map_mul, derivation_coarse_error D c hs hTwoNe2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ hNonzero
    have hProduct4 : w 8 ≤ 1 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
      exact pow_le_one' h2.le 3
    have hThirteenTenths : w (c 1 / c 3) ≤ 1 := by
      rw [map_div₀]
      refine (div_le_one₀ (zero_lt_iff.mpr hN)).mpr ?_
      rw [h3]
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
    have hRatioPow7 : w (c 0 / c 1) ^ 7 = 1 := by
      rw [map_div₀, hPair2, div_self hOneMemN, one_pow]
    have hEntry2 : w (derivativeBracket D c 1 0 / c 3 ^ 2) ≤ o153732 D w c := by
      unfold o153732
      rw [map_div₀, map_pow, h3, show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by unfold derivativeBracket; ring,
        Valuation.map_neg]
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have hPair31 : w (derivativeBracket D c 3 1 / c 3 ^ 2) ≤ f670928 D w c := by
      unfold f670928
      rw [map_div₀, map_pow, h3]
      simp only [div_eq_mul_inv]
      exact mul_le_mul'
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
          (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    rw [map_mul, map_pow, hRatioPow7, mul_one, map_mul, map_mul, map_mul]
    calc w 8 * w (c 1 / c 3) * w (derivativeBracket D c 1 0 / c 3 ^ 2) * w (derivativeBracket D c 3 1 / c 3 ^ 2)
        ≤ 1 * 1 * o153732 D w c * f670928 D w c := mul_le_mul' (mul_le_mul' (mul_le_mul' hProduct4 hThirteenTenths) hEntry2) hPair31
      _ = o153732 D w c * f670928 D w c := by rw [one_mul, one_mul]
  · rw [map_mul, cyclotomic_pair_admissible, map_pow]
    exact mul_lt_of_lt_one_left hXZero (pow_lt_one' h2 (by norm_num))

theorem approximation_coarse_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (u v : F) (hu : u ≠ 0) (hWitness : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le zero_le h

theorem approximation_coarse_difference {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := approximation_coarse_bound w δ hap 1 1 one_ne_zero one_ne_zero
  have e : δ (1 * 1) / (1 * 1) - δ 1 / 1 - δ 1 / 1 = -δ 1 := by
    simp only [mul_one, div_one, sub_self, zero_sub]
  rwa [e, Valuation.map_neg] at h

theorem approximation_coarse_product {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (y : F) (hy : y ≠ 0) (n : ℕ) :
    w (δ (y ^ n) / y ^ n - n * (δ y / y)) ≤ w 2 := by
  induction n with
  | zero => simpa using approximation_coarse_difference w δ hap
  | succ n ih =>
    have h := approximation_coarse_bound w δ hap (y ^ n) y (pow_ne_zero _ hy) hy
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - n * (δ y / y)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem approximation_coarse_power {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h1 := approximation_coarse_bound w δ hap (x / y ^ 8) (y ^ 8)
      (div_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hy)
    have h2 := approximation_coarse_product w δ hap y hy 8
    rw [div_mul_cancel₀ x (pow_ne_zero 8 hy)] at h1
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h1 := approximation_coarse_bound w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy] at h1
    have h0 := approximation_coarse_difference w δ hap
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 / 1 - (δ 1 / 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h1)
    rwa [div_one]

theorem derivation_coarse_upper_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (h2 : (2 : F) ≠ 0) :
    weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c =
      scaledLambdaSquare D c * (δ (octicDifference c / c 1 ^ 8) / (octicDifference c / c 1 ^ 8) - δ (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) -
        8 * scaledLambdaSquare D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold weightedSymbol symbol scaledLambdaSquare lam derivativeBracket octicDifference swapPairs3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem derivation_coarse_lower_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : NondegenerateSolution D c) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (cyclotomic_pair_admissible : w (scaledLambdaSquare D c) = X)
    (hT : w 2 * w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
      (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) < X) :
    w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) < X := by
  have hXZero : 0 < X := lt_of_le_of_lt zero_le hT
  have hTwoNe2 : (2 : F) ≠ 0 := by
    intro h0
    have e0 : scaledLambdaSquare D c = 0 := by unfold scaledLambdaSquare; rw [h0]; simp
    rw [e0, map_zero] at cyclotomic_pair_admissible
    rw [← cyclotomic_pair_admissible] at hXZero
    exact lt_irrefl _ hXZero
  have hx : octicDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨hOneLe2, hCTwoLe⟩ := approximation_coarse_power w δ hap _ _ hx hy
  have e1 : octicDifference c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = octicDifference c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at hOneLe2
  rw [inv_div] at hCTwoLe
  have hMulLe33 : w 8 ≤ 1 := by
    have hProduct4 : (8 : F) = 2 ^ 3 := by norm_num
    rw [hProduct4, map_pow]
    exact pow_le_one' h2.le 3
  rw [derivation_coarse_upper_bound D δ c hs hTwoNe2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, cyclotomic_pair_admissible]
    calc X * _ ≤ X * w 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right hXZero h2
  · rw [map_mul]
    have hm : w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) -
        8 * scaledLambdaSquare D c) ≤ max (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)))) (w (8 * scaledLambdaSquare D c)) := Valuation.map_sub _ _ _
    rcases le_total (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)))) (w (8 * scaledLambdaSquare D c)) with hle | hle
    · rw [max_eq_right hle] at hm
      calc _ ≤ w (8 * scaledLambdaSquare D c) * w 2 := by gcongr
        _ ≤ X * w 2 := by
          gcongr
          rw [map_mul, cyclotomic_pair_admissible]
          exact mul_le_of_le_one_left' hMulLe33
        _ < X := mul_lt_of_lt_one_right hXZero h2
    · rw [max_eq_left hle] at hm
      calc _ ≤ w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) * w 2 := by gcongr
        _ < X := by rw [mul_comm]; exact hT

theorem derivation_coarse_final_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) := by
  have hp := fun x => derivation_erase_order_value S d x
  obtain ⟨hAdd2, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := erase_valuation_order_monotone (hAdd2 g h)
    rwa [map_mul, erase_valuation_order_monotone.map_max, hp, hp, hp, hp] at this
  · have := erase_valuation_order_monotone (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := erase_valuation_order_monotone hpr
    rwa [map_mul, hp, hp] at this

end coarse_valuation_frame_reduction


theorem coarse_valuation_frame_reduction (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X) :
    ∀ d, ¬ ValuationAdmissibility D (S.w d) (S.δ d) (reorderCoordinates (algebraMap K F z) i a) X := by
  intro d hDiff
  have hParamBound2 := derivation_scale_bound hDataZ hF
  rcases hDiff.2 with h | h
  · apply hParamBound2.1
    have := congrArg eraseValuationOrder2 h
    rwa [derivation_erase_order_comparison, map_pow, derivation_erase_order_scale] at this
  · have hX : S.projectedUnitValuation (weightedSymbol D (S.δ d) (reorderCoordinates (algebraMap K F z) i a)) = X := by
      have := congrArg eraseValuationOrder2 h
      rwa [derivation_erase_order_value, erase_valuation_order_eq_self ht.1.2.1] at this
    have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have hSolution : NondegenerateSolution D (selectedColumn a (algebraMap K F z) (i, s)) := (exists_frame_of_choice hCBound S a _ hz' hs d (i, s)).1
    have hTwoNe2 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    have hOff2 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
    have hA := dyadic_frame_reduction hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN
    have hB := frame_reduction_of_error_bounds hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN
    have hpos := normalized_derivation_scale_eq D S.projectedUnitValuation S.δ0 _ X h2 hA hB.1 hB.2
    have hEvent := normalized_frame_reduction hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos
    have hS0 := frame_reduction_of_power_bounds hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hpos hEvent
    have hP := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction.derivation_coarse_difference D S.projectedUnitValuation S.δ0 _ hSolution hB.1 hR
    have hT := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction.derivation_coarse_power_bound D S.projectedUnitValuation _ X hSolution hOff2 hA
      hP.1 hP.2 hS0
    have hCoordNondeg : S.projectedUnitValuation (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (i, s))) = X := by
      cases s
      · simpa [selectedColumn, homogeneous_vanish_of_generic] using hX
      · have hE := ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction.derivation_coarse_lower_bound D S.projectedUnitValuation (S.δ d) _ X
          hSolution hOff2 (ArithmeticCore.ExistsOcticWithUniqueSingularRoot.frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction.derivation_coarse_final_bound S d) hS0 hT
        have hb : swapPairs3 (selectedColumn a (algebraMap K F z) (i, true)) = reorderCoordinates (algebraMap K F z) i a := by
          funext k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, swapPairs3]
        rw [hb] at hE
        have := S.projectedUnitValuation.map_sub_eq_of_lt_left (x := weightedSymbol D (S.δ d) (reorderCoordinates (algebraMap K F z) i a))
          (y := weightedSymbol D (S.δ d) (reorderCoordinates (algebraMap K F z) i a) -
            weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (i, true))) (by rw [hX]; exact hE)
        rwa [sub_sub_cancel, hX] at this
    have h0 := derivation_coarse_comparison S d _ X hSolution hTwoNe2 hS0 hT hCoordNondeg
    have hlt := hB.2
    rw [h0] at hlt
    exact lt_irrefl _ hlt

theorem dim_le_of_le14 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    size2 γ ≤ size2 γ' := by
  have e : γ ≤ γ' ↔ toLex (size2 γ, -secondaryOrder γ) ≤ toLex (size2 γ', -secondaryOrder γ') := by
    conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order h, eq_coe_of_add_dim_neg_valuation_order h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hl) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem lt_of_dim_lt8 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  rcases lt_or_ge γ γ' with h1 | h1
  · exact h1
  · exact absurd (dim_le_of_le14 h' h h1) (not_le.mpr hl)

theorem dim_and_order_one4 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  constructor <;> simp [size2, secondaryOrder] <;> rfl

theorem valuation_order_mul12 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ), secondaryOrder (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 :=
    fun m => by simp [secondaryOrder]
  rw [e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem valuation_order_pow11 {x : Γ} (hx : x ≠ 0) (n : ℕ) : secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero => simp [dim_and_order_one4.2]
  | succ n ih =>
    rw [pow_succ, valuation_order_mul12 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem valuation_order_inv8 {x : Γ} (hx : x ≠ 0) : secondaryOrder x⁻¹ = -secondaryOrder x := by
  have h := valuation_order_mul12 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, dim_and_order_one4.2] at h
  linarith

theorem derivation_order_estimate2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) {g : F} (hg : S.projectedUnitValuation g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases hStepAux5 : g = 0
  · rw [hStepAux5, map_zero]; exact zero_lt_one
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hStepAux5
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hStepAux5
  have hl : size2 (S.projectedUnitValuation g) < size2 1 := by
    rcases (dim_le_of_le14 h0 one_ne_zero hg.le).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_of_dim_eq_of_valuation_order_eq7 h0 one_ne_zero h (by rw [S.real2, dim_and_order_one4.2])) hg.ne
  exact lt_of_dim_lt8 hd one_ne_zero (by rw [S.size]; exact hl)

theorem valuation_four_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h : w 2 < 1) : w 4 < 1 := by
  have e : (4 : F) = 2 * 2 := by norm_num
  rw [e, map_mul]
  calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_right h.le _
    _ = w 2 := mul_one _
    _ < 1 := h

theorem valuation_power_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with hlt | hlt
  · have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hMulLe33, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hMulLe33, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem quad_norm_max_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · have l : ∀ k, w (c k) ≤ Finset.univ.sup fun k => w (c k) := fun k =>
      Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
    exact max_le (max_le (l 0) (l 1)) (max_le (l 2) (l 3))

theorem quad_norm_of_coordinate_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    o097893 w c ≤ w 4 * e721402 w c ^ 8 ↔ w (octicDifference c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8 := by
  have hA : 0 < n746359 w c ^ 8 := by
    rw [quad_norm_max_bound]
    exact pow_pos (lt_max_of_lt_left (lt_max_of_lt_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0))))) 8
  unfold o097893 e721402
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hA]

theorem quad_norm_of_coordinate_comparison {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) (h4 : w 4 < 1) (hd : w (octicDifference c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) := by
  apply valuation_power_difference_bound w
  have hM : 0 < max (w (c 0)) (w (c 1)) ^ 8 :=
    pow_pos (lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))) 8
  calc w (c 0 ^ 8 - c 1 ^ 8) = w (octicDifference c) := rfl
    _ ≤ _ := hd
    _ < 1 * max (w (c 0)) (w (c 1)) ^ 8 := mul_lt_mul_of_pos_right h4 hM
    _ = _ := one_mul _

theorem valuation_eighth_root_eq_one {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    w ζ = 1 :=
  pow_left_injective (M := Γ) (n := 8) (by norm_num) (by
    show w ζ ^ 8 = 1 ^ 8
    rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow])

theorem derivation_eighth_root_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ k, σ (τ k) = k) (hu : ∀ k, w (u k) = 1 ∧ D (u k) = 0)
    (hb : ∀ k, b' k = u k * b (σ k)) :
    (∀ k, w (b' k) = w (b (σ k))) ∧ n746359 w b' = n746359 w b ∧ f670928 D w b' = f670928 D w b := by
  have hw : ∀ k, w (b' k) = w (b (σ k)) := fun k => by rw [hb, map_mul, (hu k).1, one_mul]
  have hLabelBound : ∀ i j, w (derivativeBracket D b' i j) = w (derivativeBracket D b (σ i) (σ j)) := by
    intro i j
    have e : derivativeBracket D b' i j = u i * u j * derivativeBracket D b (σ i) (σ j) := by
      simp only [derivativeBracket, hb, Derivation.leibniz, (hu i).2, (hu j).2, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, (hu i).1, (hu j).1, one_mul, one_mul]
  have hA : n746359 w b' = n746359 w b := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun k _ =>
        (hw k).trans_le (Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ _))
    · refine Finset.sup_le fun k _ => ?_
      calc w (b k) = w (b' (τ k)) := by rw [hw, hστ]
        _ ≤ _ := Finset.le_sup (f := fun k => w (b' k)) (Finset.mem_univ _)
  refine ⟨hw, hA, ?_⟩
  unfold f670928
  rw [hA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (hLabelBound q.1 q.2).trans_le
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    calc w (derivativeBracket D b q.1 q.2) = w (derivativeBracket D b' (τ q.1) (τ q.2)) := by rw [hLabelBound, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket     D b' q.1 q.2))
          (Finset.mem_univ (τ q.1, τ q.2))

theorem selected_quad_apply {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ k, σ (τ k) = k) ∧ (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, selectedColumn a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩

theorem derivation_selected_quad_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ k', w (selectedColumn a ζ q k) = w (a k')) ∧ (∀ k, ∃ k', w (a k) = w (selectedColumn a ζ q k')) ∧
      n746359 w (selectedColumn a ζ q) = n746359 w a ∧ f670928 D w (selectedColumn a ζ q) = f670928 D w a := by
  obtain ⟨σ, τ, u, hστ, hu, hb⟩ := selected_quad_apply ζ a q
  have hu' : ∀ k, w (u k) = 1 ∧ D (u k) = 0 := by
    intro k
    rcases hu k with h | h <;> rw [h]
    · exact ⟨map_one w, D.map_one_eq_zero⟩
    · exact ⟨valuation_eighth_root_eq_one w hz, hD⟩
  obtain ⟨h1, h2, h3⟩ := derivation_eighth_root_bound D w a (selectedColumn a ζ q) u σ τ hστ hu' hb
  exact ⟨fun k => ⟨σ k, h1 k⟩, fun k => ⟨τ k, by rw [h1, hστ]⟩, h2, h3⟩

theorem derivation_selected_quad_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (swapPairs3 b) = n746359 w b ∧ f670928 D w (swapPairs3 b) = f670928 D w b ∧ pairMaxRatio w (swapPairs3 b) = pairMaxRatio w b ∧
      e721402 w (swapPairs3 b) = max (w (b 2)) (w (b 3)) / n746359 w b := by
  obtain ⟨-, h2, h3⟩ := derivation_eighth_root_bound D w b (swapPairs3 b) (fun _ => 1) ![2, 3, 0, 1]
    ![2, 3, 0, 1] (by intro k; fin_cases k <;> rfl) (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)
    (by intro k; fin_cases k <;> simp [swapPairs3])
  refine ⟨h2, h3, ?_, ?_⟩
  · show min (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) / n746359 w (swapPairs3 b) = _
    rw [h2, min_comm]
    rfl
  · show max (w (b 2)) (w (b 3)) / n746359 w (swapPairs3 b) = _
    rw [h2]

theorem derivation_selected_quad_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    pairMaxRatio w (homogeneous_vanish_of_generic s b) = pairMaxRatio w b := by
  cases s
  · rfl
  · exact (derivation_selected_quad_scale D w b).2.2.1

theorem selected_quad_change_orientation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s s' : Bool) (h : s' ≠ s) : selectedColumn a ζ (i, s') = swapPairs3 (selectedColumn a ζ (i, s)) := by
  cases s <;> cases s'
  · exact absurd rfl h
  · rfl
  · funext k; fin_cases k <;> rfl
  · exact absurd rfl h

theorem derivation_selection_orientation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ k, c k ≠ 0) (h2 : (2 : F) ≠ 0) (hbe : octicDifference c ≠ 0)
    (hLabelBound : derivativeBracket D c 3 1 ≠ 0) (hPair2 : w (c 0) = w (c 1)) (h23 : w (c 2) = w (c 3))
    (h13 : w (c 1) ≤ w (c 3)) (hh : w (octicDifference c) ≤ w 4 * w (c 1) ^ 8) :
    n746359 w c = w (c 3) ∧ e721402 w c = w (c 1) / w (c 3) ∧ pairMaxRatio w c = w (c 1) / w (c 3) ∧
      w (scaledLambdaSquare D c) ^ 2 ≤ p531163 D w c ∧ (w (scaledLambdaSquare D c) ^ 2 = p531163 D w c →
        w (scaledLambdaSquare D c) = w 2 * (f670928 D w c * e721402 w c) ^ 2 * (w (octicDifference c) / (w 2 ^ 2 * w (c 1) ^ 8))) := by
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hc k)
  have hWeightAux4 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hwb : w (octicDifference c) ≠ 0 := (Valuation.ne_zero_iff w).mpr hbe
  have hwp : w (derivativeBracket D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hLabelBound
  have hw1 := hw 1
  have hPowBound := hw 3
  have hnA : n746359 w c = w (c 3) := by
    rw [quad_norm_max_bound, hPair2, h23, max_self, max_self, max_eq_right h13]
  have hem : e721402 w c = w (c 1) / w (c 3) := by unfold e721402; rw [hnA, hPair2, max_self]
  have hFourK : pairMaxRatio w c = w (c 1) / w (c 3) := by
    unfold pairMaxRatio; rw [hnA, hPair2, h23, max_self, max_self, min_eq_left h13]
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hnb : o097893 w c = w (octicDifference c) / w (c 3) ^ 8 := by unfold o097893; rw [hnA]
  have hThreePLeOne : 0 < w (c 3) := zero_lt_iff.mpr hPowBound
  have hP : w (derivativeBracket D c 3 1) / w (c 3) ^ 2 ≤ f670928 D w c := by
    unfold f670928; rw [hnA]
    exact (div_le_div_iff_of_pos_right (pow_pos hThreePLeOne 2)).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = w 4 * e721402 w c ^ 8 := by
    apply max_eq_right
    rw [hnb, hem, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos hThreePLeOne 8)).mpr hh
  have hProductNonneg4 : p531163 D w c = (w 2 * (f670928 D w c * (w (c 1) / w (c 3))) ^ 2 *
      (w (octicDifference c) / (w 2 ^ 2 * w (c 1) ^ 8))) ^ 2 := by
    unfold p531163; rw [hmax, hnb, hem, h4]; field_simp
  have cyclotomic_pair_admissible : w (scaledLambdaSquare D c) = w 2 * (w (derivativeBracket D c 3 1) / w (c 3) ^ 2 * (w (c 1) / w (c 3))) ^ 2 *
      (w (octicDifference c) / (w 2 ^ 2 * w (c 1) ^ 8)) := by
    unfold scaledLambdaSquare lam; simp only [map_div₀, map_mul, map_pow]; field_simp
  refine ⟨hnA, hem, hFourK, ?_, ?_⟩
  · rw [cyclotomic_pair_admissible, hProductNonneg4]
    apply pow_le_pow_left₀ zero_le'
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact pow_le_pow_left₀ zero_le' (mul_le_mul_left hP _) 2
  · intro heq
    rw [hem]
    exact pow_left_injective (M := Γ) (n := 2) two_ne_zero (heq.trans hProductNonneg4)


theorem frame_reduction_of_selected_quad (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hEvent : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (e721402 (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (e721402 (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X))
    (hM : ¬ HasNonconstantReduction S a)
    (hMLe : ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a) * f670928 D (S.w d) a)) :
    ∀ d, X ^ 2 ≤ selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) := by
  set ζ : F := algebraMap K F z with hζ
  set c := selectedColumn a ζ (i, s) with hcEq
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  have hDz : D ζ = 0 := D.map_algebraMap z
  have hPow20 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hSolution : NondegenerateSolution D c := (hCBound K F D S.projectedUnitValuation S.δ0 a ζ hPow20 S.alpha_grade_zero_projection hz' hs (i, s)).1
  have hc0 : ∀ k, c k ≠ 0 := hSolution.ne
  have hbe : octicDifference c ≠ 0 := sub_ne_zero.mpr hSolution.off.1
  have hLabelBound : derivativeBracket D c 3 1 ≠ 0 := hSolution.exists_nondegenerate_index 3 1 (by decide)
  have hTwoNe2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have hFourNeZero : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have hBNe5 : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold octicDifference; linear_combination hSolution.eq
  have hUnitB2 : octicDifference (swapPairs3 c) = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -hSolution.eq
  have hXZero : X ≠ 0 := ht.1.1
  have hXAux2 : secondaryOrder X = 0 := ht.1.2.1
  have hE : ∀ d, S.w d (scaledLambdaSquare D c) = X := by
    have hNonzero : scaledLambdaSquare D c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hS0; exact hXZero hS0.symm
    have hnd : ∀ d, S.w d (scaledLambdaSquare D c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hNonzero
    have hlg : ∀ d, size2 (S.w d (scaledLambdaSquare D c)) = size2 X := fun d => by rw [S.size, hS0]
    have reduction_main2 : ∀ d, 0 ≤ secondaryOrder (S.w d (scaledLambdaSquare D c)) := fun d => by
      have h := (le_iff_valuation_order_ge_of_dim_eq (hnd d) hXZero (hlg d)).mp (hreg d).1
      rwa [hXAux2] at h
    intro d
    exact eq_of_dim_eq_of_valuation_order_eq7 (hnd d) hXZero (hlg d) (by rw [derivation_bound_at_prime S _ reduction_main2 d, hXAux2])
  have hSumRatioBound : ∀ w : Valuation F Γ,
      w (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 ↔ w (octicDifference c) ≤ w 4 * w (c 1) ^ 8 := by
    intro w
    have hp : 0 < w 4 * w (c 1) ^ 8 := zero_lt_iff.mpr (mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr hFourNeZero) (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hc0 1))))
    rw [map_div₀, map_mul, map_pow, div_le_one₀ hp]
  have hForty : S.projectedUnitValuation 4 < 1 := valuation_four_lt_one S.projectedUnitValuation hPow20
  have hdNonneg : S.projectedUnitValuation (octicDifference c) ≤ S.projectedUnitValuation 4 * max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 :=
    (quad_norm_of_coordinate_bound S.projectedUnitValuation c hc0).mp hEvent
  have hC0EqC1 : S.projectedUnitValuation (c 0) = S.projectedUnitValuation (c 1) := quad_norm_of_coordinate_comparison S.projectedUnitValuation c hc0 hForty hdNonneg
  have hhValAux : S.projectedUnitValuation (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
    rw [hSumRatioBound]; rw [hC0EqC1, max_self] at hdNonneg; exact hdNonneg
  have hnLarge2 := quad_norm_max_bound S.projectedUnitValuation c
  have hMBound : 0 < max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) :=
    lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 0)))
  have hUnitLt3 : S.projectedUnitValuation (octicDifference c) < max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 := by
    refine hdNonneg.trans_lt ?_
    calc S.projectedUnitValuation 4 * max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8
        < 1 * max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 := mul_lt_mul_of_pos_right hForty (pow_pos hMBound 8)
      _ = _ := one_mul _
  have hOneLeF : ∀ d, S.w d (c 2) = S.w d (c 3) ∧ S.w d (c 1) ≤ S.w d (c 3) ∧
      S.w d (c 0) ≤ S.w d (c 3) := by
    by_cases hA : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < n746359 S.projectedUnitValuation c
    · rw [hnLarge2] at hA
      have hlt : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) := by
        rcases lt_max_iff.mp hA with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have hPP23Eq : S.projectedUnitValuation (c 2) = S.projectedUnitValuation (c 3) := valuation_power_difference_bound S.projectedUnitValuation (c 2) (c 3) (by
        rw [← hBNe5]; exact hUnitLt3.trans (pow_lt_pow_left₀ hlt zero_le' (by norm_num)))
      rw [hPP23Eq, max_self] at hlt
      have hThreePLeOne : 0 < S.projectedUnitValuation (c 3) := lt_of_le_of_lt zero_le' hlt
      have hrZeroCond : S.projectedUnitValuation (c 0 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ hThreePLeOne]; exact (le_max_left _ _).trans_lt hlt
      have r1 : S.projectedUnitValuation (c 1 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ hThreePLeOne]; exact (le_max_right _ _).trans_lt hlt
      intro d
      have hThree2 : 0 < S.w d (c 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 3))
      have d0 := derivation_order_estimate2 S hrZeroCond d
      have d1 := derivation_order_estimate2 S r1 d
      rw [map_div₀, div_lt_one₀ hThree2] at d0 d1
      have hb : S.w d (c 2 ^ 8 - c 3 ^ 8) < max (S.w d (c 2)) (S.w d (c 3)) ^ 8 := by
        rw [← hBNe5]
        calc S.w d (octicDifference c) ≤ max (S.w d (c 0 ^ 8)) (S.w d (c 1 ^ 8)) := Valuation.map_sub _ _ _
          _ < S.w d (c 3) ^ 8 := by
            rw [map_pow, map_pow]
            exact max_lt (pow_lt_pow_left₀ d0 zero_le' (by norm_num))
              (pow_lt_pow_left₀ d1 zero_le' (by norm_num))
          _ ≤ _ := pow_le_pow_left₀ zero_le' (le_max_right _ _) 8
      exact ⟨valuation_power_difference_bound (S.w d) _ _ hb, d1.le, d0.le⟩
    · have hProdLe : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = n746359 S.projectedUnitValuation c :=
        le_antisymm (by rw [hnLarge2]; exact le_max_left _ _) (not_lt.mp hA)
      have hMaxNe2 : 0 < n746359 S.projectedUnitValuation c := hProdLe ▸ hMBound
      have hRatioSwapOne : ¬ e721402 S.projectedUnitValuation c < 1 := by unfold e721402; rw [div_lt_one₀ hMaxNe2]; exact hA
      have hBallMem := hR
      unfold IsAdmissibleBlock at hBallMem
      rw [if_neg hRatioSwapOne] at hBallMem
      have hac := hBallMem.1
      rw [(derivation_selected_quad_scale D S.projectedUnitValuation c).2.2.2, div_eq_one_iff_eq hMaxNe2.ne'] at hac
      have hPP23Eq : S.projectedUnitValuation (c 2) = S.projectedUnitValuation (c 3) := valuation_power_difference_bound S.projectedUnitValuation (c 2) (c 3) (by
        rw [← hBNe5, hac, ← hProdLe]; exact hUnitLt3)
      have hAllEq : ∀ k, S.projectedUnitValuation (c k) = n746359 S.projectedUnitValuation c := by
        intro k
        rw [hC0EqC1, max_self] at hProdLe
        rw [hPP23Eq, max_self] at hac
        fin_cases k
        · exact hC0EqC1.trans hProdLe
        · exact hProdLe
        · exact hPP23Eq.trans hac
        · exact hac
      obtain ⟨-, hVSpec3, hvAux7, -⟩ := derivation_selected_quad_eq D S.projectedUnitValuation a hz' hDz (i, s)
      rw [← hcEq] at hVSpec3 hvAux7
      have ha : ∀ k, S.projectedUnitValuation (a k) = n746359 S.projectedUnitValuation a := by
        intro k; obtain ⟨k', hk'⟩ := hVSpec3 k; rw [hk', hAllEq, hvAux7]
      have hUnfold := hM
      unfold HasNonconstantReduction at hUnfold
      push_neg at hUnfold
      intro d
      have hj : ∀ j, S.w d (a j) = S.w d (a 0) := by
        intro j
        obtain ⟨k, hk⟩ := hUnfold 0 j (ha 0)
        have ha0 : S.projectedUnitValuation (a 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
        have hq : S.projectedUnitValuation (a j / a 0) = 1 := by
          rw [map_div₀, ha j, ← ha 0]; exact div_self ha0
        have hkBound5 : S.projectedUnitValuation (algebraMap K F k) = 1 := by
          rw [← hq]
          exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hq]; exact hk)
        have projHeight_factorial : S.w d (algebraMap K F k) = 1 := by rw [derivation_order_at_prime S d k, hkBound5]
        have hd := derivation_order_estimate2 S hk d
        have e : S.w d (a j / a 0) = 1 := by
          rw [← projHeight_factorial]; exact Valuation.map_eq_of_sub_lt _ (by rw [projHeight_factorial]; exact hd)
        rwa [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hs.ne 0))] at e
      obtain ⟨hw1, -, -, -⟩ := derivation_selected_quad_eq D (S.w d) a hz' hDz (i, s)
      rw [← hcEq] at hw1
      have hcd : ∀ k, S.w d (c k) = S.w d (a 0) := by
        intro k; obtain ⟨k', hk'⟩ := hw1 k; rw [hk', hj]
      exact ⟨(hcd 2).trans (hcd 3).symm, ((hcd 1).trans (hcd 3).symm).le,
        ((hcd 0).trans (hcd 3).symm).le⟩
  have hMainBound : ∀ d, S.w d (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 →
      X ^ 2 ≤ p531163 D (S.w d) c ∧ p531163 D (S.w d) c ≤ selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ ∧
      (X ^ 2 = p531163 D (S.w d) c → X = S.w d 2 * (f670928 D (S.w d) c * e721402 (S.w d) c) ^ 2 *
        (S.w d (octicDifference c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8))) ∧
      pairMaxRatio (S.w d) c = e721402 (S.w d) c := by
    intro d hle
    obtain ⟨hCombo23Lt, f1, hAtZero3⟩ := hOneLeF d
    have hb := (hSumRatioBound (S.w d)).mp hle
    have hCardLog := valuation_four_lt_one (S.w d) (derivation_value_comparison S d)
    have zmod2_eq_zero_or_one : S.w d (c 0) = S.w d (c 1) := quad_norm_of_coordinate_comparison (S.w d) c hc0 hCardLog
      (hb.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' (le_max_right _ _) 8) _))
    obtain ⟨hnA, hem, hFourK, hMapLe, heq2⟩ :=
      derivation_selection_orientation D (S.w d) c hc0 hTwoNe2 hbe hLabelBound zmod2_eq_zero_or_one hCombo23Lt f1 hb
    rw [hE d] at hMapLe heq2
    refine ⟨hMapLe, ?_, heq2, by rw [hFourK, hem]⟩
    obtain ⟨s', hR'⟩ : ∃ s', IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ (i, s')) :=
      ((hCAux7 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
    have hx := ((exists_frame_of_choice hCBound S a ζ hz' hs d (i, s')).2 hR').1
    have hz2 : p531163 D (S.w d) (selectedColumn a ζ (i, s')) ≤ selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ := by
      rw [hx]; unfold primaryBoundSquared; exact le_max_of_le_left (le_max_right _ _)
    by_cases hss : s' = s
    · rw [hss] at hz2; exact hz2
    · rw [selected_quad_change_orientation a ζ i s s' hss, ← hcEq] at hR' hz2
      obtain ⟨hA', hScaleEstimate13, -, hNorm4⟩ := derivation_selected_quad_scale D (S.w d) c
      have hRatioSwapOne : e721402 (S.w d) (swapPairs3 c) = 1 := by
        rw [hNorm4, hnA, hCombo23Lt, max_self, div_self ((Valuation.ne_zero_iff _).mpr (hc0 3))]
      unfold IsAdmissibleBlock at hR'
      rw [if_neg (by rw [hRatioSwapOne]; exact lt_irrefl 1)] at hR'
      have hcc : swapPairs3 (swapPairs3 c) = c := by funext k; fin_cases k <;> rfl
      have hRatioOne2 : e721402 (S.w d) c = 1 := by rw [← hcc]; exact hR'.1
      have hp : p531163 D (S.w d) (swapPairs3 c) = p531163 D (S.w d) c := by
        unfold p531163 o097893; rw [hScaleEstimate13, hA', hUnitB2, hRatioSwapOne, hRatioOne2]
      rw [hp] at hz2; exact hz2
  have hNonzero : octicDifference c / (4 * c 1 ^ 8) ≠ 0 :=
    div_ne_zero hbe (mul_ne_zero hFourNeZero (pow_ne_zero _ (hc0 1)))
  have imported_bound_spec : ∀ d, S.w d (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
    rcases hhValAux.lt_or_eq with hlt | heq
    · exact fun d => (derivation_order_estimate2 S hlt d).le
    · have hnd : ∀ d, S.w d (octicDifference c / (4 * c 1 ^ 8)) ≠ 0 :=
        fun d => (Valuation.ne_zero_iff _).mpr hNonzero
      have hnBase : S.projectedUnitValuation (octicDifference c / (4 * c 1 ^ 8)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hNonzero
      have reduction_main2 : ∀ d, secondaryOrder (S.w d (octicDifference c / (4 * c 1 ^ 8))) ≤ 0 := by
        intro d
        by_contra hpos
        push_neg at hpos
        have hle : S.w d (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
          rw [← heq]
          exact (le_iff_valuation_order_ge_of_dim_eq (hnd d) hnBase (S.size d _)).mpr (by rw [S.real2]; exact hpos.le)
        obtain ⟨p1, p2, hStep16, hSucc⟩ := hMainBound d hle
        have hx : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ = X ^ 2 := le_antisymm (ht.1.2.2.2 d) (p1.trans p2)
        have hY := hStep16 (le_antisymm p1 (p2.trans hx.le))
        have hT := hMLe d hx
        obtain ⟨-, -, -, hFDef5⟩ := derivation_selected_quad_eq D (S.w d) a hz' hDz (i, s)
        rw [← hcEq] at hFDef5
        have hDegScale : pairMaxRatio (S.w d) (reorderCoordinates ζ i a) = pairMaxRatio (S.w d) c :=
          (derivation_selected_quad_comparison D (S.w d) (reorderCoordinates ζ i a) s).symm
        rw [hDegScale, ← hFDef5, hSucc, mul_comm] at hT
        have hFourSq : S.w d 4 = S.w d 2 ^ 2 := by rw [← map_pow]; norm_num
        have hHtBound : S.w d (octicDifference c / (4 * c 1 ^ 8)) =
            S.w d (octicDifference c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8) := by
          rw [map_div₀, map_mul, map_pow, hFourSq]
        rw [← hHtBound] at hY
        have hX' := hXZero
        rw [hY] at hX'
        have hA1 := left_ne_zero_of_mul hX'
        have hW := right_ne_zero_of_mul hX'
        have hWeightAux4 := left_ne_zero_of_mul hA1
        have hFNe2 := right_ne_zero_of_mul hA1
        have hMLe2 : f670928 D (S.w d) c * e721402 (S.w d) c ≠ 0 := fun h0 => hFNe2 (by rw [h0]; simp)
        have e := congrArg secondaryOrder hY
        rw [valuation_order_mul12 hA1 hW, valuation_order_mul12 hWeightAux4 hFNe2,
          valuation_order_pow11 hMLe2] at e
        have three_le_two_pow_I_one : secondaryOrder (S.w d 2) = 0 := by
          have h := S.const d 2
          rwa [map_ofNat] at h
        push_cast at e
        linarith
      have hZero : ∀ d, secondaryOrder (S.w d (octicDifference c / (4 * c 1 ^ 8))) = 0 := by
        have hinv := derivation_bound_at_prime S (octicDifference c / (4 * c 1 ^ 8))⁻¹ (fun d => by
          rw [map_inv₀, valuation_order_inv8 (hnd d)]; linarith [reduction_main2 d])
        intro d
        have h := hinv d
        rw [map_inv₀, valuation_order_inv8 (hnd d)] at h
        linarith
      intro d
      exact (eq_of_dim_eq_of_valuation_order_eq7 (hnd d) hnBase (S.size d _) (by rw [hZero d, S.real2])).trans_le hhValAux
  intro d
  obtain ⟨p1, p2, -⟩ := hMainBound d (imported_bound_spec d)
  exact p1.trans p2

def eraseLexOrder2 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    show toLex ((ofLex x).1 + (ofLex y).1, (0 : ℤ)) =
      toLex ((ofLex x).1, 0) + toLex ((ofLex y).1, 0)
    rfl

def coarsenValue : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative eraseLexOrder2)

theorem coarsen_value_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    coarsenValue (x : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem coarsen_value_monotone : Monotone coarsenValue := by
  intro x y h
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [coarsen_value_coe, coarsen_value_coe, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [WithZero.coe_le_coe] at h
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  rw [Prod.Lex.toLex_le_toLex]
  rcases h1.lt_or_eq with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_rfl⟩

theorem dim_coarsen_value (γ : Γ) : size2 (coarsenValue γ) = size2 γ := by
  rcases eq_or_ne γ 0 with h | h
  · rw [h, map_zero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [coarsen_value_coe]
  simp [size2]

theorem coarsen_value_eq_of_dim_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ') :
    coarsenValue γ = coarsenValue γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [coarsen_value_coe, coarsen_value_coe, hl]

theorem coarsen_value_lt_of_dim_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  rw [eq_coe_of_add_dim_neg_valuation_order h, eq_coe_of_add_dim_neg_valuation_order h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem dim_and_valuation_order_one : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  constructor <;> simp [size2, secondaryOrder] <;> rfl

theorem quad_norm_coarsen {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    n746359 (v.map coarsenValue coarsen_value_monotone) b = coarsenValue (n746359 v b) := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ coarsen_value_monotone (map_zero _)]
  rfl

theorem quad_condition_coarsen {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    pairMaxRatio (v.map coarsenValue coarsen_value_monotone) b = coarsenValue (pairMaxRatio v b) := by
  unfold pairMaxRatio
  rw [map_div₀, coarsen_value_monotone.map_min, coarsen_value_monotone.map_max,
    coarsen_value_monotone.map_max, quad_norm_coarsen]
  rfl

theorem derivation_coarsen {K F : Type} [Field F] [Field K] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (b : Fin 4 → F) :
    f670928 D (v.map coarsenValue coarsen_value_monotone) b = coarsenValue (f670928 D v b) := by
  unfold f670928
  rw [map_div₀, map_pow, quad_norm_coarsen,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ coarsen_value_monotone (map_zero _)]
  rfl

theorem derivation_coarsen_at_prime {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (d : S.Dir) :
    (S.w d).map coarsenValue coarsen_value_monotone =
      S.projectedUnitValuation.map coarsenValue coarsen_value_monotone := by
  refine Valuation.ext fun x => ?_
  rw [Valuation.map_apply, Valuation.map_apply]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  exact coarsen_value_eq_of_dim_eq ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hx)
    (S.size d x)

theorem derivation_coarsen_bound_at_prime {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (d : S.Dir) (x : F) (h : S.projectedUnitValuation x < 1) : S.w d x < 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have h0 : S.projectedUnitValuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl : size2 (S.projectedUnitValuation x) < 0 := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases hc.lt_or_eq with hc | hc
    · have := coarsen_value_lt_of_dim_lt one_ne_zero h0 (dim_and_valuation_order_one.1 ▸ hc)
      exact absurd h (not_lt.mpr this.le)
    · have := (le_iff_valuation_order_ge_of_dim_eq one_ne_zero h0 (dim_and_valuation_order_one.1.trans hc)).mpr
        (by rw [S.real2, dim_and_valuation_order_one.2])
      exact absurd h (not_lt.mpr this)
  exact coarsen_value_lt_of_dim_lt hd one_ne_zero
    (by rw [S.size, dim_and_valuation_order_one.1]; exact hl)

theorem valuation_eighth_root_of_unity {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have hMulLe33 : v ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem quad_norm_selection_bound {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    n746359 v b = max (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert, max_assoc]

theorem eighth_root_valuation_bound {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1)
    (i : Fin 3)
    (a : Fin 4 → F) : n746359 v (reorderCoordinates ζ i a) = n746359 v a := by
  have hu := valuation_eighth_root_of_unity v ζ hz
  rw [quad_norm_selection_bound, quad_norm_selection_bound]
  fin_cases i <;> simp [reorderCoordinates, hu] <;> simp only [max_comm, max_left_comm]

theorem quad_condition_selection {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    pairMaxRatio v b = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) / n746359 v b ^ 2 := by
  unfold pairMaxRatio
  rw [quad_norm_selection_bound]
  set x := max (v (b 0)) (v (b 1))
  set y := max (v (b 2)) (v (b 3))
  rcases eq_or_ne (max x y) 0 with h0 | h0
  · have hx : x = 0 := le_antisymm (h0 ▸ le_max_left x y) zero_le
    have hy : y = 0 := le_antisymm (h0 ▸ le_max_right x y) zero_le
    simp [hx, hy]
  rw [← min_mul_max x y, sq, ← div_div, mul_div_assoc, div_self h0, mul_one]

theorem frame_reduction_of_coarsening (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hEvent : o097893 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (e721402 (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (e721402 (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X))
    (hM : ¬ HasNonconstantReduction S a)
    (hMLe : ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a) * f670928 D (S.w d) a))
    (hx : ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2) :
    ∀ d, secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a) * f670928 D (S.w d) a) = 0 := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  set b := reorderCoordinates (algebraMap K F z) i a with hbDef
  have hsb : NondegenerateSolution D b := by
    have := (hCBound K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) S.small S.alpha_grade_zero_projection hz' hs (i, false)).1
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  have hnA : ∀ v : Valuation F Γ, n746359 v b = n746359 v a := fun v =>
    eighth_root_valuation_bound v _ hz' i a
  obtain ⟨i0, -, hiBound3⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.projectedUnitValuation (a k))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  obtain ⟨j, hj0, hj⟩ : ∃ j, S.projectedUnitValuation (b j) = max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) ∧
      ∀ v : Valuation F Γ, v (b j) ≤ max (v (b 0)) (v (b 1)) := by
    rcases le_total (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨0, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  obtain ⟨k, hkReal, hk⟩ : ∃ k, S.projectedUnitValuation (b k) = max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) ∧
      ∀ v : Valuation F Γ, v (b k) ≤ max (v (b 2)) (v (b 3)) := by
    rcases le_total (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have hMAux4 : ∀ d, n746359 (S.w d) a = S.w d (a i0) := by
    intro d
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.le_sup (f := fun k => S.w d (a k))
      (Finset.mem_univ i0))
    have hNonzero : a i0 ≠ 0 := hs.ne i0
    obtain ⟨κ, hκ⟩ : ∃ κ : K, S.projectedUnitValuation (a l / a i0 - algebraMap K F κ) < 1 := by
      by_contra hc
      exact hM ⟨i0, l, hiBound3.symm, fun c h => hc ⟨c, h⟩⟩
    have hy0 : S.projectedUnitValuation (a l / a i0) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hNonzero)),
        ← hiBound3]
      exact Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ l)
    have hKappaPos : S.projectedUnitValuation (algebraMap K F κ) ≤ 1 := by
      have e : algebraMap K F κ = a l / a i0 - (a l / a i0 - algebraMap K F κ) := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hy0 hκ.le)
    have hyStep : S.w d (a l / a i0) ≤ 1 := by
      have e : a l / a i0 = (a l / a i0 - algebraMap K F κ) + algebraMap K F κ := by ring
      rw [e]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (derivation_coarsen_bound_at_prime S d _ hκ).le (by rw [derivation_order_at_prime S d κ]; exact hKappaPos))
    have e : a l = a l / a i0 * a i0 := (div_mul_cancel₀ _ hNonzero).symm
    show S.w d (a l) ≤ S.w d (a i0)
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hyStep
  have hnNonneg : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a i0) := hiBound3
  have hComboNe3 : derivativeBracket D a q.1 q.2 ≠ 0 := by
    have h1 : S.projectedUnitValuation (derivativeBracket D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.exists_nondegenerate_index 0 1 (by decide))
    have h2 : S.projectedUnitValuation (derivativeBracket D a 0 1) ≤ S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4))
    intro h
    rw [h, map_zero] at h2
    exact h1 (le_antisymm h2 zero_le)
  set g := b j * b k * derivativeBracket D a q.1 q.2 / a i0 ^ 4 with hgDef
  have hgne : g ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (hsb.ne j) (hsb.ne k)) hComboNe3) (pow_ne_zero _ (hs.ne i0))
  have hP : ∀ v : Valuation F Γ, n746359 v a = v (a i0) →
      pairMaxRatio v b * f670928 D v a = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) *
        (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D a q.1 q.2)) / v (a i0) ^ 4 := by
    intro v hWitness
    rw [quad_condition_selection, f670928, hnA, hWitness, div_mul_div_comm, ← pow_add]
  have hg : ∀ v : Valuation F Γ,
      v g = v (b j) * v (b k) * v (derivativeBracket D a q.1 q.2) / v (a i0) ^ 4 := by
    intro v
    simp only [hgDef, map_div₀, map_mul, map_pow]
  have hg0 : S.projectedUnitValuation g = pairMaxRatio S.projectedUnitValuation b * f670928 D S.projectedUnitValuation a := by
    rw [hP S.projectedUnitValuation hnNonneg, hg, hj0, hkReal, hq]
  have hgd : ∀ d, S.w d g ≤ pairMaxRatio (S.w d) b * f670928 D (S.w d) a := by
    intro d
    rw [hP (S.w d) (hMAux4 d), hg]
    apply div_le_div_of_nonneg_right _ zero_le
    exact mul_le_mul' (mul_le_mul' (hj _) (hk _))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2)) (Finset.mem_univ q))
  have hlg : ∀ d, size2 (pairMaxRatio (S.w d) b * f670928 D (S.w d) a) = size2 (S.w d g) := by
    intro d
    have hfl : coarsenValue (pairMaxRatio (S.w d) b * f670928 D (S.w d) a) =
        coarsenValue (pairMaxRatio S.projectedUnitValuation b * f670928 D S.projectedUnitValuation a) := by
      rw [map_mul, map_mul, ← quad_condition_coarsen, ← quad_condition_coarsen, ← derivation_coarsen,
        ← derivation_coarsen, derivation_coarsen_at_prime]
    calc size2 (pairMaxRatio (S.w d) b * f670928 D (S.w d) a)
        = size2 (coarsenValue (pairMaxRatio (S.w d) b * f670928 D (S.w d) a)) := (dim_coarsen_value _).symm
      _ = size2 (coarsenValue (pairMaxRatio S.projectedUnitValuation b * f670928 D S.projectedUnitValuation a)) := by rw [hfl]
      _ = size2 (S.projectedUnitValuation g) := by rw [dim_coarsen_value, hg0]
      _ = size2 (S.w d g) := (S.size d g).symm
  have reduction_main2 : ∀ d, secondaryOrder (pairMaxRatio (S.w d) b * f670928 D (S.w d) a) ≤ secondaryOrder (S.w d g) := by
    intro d
    have hGauge : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgne
    have hNatDegEq : pairMaxRatio (S.w d) b * f670928 D (S.w d) a ≠ 0 := fun h =>
      hGauge (le_antisymm (h ▸ hgd d) zero_le)
    exact (le_iff_valuation_order_ge_of_dim_eq hGauge hNatDegEq (hlg d).symm).mp (hgd d)
  have hnn : ∀ d, 0 ≤ secondaryOrder (S.w d g) := fun d => le_trans (hMLe d (hx d)) (reduction_main2 d)
  intro d
  exact le_antisymm (derivation_bound_at_prime S g hnn d ▸ reduction_main2 d) (hMLe d (hx d))

end frame_reduction_non_full_dichotomy

theorem frame_reduction_non_full_dichotomy : Hypotheses2 NonFullDichotomy := by
  intro hHeightEstimates hCBound hCAux7 K F _ _ _ _ _ D S a z X hz hs ht i hDataZ hF
  obtain ⟨s, hR, h2, hN⟩ := id hDataZ
  have hA := frame_reduction_non_full_dichotomy.dyadic_frame_reduction hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN
  have hB := frame_reduction_non_full_dichotomy.frame_reduction_of_error_bounds hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN
  have hpos := frame_reduction_non_full_dichotomy.normalized_derivation_scale_eq D S.projectedUnitValuation S.δ0 _ X h2 hA hB.1 hB.2
  have hEvent := frame_reduction_non_full_dichotomy.normalized_frame_reduction hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos
  have hS0 := frame_reduction_non_full_dichotomy.frame_reduction_of_power_bounds hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hpos hEvent
  have hreg := (lt_or_eq_of_le hEvent).elim
    (fun hlt => frame_reduction_non_full_dichotomy.frame_reduction_of_orientation hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hEvent hS0 hlt)
    (fun heq => frame_reduction_non_full_dichotomy.ratio_defect_frame_reduction hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hEvent hS0 heq)
  have hM := frame_reduction_non_full_dichotomy.frame_reduction_of_pair_comparison hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hEvent hS0 hreg
  refine ⟨hM, frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN, fun hMLe => ?_⟩
  have hx : ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := fun d =>
    le_antisymm (ht.1.2.2.2 d)
      (frame_reduction_non_full_dichotomy.frame_reduction_of_selected_quad hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hEvent hS0 hreg hM hMLe d)
  exact fun d => ⟨hx d,
    frame_reduction_non_full_dichotomy.frame_reduction_of_coarsening hHeightEstimates hCBound hCAux7 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hEvent hS0 hreg hM hMLe hx d⟩

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
