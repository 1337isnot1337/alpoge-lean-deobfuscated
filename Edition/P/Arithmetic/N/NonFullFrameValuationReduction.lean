/- Reading edition
Combines lexicographic valuation comparisons, estimates for derivations and symmetries of
four coordinates to establish the frame reduction for the non-full dichotomy.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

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

theorem exists_frame_of_choice (choice4 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : F)
    (hz : ζ ^ 8 = -1) (hs : NondegenerateSolution D a) (d : S.Dir) (q : Fin 3 × Bool) :
    NondegenerateSolution D (selectedColumn a ζ q) ∧ (IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ q) →
      selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ = primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a ζ q) ∧
      selectedSecondaryBound D (S.w d) (S.δ d) a ζ = secondaryBound D (S.w d) (S.δ d) (selectedColumn a ζ q) ∧
      ∀ q', IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ q') → q'.1 = q.1) :=
  choice4 K F D (S.w d) (S.δ d) a ζ (derivation_value_comparison S d) (S.ap d) hz hs q

theorem derivation_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ} (hDataZ : AdmissiblePairBounds D w δ b X)
    (hF : ¬ ValuationAdmissibility D w δ b X) : normalizedOcticDifference w b ≠ pairMaxRatio w b ^ 8 ∧ w (weightedSymbol D δ b) ≠ X :=
  ⟨fun h => hF ⟨hDataZ, Or.inl h⟩, fun h => hF ⟨hDataZ, Or.inr h⟩⟩

def derivationScale {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (derivativeBracket D c 1 0 / (c 0 * c 1)) * (c 0 / c 1) ^ 8 * (c 1 / c 3) ^ 4

def normalizedDerivationScale {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (derivativeBracket D c 3 2 / (c 2 * c 3)) * (c 2 / c 3) ^ 8 / (c 1 / c 3) ^ 4

theorem normalized_derivation_scale_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h2 : primaryBoundSquared D w δ c = X ^ 2)
    (hA : (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 < X ^ 2) (hnb : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8)
    (hE : w (weightedSymbol D δ c) ^ 2 < X ^ 2) : octicPairingBoundTerm D w c = X ^ 2 := by
  unfold primaryBoundSquared at h2
  rw [ite_cond_eq_true _ _ (eq_true hnb)] at h2
  have hle : octicPairingBoundTerm D w c ≤ X ^ 2 := by
    rw [← h2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases lt_or_ge (octicPairingBoundTerm D w c) (X ^ 2) with hlt | hNotLt13
  · have h := max_lt (max_lt hA hlt) hE
    rw [h2] at h
    exact absurd h (lt_irrefl _)
  · exact le_antisymm hle hNotLt13

theorem lt_of_le_small_mul {t t2 X : Γ} (h2 : t2 < 1) (hX : X ≠ 0) (ht : t ≤ t2 * X) :
    t ^ 2 < X ^ 2 := by
  have h1 : t2 * X < X := by
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
    simpa using this
  exact pow_lt_pow_left₀ (lt_of_le_of_lt ht h1) zero_le two_ne_zero

theorem derivation_scale_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hd : primaryBoundSquared D w δ c ≤ (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2) :
    secondaryBound D w δ c = normalizedBracketPairMax D w c * normalizedBracketSup D w c := by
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
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (translationBound : DyadicOcticApproximationBounds)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1)
    (hw : w (B ^ 8 - 1) < 1) :
    w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b)) ≤
      w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) := by
  rw [derivation_bound_char_zero D δ B b hB hb h1, Valuation.map_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_right
    ((translationBound K F w δ h2 hap).2 B (dyadic_bound_for_b w B h2 hw)) _)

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
    w (scaledDeletedRowMinor D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaledDeletedRowMinor D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have hErr6 := derivation_error_bound2 D (c 2) (c 3) h2 h3
  have dC13 := derivation_error_bound2 D (c 1) (c 3) h1 h3
  have dA := derivation_error_bound2 D (c 0) (c 1) h0 h1
  have eB := approximation_value_bound w δ hap (c 2) (c 3) h2 h3
  have eC13 := approximation_value_bound w δ hap (c 1) (c 3) h1 h3
  have eA := approximation_value_bound w δ hap (c 0) (c 1) h0 h1
  have hB : c 2 / c 3 ≠ 0 := div_ne_zero h2 h3
  have hb : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have hDQuot23 : D (c 2 / c 3) = c 2 / c 3 * (D (c 2) / c 2 - D (c 3) / c 3) := by
    rw [← hErr6]; field_simp
  have hDQuot13 : D (c 1 / c 3) = c 1 / c 3 * (D (c 1) / c 1 - D (c 3) / c 3) := by
    rw [← dC13]; field_simp
  have hDQuot01 : D (c 0 / c 1) = c 0 / c 1 * (D (c 0) / c 0 - D (c 1) / c 1) := by
    rw [← dA]; field_simp
  constructor
  · have e : scaledDeletedRowMinor D δ c 0 = c 1 * c 2 * c 3 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 2) / c 2 - δ (c 3) / c 3 -
          δ (c 2 / c 3) / (c 2 / c 3)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 2 / c 3) / (c 2 / c 3)))) := by
      unfold scaledDeletedRowMinor deletedRowDerivativeMinor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [hDQuot23, hDQuot13]
      generalize δ (c 2 / c 3) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, map_mul]
    exact mul_le_mul_right (valuation_bound_of_two_errors w _ _ _ _ _ eB eC13) _
  · have e : scaledDeletedRowMinor D δ c 2 = -(c 0 * c 1 * c 3 * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 0) / c 0 - δ (c 1) / c 1 -
          δ (c 0 / c 1) / (c 0 / c 1)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 0 / c 1) / (c 0 / c 1))))) := by
      unfold scaledDeletedRowMinor deletedRowDerivativeMinor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [hDQuot01, hDQuot13]
      generalize δ (c 0 / c 1) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_mul_right (valuation_bound_of_two_errors w _ _ _ _ _ eA eC13) _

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
    (hCoordBound20 : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (scaledDeletedRowMinor D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaledDeletedRowMinor D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hc : ∀ k, w (c k) = maxCoordValuation w c) (hnb : normalizedOcticDifference w c < 1)
    (hla : w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2) :
    (normalizedBracketSup D w c * normalizedCubicMinor D w δ c 0) ^ 2 ≤
      max (max (w (weightedSymbol D δ c) ^ 2) (octicPairingBoundTerm D w c)) ((w 2 * normalizedBracketSup D w c ^ 2) ^ 2) := by
  have hNonzero := hs.ne
  have hMaxNe10 : maxCoordValuation w c ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hMaxPowPos : ∀ n : ℕ, 0 < maxCoordValuation w c ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n hMaxNe10)
  have hem : firstPairMaxRatio w c = 1 := by rw [firstPairMaxRatio, hc 0, hc 1, max_self, div_self hMaxNe10]
  have hsup : ∀ i j, w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    intro i j
    rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNe10)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hLogDerivRatio2 : ∀ i j, w (D (c i / c j) / (c i / c j)) = w (derivativeBracket D c j i) / maxCoordValuation w c ^ 2 := by
    intro i j
    rw [derivation_max_bound D c hNonzero, map_div₀, map_mul, hc i, hc j, ← sq]
  have h31 : derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 := by simp only [derivativeBracket]; ring
  have hdb : w (D (c 1 / c 3) / (c 1 / c 3)) = normalizedBracketSup D w c := by
    rw [hLogDerivRatio2, h31, Valuation.map_neg, hla, mul_div_cancel_right₀ _ (pow_ne_zero 2 hMaxNe10)]
  have hLogDerivLe : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ normalizedBracketSup D w c := by
    rw [hLogDerivRatio2, div_le_iff₀ (hMaxPowPos 2)]; exact hsup 3 2
  have hB1 : w (c 2 / c 3) = 1 := by rw [map_div₀, hc 2, hc 3, div_self hMaxNe10]
  have hb1 : w (c 1 / c 3) = 1 := by rw [map_div₀, hc 1, hc 3, div_self hMaxNe10]
  have hB0 : c 2 / c 3 ≠ 0 := div_ne_zero (hNonzero 2) (hNonzero 3)
  have hRatioNe10 : c 1 / c 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hUnitBDiv : octicDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
    have e := hs.eq
    rw [div_pow, div_sub_one (pow_ne_zero 8 (hNonzero 3))]
    unfold octicDifference
    congr 1
    linear_combination e
  have hDiffNe8 : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hUnitRatioEq : w ((c 2 / c 3) ^ 8 - 1) = normalizedOcticDifference w c := by
    rw [← hUnitBDiv, map_div₀, map_pow, hc 3]; rfl
  have hPow8Ne : (c 2 / c 3) ^ 8 ≠ 1 := by
    intro h
    apply hDiffNe8
    have h0 : octicDifference c / c 3 ^ 8 = 0 := by rw [hUnitBDiv, h, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 8 (hNonzero 3))
  have hy := hsym _ _ hB0 hRatioNe10 hPow8Ne (hUnitRatioEq ▸ hnb)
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
  have hwz : w (q * (D (c 1 / c 3) / (c 1 / c 3))) = w q * normalizedBracketSup D w c := by rw [map_mul, hdb]
  have hWyLe : w y ≤ max (w x) (max (w (q * (D (c 1 / c 3) / (c 1 / c 3))))
      (w (x - y - q * (D (c 1 / c 3) / (c 1 / c 3))))) := by
    set z := q * (D (c 1 / c 3) / (c 1 / c 3))
    have e : y = x - (x - y - z) - z := by ring
    have h1 := w.map_sub (x - (x - y - z)) z
    have h2 := w.map_sub x (x - y - z)
    rw [← e] at h1
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_right _ _)))) (le_max_of_le_right (le_max_left _ _)))
  have hSymbolVal2 : w (weightedSymbol D δ c) = normalizedBracketSup D w c * w x := by
    have e : weightedSymbol D δ c = lam D c * x * (c 3 ^ 4 / c 1 ^ 4) := by
      rw [weightedSymbol, hUnitBDiv, hx, ← hUnitBDiv]
      by_cases hTwoLt11 : (2 : F) = 0
      · simp [hTwoLt11]
      · field_simp [hNonzero 1, hNonzero 3]
    have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
      rw [lam, derivation_max_bound D c hNonzero]
    rw [e, map_mul, map_mul, hl, hdb, map_div₀, map_pow, map_pow, hc 1, hc 3,
      div_self (pow_ne_zero 4 hMaxNe10), mul_one]
  have hFourVal2 : w 4 = w 2 ^ 2 := by
    rw [sq, ← map_mul]; norm_num
  have hFourLeTwo : w 4 ≤ w 2 := by
    rw [hFourVal2, sq]; exact (mul_le_mul_of_nonneg_left h2.le zero_le).trans (mul_one _).le
  have hFourLeOne2 : w 4 ≤ 1 := hFourLeTwo.trans h2.le
  have hEightLe9 : w 8 ≤ w 2 := by
    have e : w 8 = w 2 * w 4 := by rw [← map_mul]; norm_num
    rw [e]; exact (mul_le_mul_of_nonneg_left hFourLeOne2 zero_le).trans (mul_one _).le
  have hLeOne2 : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 :=
    (w.map_sub _ _).trans (max_le (by rw [map_pow, hB1, one_pow]) w.map_one.le)
  have hWTwoLe : w (2 * ((c 2 / c 3) ^ 2 - 1)) ≤ w 2 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hLeOne2 zero_le).trans (mul_one _).le
  have hS : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) ≤
      max (w x) (max (w q * normalizedBracketSup D w c) (max (w 2 * normalizedBracketSup D w c) (normalizedOcticDifference w c * normalizedBracketSup D w c))) := by
    rw [← hwy]
    refine le_trans hWyLe (max_le (le_max_left _ _) (max_le ?_ ?_))
    · rw [hwz]; exact le_max_of_le_right (le_max_left _ _)
    · refine le_trans hy ?_
      have hm : max (w (2 * ((c 2 / c 3) ^ 2 - 1))) (max (w 4) (normalizedOcticDifference w c)) ≤ max (w 2) (normalizedOcticDifference w c) :=
        max_le (le_max_of_le_left hWTwoLe) (max_le (le_max_of_le_left hFourLeTwo) (le_max_right _ _))
      rcases le_max_iff.mp hm with h' | h'
      · calc _ ≤ normalizedBracketSup D w c * w 2 := mul_le_mul_of_nonneg_left h' zero_le
          _ = w 2 * normalizedBracketSup D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · calc _ ≤ normalizedBracketSup D w c * normalizedOcticDifference w c := mul_le_mul_of_nonneg_left h' zero_le
          _ = normalizedOcticDifference w c * normalizedBracketSup D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hmn : normalizedCubicMinor D w δ c 0 ≤ max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3))) (w 8 * normalizedBracketSup D w c) := by
    have hm := (hCoordBound20 c hNonzero).1
    rw [normalizedCubicMinor, div_le_iff₀ (hMaxPowPos 3)]
    calc w (scaledDeletedRowMinor D δ c 0) ≤ _ := hm
      _ = max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
          (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) *
          maxCoordValuation w c ^ 3 := by
        rw [map_mul, map_mul, hc 1, hc 2, hc 3, mul_comm]; congr 1; rw [pow_three, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (max_le_max le_rfl
          (mul_le_mul_of_nonneg_left (max_le hdb.le hLogDerivLe) zero_le)) zero_le
  have hmn' : normalizedCubicMinor D w δ c 0 ≤
      max (w x) (max (w q * normalizedBracketSup D w c) (max (w 2 * normalizedBracketSup D w c) (normalizedOcticDifference w c * normalizedBracketSup D w c))) :=
    hmn.trans (max_le hS (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (mul_le_mul_of_nonneg_right hEightLe9 zero_le)))))
  have hpos : octicPairingBoundTerm D w c = normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c ^ 2 / max (normalizedOcticDifference w c) (w 4) := by
    rw [octicPairingBoundTerm, hem]; simp only [one_pow, one_mul, mul_one]
  have hDefectNe : normalizedOcticDifference w c ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hDiffNe8) (pow_ne_zero 8 hMaxNe10)
  have hMaxPos : 0 < max (normalizedOcticDifference w c) (w 4) := lt_of_lt_of_le (zero_lt_iff.mpr hDefectNe) (le_max_left _ _)
  have hMaxLeOne : max (normalizedOcticDifference w c) (w 4) ≤ 1 := max_le hnb.le hFourLeOne2
  refine mul_le_of_le_max_four hmn' ?_ ?_ ?_ ?_
  · rw [← hSymbolVal2]; exact le_max_of_le_left (le_max_left _ _)
  · rcases le_or_gt (w q) (w 2) with hComboLt2 | hComboLt2
    · refine le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hComboLt2 zero_le) zero_le) 2) ?_
      refine le_max_of_le_right (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hWQ2 : w (q + 2) = w q := w.map_add_eq_of_lt_left hComboLt2
      have hqb : normalizedOcticDifference w c = w q ^ 2 := by
        rw [← hUnitRatioEq, show (c 2 / c 3) ^ 8 - 1 = q * (q + 2) by rw [hq]; ring, map_mul, hWQ2, sq]
      have h4 : w 4 < normalizedOcticDifference w c := by rw [hFourVal2, hqb]; exact pow_lt_pow_left₀ hComboLt2 zero_le two_ne_zero
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hpos, max_eq_left h4.le, hqb, eq_div_iff (pow_ne_zero 2 (zero_le.trans_lt hComboLt2).ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_right (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, le_div_iff₀ hMaxPos]
    calc _ ≤ (normalizedBracketSup D w c * (normalizedOcticDifference w c * normalizedBracketSup D w c)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hMaxLeOne zero_le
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
  have hBound2 := dyadic_approximation_bound w δ h2 hap (b ^ 4) (2 * b ^ 2 * (2 * b * δ b)) (by
    have e1 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [e1, Valuation.map_pow w (b ^ 2) 2]; exact s2)
  have e2 : (8 : F) * b ^ 7 * δ b = 2 * b ^ 4 * (2 * b ^ 2 * (2 * b * δ b)) := by ring
  have hValFactor : b ^ 8 = (b ^ 4) ^ 2 := by ring
  have hPowEq44 : w b ^ 8 = w (b ^ 4) ^ 2 := by rw [Valuation.map_pow, ← pow_mul]
  rw [hPowEq44, e2, hValFactor]
  exact hBound2

theorem derivation_dyadic_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (al b : F) (halNe : al ≠ 0) (hb : b ≠ 0) :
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
  have hValNe : w b ^ 8 * w al ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hb))
      ((Valuation.ne_zero_iff w).mpr halNe)
  rw [key, Valuation.map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_pow]
  apply mul_le_mul_left
  rw [div_div, div_le_iff₀ (zero_lt_iff.mpr hValNe)]
  exact hE

theorem combine_dyadic_scale_bounds {M L S normalizedCubicMinor Y p2 t2 hSqLt4 t8 a x termB2 termA2 : Γ}
    (hmn : normalizedCubicMinor ≤ M ^ 2 * max termA2 (t8 * max L termB2)) (hTermLe17 : termB2 ≤ L)
    (hsA : termA2 ≤ max S (L * max t2 (max a x))) (hMulLe33 : t8 ≤ t2) (hY : Y = M ^ 4 * L * S)
    (hp : hSqLt4 < a → p2 = (M * (M * L)) ^ 4 * a) (hx : x ≤ t2 ∨ a = x ^ 2) (ha : a ≤ 1)
    (h4 : hSqLt4 = t2 ^ 2) :
    (M * (M * L) * normalizedCubicMinor) ^ 2 ≤ max (max (Y ^ 2) p2) ((t2 * (M * (M * L)) ^ 2) ^ 2) := by
  have hX : max termA2 (t8 * max L termB2) ≤ max S (L * max t2 (max a x)) := by
    refine max_le hsA (le_trans ?_ (le_max_right _ _))
    rw [max_eq_left hTermLe17, mul_comm]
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
  have hASqLe : a ^ 2 ≤ a := by rw [pow_two]; exact mul_le_of_le_one_right' ha
  have hc : max t2 (max a x) ^ 2 ≤ t2 ^ 2 ∨ (hSqLt4 < a ∧ max t2 (max a x) ^ 2 ≤ a) := by
    rcases le_or_gt a hSqLt4 with hat | hat
    · left
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact le_trans hASqLe (h4 ▸ hat)
      · rcases hx with hx | hx
        · exact pow_le_pow_left₀ zero_le hx 2
        · rw [← hx]; exact h4 ▸ hat
    · right
      refine ⟨hat, ?_⟩
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      · exact (h4 ▸ hat).le
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact hASqLe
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
    have hValFactor : (t2 * (M * (M * L)) ^ 2) ^ 2 = (M * (M * L)) ^ 4 * t2 ^ 2 := by
      rw [mul_pow, mul_comm, ← pow_mul]
    rw [hValFactor]
    exact mul_le_mul_right h _
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hp hlt]
    exact mul_le_mul_right h _

theorem scale_bound_of_product_le {M L a hSqLt4 : Γ} (hM : M ≠ 0) (ha : a ≠ 0) (h : hSqLt4 ≤ a) :
    (M * L) ^ 4 * (M ^ 8 * a) ^ 2 / (M ^ 4 * max (M ^ 8 * a) (hSqLt4 * M ^ 8)) =
      (M * (M * L)) ^ 4 * a := by
  have hMaxEq3 : max (M ^ 8 * a) (hSqLt4 * M ^ 8) = M ^ 8 * a :=
    max_eq_left (by rw [mul_comm]; exact mul_le_mul_right h _)
  have hn : M ^ 8 * a ≠ 0 := mul_ne_zero (pow_ne_zero 8 hM) ha
  rw [hMaxEq3, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hM) hn)]
  have hPowSplit18 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
  rw [pow_two, hPowSplit18, mul_pow M (M * L)]
  generalize M ^ 4 = P
  generalize (M * L) ^ 4 = X
  simp only [mul_comm, mul_left_comm]

theorem frame_dyadic_scale_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (hCoordBound20 : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (scaledDeletedRowMinor D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaledDeletedRowMinor D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hCZeroLeOne : w (c 0) = w (c 1)) (hc2Max : w (c 2) = maxCoordValuation w c) (hc3 : w (c 3) = maxCoordValuation w c)
    (hnb : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8) (hpn : normalizedFirstMinor D w c ≤ firstPairMaxRatio w c * normalizedBracketSup D w c)
    (hla : w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2) :
    (firstPairMaxRatio w c * normalizedBracketSup D w c * normalizedCubicMinor D w δ c 2) ^ 2 ≤
      max (max (w (weightedSymbol D δ c) ^ 2) (octicPairingBoundTerm D w c)) ((w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2) := by
  have hNonzero := hs.ne
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hNonzero k)
  have hMaxNe10 : maxCoordValuation w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hMN : w (c 1) = firstPairMaxRatio w c * maxCoordValuation w c := by
    unfold firstPairMaxRatio; rw [hCZeroLeOne, max_self, div_mul_cancel₀ _ hMaxNe10]
  have hRatioNe12 : firstPairMaxRatio w c ≠ 0 := by intro h; apply hw 1; rw [hMN, h, zero_mul]
  have hTwoNe : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hTwoValNe5 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr hTwoNe
  have hRatioNe13 : c 0 / c 1 ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 1)
  have hRatioNe10 : c 1 / c 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hRatioPowNe : (c 0 / c 1) ^ 8 ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ (hNonzero 1))]; exact hs.off.1
  have hα0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hRatioPowNe
  have hbe : octicDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := hNonzero 1
    unfold octicDifference; field_simp; try ring
  have hβ : octicDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := hNonzero 1; have := hNonzero 3
    unfold octicDifference; field_simp; try ring
  have hLamEq9 : D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
    have := hNonzero 1; have := hNonzero 3
    unfold lam derivativeBracket; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have hLogDerivEq3 : D (c 0 / c 1) / (c 0 / c 1) = derivativeBracket D c 1 0 / (c 0 * c 1) := by
    have := hNonzero 0; have := hNonzero 1
    unfold derivativeBracket; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have hSymbolVal2 : weightedSymbol D δ c = (c 1 / c 3) ^ 4 * (D (c 1 / c 3) / (c 1 / c 3)) *
      (((c 0 / c 1) ^ 8 - 1) / 2 *
        symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)) := by
    unfold weightedSymbol
    rw [hβ, hLamEq9]
    generalize symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) = s
    generalize lam D c = l
    have := hNonzero 0; have := hNonzero 1; have := hNonzero 3
    unfold octicDifference; field_simp; try ring
  have hC31Ne : w (derivativeBracket D c 3 1) = w (derivativeBracket D c 1 3) := by
    rw [show derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 by unfold derivativeBracket; ring, Valuation.map_neg]
  have hComboSymm : w (derivativeBracket D c 1 0) = w (derivativeBracket D c 0 1) := by
    rw [show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by unfold derivativeBracket; ring, Valuation.map_neg]
  have hwb : w (c 1 / c 3) = firstPairMaxRatio w c := by
    rw [Valuation.map_div, hMN, hc3, mul_div_cancel_right₀ _ hMaxNe10]
  have hODecomp : normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    unfold normalizedOcticDifference
    rw [hbe, Valuation.map_mul, Valuation.map_pow, hMN, mul_pow, div_eq_iff (pow_ne_zero 8 hMaxNe10)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hSwapCoord2 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    rw [hODecomp] at hnb
    by_contra hc
    exact absurd hnb (not_lt.mpr (le_mul_of_one_le_right' (not_lt.mp hc)))
  have hFEq : normalizedBracketSup D w c = firstPairMaxRatio w c * w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [hLamEq9]; unfold lam
    rw [Valuation.map_div, Valuation.map_mul, hC31Ne, hla, hMN, hc3, ← mul_div_assoc, eq_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero hRatioNe12 hMaxNe10) hMaxNe10), pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hTermLe17 : w (D (c 0 / c 1) / (c 0 / c 1)) ≤ w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [hLogDerivEq3, Valuation.map_div, Valuation.map_mul, hComboSymm,
      div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero (hw 0) (hw 1)))]
    unfold normalizedFirstMinor at hpn
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hMaxNe10)), hFEq] at hpn
    refine le_trans hpn (le_of_eq ?_)
    rw [hCZeroLeOne, hMN, pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmn : normalizedCubicMinor D w δ c 2 ≤ firstPairMaxRatio w c ^ 2 * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
      (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
    unfold normalizedCubicMinor
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hMaxNe10))]
    refine le_trans (hCoordBound20 c hNonzero).2 (le_of_eq ?_)
    rw [Valuation.map_mul, Valuation.map_mul, hCZeroLeOne, hMN, hc3]
    simp only [pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hRatioOne3 : w (c 0 / c 1) = 1 := by rw [Valuation.map_div, hCZeroLeOne, div_self (hw 1)]
  have hRatioPowVal : w ((c 0 / c 1) ^ 8) = 1 := by rw [Valuation.map_pow, hRatioOne3, one_pow]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, pow_two]
  have h42 : w 4 ≤ w 2 := by rw [h4, pow_two]; exact mul_le_of_le_one_left' h2.le
  have hMulLe33 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    exact mul_le_of_le_one_right' (le_trans h42 h2.le)
  have hTwoBound8 : w (2 * ((c 0 / c 1) ^ 2 - 1)) ≤ w 2 := by
    rw [Valuation.map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le w ?_ ?_)
    · rw [Valuation.map_pow, hRatioOne3, one_pow]
    · rw [Valuation.map_one]
  have hx : w ((c 0 / c 1) ^ 4 - 1) ≤ w 2 ∨
      w ((c 0 / c 1) ^ 8 - 1) = w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    rcases le_or_gt (w ((c 0 / c 1) ^ 4 - 1)) (w 2) with h | h
    · exact Or.inl h
    · right
      have e : (c 0 / c 1) ^ 8 - 1 = ((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2) := by ring
      rw [e, Valuation.map_mul, Valuation.map_add_eq_of_lt_left w h, pow_two]
  have hsA := hsym (c 0 / c 1) (c 1 / c 3) hRatioNe13 hRatioNe10 hRatioPowNe hSwapCoord2
  have hMatched12 := derivation_dyadic_bound D w δ h2 hap ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3) hα0 hRatioNe10
  have hMaxEq13 : 4 * symbol D δ (c 0 / c 1) (c 1 / c 3) * (c 0 / c 1) ^ 8 =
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
    rw [e, hMaxEq13]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (le_max_left _ _) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, Valuation.map_div]
      calc w (A ^ 8 - 1) / w 2 * w (symbol D δ (b ^ 8 * (A ^ 8 - 1)) b
            - symbol D δ (A ^ 8 - 1) b) ≤ w (A ^ 8 - 1) / w 2 * (w 2 * L) :=
            mul_le_mul_right hMatched12 _
        _ = L * a := by rw [← mul_assoc, div_mul_cancel₀ _ hTwoValNe5, mul_comm]
        _ ≤ L * max (w 2) (max a x) :=
            mul_le_mul_right (le_trans (le_max_left _ _) (le_max_right _ _)) _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, mul_comm]
      exact mul_le_mul_right (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · refine le_trans hsA (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_right (max_le (le_trans hTwoBound8 (le_max_left _ _))
        (max_le (le_trans h42 (le_max_left _ _)) (le_trans (le_max_left a x) (le_max_right _ _)))) _
  have hY : w (weightedSymbol D δ c) = firstPairMaxRatio w c ^ 4 * L *
      w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b) := by
    rw [hSymbolVal2, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hwb]
  have hp : w 4 < a → octicPairingBoundTerm D w c = (firstPairMaxRatio w c * (firstPairMaxRatio w c * L)) ^ 4 * a := by
    intro hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    unfold octicPairingBoundTerm
    rw [hFEq, hODecomp]
    exact scale_bound_of_product_le hRatioNe12 ha0 hlt.le
  rw [hFEq]
  exact combine_dyadic_scale_bounds hmn hTermLe17 hG hMulLe33 hY hp hx hSwapCoord2.le h4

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
    (hc2Max : w (c 2) = maxCoordValuation w c) (hc3 : w (c 3) = maxCoordValuation w c) (hpn : normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c)
    (h23 : w (derivativeBracket D c 2 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2) :
    (w (c 0) ≤ w (c 1) → w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (derivativeBracket D c 0 2) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2) := by
  have hN : maxCoordValuation w c ≠ 0 := by rw [← hc2Max]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have hCoordLe : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hE : normalizedBracketSup D w c * maxCoordValuation w c ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) := by
    unfold normalizedBracketSup; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hP : normalizedFirstMinor D w c * maxCoordValuation w c ^ 2 = w (derivativeBracket D c 0 1) := by
    unfold normalizedFirstMinor; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hM : firstPairMaxRatio w c * maxCoordValuation w c = max (w (c 0)) (w (c 1)) := by
    unfold firstPairMaxRatio; exact div_mul_cancel₀ _ hN
  have hDigitLt : w (derivativeBracket D c 0 1) * maxCoordValuation w c <
      max (w (c 0)) (w (c 1)) * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) := by
    have h := mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 3 hN))
    rw [← hP, ← hM]
    calc normalizedFirstMinor D w c * maxCoordValuation w c ^ 2 * maxCoordValuation w c = normalizedFirstMinor D w c * maxCoordValuation w c ^ 3 := by
          rw [mul_assoc, show maxCoordValuation w c ^ 3 = maxCoordValuation w c ^ 2 * maxCoordValuation w c from pow_succ _ 2]
      _ < firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := h
      _ = firstPairMaxRatio w c * maxCoordValuation w c * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) := by
          rw [show maxCoordValuation w c ^ 3 = maxCoordValuation w c ^ 2 * maxCoordValuation w c from pow_succ _ 2]; ac_rfl
  set S := normalizedBracketSup D w c * maxCoordValuation w c ^ 2 with hS
  have hpS : ∀ i j, w (derivativeBracket D c i j) ≤ S := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hS0 : S ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.exists_nondegenerate_index 0 1 (by decide)))
      (le_antisymm ((hpS 0 1).trans h0.le) zero_le)
  have hdiag : ∀ i, w (derivativeBracket D c i i) = 0 := fun i => by simp [derivativeBracket]
  have hMaxEq14 : w (derivativeBracket D c 0 1) < S := by
    by_contra hNotLt13
    replace hNotLt13 := not_lt.mp hNotLt13
    have h1 : maxCoordValuation w c * S ≤ w (derivativeBracket D c 0 1) * maxCoordValuation w c := by
      rw [mul_comm (w (derivativeBracket D c 0 1))]; exact mul_le_mul_right hNotLt13 _
    have h2 : max (w (c 0)) (w (c 1)) * S ≤ maxCoordValuation w c * S :=
      mul_le_mul_left (max_le (hCoordLe 0) (hCoordLe 1)) _
    exact absurd (lt_of_lt_of_le hDigitLt (h2.trans h1)) (lt_irrefl _)
  have hRatioDef3 : ∀ i, w (derivativeBracket D c i 2) = S ↔ w (derivativeBracket D c i 3) = S := by
    intro i
    have hComboIdent2 : c 3 * derivativeBracket D c i 2 - c 2 * derivativeBracket D c i 3 = c i * derivativeBracket D c 3 2 := by simp only [derivativeBracket]; ring
    have hTwoLtOne3 : w (c 3 * derivativeBracket D c i 2 - c 2 * derivativeBracket D c i 3) < maxCoordValuation w c * S := by
      rw [hComboIdent2, map_mul, derivation_difference_bound D w c 2 3]
      exact lt_of_le_of_lt (mul_le_mul_left (hCoordLe i) _)
        (mul_lt_mul_of_pos_left h23 (zero_lt_iff.mpr hN))
    constructor
    · intro h
      have hx : w (c 3 * derivativeBracket D c i 2) = maxCoordValuation w c * S := by rw [map_mul, hc3, h]
      have h3 := valuation_eq_of_small_sub w (by rw [hx]; exact hTwoLtOne3)
      rw [hx, map_mul, hc2Max] at h3
      exact mul_left_cancel₀ hN h3
    · intro h
      have hy : w (c 2 * derivativeBracket D c i 3) = maxCoordValuation w c * S := by rw [map_mul, hc2Max, h]
      rw [Valuation.map_sub_swap] at hTwoLtOne3
      have h3 := valuation_eq_of_small_sub w (by rw [hy]; exact hTwoLtOne3)
      rw [hy, map_mul, hc3] at h3
      exact mul_left_cancel₀ hN h3
  have hDiffLt3 : ∀ j, w (c 1 * derivativeBracket D c 0 j - c 0 * derivativeBracket D c 1 j) <
      max (w (c 0)) (w (c 1)) * S := by
    intro j
    have hComboIdent2 : c 1 * derivativeBracket D c 0 j - c 0 * derivativeBracket D c 1 j = c j * derivativeBracket D c 0 1 := by simp only [derivativeBracket]; ring
    rw [hComboIdent2, map_mul, mul_comm (w (c j))]
    exact lt_of_le_of_lt (mul_le_mul_right (hCoordLe j) _) hDigitLt
  have hB1 : ∀ j, w (c 0) ≤ w (c 1) → w (derivativeBracket D c 0 j) = S → w (derivativeBracket D c 1 j) = S := by
    intro j hle h
    have hx : w (c 1 * derivativeBracket D c 0 j) = w (c 1) * S := by rw [map_mul, h]
    have hlt := hDiffLt3 j
    rw [max_eq_right hle, ← hx] at hlt
    have h3 := valuation_eq_of_small_sub w hlt
    rw [hx, map_mul] at h3
    exact product_bound_of_factor_bounds ((Valuation.ne_zero_iff w).mpr (hs.ne 0)) hle (hpS 1 j) h3
  have hSymbolSqLt : ∀ j, w (c 1) ≤ w (c 0) → w (derivativeBracket D c 1 j) = S → w (derivativeBracket D c 0 j) = S := by
    intro j hle h
    have hy : w (c 0 * derivativeBracket D c 1 j) = w (c 0) * S := by rw [map_mul, h]
    have hlt := hDiffLt3 j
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
      | exact Or.inl ((hRatioDef3 0).mpr ht)
      | exact Or.inl ((hRatioDef3 0).mpr ((derivation_difference_bound D w c 0 3).symm.trans ht))
      | exact Or.inr ((hRatioDef3 1).mpr ht)
      | exact Or.inr ((hRatioDef3 1).mpr ((derivation_difference_bound D w c 1 3).symm.trans ht))
      | exact absurd ht (ne_of_lt hMaxEq14)
      | exact absurd ((derivation_difference_bound D w c 0 1).symm.trans ht) (ne_of_lt hMaxEq14)
      | exact absurd ht (ne_of_lt h23)
      | exact absurd ((derivation_difference_bound D w c 2 3).symm.trans ht) (ne_of_lt h23)
      | exact absurd ((hdiag _).symm.trans ht).symm hS0
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rcases H with h | h
    · exact (hRatioDef3 1).mp (hB1 2 hle h)
    · exact (hRatioDef3 1).mp h
  · rcases H with h | h
    · exact h
    · exact hSymbolSqLt 2 hle h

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
  have hRatioNe11 : em ≠ 0 := by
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
  · have hy : b * e / em * em = b * e := div_mul_cancel₀ _ hRatioNe11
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
    (hc2Max : w (c 2) = maxCoordValuation w c) (hc3 : w (c 3) = maxCoordValuation w c) :
    w (derivativeBracket D c 2 3) / maxCoordValuation w c ^ 2 ≤ max (firstPairMaxRatio w c ^ 6 * normalizedFirstMinor D w c) (normalizedOcticDifference w c * normalizedBracketSup D w c / firstPairMaxRatio w c) := by
  obtain ⟨e1, e2⟩ := derivation_ratio_bound D c hs
  have hNonzero : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have hMaxNe10 : maxCoordValuation w c ≠ 0 := by
    rw [← hc2Max]
    exact hNonzero 2
  have hRatioNe12 : max (w (c 0)) (w (c 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hNonzero 0)) (le_max_left _ _))
  have hem : firstPairMaxRatio w c * maxCoordValuation w c = max (w (c 0)) (w (c 1)) := div_mul_cancel₀ _ hMaxNe10
  have hpn : normalizedFirstMinor D w c * maxCoordValuation w c ^ 2 = w (derivativeBracket D c 0 1) := div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNe10)
  have hnb : normalizedOcticDifference w c * maxCoordValuation w c ^ 8 = w (octicDifference c) := div_mul_cancel₀ _ (pow_ne_zero 8 hMaxNe10)
  have hep : ∀ i j, w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNe10)]
    exact this
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.mpr hMaxNe10) 2)]
  rcases le_total (w (c 0)) (w (c 1)) with h | h
  · have hM : max (w (c 0)) (w (c 1)) = w (c 1) := max_eq_right h
    refine combine_normalized_scale_bounds hem hMaxNe10 hRatioNe12 (le_max_left _ _) (hep 1 3) ?_
    have hWitness := w.map_add (c 0 ^ 7 * c 3 * derivativeBracket D c 0 1) (octicDifference c * derivativeBracket D c 1 3)
    rw [← e1] at hWitness
    simpa only [map_mul, map_pow, hc2Max, hc3, hM, ← hpn, ← hnb] using hWitness
  · have hM : max (w (c 0)) (w (c 1)) = w (c 0) := max_eq_left h
    refine combine_normalized_scale_bounds hem hMaxNe10 hRatioNe12 (le_max_right _ _) (hep 0 2) ?_
    have hWitness := w.map_add (c 1 ^ 7 * c 2 * derivativeBracket D c 0 1) (octicDifference c * derivativeBracket D c 0 2)
    rw [← e2] at hWitness
    simpa only [map_mul, map_pow, hc2Max, hc3, hM, ← hpn, ← hnb] using hWitness

theorem derivation_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (h2 : c 2 ≠ 0) :
    derivativeBracket D c 0 1 / c 2 ^ 2 * (derivativeBracket D c 1 3 / c 2 ^ 2) * (c 3 / c 2) =
      c 2 * secondChartExpression D δ c - (c 0 / c 2) ^ 7 * (scaledDeletedRowMinor D δ c 2 / c 2 ^ 3) ^ 2 -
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
    (hc0 : w (c 0) < maxCoordValuation w c) (hc2Max : w (c 2) = maxCoordValuation w c) (hc3 : w (c 3) = maxCoordValuation w c)
    (hla : w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2) (X : Γ) (hValEqX3 : chartBound5 D w δ c ≤ w 2 * X) :
    normalizedFirstMinor D w c * normalizedBracketSup D w c ≤ max (w 2 * X) (max ((w (c 0) / maxCoordValuation w c) ^ 7 * normalizedCubicMinor D w δ c 2 ^ 2)
      (normalizedOcticDifference w c * (w (c 0) / maxCoordValuation w c) * normalizedBracketSup D w c ^ 2)) := by
  have hTwoNe10 : c 2 ≠ 0 := hs.ne 2
  have hTwoValNe5 : w (c 2) ≠ 0 := (Valuation.ne_zero_iff w).mpr hTwoNe10
  have hn : maxCoordValuation w c = w (c 2) := hc2Max.symm
  have hpn : normalizedFirstMinor D w c = w (derivativeBracket D c 0 1 / c 2 ^ 2) := by
    rw [normalizedFirstMinor, hn, map_div₀, map_pow]
  have hep : normalizedBracketSup D w c = w (derivativeBracket D c 1 3 / c 2 ^ 2) := by
    rw [map_div₀, map_pow, hla, hn, mul_div_assoc, div_self (pow_ne_zero 2 hTwoValNe5), mul_one]
  have ha : w (c 0) / maxCoordValuation w c = w (c 0 / c 2) := by rw [hn, map_div₀]
  have hmn : normalizedCubicMinor D w δ c 2 = w (scaledDeletedRowMinor D δ c 2 / c 2 ^ 3) := by rw [normalizedCubicMinor, hn, map_div₀, map_pow]
  have hnb : normalizedOcticDifference w c = w (octicDifference c / c 2 ^ 8) := by rw [normalizedOcticDifference, hn, map_div₀, map_pow]
  have hValEq : chartBound5 D w δ c = w (c 2 * secondChartExpression D δ c) := by
    rw [chartBound5, if_neg (ne_of_lt hc0), if_pos hc2Max, hn, map_mul]
  have h3 : w (c 3 / c 2) = 1 := by rw [map_div₀, hc3, hn, div_self hTwoValNe5]
  have key : normalizedFirstMinor D w c * normalizedBracketSup D w c = w (c 2 * secondChartExpression D δ c - (c 0 / c 2) ^ 7 *
      (scaledDeletedRowMinor D δ c 2 / c 2 ^ 3) ^ 2 - octicDifference c / c 2 ^ 8 * (c 0 / c 2) * (derivativeBracket D c 1 3 / c 2 ^ 2) ^ 2) := by
    rw [← derivation_product_estimate D δ c hTwoNe10, map_mul, map_mul, h3, mul_one, hpn, hep]
  have hu : w (c 2 * secondChartExpression D δ c) ≤ w 2 * X := hValEq ▸ hValEqX3
  have hy : w ((c 0 / c 2) ^ 7 * (scaledDeletedRowMinor D δ c 2 / c 2 ^ 3) ^ 2) =
      w (c 0 / c 2) ^ 7 * w (scaledDeletedRowMinor D δ c 2 / c 2 ^ 3) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
  have hz : w (octicDifference c / c 2 ^ 8 * (c 0 / c 2) * (derivativeBracket D c 1 3 / c 2 ^ 2) ^ 2) =
      w (octicDifference c / c 2 ^ 8) * w (c 0 / c 2) * w (derivativeBracket D c 1 3 / c 2 ^ 2) ^ 2 := by
    rw [map_mul, map_mul, map_pow]
  rw [key, ha, hmn, hnb, hep, ← hy, ← hz]
  exact valuation_three_term_bound2 w _ _ _ _ hu

theorem derivation_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDeletedRowMinor D δ (kleinFourPermute 1 c) 2 = -scaledDeletedRowMinor D δ c 3 := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem max_coord_valuation_klein_four_permute_one {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w (kleinFourPermute 1 c) = maxCoordValuation w c := by
  unfold maxCoordValuation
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
    secondChartExpression D δ (kleinFourPermute 1 c) = (c 1 ^ 7 * scaledDeletedRowMinor D δ c 3 ^ 2 + derivativeBracket D c 0 2 *
      (c 3 ^ 8 * c 2 * derivativeBracket D c 1 0 + -octicDifference c * c 1 * derivativeBracket D c 0 2)) / c 3 ^ 14 := by
  rw [secondChartExpression, derivation_coordinate_bound]
  simp only [kleinFourPermute, octicDifference, derivativeBracket, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem frame_coordinate_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hc1 : w (c 1) < maxCoordValuation w c) (hc2Max : w (c 2) = maxCoordValuation w c) (hc3 : w (c 3) = maxCoordValuation w c)
    (hla : w (derivativeBracket D c 0 2) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2) (X : Γ)
    (hValEqX3 : chartBound5 D w δ (kleinFourPermute 1 c) ≤ w 2 * X) :
    normalizedFirstMinor D w c * normalizedBracketSup D w c ≤ max (w 2 * X) (max ((w (c 1) / maxCoordValuation w c) ^ 7 * normalizedCubicMinor D w δ c 3 ^ 2)
      (normalizedOcticDifference w c * (w (c 1) / maxCoordValuation w c) * normalizedBracketSup D w c ^ 2)) := by
  have hMaxNe10 : maxCoordValuation w c ≠ 0 := by rw [← hc2Max]; exact (Valuation.ne_zero_iff w).2 (hs.ne 2)
  have hMaxPowPos : 0 < maxCoordValuation w c ^ 13 := zero_lt_iff.2 (pow_ne_zero _ hMaxNe10)
  set m := scaledDeletedRowMinor D δ c 3 with hm
  set P := derivativeBracket D c 0 2 with hP
  set Q := derivativeBracket D c 1 0 with hQAux
  set T1 := c 1 ^ 7 * m ^ 2 with hTermLt
  set termT := P * (-octicDifference c * c 1 * P) with hTorsionEq
  set M := P * (c 3 ^ 8 * c 2 * Q) with hM
  set S := c 1 ^ 7 * m ^ 2 + P * (c 3 ^ 8 * c 2 * Q + -octicDifference c * c 1 * P) with hS
  have hMEq : M = S - T1 - termT := by rw [hM, hS, hTermLt, hTorsionEq]; ring
  have hMLe3 : w M ≤ max (w S) (max (w T1) (w termT)) := by
    rw [hMEq]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans ?_) ?_)
    · exact max_le_max le_rfl (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hValScaled : chartBound5 D w δ (kleinFourPermute 1 c) = maxCoordValuation w c * (w S / maxCoordValuation w c ^ 14) := by
    have e0 : ¬ w (kleinFourPermute 1 c 0) = maxCoordValuation w c := ne_of_lt hc1
    have e2 : w (kleinFourPermute 1 c 2) = maxCoordValuation w c := hc3
    unfold chartBound5
    rw [max_coord_valuation_klein_four_permute_one, if_neg e0, if_pos e2, derivation_norm_bound, map_div₀, map_pow,
      hc3]
  have hQ : w Q = w (derivativeBracket D c 0 1) := by
    rw [show Q = -derivativeBracket D c 0 1 by rw [hQAux]; simp only [derivativeBracket]; ring, w.map_neg]
  have hWMEq : normalizedFirstMinor D w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 13 = w M := by
    simp only [hM, map_mul, map_pow, hc3, hc2Max, hQ, hla, normalizedFirstMinor]
    field_simp
  have hWSEq : chartBound5 D w δ (kleinFourPermute 1 c) * maxCoordValuation w c ^ 13 = w S := by rw [hValScaled]; field_simp
  have hWT1Eq : (w (c 1) / maxCoordValuation w c) ^ 7 * normalizedCubicMinor D w δ c 3 ^ 2 * maxCoordValuation w c ^ 13 = w T1 := by
    simp only [hTermLt, map_mul, map_pow, normalizedCubicMinor, hm]
    field_simp
  have hWT2Eq : normalizedOcticDifference w c * (w (c 1) / maxCoordValuation w c) * normalizedBracketSup D w c ^ 2 * maxCoordValuation w c ^ 13 = w termT := by
    simp only [hTorsionEq, map_mul, Valuation.map_neg, hla, normalizedOcticDifference]
    field_simp
  have key : ∀ A : Γ, w M ≤ A * maxCoordValuation w c ^ 13 → normalizedFirstMinor D w c * normalizedBracketSup D w c ≤ A := fun A h =>
    le_of_mul_le_mul_right (hWMEq.symm ▸ h) hMaxPowPos
  rcases le_max_iff.1 hMLe3 with h | h
  · exact (key _ (h.trans hWSEq.ge)).trans (hValEqX3.trans (le_max_left _ _))
  rcases le_max_iff.1 h with h | h
  · exact (key _ (h.trans hWT1Eq.ge)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (key _ (h.trans hWT2Eq.ge)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem derivation_power_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) :
    c 2 ^ 7 * scaledDeletedRowMinor D δ c 3 = c 3 ^ 7 * scaledDeletedRowMinor D δ c 2 -
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        derivativeBracket D c 0 1 := by
  have hMulLe33 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have hPowSplit18 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp hPowSplit18).resolve_left hMulLe33
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have t0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have t1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have t2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, s0, s1,
    s2, t0, t1, t2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  linear_combination (4 : F) * (-(D (c 0) * δ (c 1) - D (c 1) * δ (c 0)) * hs.eq +
    (c 0 * δ (c 1) - c 1 * δ (c 0)) * hD)

theorem frame_power_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (translationBound : DyadicOcticApproximationBounds)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hc2Max : w (c 2) = maxCoordValuation w c) (hc3 : w (c 3) = maxCoordValuation w c) :
    normalizedCubicMinor D w δ c 3 ≤ max (normalizedCubicMinor D w δ c 2) (normalizedFirstMinor D w c) := by
  have hF : ∀ k, w (c k) ≤ maxCoordValuation w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : maxCoordValuation w c ≠ 0 := by rw [← hc2Max]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have hTwoNe2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hx : ∀ k, w (c k ^ 4) ≤ maxCoordValuation w c ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hF k) 4
  have hEqSpec2 := (translationBound K F w δ h2 hap).1 c hs.eq
  have hDiff01Le : w (c 0 ^ 4 - c 1 ^ 4) ≤ maxCoordValuation w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 1))
  have hDiff02Le : w (c 0 ^ 4 - c 2 ^ 4) ≤ maxCoordValuation w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 2))
  have hCombLe : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ maxCoordValuation w c ^ 4 :=
    (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (hx 0) (hx 3))) (hx 1))) (hx 2))
  have hIdentity11 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 = 2 * ((c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hComboIdent2 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [hIdentity11, mul_div_cancel_left₀ _ hTwoNe2]
  have h4 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ≤ maxCoordValuation w c ^ 8 := by
    rw [← add_sub_cancel_right (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2)]
    refine (w.map_sub _ _).trans (max_le (hEqSpec2.trans (mul_le_of_le_one_left zero_le h2.le)) ?_)
    rw [hComboIdent2]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show maxCoordValuation w c ^ 8 = maxCoordValuation w c ^ 4 * maxCoordValuation w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' hDiff01Le hDiff02Le
    · rw [map_mul, show maxCoordValuation w c ^ 8 = maxCoordValuation w c ^ 4 * maxCoordValuation w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' hCombLe (hx 3)
  have key := derivation_power_bound D δ c hs
  have hle : maxCoordValuation w c ^ 7 * w (scaledDeletedRowMinor D δ c 3) ≤
      maxCoordValuation w c ^ 7 * max (w (scaledDeletedRowMinor D δ c 2)) (maxCoordValuation w c * w (derivativeBracket D c 0 1)) := by
    have e1 : maxCoordValuation w c ^ 7 * w (scaledDeletedRowMinor D δ c 3) = w (c 2 ^ 7 * scaledDeletedRowMinor D δ c 3) := by
      rw [map_mul, map_pow, hc2Max]
    rw [e1, key, mul_max]
    refine (w.map_sub _ _).trans (max_le_max (le_of_eq (by rw [map_mul, map_pow, hc3])) ?_)
    rw [map_mul, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_left h4 _
  have h7 := le_of_mul_le_mul_left hle (pow_pos (zero_lt_iff.mpr hN) 7)
  have e2 : w (derivativeBracket D c 0 1) / maxCoordValuation w c ^ 2 = maxCoordValuation w c * w (derivativeBracket D c 0 1) / maxCoordValuation w c ^ 3 := by
    rw [pow_succ' (maxCoordValuation w c) 2, mul_div_mul_left _ _ hN]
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
  · have hWyEq : w y = N := by rw [← hm, max_eq_right h]
    refine ⟨key y x hWyEq hx ?_, hWyEq⟩
    rwa [Valuation.map_sub_swap]
  · have hxEq8 : w x = N := by rw [← hm, max_eq_left h]
    exact ⟨hxEq8, key x y hxEq8 hy hb⟩

theorem quad_norm_eq_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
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
    (hem : ¬ firstPairMaxRatio w c < 1) (hRatioLt5 : firstPairMaxRatio w (swapPairs3 c) = 1) (hnb : normalizedOcticDifference w c < 1) :
    ∀ k, w (c k) = maxCoordValuation w c := by
  have hle : ∀ k, w (c k) ≤ maxCoordValuation w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : maxCoordValuation w c ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) (hle 0))
  have hMaxNe10 : 0 < maxCoordValuation w c := zero_lt_iff.mpr hN
  have hbe : w (octicDifference c) < maxCoordValuation w c ^ 8 := by
    have h := hnb
    unfold normalizedOcticDifference at h
    rwa [div_lt_iff₀ (pow_pos hMaxNe10 8), one_mul] at h
  have hMaxEq14 : max (w (c 0)) (w (c 1)) = maxCoordValuation w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have h := not_lt.mp hem
    unfold firstPairMaxRatio at h
    rwa [le_div_iff₀ hMaxNe10, one_mul] at h
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
    have h := hRatioLt5
    unfold firstPairMaxRatio at h
    rw [quad_norm_eq_max, div_eq_one_iff_eq hN] at h
    exact h
  have hDiffLt2 : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordValuation w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by
      unfold octicDifference
      linear_combination (-1 : F) * hs.eq
    rw [e]
    exact hbe
  obtain ⟨h0, h1⟩ := valuation_pair_bound w (c 0) (c 1) _ (hle 0) (hle 1) hMaxEq14 hbe
  obtain ⟨h2, h3⟩ := valuation_pair_bound w (c 2) (c 3) _ (hle 2) (hle 3) h23 hDiffLt2
  intro k
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem derivation_normalized_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDeletedRowMinor D δ (swapPairs3 c) 0 = scaledDeletedRowMinor D δ c 2 := by
  unfold scaledDeletedRowMinor
  congr 1
  simp [deletedRowDerivativeMinor, Matrix.det_fin_three, swapPairs3, Fin.succAbove, Fin.lt_def]
  ring

theorem valuation_scaled_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (N e m X : Γ) (hN : N ≠ 0) (hX : X ≠ 0) (hu : w u = m * N ^ 3) (hWitness : w v = X * N ^ 6)
    (hmLtE : m < e) (hem : e * m ≤ X) : w (u ^ 2 + v) = X * N ^ 6 := by
  have hSqLt3 : m ^ 2 < X := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, pow_two, mul_zero]
      exact zero_lt_iff.mpr hX
    · calc m ^ 2 = m * m := pow_two m
        _ < e * m := mul_lt_mul_of_pos_right hmLtE (zero_lt_iff.mpr h0)
        _ ≤ X := hem
  have hlt : w (u ^ 2) < w v := by
    rw [map_pow, hu, hWitness, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_right hSqLt3 (pow_pos (zero_lt_iff.mpr hN) _)
  rw [Valuation.map_add_eq_of_lt_right w hlt, hWitness]

theorem mul_div_seventh_cancel (N X : Γ) (hN : N ≠ 0) : N * (X * N ^ 6 / N ^ 7) = X := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN), show N ^ 7 = N ^ 6 * N from pow_succ N 6]
  ac_rfl

theorem sixth_power_factorization (N : Γ) : N ^ 6 = N * N * N ^ 2 * N ^ 2 := by
  rw [show (6 : ℕ) = 1 + 1 + 2 + 2 from rfl, pow_add, pow_add, pow_add, pow_one]

theorem frame_normalized_bound2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAC : ∀ c : Fin 4 → F, NondegenerateSolution D c → (∀ k, w (c k) = maxCoordValuation w c) → normalizedOcticDifference w c < 1 →
      w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 →
      (normalizedBracketSup D w c * normalizedCubicMinor D w δ c 0) ^ 2 ≤
        max (max (w (weightedSymbol D δ c) ^ 2) (octicPairingBoundTerm D w c)) ((w 2 * normalizedBracketSup D w c ^ 2) ^ 2))
    (hAD : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 0) = w (c 1) → w (c 2) = maxCoordValuation w c →
      w (c 3) = maxCoordValuation w c → normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8 → normalizedFirstMinor D w c ≤ firstPairMaxRatio w c * normalizedBracketSup D w c →
      w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 →
      (firstPairMaxRatio w c * normalizedBracketSup D w c * normalizedCubicMinor D w δ c 2) ^ 2 ≤
        max (max (w (weightedSymbol D δ c) ^ 2) (octicPairingBoundTerm D w c)) ((w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2))
    (hDiffBound11 : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c →
      normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c → w (derivativeBracket D c 2 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (derivativeBracket D c 0 2) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hem : ¬ firstPairMaxRatio w c < 1)
    (hR : firstPairMaxRatio w (swapPairs3 c) = 1 ∧ normalizedOcticDifference w c < 1 ∧ normalizedBracketPairMax D w c < normalizedBracketSup D w c ∧ normalizedCubicMinorSup D w δ c < normalizedBracketSup D w c)
    (hz : primaryBoundSquared D w δ c = X ^ 2)
    (hd : ¬ primaryBoundSquared D w δ c ≤ (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2)
    (hChartBound4 : chartBoundSup D w δ c ≤ w 2 * X) :
    (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 < X ^ 2 := by
  have hBound156 := derivation_pair_bound D w c hs hem hR.1 hR.2.1
  have hN : maxCoordValuation w c ≠ 0 := by
    rw [← hBound156 0]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hN2 : 0 < maxCoordValuation w c ^ 2 := pow_pos (zero_lt_iff.mpr hN) 2
  have hRatioLeOne6 : firstPairMaxRatio w c = 1 := by
    unfold firstPairMaxRatio
    rw [hBound156 0, hBound156 1, max_self, div_self hN]
  have hOLtE8 : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8 := by
    rw [hRatioLeOne6, one_pow]
    exact hR.2.1
  have hz' := hz
  unfold primaryBoundSquared at hz'
  rw [if_pos hOLtE8] at hz'
  have hA2 : (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hP2 : octicPairingBoundTerm D w c ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hSqLe29 : w (weightedSymbol D δ c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_max_right _ _
  have hSqLt5 : (w 2 * normalizedBracketSup D w c ^ 2) ^ 2 < X ^ 2 := by
    have h := not_le.mp hd
    rwa [hz, hRatioLeOne6, one_mul] at h
  have bound : ∀ t : Γ,
      t ≤ max (max (w (weightedSymbol D δ c) ^ 2) (octicPairingBoundTerm D w c)) ((w 2 * normalizedBracketSup D w c ^ 2) ^ 2) → t ≤ X ^ 2 :=
    fun t ht => ht.trans (max_le (max_le hSqLe29 hP2) hSqLt5.le)
  have le_of_sq_le : ∀ a b : Γ, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  by_contra hlt
  have hX' : normalizedBracketPairMax D w c * normalizedBracketSup D w c = X := le_antisymm (le_of_sq_le _ _ hA2) (le_of_sq_le _ _ (not_lt.mp hlt))
  have hMaxComboLt : max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    have h := hR.2.2.1
    unfold normalizedBracketPairMax at h
    exact (div_lt_iff₀ hN2).mp h
  have hpn : normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c := by
    rw [hRatioLeOne6, one_mul]
    unfold normalizedFirstMinor
    exact (div_lt_iff₀ hN2).mpr (lt_of_le_of_lt (le_max_left _ _) hMaxComboLt)
  have h23 : w (derivativeBracket D c 2 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := lt_of_le_of_lt (le_max_right _ _) hMaxComboLt
  have h13 := (hDiffBound11 c hs (hBound156 2) (hBound156 3) hpn h23).1 (le_of_eq ((hBound156 0).trans (hBound156 1).symm))
  have hDiffLt3 : w 2 * X < X := by
    simpa using mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
  have hmn : ∀ k, normalizedCubicMinor D w δ c k < normalizedBracketSup D w c := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ k)) hR.2.2.2
  have hmi : ∀ k, w (scaledDeletedRowMinor D δ c k) = normalizedCubicMinor D w δ c k * maxCoordValuation w c ^ 3 := fun k => by
    unfold normalizedCubicMinor
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
  rcases le_total (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) with hle | hle
  ·
    have hQ : w (derivativeBracket D c 2 3) = normalizedBracketPairMax D w c * maxCoordValuation w c ^ 2 := by
      unfold normalizedBracketPairMax
      rw [max_eq_right hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hm0 : normalizedBracketSup D w c * normalizedCubicMinor D w δ c 0 ≤ X := le_of_sq_le _ _ (bound _ (hAC c hs hBound156 hR.2.1 h13))
    have hWitness : w (c 1 * c 2 * derivativeBracket D c 1 3 * derivativeBracket D c 2 3) = X * maxCoordValuation w c ^ 6 := by
      simp only [map_mul]
      rw [hBound156 1, hBound156 2, h13, hQ, ← hX', sixth_power_factorization]
      ac_rfl
    have hsum := valuation_scaled_pair_bound w _ _ _ _ _ _ hN hX (hmi 0) hWitness (hmn 0) hm0
    have hValEqX3 : chartBound5 D w δ c = X := by
      unfold chartBound5
      rw [if_pos (hBound156 0)]
      unfold firstChartExpression
      rw [map_div₀, map_pow, hsum, hBound156 0]
      exact mul_div_seventh_cancel _ _ hN
    have hle' : chartBound5 D w δ (kleinFourPermute 0 c) ≤ chartBoundSup D w δ c :=
      Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k c)) (Finset.mem_univ 0)
    have hk : kleinFourPermute 0 c = c := rfl
    rw [hk, hValEqX3] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans hChartBound4) hDiffLt3)
  ·
    have hP : w (derivativeBracket D c 0 1) = normalizedBracketPairMax D w c * maxCoordValuation w c ^ 2 := by
      unfold normalizedBracketPairMax
      rw [max_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hD := hAD c hs ((hBound156 0).trans (hBound156 1).symm) (hBound156 2) (hBound156 3) hOLtE8 hpn.le h13
    rw [hRatioLeOne6, one_mul] at hD
    have hSqLt3 : normalizedBracketSup D w c * normalizedCubicMinor D w δ c 2 ≤ X := le_of_sq_le _ _ (bound _ hD)
    have hRatioNe13 : maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := quad_norm_eq_max w c
    have h31 : derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 := by
      unfold derivativeBracket
      ring
    have hWitness : w (swapPairs3 c 1 * swapPairs3 c 2 * derivativeBracket D (swapPairs3 c) 1 3 * derivativeBracket D (swapPairs3 c) 2 3) =
        X * maxCoordValuation w c ^ 6 := by
      show w (c 3 * c 0 * derivativeBracket D c 3 1 * derivativeBracket D c 0 1) = X * maxCoordValuation w c ^ 6
      simp only [map_mul]
      rw [h31, Valuation.map_neg, hBound156 3, hBound156 0, h13, hP, ← hX', sixth_power_factorization]
      ac_rfl
    have hsum := valuation_scaled_pair_bound w _ _ _ _ _ _ hN hX (hmi 2) hWitness (hmn 2) hSqLt3
    have hValEqX3 : chartBound5 D w δ (swapPairs3 c) = X := by
      unfold chartBound5
      rw [if_pos (show w (swapPairs3 c 0) = maxCoordValuation w (swapPairs3 c) from by rw [hRatioNe13]; exact hBound156 2)]
      unfold firstChartExpression
      rw [derivation_normalized_bound, hRatioNe13, map_div₀, map_pow, hsum,
        show swapPairs3 c 0 = c 2 from rfl, hBound156 2]
      exact mul_div_seventh_cancel _ _ hN
    have hle' : chartBound5 D w δ (kleinFourPermute 2 c) ≤ chartBoundSup D w δ c :=
      Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k c)) (Finset.mem_univ 2)
    have hk : kleinFourPermute 2 c = swapPairs3 c := rfl
    rw [hk, hValEqX3] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans hChartBound4) hDiffLt3)

theorem derivation_strict_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hc0Lt : w (c 0) < maxCoordValuation w c) (hc1Lt : w (c 1) < maxCoordValuation w c) :
    w (c 2) = maxCoordValuation w c ∧ w (c 3) = maxCoordValuation w c := by
  have hle : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : maxCoordValuation w c = w (c i) := hi
  have hbe : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordValuation w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ?_ ?_) <;> rw [map_pow]
    · exact pow_lt_pow_left₀ hc0Lt zero_le (by norm_num)
    · exact pow_lt_pow_left₀ hc1Lt zero_le (by norm_num)
  have h23 : w (c 2) = maxCoordValuation w c ∨ w (c 3) = maxCoordValuation w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt hc0Lt)
    · exact absurd hi' (ne_of_gt hc1Lt)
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
    (hAD : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 0) = w (c 1) → w (c 2) = maxCoordValuation w c →
      w (c 3) = maxCoordValuation w c → normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8 → normalizedFirstMinor D w c ≤ firstPairMaxRatio w c * normalizedBracketSup D w c →
      w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 →
      (firstPairMaxRatio w c * normalizedBracketSup D w c * normalizedCubicMinor D w δ c 2) ^ 2 ≤
        max (max (w (weightedSymbol D δ c) ^ 2) (octicPairingBoundTerm D w c)) ((w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2))
    (hDiffBound11 : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c →
      normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c → w (derivativeBracket D c 2 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (derivativeBracket D c 0 2) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c →
      w (derivativeBracket D c 2 3) / maxCoordValuation w c ^ 2 ≤ max (firstPairMaxRatio w c ^ 6 * normalizedFirstMinor D w c) (normalizedOcticDifference w c * normalizedBracketSup D w c / firstPairMaxRatio w c))
    (hFrameBound7 : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 0) < maxCoordValuation w c → w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c →
      w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 → ∀ X : Γ, chartBound5 D w δ c ≤ w 2 * X →
      normalizedFirstMinor D w c * normalizedBracketSup D w c ≤ max (w 2 * X) (max ((w (c 0) / maxCoordValuation w c) ^ 7 * normalizedCubicMinor D w δ c 2 ^ 2)
        (normalizedOcticDifference w c * (w (c 0) / maxCoordValuation w c) * normalizedBracketSup D w c ^ 2)))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hem : firstPairMaxRatio w c < 1)
    (hR : normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c ∧ normalizedCubicMinor D w δ c 2 < firstPairMaxRatio w c * normalizedBracketSup D w c)
    (hMaxEq14 : w (c 0) = w (c 1))
    (hz : primaryBoundSquared D w δ c = X ^ 2)
    (hd : ¬ primaryBoundSquared D w δ c ≤ (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2)
    (hChartBound4 : chartBoundSup D w δ c ≤ w 2 * X) :
    (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 < X ^ 2 := by
  have hc0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hle : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hMaxNe10 : 0 < maxCoordValuation w c := lt_of_lt_of_le (zero_lt_iff.mpr hc0) (hle 0)
  have hm : w (c 0) / maxCoordValuation w c = firstPairMaxRatio w c := by
    show w (c 0) / maxCoordValuation w c = max (w (c 0)) (w (c 1)) / maxCoordValuation w c
    rw [← hMaxEq14, max_self]
  have hw0 : w (c 0) = firstPairMaxRatio w c * maxCoordValuation w c := by rw [← hm, div_mul_cancel₀ _ hMaxNe10.ne']
  have hm0 : 0 < firstPairMaxRatio w c := by rw [← hm]; exact div_pos (zero_lt_iff.mpr hc0) hMaxNe10
  have hc0Lt : w (c 0) < maxCoordValuation w c := by rw [hw0]; exact mul_lt_of_lt_one_left hMaxNe10 hem
  have hc1Lt : w (c 1) < maxCoordValuation w c := hMaxEq14 ▸ hc0Lt
  obtain ⟨hc2Max, hc3⟩ := derivation_strict_comparison w c hs hc0Lt hc1Lt
  have hnb : normalizedOcticDifference w c ≤ firstPairMaxRatio w c ^ 8 := by
    show w (c 0 ^ 8 - c 1 ^ 8) / maxCoordValuation w c ^ 8 ≤ _
    rw [div_le_iff₀ (pow_pos hMaxNe10 8), ← mul_pow, ← hw0]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [map_pow]
    rw [hMaxEq14]
  have he0 : 0 < normalizedBracketSup D w c := zero_lt_iff.mpr fun h => by
    have := hR.1
    rw [h, mul_zero] at this
    exact not_lt_zero this
  have h4 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' h2.le h2.le
  have hE6Le : firstPairMaxRatio w c ^ 6 ≤ 1 := pow_le_one₀ zero_le hem.le
  have hF := hAF c hs hc2Max hc3
  have hmax : max (firstPairMaxRatio w c ^ 6 * normalizedFirstMinor D w c) (normalizedOcticDifference w c * normalizedBracketSup D w c / firstPairMaxRatio w c) < normalizedBracketSup D w c := by
    refine max_lt ?_ ?_
    · calc firstPairMaxRatio w c ^ 6 * normalizedFirstMinor D w c ≤ normalizedFirstMinor D w c := mul_le_of_le_one_left zero_le hE6Le
        _ < firstPairMaxRatio w c * normalizedBracketSup D w c := hR.1
        _ < normalizedBracketSup D w c := mul_lt_of_lt_one_left he0 hem
    · rw [div_lt_iff₀ hm0]
      calc normalizedOcticDifference w c * normalizedBracketSup D w c ≤ firstPairMaxRatio w c ^ 8 * normalizedBracketSup D w c := mul_le_mul_of_nonneg_right hnb zero_le
        _ = firstPairMaxRatio w c ^ 7 * (normalizedBracketSup D w c * firstPairMaxRatio w c) := by rw [pow_succ]; ac_rfl
        _ < normalizedBracketSup D w c * firstPairMaxRatio w c :=
          mul_lt_of_lt_one_left (mul_pos he0 hm0) (pow_lt_one₀ zero_le hem (by norm_num))
  have h23 : w (derivativeBracket D c 2 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    rw [← div_lt_iff₀ (pow_pos hMaxNe10 2)]
    exact lt_of_le_of_lt hF hmax
  have hla := (hDiffBound11 c hs hc2Max hc3 hR.1 h23).1 hMaxEq14.le
  have hXPos16 : 0 < X := zero_lt_iff.mpr hX
  have hpos : octicPairingBoundTerm D w c ≤ X ^ 2 := by
    rw [← hz]; unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hSqLt5 : (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.mp hd
  have hProdLe2 : normalizedOcticDifference w c * normalizedBracketSup D w c ^ 2 ≤ X * firstPairMaxRatio w c ^ 6 := by
    rcases eq_or_ne (normalizedOcticDifference w c) 0 with hb | hb
    · rw [hb, zero_mul]; exact zero_le
    have hMaxProdPos : 0 < firstPairMaxRatio w c ^ 4 * max (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8) :=
      mul_pos (pow_pos hm0 4) (lt_of_lt_of_le (zero_lt_iff.mpr hb) (le_max_left _ _))
    have hMaxProdLe : firstPairMaxRatio w c ^ 4 * max (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8) ≤ firstPairMaxRatio w c ^ 4 * firstPairMaxRatio w c ^ 8 :=
      mul_le_mul_of_nonneg_left (max_le hnb (mul_le_of_le_one_left zero_le h4)) zero_le
    have h1 : normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c ^ 2 ≤ X ^ 2 * (firstPairMaxRatio w c ^ 4 * firstPairMaxRatio w c ^ 8) := by
      have h := hpos
      unfold octicPairingBoundTerm at h
      rw [div_le_iff₀ hMaxProdPos] at h
      exact h.trans (mul_le_mul_of_nonneg_left hMaxProdLe zero_le)
    have h3 : (normalizedOcticDifference w c * normalizedBracketSup D w c ^ 2) ^ 2 ≤ (X * firstPairMaxRatio w c ^ 6) ^ 2 := by
      calc (normalizedOcticDifference w c * normalizedBracketSup D w c ^ 2) ^ 2 = normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ac_rfl
        _ ≤ X ^ 2 * (firstPairMaxRatio w c ^ 4 * firstPairMaxRatio w c ^ 8) := h1
        _ = (X * firstPairMaxRatio w c ^ 6) ^ 2 := by simp only [mul_pow, ← pow_mul, ← pow_add]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have hProdLeX : firstPairMaxRatio w c * normalizedBracketSup D w c * normalizedCubicMinor D w δ c 2 ≤ X := by
    rcases lt_or_eq_of_le hnb with hb | hb
    · have h := hAD c hs hMaxEq14 hc2Max hc3 hb hR.1.le hla
      have hE : w (weightedSymbol D δ c) ^ 2 ≤ X ^ 2 := by
        rw [← hz]; unfold primaryBoundSquared; rw [if_pos hb]; exact le_max_right _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le
        (h.trans (max_le (max_le hE hpos) hSqLt5.le))
    · have h1 : (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2 * firstPairMaxRatio w c ^ 6 ≤ X * firstPairMaxRatio w c ^ 6 := by
        calc (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2 * firstPairMaxRatio w c ^ 6 = normalizedOcticDifference w c * normalizedBracketSup D w c ^ 2 := by
              rw [hb, mul_pow, mul_right_comm, ← pow_add]
          _ ≤ X * firstPairMaxRatio w c ^ 6 := hProdLe2
      have h2' := le_of_mul_le_mul_right h1 (pow_pos hm0 6)
      calc firstPairMaxRatio w c * normalizedBracketSup D w c * normalizedCubicMinor D w δ c 2 ≤ firstPairMaxRatio w c * normalizedBracketSup D w c * (firstPairMaxRatio w c * normalizedBracketSup D w c) :=
            mul_le_mul_of_nonneg_left hR.2.le zero_le
        _ = (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2 := (sq _).symm
        _ ≤ X := h2'
  have hM2 : normalizedCubicMinor D w δ c 2 ^ 2 < X := by
    rcases eq_or_ne (normalizedCubicMinor D w δ c 2) 0 with h0 | h0
    · rw [h0, sq, mul_zero]; exact hXPos16
    · calc normalizedCubicMinor D w δ c 2 ^ 2 = normalizedCubicMinor D w δ c 2 * normalizedCubicMinor D w δ c 2 := sq _
        _ < firstPairMaxRatio w c * normalizedBracketSup D w c * normalizedCubicMinor D w δ c 2 :=
          mul_lt_mul_of_pos_right hR.2 (zero_lt_iff.mpr h0)
        _ ≤ X := hProdLeX
  have hValEqX3 : chartBound5 D w δ c ≤ w 2 * X := by
    refine le_trans ?_ hChartBound4
    have h := Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k c)) (Finset.mem_univ 0)
    have hk : kleinFourPermute 0 c = c := by simp [kleinFourPermute]
    simp only [hk] at h
    exact h
  have hG := hFrameBound7 c hs hc0Lt hc2Max hc3 hla X hValEqX3
  rw [hm] at hG
  have hDomLt2 : normalizedFirstMinor D w c * normalizedBracketSup D w c < X := by
    refine lt_of_le_of_lt hG (max_lt (mul_lt_of_lt_one_left hXPos16 h2) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le)) hM2
    · have h1 : normalizedOcticDifference w c * firstPairMaxRatio w c * normalizedBracketSup D w c ^ 2 * firstPairMaxRatio w c ^ 6 ≤ firstPairMaxRatio w c ^ 7 * X * firstPairMaxRatio w c ^ 6 := by
        calc normalizedOcticDifference w c * firstPairMaxRatio w c * normalizedBracketSup D w c ^ 2 * firstPairMaxRatio w c ^ 6
            = firstPairMaxRatio w c ^ 7 * (normalizedOcticDifference w c * normalizedBracketSup D w c ^ 2) := by rw [pow_succ' (firstPairMaxRatio w c) 6]; ac_rfl
          _ ≤ firstPairMaxRatio w c ^ 7 * (X * firstPairMaxRatio w c ^ 6) := mul_le_mul_of_nonneg_left hProdLe2 zero_le
          _ = firstPairMaxRatio w c ^ 7 * X * firstPairMaxRatio w c ^ 6 := (mul_assoc _ _ _).symm
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 (pow_pos hm0 6))
        (mul_lt_of_lt_one_left hXPos16 (pow_lt_one₀ zero_le hem (by norm_num)))
  have hComboLtX : w (derivativeBracket D c 2 3) / maxCoordValuation w c ^ 2 * normalizedBracketSup D w c < X := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hF zero_le) ?_
    rcases max_choice (firstPairMaxRatio w c ^ 6 * normalizedFirstMinor D w c) (normalizedOcticDifference w c * normalizedBracketSup D w c / firstPairMaxRatio w c) with h | h <;>
      rw [h]
    · rw [mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hE6Le) hDomLt2
    · have h1 : normalizedOcticDifference w c * normalizedBracketSup D w c / firstPairMaxRatio w c * normalizedBracketSup D w c * firstPairMaxRatio w c ≤
          X * firstPairMaxRatio w c ^ 5 * firstPairMaxRatio w c := by
        calc normalizedOcticDifference w c * normalizedBracketSup D w c / firstPairMaxRatio w c * normalizedBracketSup D w c * firstPairMaxRatio w c = normalizedOcticDifference w c * normalizedBracketSup D w c ^ 2 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hm0.ne', sq, mul_assoc]
          _ ≤ X * firstPairMaxRatio w c ^ 6 := hProdLe2
          _ = X * firstPairMaxRatio w c ^ 5 * firstPairMaxRatio w c := by rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hm0)
        (mul_lt_of_lt_one_right hXPos16 (pow_lt_one₀ zero_le hem (by norm_num)))
  have hnn : normalizedBracketPairMax D w c * normalizedBracketSup D w c < X := by
    show max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) / maxCoordValuation w c ^ 2 * normalizedBracketSup D w c < X
    rcases max_choice (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) with h | h <;> rw [h]
    · exact hDomLt2
    · exact hComboLtX
  exact pow_lt_pow_left₀ hnn zero_le two_ne_zero

theorem mul_lt_of_lt_one_of_le {a b X : Γ} (ha : a < 1) (hb : b ≤ X) (hX : X ≠ 0) :
    a * b < X := by
  rcases eq_or_ne b 0 with rfl | hRatioNe10
  · rw [mul_zero]; exact zero_lt_iff.mpr hX
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (zero_lt_iff.mpr hRatioNe10) ha) hb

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
    (hXPos16 : X ≠ 0) : m ^ 8 * r * e ^ 2 < X := by
  have h : m ^ 8 * r * e ^ 2 ≤ m ^ 7 * (m * e) ^ 2 := by
    calc m ^ 8 * r * e ^ 2 ≤ m ^ 8 * m * e ^ 2 := mul_le_mul_left (mul_le_mul_right hr _) _
      _ = m ^ 7 * (m * e) ^ 2 := by
        rw [mul_pow, sq m, (pow_succ m 7 : m ^ 8 = m ^ 7 * m)]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  exact lt_of_le_of_lt h (mul_lt_of_lt_one_of_le (pow_lt_one₀ zero_le hm (by norm_num)) hX hXPos16)

theorem frame_small_factor_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hDiffBound11 : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c →
      normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c → w (derivativeBracket D c 2 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (derivativeBracket D c 0 2) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c →
      w (derivativeBracket D c 2 3) / maxCoordValuation w c ^ 2 ≤ max (firstPairMaxRatio w c ^ 6 * normalizedFirstMinor D w c) (normalizedOcticDifference w c * normalizedBracketSup D w c / firstPairMaxRatio w c))
    (hFrameBound7 : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 0) < maxCoordValuation w c → w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c →
      w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 → ∀ X : Γ, chartBound5 D w δ c ≤ w 2 * X →
      normalizedFirstMinor D w c * normalizedBracketSup D w c ≤ max (w 2 * X) (max ((w (c 0) / maxCoordValuation w c) ^ 7 * normalizedCubicMinor D w δ c 2 ^ 2)
        (normalizedOcticDifference w c * (w (c 0) / maxCoordValuation w c) * normalizedBracketSup D w c ^ 2)))
    (hCoordBound21 : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 1) < maxCoordValuation w c → w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c →
      w (derivativeBracket D c 0 2) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 → ∀ X : Γ, chartBound5 D w δ (kleinFourPermute 1 c) ≤ w 2 * X →
      normalizedFirstMinor D w c * normalizedBracketSup D w c ≤ max (w 2 * X) (max ((w (c 1) / maxCoordValuation w c) ^ 7 * normalizedCubicMinor D w δ c 3 ^ 2)
        (normalizedOcticDifference w c * (w (c 1) / maxCoordValuation w c) * normalizedBracketSup D w c ^ 2)))
    (hAI : ∀ c : Fin 4 → F, NondegenerateSolution D c → w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c →
      normalizedCubicMinor D w δ c 3 ≤ max (normalizedCubicMinor D w δ c 2) (normalizedFirstMinor D w c))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hem : firstPairMaxRatio w c < 1)
    (hR : normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c ∧ normalizedCubicMinor D w δ c 2 < firstPairMaxRatio w c * normalizedBracketSup D w c)
    (hMaxEq14 : w (c 0) ≠ w (c 1))
    (hz : primaryBoundSquared D w δ c = X ^ 2)
    (hd : ¬ primaryBoundSquared D w δ c ≤ (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2)
    (hChartBound4 : chartBoundSup D w δ c ≤ w 2 * X) :
    (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 < X ^ 2 := by
  obtain ⟨hpn, hRSnd⟩ := hR
  have hNonzero : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hle : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hN : 0 < maxCoordValuation w c := lt_of_lt_of_le (zero_lt_iff.mpr (hNonzero 0)) (hle 0)
  have hRatioLt5 : max (w (c 0)) (w (c 1)) / maxCoordValuation w c < 1 := hem
  have hM : max (w (c 0)) (w (c 1)) < maxCoordValuation w c := (div_lt_one₀ hN).mp hRatioLt5
  have hC0Lt : w (c 0) < maxCoordValuation w c := lt_of_le_of_lt (le_max_left _ _) hM
  have hc1Lt2 : w (c 1) < maxCoordValuation w c := lt_of_le_of_lt (le_max_right _ _) hM
  have hsub : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination hs.eq
  have hDiffLt3 : w (c 1 ^ 8 - c 0 ^ 8) < maxCoordValuation w c ^ 8 :=
    w.map_sub_lt (by rw [map_pow]; exact pow_lt_pow_left₀ hc1Lt2 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ hC0Lt zero_le (by norm_num))
  have hA : w (c 2) = maxCoordValuation w c → w (c 3) = maxCoordValuation w c := by
    intro he
    by_contra h3
    have hCThreeLtMax : w (c 3) < maxCoordValuation w c := lt_of_le_of_ne (hle 3) h3
    have hWitness : w (c 3 ^ 8 - c 2 ^ 8) = maxCoordValuation w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_right (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ hCThreeLtMax zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at hWitness
    exact absurd hWitness (ne_of_lt hDiffLt3)
  have hB : w (c 3) = maxCoordValuation w c → w (c 2) = maxCoordValuation w c := by
    intro he
    by_contra h2'
    have hC2Lt : w (c 2) < maxCoordValuation w c := lt_of_le_of_ne (hle 2) h2'
    have hWitness : w (c 3 ^ 8 - c 2 ^ 8) = maxCoordValuation w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_left (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ hC2Lt zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at hWitness
    exact absurd hWitness (ne_of_lt hDiffLt3)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : maxCoordValuation w c = w (c i) := hi
  obtain ⟨hC2Eq, hC3Eq2⟩ : w (c 2) = maxCoordValuation w c ∧ w (c 3) = maxCoordValuation w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt hC0Lt)
    · exact absurd hi' (ne_of_gt hc1Lt2)
    · exact ⟨hi'.symm, hA hi'.symm⟩
    · exact ⟨hB hi'.symm, hi'.symm⟩
  have hbe : w (octicDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := valuation_sub_of_ne w _ _ hMaxEq14
  have hnb : normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8 := by
    unfold normalizedOcticDifference firstPairMaxRatio; rw [hbe, div_pow]
  have hE : firstPairMaxRatio w c * normalizedBracketSup D w c ≠ 0 := (lt_of_le_of_lt zero_le hpn).ne'
  have hRatioNe11 : firstPairMaxRatio w c ≠ 0 := left_ne_zero_of_mul hE
  have hLamNe9 : normalizedBracketSup D w c ≠ 0 := right_ne_zero_of_mul hE
  have hRatioLeOne6 : firstPairMaxRatio w c ≤ 1 := hem.le
  have hFourVal2 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_of_le h2 h2.le one_ne_zero
  have hpos : octicPairingBoundTerm D w c = (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 4 := by
    have hmax : max (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8) = firstPairMaxRatio w c ^ 8 := by
      rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le hFourVal2.le)
    unfold octicPairingBoundTerm
    rw [hmax, hnb, div_eq_iff (mul_ne_zero (pow_ne_zero _ hRatioNe11) (pow_ne_zero _ hRatioNe11)),
      mul_pow, ← pow_mul, ← pow_add, mul_comm (firstPairMaxRatio w c ^ 4) (normalizedBracketSup D w c ^ 4), mul_assoc,
      ← pow_add]
  have hXE : (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2 ≤ X := by
    refine le_of_not_gt fun hlt => ?_
    have h1 : X ^ 2 < ((firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
    have h2' : octicPairingBoundTerm D w c ≤ X ^ 2 := by
      rw [← hz]; unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hpos, (pow_mul _ 2 2 : (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 4 = _)] at h2'
    exact absurd h2' (not_le.mpr h1)
  have hDigitBound : w (derivativeBracket D c 2 3) / maxCoordValuation w c ^ 2 ≤
      max (firstPairMaxRatio w c ^ 6 * normalizedFirstMinor D w c) (firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c) := by
    have h := hAF c hs hC2Eq hC3Eq2
    rwa [hnb, (pow_succ (firstPairMaxRatio w c) 7 : firstPairMaxRatio w c ^ 8 = firstPairMaxRatio w c ^ 7 * firstPairMaxRatio w c), mul_right_comm,
      mul_div_cancel_right₀ _ hRatioNe11] at h
  have hCombo23Lt3 : w (derivativeBracket D c 2 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    have hN2 : 0 < maxCoordValuation w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN.ne')
    refine (div_lt_iff₀ hN2).mp (lt_of_le_of_lt hDigitBound (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hRatioLeOne6))
        (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le hRatioLeOne6))
    · exact mul_lt_of_lt_one_of_le (pow_lt_one₀ zero_le hem (by norm_num)) le_rfl hLamNe9
  have hr0 : w (c 0) / maxCoordValuation w c ≤ firstPairMaxRatio w c := by
    unfold firstPairMaxRatio
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_left (w (c 0)) (w (c 1))) (maxCoordValuation w c)⁻¹
  have hr1 : w (c 1) / maxCoordValuation w c ≤ firstPairMaxRatio w c := by
    unfold firstPairMaxRatio
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_right (w (c 0)) (w (c 1))) (maxCoordValuation w c)⁻¹
  have hPermBoundLeTwoX : ∀ k, chartBound5 D w δ (kleinFourPermute k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k c)) (Finset.mem_univ k)) hChartBound4
  have hTermLt : w 2 * X < X := mul_lt_of_lt_one_of_le h2 le_rfl hX
  have hDomLt : normalizedFirstMinor D w c * normalizedBracketSup D w c < X := by
    rcases lt_or_gt_of_ne hMaxEq14 with h | h
    · have hla := (hDiffBound11 c hs hC2Eq hC3Eq2 hpn hCombo23Lt3).1 h.le
      refine lt_of_le_of_lt (hFrameBound7 c hs hC0Lt hC2Eq hC3Eq2 hla X (hPermBoundLeTwoX 0)) (max_lt hTermLt (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr0 hRatioLeOne6)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ hRSnd zero_le two_ne_zero) hXE)
      · rw [hnb]; exact small_factor_square_bound hem hr0 hXE hX
    · have hla := (hDiffBound11 c hs hC2Eq hC3Eq2 hpn hCombo23Lt3).2 h.le
      have hGenLt : normalizedCubicMinor D w δ c 3 < firstPairMaxRatio w c * normalizedBracketSup D w c :=
        lt_of_le_of_lt (hAI c hs hC2Eq hC3Eq2) (max_lt hRSnd hpn)
      refine lt_of_le_of_lt (hCoordBound21 c hs hc1Lt2 hC2Eq hC3Eq2 hla X (hPermBoundLeTwoX 1)) (max_lt hTermLt (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr1 hRatioLeOne6)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ hGenLt zero_le two_ne_zero) hXE)
      · rw [hnb]; exact small_factor_square_bound hem hr1 hXE hX
  have hOLt3 : normalizedBracketPairMax D w c * normalizedBracketSup D w c < X := by
    unfold normalizedBracketPairMax
    rcases max_choice (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) with h | h <;> rw [h]
    · exact hDomLt
    · refine lt_of_le_of_lt (mul_le_mul_left hDigitBound _) ?_
      rcases max_choice (firstPairMaxRatio w c ^ 6 * normalizedFirstMinor D w c) (firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c) with h' | h' <;>
        rw [h']
      · rw [mul_assoc]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hRatioLeOne6)) hDomLt
      · have he : firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c * normalizedBracketSup D w c =
            firstPairMaxRatio w c ^ 5 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2 := by
          rw [mul_pow, sq (normalizedBracketSup D w c), (pow_add (firstPairMaxRatio w c) 5 2 : firstPairMaxRatio w c ^ 7 = _)]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [he]
        exact mul_lt_of_lt_one_of_le (pow_lt_one₀ zero_le hem (by norm_num)) hXE hX
  exact pow_lt_pow_left₀ hOLt3 zero_le two_ne_zero

end dyadic_frame_reduction

theorem dyadic_frame_reduction (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X) :
    (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hX : X ≠ 0 := ht.1.1
  have hTwoLt : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  by_cases hd : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤
      (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) *
        normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · rw [derivation_scale_comparison D S.projectedUnitValuation S.δ0 _ hd] at hN
    exact lt_of_le_small_mul hTwoLt hX hN
  ·
    have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have hMatched11 : NondegenerateSolution D (selectedColumn a (algebraMap K F z) (i, s)) :=
      (choice4 K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hTwoLt S.generatorPencil2 hζ hs (i, s)).1
    have hChartBound4 : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X := by
      unfold secondaryBound at hN
      rwa [if_neg hd] at hN
    have hRed := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_scale_bound D S.projectedUnitValuation S.δ0 translationBound hTwoLt S.generatorPencil2
    have hAB := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_error_bound D S.projectedUnitValuation S.δ0 S.generatorPencil2
    have hAC := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_max_bound D S.projectedUnitValuation S.δ0 hRed hAB hTwoLt S.generatorPencil2
    have hAD := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_dyadic_scale_bound D S.projectedUnitValuation S.δ0 hRed hAB hTwoLt S.generatorPencil2
    have hDiffBound11 := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_difference_bound D S.projectedUnitValuation
    have hAF := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_ratio_bound2 D S.projectedUnitValuation
    have hFrameBound7 := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_product_estimate D S.projectedUnitValuation S.δ0
    have hCoordBound21 := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_coordinate_bound D S.projectedUnitValuation S.δ0
    have hAI := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_power_bound D S.projectedUnitValuation S.δ0 translationBound hTwoLt S.generatorPencil2
    by_cases hem : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < 1
    · have hR' := hR
      rw [IsAdmissibleBlock, if_pos hem] at hR'
      by_cases hMaxEq14 : S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s) 0) = S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s) 1)
      · exact ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_strict_comparison D S.projectedUnitValuation S.δ0 hAD hDiffBound11 hAF hFrameBound7 hTwoLt X hX _ hMatched11 hem hR' hMaxEq14
          h2 hd hChartBound4
      · exact ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_small_factor_bound D S.projectedUnitValuation S.δ0 hDiffBound11 hAF hFrameBound7 hCoordBound21 hAI hTwoLt X hX _ hMatched11 hem hR'
          hMaxEq14 h2 hd hChartBound4
    · have hR' := hR
      rw [IsAdmissibleBlock, if_neg hem] at hR'
      exact ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.dyadic_frame_reduction.frame_normalized_bound2 D S.projectedUnitValuation S.δ0 hAC hAD hDiffBound11 hTwoLt X hX _ hMatched11 hem hR' h2 hd hChartBound4

theorem quad_norm_coordinate_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp [maxCoordValuation, Fin.univ_succ, max_assoc]

theorem quad_norm_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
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
    (hn : normalizedOcticDifference w b ≠ pairMaxRatio w b ^ 8) (s : Bool) : normalizedOcticDifference w (homogeneous_vanish_of_generic s b) < firstPairMaxRatio w (homogeneous_vanish_of_generic s b) ^ 8 := by
  have hDiffEq16 : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination hs.eq
  have hMaxNe9 : maxCoordValuation w b ≠ 0 := by
    have : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
    intro h; apply this; apply le_antisymm _ zero_le
    rw [← h, quad_norm_coordinate_bound]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < maxCoordValuation w b ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hMaxNe9)
  have hle : normalizedOcticDifference w b ≤ pairMaxRatio w b ^ 8 := by
    unfold normalizedOcticDifference pairMaxRatio; rw [div_pow, div_le_div_iff_of_pos_right hpos]
    have hMaxEq14 : w (octicDifference b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    have h23 : w (octicDifference b) ≤ max (w (b 2)) (w (b 3)) ^ 8 := by
      rw [hDiffEq16]; refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    rcases min_cases (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> assumption
  have hlt : normalizedOcticDifference w b < pairMaxRatio w b ^ 8 := lt_of_le_of_ne hle hn
  have hp : 0 < maxCoordValuation w b := zero_lt_iff.mpr hMaxNe9
  have hDegLe : pairMaxRatio w b ≤ firstPairMaxRatio w b := by
    unfold pairMaxRatio firstPairMaxRatio; exact (div_le_div_iff_of_pos_right hp).mpr (min_le_left _ _)
  have hDegLeSwap : pairMaxRatio w b ≤ firstPairMaxRatio w (swapPairs3 b) := by
    unfold pairMaxRatio firstPairMaxRatio; rw [quad_norm_pair_bound]
    exact (div_le_div_iff_of_pos_right hp).mpr (min_le_right _ _)
  have hOEq : normalizedOcticDifference w (swapPairs3 b) = normalizedOcticDifference w b := by
    unfold normalizedOcticDifference; rw [quad_norm_pair_bound]
    rw [show octicDifference (swapPairs3 b) = octicDifference b from hDiffEq16.symm]
  cases s
  · show normalizedOcticDifference w b < firstPairMaxRatio w b ^ 8
    exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le hDegLe 8)
  · show normalizedOcticDifference w (swapPairs3 b) < firstPairMaxRatio w (swapPairs3 b) ^ 8
    rw [hOEq]; exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le hDegLeSwap 8)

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
  have hSwapCoord2 : swapPairs3 c 1 = c 3 := rfl
  have hSwapC3 : swapPairs3 c 3 = c 1 := rfl
  unfold weightedSymbol
  rw [hba, hla, hSwapCoord2, hSwapC3]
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
    (hTwoValNe5 : w 2 < 1) (he1 : w e1 ≤ w 2) (hErrBound16 : w e2 ≤ w 2) (hE : w (2 * s) < X)
    (hT : w t < X) : w (s * e1 - (4 * t + 8 * s) * e2) < X := by
  have hW2Le : w 2 ≤ 1 := hTwoValNe5.le
  have hFourVal2 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact le_trans (mul_le_mul' le_rfl hW2Le) (by rw [mul_one]; exact hW2Le)
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w s * w e1 ≤ w s * w 2 := mul_le_mul' le_rfl he1
      _ = w (2 * s) := by rw [map_mul, mul_comm]
      _ < X := hE
  · rw [show 4 * t + 8 * s = 4 * (t + 2 * s) by ring, map_mul, map_mul]
    calc w 4 * w (t + 2 * s) * w e2 ≤ 1 * w (t + 2 * s) * 1 :=
          mul_le_mul' (mul_le_mul' hFourVal2 le_rfl) (le_trans hErrBound16 hW2Le)
      _ = w (t + 2 * s) := by rw [one_mul, mul_one]
      _ < X := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hT hE)

theorem derivation_two_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hTwoValNe5 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (two : (2 : F) ≠ 0) (hs : NondegenerateSolution D c)
    (hE : w (2 * scaledLambdaSquare D c) < X) (hT : w (derivationScale D c) < X) :
    w (weightedSymbol D δ c - weightedSymbol D δ (swapPairs3 c)) < X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hg1 : octicDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hRatio31Ne : c 3 / c 1 ≠ 0 := div_ne_zero h3 h1
  have hRatio13Ne : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : octicDifference c / c 1 ^ 8 = octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8 := by field_simp
  have he1 : w (δ (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
      δ (octicDifference c / c 1 ^ 8) / (octicDifference c / c 1 ^ 8)) ≤ w 2 := by
    rw [key]
    have hm := approximation_add_bound hA hg1 (pow_ne_zero 8 hRatio31Ne)
    have hp := approximation_power_bound hA hRatio31Ne 8
    push_cast at hp
    have e : δ (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) =
        -((δ (octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (octicDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) -
          δ (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) - δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8) +
          (δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8 - 8 * (δ (c 3 / c 1) / (c 3 / c 1)))) := by
      ring
    rw [e, Valuation.map_neg]
    exact le_trans (Valuation.map_add _ _ _) (max_le hm hp)
  have hErrBound16 : w (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) ≤ w 2 := by
    have hm := approximation_add_bound hA hRatio13Ne hRatio31Ne
    have hRatioMul : c 1 / c 3 * (c 3 / c 1) = 1 := by field_simp
    rw [hRatioMul, div_one] at hm
    have e : δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1) =
        δ 1 - (δ 1 - δ (c 1 / c 3) / (c 1 / c 3) - δ (c 3 / c 1) / (c 3 / c 1)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (approximation_mul_bound hA) hm)
  rw [derivation_approximation_error D δ hs two]
  exact valuation_two_error_bound w X _ _ _ _ hTwoValNe5 he1 hErrBound16 hE hT

theorem derivation_scale_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hTwoValNe5 : w 2 < 1) (two : (2 : F) ≠ 0) (hs : NondegenerateSolution D c) (hR : IsAdmissibleBlock D w δ c)
    (h2 : primaryBoundSquared D w δ c = X ^ 2) (hX : X ≠ 0) (hA : (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 < X ^ 2)
    (hnb : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8) : w (2 * scaledLambdaSquare D c) < X ∧ w (derivationScale D c) < X := by
  have hc : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hn := quad_norm_coordinate_bound w c
  have hMaxNe9 : maxCoordValuation w c ≠ 0 := by
    intro h; apply hc 0; apply le_antisymm _ zero_le
    rw [← h, hn]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnpos : 0 < maxCoordValuation w c := zero_lt_iff.mpr hMaxNe9
  have hDiffLt2 : w (octicDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold normalizedOcticDifference firstPairMaxRatio at hnb
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hMaxNe9))] at hnb
  have hMaxEq14 : w (c 0) = w (c 1) := valuation_eq_of_close_powers w hDiffLt2
  have hMaxEq : max (w (c 0)) (w (c 1)) = w (c 1) := by rw [hMaxEq14, max_self]
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · have hlt : max (w (c 0)) (w (c 1)) < maxCoordValuation w c := by
        unfold firstPairMaxRatio at hem; rwa [div_lt_iff₀ hnpos, one_mul] at hem
      rw [hn] at hlt ⊢
      rcases max_cases (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.symm
    · have he := hR.1
      unfold firstPairMaxRatio at he
      rw [quad_norm_pair_bound, div_eq_iff hMaxNe9, one_mul] at he
      exact he
  have hDiffEq16 : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold octicDifference; linear_combination hs.eq
  have hComboLt3 : w (c 2 ^ 8 - c 3 ^ 8) < max (w (c 2)) (w (c 3)) ^ 8 := by
    rw [← hDiffEq16, h23]
    exact hDiffLt2.trans_le (pow_le_pow_left₀ zero_le (hn ▸ le_max_left _ _) 8)
  have hc3 : w (c 3) = maxCoordValuation w c := by rw [← h23, valuation_eq_of_close_powers w hComboLt3, max_self]
  have hem : firstPairMaxRatio w c = w (c 1 / c 3) := by unfold firstPairMaxRatio; rw [hMaxEq, map_div₀, hc3]
  have hUnitRatioEq : normalizedOcticDifference w c = w (octicDifference c / c 3 ^ 8) := by unfold normalizedOcticDifference; rw [map_div₀, map_pow, hc3]
  have hRatioLeOne2 : firstPairMaxRatio w c ≤ 1 := by
    unfold firstPairMaxRatio; rw [div_le_iff₀ hnpos, one_mul, hn]; exact le_max_left _ _
  have hn2 : 0 < maxCoordValuation w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hMaxNe9)
  have hep : w (derivativeBracket D c 3 1 / c 3 ^ 2) ≤ normalizedBracketSup D w c := by
    unfold normalizedBracketSup; rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right hn2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hRatioBound22 : w (derivativeBracket D c 1 0 / c 3 ^ 2) ≤ normalizedBracketPairMax D w c := by
    unfold normalizedBracketPairMax; rw [map_div₀, map_pow, hc3]
    have : w (derivativeBracket D c 1 0) = w (derivativeBracket D c 0 1) := by
      rw [show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by unfold derivativeBracket; ring, Valuation.map_neg]
    rw [this]; exact (div_le_div_iff_of_pos_right hn2).mpr (le_max_left _ _)
  have hOLt2 : normalizedBracketPairMax D w c * normalizedBracketSup D w c < X := lt_of_pow_lt_pow_left' 2 hA
  constructor
  swap
  · have hComboIdent2 : derivationScale D c = (derivativeBracket D c 3 1 / c 3 ^ 2) * (derivativeBracket D c 1 0 / c 3 ^ 2) * (c 1 / c 3) *
        (c 0 / c 1) ^ 7 := by
      unfold derivationScale lam; field_simp
    have hRatioOne4 : w (c 0 / c 1) = 1 := by rw [map_div₀, hMaxEq14, div_self (hc 1)]
    rw [hComboIdent2, map_mul, map_mul, map_mul, map_pow, hRatioOne4, one_pow, mul_one, ← hem]
    calc _ ≤ normalizedBracketSup D w c * normalizedBracketPairMax D w c * 1 := mul_le_mul' (mul_le_mul' hep hRatioBound22) hRatioLeOne2
      _ = normalizedBracketPairMax D w c * normalizedBracketSup D w c := by rw [mul_one, mul_comm]
      _ < X := hOLt2
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
    have hDigitLe : w (derivativeBracket D c 3 1) ≤ w (derivativeBracket D c q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (3, 1))
    have hCombo31Ne : w (derivativeBracket D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.exists_nondegenerate_index 3 1 (by decide))
    have hDigitPos : 0 < w (derivativeBracket D c q.1 q.2) := lt_of_lt_of_le (zero_lt_iff.mpr hCombo31Ne) hDigitLe
    have hDigitNe : derivativeBracket D c q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff w).mp hDigitPos.ne'
    have hFEq2 : normalizedBracketSup D w c = w (derivativeBracket D c q.1 q.2 / c 3 ^ 2) := by
      unfold normalizedBracketSup; rw [hq, map_div₀, map_pow, hc3]
    have hU : w (c 1 / c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (div_ne_zero h1 h3)
    have hFourVal2 : w 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hTwoValNe5.le) (by rw [mul_one]; exact hTwoValNe5)
    have hMf : ∃ Mf : F, Mf ≠ 0 ∧ max (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8) = w Mf := by
      rcases le_total (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8) with h | h
      · refine ⟨4 * (c 1 / c 3) ^ 8, ?_, ?_⟩
        · have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
          exact mul_ne_zero h4 (pow_ne_zero _ (div_ne_zero h1 h3))
        · rw [max_eq_right h, hem, map_mul, map_pow]
      · exact ⟨octicDifference c / c 3 ^ 8, div_ne_zero hbe (pow_ne_zero _ h3), by rw [max_eq_left h, hUnitRatioEq]⟩
    obtain ⟨Mf, hMfSpec1, hMfSpec2⟩ := hMf
    have hMaxLt6 : w Mf < w (c 1 / c 3) ^ 8 := by
      rw [← hMfSpec2, ← hem]
      refine max_lt hnb (mul_lt_of_lt_one_left ?_ hFourVal2)
      rw [hem]; exact zero_lt_iff.mpr (pow_ne_zero _ hU)
    have hpos : octicPairingBoundTerm D w c = w ((derivativeBracket D c q.1 q.2 / c 3 ^ 2) ^ 4 * (octicDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * Mf)) := by
      unfold octicPairingBoundTerm; rw [hMfSpec2, hFEq2, hUnitRatioEq, hem]; simp only [map_div₀, map_mul, map_pow]
    have hPLe2 : octicPairingBoundTerm D w c ≤ X ^ 2 := by
      rw [← h2]; unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hDigitRatioLe : w (derivativeBracket D c 3 1 / derivativeBracket D c q.1 q.2) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ hDigitPos, one_mul]; exact hDigitLe
    have hIdentity11 : (2 * scaledLambdaSquare D c) ^ 2 * (c 1 / c 3) ^ 8 =
        (derivativeBracket D c q.1 q.2 / c 3 ^ 2) ^ 4 * (octicDifference c / c 3 ^ 8) ^ 2 / ((c 1 / c 3) ^ 4 * Mf) * Mf *
          (derivativeBracket D c 3 1 / derivativeBracket D c q.1 q.2) ^ 4 := by
      unfold scaledLambdaSquare lam; field_simp
    have e : w (2 * scaledLambdaSquare D c) ^ 2 * w (c 1 / c 3) ^ 8 =
        octicPairingBoundTerm D w c * w Mf * w (derivativeBracket D c 3 1 / derivativeBracket D c q.1 q.2) ^ 4 := by
      rw [hpos]; simp only [← map_pow, ← map_mul]; exact congrArg w hIdentity11
    have hX2 : 0 < X ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hX)
    have key : w (2 * scaledLambdaSquare D c) ^ 2 * w (c 1 / c 3) ^ 8 < X ^ 2 * w (c 1 / c 3) ^ 8 := by
      rw [e]
      calc octicPairingBoundTerm D w c * w Mf * w (derivativeBracket D c 3 1 / derivativeBracket D c q.1 q.2) ^ 4 ≤ X ^ 2 * w Mf * 1 :=
            mul_le_mul' (mul_le_mul' hPLe2 le_rfl) (pow_le_one₀ zero_le hDigitRatioLe)
        _ = X ^ 2 * w Mf := mul_one _
        _ < X ^ 2 * w (c 1 / c 3) ^ 8 := mul_lt_mul_of_pos_left hMaxLt6 hX2
    exact lt_of_pow_lt_pow_left' 2 (lt_of_mul_lt_mul_right' key)

theorem frame_reduction_of_error_bounds (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X) :
    normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hTwoValNe5 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hZPow8 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have two : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hPair := choice4 K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hTwoValNe5 S.generatorPencil2 hZPow8 hs (i, s)
  have hDiffPoly : NondegenerateSolution D (reorderCoordinates (algebraMap K F z) i a) :=
    (choice4 K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hTwoValNe5 S.generatorPencil2 hZPow8 hs (i, false)).1
  have hSc := hPair.1
  obtain ⟨eltE, heF⟩ := derivation_scale_bound hDataZ hF
  have hX : X ≠ 0 := ht.1.1
  have hnb : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) <
      firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 := derivation_approximation_bound hDiffPoly eltE s
  refine ⟨hnb, ?_⟩
  have hle : S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 ≤ X ^ 2 := by
    rw [← h2]; unfold primaryBoundSquared; rw [if_pos hnb]; exact le_max_right _ _
  have hle' : S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have hNonzero : S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ≠ X := by
    cases s
    · exact heF
    · have hA := dyadic_frame_reduction translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF true hR h2 hN
      obtain ⟨hE, hT⟩ := derivation_scale_error_bound D S.projectedUnitValuation S.δ0 _ X hTwoValNe5 two hSc hR h2 hX hA hnb
      have hd := derivation_two_error_bound D S.projectedUnitValuation S.δ0 _ X hTwoValNe5 S.generatorPencil2 two hSc hE hT
      have hSwapEq4 : swapPairs3 (selectedColumn a (algebraMap K F z) (i, true)) = reorderCoordinates (algebraMap K F z) i a := by
        funext k; fin_cases k <;> rfl
      rw [hSwapEq4] at hd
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
    (hpos : octicPairingBoundTerm D w c = X ^ 2) (hem : firstPairMaxRatio w c ≠ 0)
    (hd : X ^ 2 ≤ (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2) :
    normalizedOcticDifference w c ≤ w 4 * firstPairMaxRatio w c ^ 8 := by
  by_contra hlt
  rw [not_le] at hlt
  have hnb : 0 < normalizedOcticDifference w c := lt_of_le_of_lt zero_le hlt
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, sq]
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hep : normalizedBracketSup D w c ≠ 0 := by
    intro h0
    apply hX2
    rw [← hpos]
    simp [octicPairingBoundTerm, h0]
  have hmax : max (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8) = normalizedOcticDifference w c := max_eq_left hlt.le
  have hden : 0 < firstPairMaxRatio w c ^ 4 * normalizedOcticDifference w c := mul_pos (pow_pos (zero_lt_iff.mpr hem) 4) hnb
  have heq : normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c ^ 2 = X ^ 2 * (firstPairMaxRatio w c ^ 4 * normalizedOcticDifference w c) := by
    have h := hpos
    unfold octicPairingBoundTerm at h
    rw [hmax, div_eq_iff hden.ne'] at h
    exact h
  have hle : normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c ^ 2 ≤
      (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2 * (firstPairMaxRatio w c ^ 4 * normalizedOcticDifference w c) := by
    rw [heq]
    gcongr
  have hq : 0 < normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c := mul_pos (pow_pos (zero_lt_iff.mpr hep) 4) hnb
  have e1 : normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c ^ 2 = (normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c) * normalizedOcticDifference w c := by
    rw [sq, mul_assoc]
  have e2 : (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2 * (firstPairMaxRatio w c ^ 4 * normalizedOcticDifference w c) =
      (normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c) * (w 4 * firstPairMaxRatio w c ^ 8) := by
    rw [h4, show firstPairMaxRatio w c ^ 8 = firstPairMaxRatio w c ^ 4 * firstPairMaxRatio w c ^ 4 by rw [← pow_add]]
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
  have hValFactor : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [hValFactor]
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
  · have hY8Ne : y ^ 8 ≠ 0 := pow_ne_zero _ hy
    have hq : x / y ^ 8 ≠ 0 := div_ne_zero hx hY8Ne
    have h1 := approximation_product_estimate w δ hap (x / y ^ 8) (y ^ 8) hq hY8Ne
    rw [div_mul_cancel₀ x hY8Ne] at h1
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
    (h2 : w 2 < 1) (hY : w (Y - 1) < 1) (hTwoLt9 : w 2 < w (Y ^ 4 - 1))
    (hR : w (R - (Y ^ 4 - 1)) ≤ max (w (2 * (Y ^ 2 - 1))) (max (w 4) (w (Y ^ 8 - 1))))
    (hE : w E < w P * w (Y ^ 4 - 1)) (hEEq5 : E = P * (Y ^ 8 * a + R)) :
    w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1) := by
  set d := w (Y ^ 4 - 1) with hd
  have hYVal3 : w Y = 1 := by
    have e : Y = 1 + (Y - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hY]
  have hWYPow : ∀ n : ℕ, w (Y ^ n) = 1 := fun n => by rw [map_pow, hYVal3, one_pow]
  have hdPos9 : 0 < d := lt_of_le_of_lt zero_le' hTwoLt9
  have hdLtOne : d < 1 := by
    have e : Y ^ 4 - 1 = (Y - 1) * (Y ^ 3 + Y ^ 2 + Y + 1) := by ring
    have hq : w (Y ^ 3 + Y ^ 2 + Y + 1) ≤ 1 :=
      Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ (hWYPow 3).le
        (hWYPow 2).le) hYVal3.le) (map_one w).le
    rw [hd, e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hY
  have hMulLe33 : w (Y ^ 8 - 1) = d ^ 2 := by
    have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hTwoLt9, sq]
  have hDSqLt : d ^ 2 < d := by rw [sq]; exact mul_lt_of_lt_one_left hdPos9 hdLtOne
  have hdSqPos : 0 < d ^ 2 := pow_pos hdPos9 2
  have hRemLt2 : w (R - (Y ^ 4 - 1)) < d := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ (by rw [hMulLe33]; exact hDSqLt)))
    · have hq : w (Y ^ 2 - 1) ≤ 1 := Valuation.map_sub_le _ (hWYPow 2).le (map_one w).le
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hTwoLt9
    · have e : (4 : F) = 2 * 2 := by norm_num
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) hTwoLt9
  have hP : 0 < w P := by
    rcases eq_or_lt_of_le (zero_le' : (0 : Γ) ≤ w P) with h | h
    · rw [← h, zero_mul] at hE
      exact absurd hE (not_lt.mpr zero_le')
    · exact h
  have hS : w (Y ^ 8 * a + R) < d := by
    rw [hEEq5, map_mul, mul_lt_mul_iff_right₀ hP] at hE
    exact hE
  set u := Y ^ 8 * a + (Y ^ 4 - 1) with huDef
  have hu : w u < d := by
    have e : u = (Y ^ 8 * a + R) - (R - (Y ^ 4 - 1)) := by rw [huDef]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hS hRemLt2
  have key : Y ^ 16 * (a ^ 2 - (Y ^ 8 - 1)) =
      (Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2 := by
    rw [huDef]; ring
  have hw : w (a ^ 2 - (Y ^ 8 - 1)) =
      w ((Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2) := by
    rw [← key, map_mul, hWYPow, one_mul]
  rw [hw, hMulLe33]
  have t1 : w ((Y ^ 8 - 1) * (1 - Y ^ 16)) < d ^ 2 := by
    have e : 1 - Y ^ 16 = -((Y ^ 8 - 1) * (Y ^ 8 + 1)) := by ring
    have hq : w (Y ^ 8 + 1) ≤ 1 := Valuation.map_add_le _ (hWYPow 8).le (map_one w).le
    have hW1SubLt : w (1 - Y ^ 16) < 1 := by
      rw [e, Valuation.map_neg, map_mul, hMulLe33]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (lt_trans hDSqLt hdLtOne)
    rw [map_mul, hMulLe33]
    exact mul_lt_of_lt_one_right hdSqPos hW1SubLt
  have t2 : w (2 * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, ← hd, sq]
    exact mul_lt_mul_of_pos_right hTwoLt9 hdPos9
  have hCrossLt3 : w (2 * u * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, map_mul, ← hd, sq]
    refine mul_lt_mul_of_pos_right ?_ hdPos9
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hu
  have hSqLt4 : w (u ^ 2) < d ^ 2 := by
    rw [map_pow, sq, sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le zero_le')
      (mul_lt_mul_of_pos_right hu hdPos9)
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) hCrossLt3) hSqLt4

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

theorem max_coord_valuation_eq_of_val_eq4 {F : Type} [Field F] (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ)
    (h : ∀ k, w (g k) = N) : maxCoordValuation w g = N := by
  unfold maxCoordValuation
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
    (hMaxEq14 : w (derivativeBracket D g 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D g q.1 q.2))
    (h23 : w (derivativeBracket D g 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D g q.1 q.2)) :
    (∀ k, w (g k) = maxCoordValuation w g) ∧ w (g 2 / g 3 - 1) < 1 ∧ w (lam D g) = normalizedBracketSup D w g := by
  have hnA := max_coord_valuation_eq_of_val_eq4 w g N hN
  have hMaxNe10 : N ≠ 0 := by rw [← hN 0]; exact (map_ne_zero w).mpr (hg 0)
  have hMaxPowPos : 0 < N := zero_lt_iff.mpr hMaxNe10
  refine ⟨fun k => by rw [hnA, hN], ?_, ?_⟩
  · apply dyadic_fourth_power_bound w h2
    · rw [show g 2 / g 3 - 1 = (g 2 - g 3) / g 3 by field_simp [hg 3], map_div₀, hN 3,
        div_le_one₀ hMaxPowPos]
      exact Valuation.map_sub_le _ (hN 2).le (hN 3).le
    · rw [show (g 2 / g 3) ^ 8 - 1 = (g 2 ^ 8 - g 3 ^ 8) / g 3 ^ 8 by field_simp [hg 3],
        map_div₀, map_pow, hN 3, div_lt_one₀ (pow_pos hMaxPowPos 8)]
      exact hb
  · set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D g q.1 q.2) with hM
    set u : Fin 4 → F := fun k => g 1 * g 3 * (D (g k) / g k) with hu
    have hNN : N * N ≠ 0 := mul_ne_zero hMaxNe10 hMaxNe10
    have key : ∀ i j, w (derivativeBracket D g i j) = w (u j - u i) := by
      intro i j
      have e : derivativeBracket D g i j * (g 1 * g 3) = g i * g j * (u j - u i) := by
        simp only [derivativeBracket, hu]
        field_simp [hg i, hg j]
      have e' := congrArg w e
      rw [map_mul, map_mul, map_mul, map_mul, hN, hN, hN, hN] at e'
      exact mul_right_cancel₀ hNN (by rw [e', mul_comm])
    have hRatioNe12 : 0 < M := lt_of_le_of_lt zero_le hMaxEq14
    have h31 : w (derivativeBracket D g 3 1) = M := by
      refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D g q.1 q.2))
        (Finset.mem_univ (3, 1))) (not_lt.mp fun hlt => ?_)
      have hd : ∀ k, w (u k - u 1) < M := by
        intro k
        fin_cases k
        · show w (u 0 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hMaxEq14
        · show w (u 1 - u 1) < M
          simp [hRatioNe12]
        · show w (u 2 - u 1) < M
          rw [show u 2 - u 1 = (u 3 - u 1) - (u 3 - u 2) by ring]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_sub_swap, ← key]; exact hlt
          · rw [← key]; exact h23
        · show w (u 3 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hlt
      have hBound156 : M < M := by
        rw [Finset.sup_lt_iff (by simpa using hRatioNe12)]
        intro q _
        rw [key, show u q.2 - u q.1 = (u q.2 - u 1) - (u q.1 - u 1) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd _) (hd _))
      exact lt_irrefl _ hBound156
    rw [lam, map_div₀, map_mul, h31, hN, hN, normalizedBracketSup, hnA, sq]

theorem derivation_residual_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : ¬ firstPairMaxRatio w c < 1)
    (hR : firstPairMaxRatio w (swapPairs3 c) = 1 ∧ normalizedOcticDifference w c < 1 ∧ normalizedBracketPairMax D w c < normalizedBracketSup D w c ∧ normalizedCubicMinorSup D w δ c < normalizedBracketSup D w c) :
    ∀ g ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)), (∀ k, w (g k) = maxCoordValuation w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = normalizedBracketSup D w g := by
  have hNonzero := hs.ne
  set N := maxCoordValuation w c with hNSpec
  have hc0 : 0 < w (c 0) := (Valuation.pos_iff w).mpr (hNonzero 0)
  have hle : ∀ k, w (c k) ≤ N := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hMaxPowPos : 0 < N := lt_of_lt_of_le hc0 (hle 0)
  have hMaxNe10 : N ≠ 0 := hMaxPowPos.ne'
  have hbe : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold octicDifference
    linear_combination hs.eq
  have hb : w (octicDifference c) < N ^ 8 := by
    have h := hR.2.1
    unfold normalizedOcticDifference at h
    rwa [div_lt_one₀ (pow_pos hMaxPowPos 8)] at h
  have hMax01Eq : max (w (c 0)) (w (c 1)) = N := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => hem ?_)
    unfold firstPairMaxRatio
    rw [div_lt_one₀ hMaxPowPos]
    exact hlt
  obtain ⟨h0, h1⟩ := valuation_pair_of_common_bound w (c 0) (c 1) N (by unfold octicDifference at hb; exact hb) hMax01Eq
  have hac : ∀ i, swapPairs3 c (i + 2) = c i := by
    intro i
    fin_cases i <;> rfl
  have hMax23Eq3 : max (w (c 2)) (w (c 3)) = N := by
    have h := hR.1
    unfold firstPairMaxRatio at h
    have hNormPos : 0 < maxCoordValuation w (swapPairs3 c) := lt_of_lt_of_le hc0
      (by rw [← hac 0]; exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ _))
    rw [div_eq_one_iff_eq hNormPos.ne'] at h
    change max (w (c 2)) (w (c 3)) = maxCoordValuation w (swapPairs3 c) at h
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    rw [h, ← h0, ← hac 0]
    exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ _)
  obtain ⟨h2', h3⟩ := valuation_pair_of_common_bound w (c 2) (c 3) N (by rw [← hbe]; exact hb) hMax23Eq3
  have hN : ∀ k, w (c k) = N := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2'
    · exact h3
  have hnn := hR.2.2.1
  unfold normalizedBracketPairMax normalizedBracketSup at hnn
  rw [div_lt_div_iff_of_pos_right (pow_pos hMaxPowPos 2)] at hnn
  have hpa : ∀ i j, derivativeBracket D (swapPairs3 c) (i + 2) (j + 2) = derivativeBracket D c i j := by
    intro i j
    simp only [derivativeBracket, hac]
  have hSupLe : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 c) q.1 q.2) := by
    refine Finset.sup_le fun q _ => ?_
    rw [← hpa]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  intro g hg
  rcases hg with rfl | rfl
  · exact derivation_residual_bound D w g N h2 hNonzero hN (by rw [← hbe]; exact hb)
      (lt_of_le_of_lt (le_max_left _ _) hnn) (lt_of_le_of_lt (le_max_right _ _) hnn)
  · have hValEq74 : derivativeBracket D (swapPairs3 c) 0 1 = derivativeBracket D c 2 3 := hpa 2 3
    have hComboSwap : derivativeBracket D (swapPairs3 c) 2 3 = derivativeBracket D c 0 1 := hpa 0 1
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
    · rw [hValEq74]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hnn hSupLe)
    · rw [hComboSwap]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnn hSupLe)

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
  have hYVal3 : w Y ≤ 1 := by
    have e : Y = (Y - 1) + 1 := by ring
    rw [e]
    exact Valuation.map_add_le w hY.le (by rw [map_one])
  have hk : ∀ k : ℕ, w (Y ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' hYVal3 k
  have hs : w (((Y ^ 3 + Y ^ 2) + Y) + 1) ≤ 1 :=
    Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w (hk 3) (hk 2)) hYVal3)
      (by rw [map_one])
  have e : Y ^ 4 - 1 = (Y - 1) * (((Y ^ 3 + Y ^ 2) + Y) + 1) := by ring
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hY

theorem derivation_leading_term_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : ¬ firstPairMaxRatio w c < 1)
    (hu : ∀ g ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)), (∀ k, w (g k) = maxCoordValuation w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = normalizedBracketSup D w g)
    (hpos : octicPairingBoundTerm D w c = X ^ 2) (hlt : w 4 * firstPairMaxRatio w c ^ 8 < normalizedOcticDifference w c)
    (hSymbolSqLt : w (weightedSymbol D δ c) ^ 2 < X ^ 2)
    (hcc : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) ≤ w 2 * max (w (scaledLambdaSquare D c))
      (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) -
        8 * scaledLambdaSquare D c))) :
    ∀ g ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)), w 2 < w ((g 2 / g 3) ^ 4 - 1) ∧
      X = normalizedBracketSup D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1) ∧
      w (weightedSymbol D δ g) < w ((g 3 / g 1) ^ 4 * lam D g ^ 2) * w ((g 2 / g 3) ^ 4 - 1) := by
  have hNonzero := hs.ne
  obtain ⟨hu0, hUMid, hLamNe8⟩ := hu c (Set.mem_insert _ _)
  obtain ⟨-, -, hLamSwapNe⟩ := hu (swapPairs3 c) (Set.mem_insert_of_mem _ rfl)
  have hnA : maxCoordValuation w c ≠ 0 := by rw [← hu0 0]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hNormPos22 : 0 < maxCoordValuation w c := zero_lt_iff.mpr hnA
  have hRatioLeOne6 : firstPairMaxRatio w c = 1 := by
    unfold firstPairMaxRatio
    rw [hu0 0, hu0 1, max_self, div_self hnA]
  rw [hRatioLeOne6, one_pow, mul_one] at hlt
  have hUnitBEq3 : octicDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    have h3 := hNonzero 3
    unfold octicDifference
    rw [div_pow]
    field_simp
    linear_combination hs.eq
  have hDiffEq15 : octicDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have h1 := hNonzero 1
    unfold octicDifference
    rw [div_pow]
    field_simp
  have hOEq2 : normalizedOcticDifference w c = w ((c 2 / c 3) ^ 8 - 1) := by
    unfold normalizedOcticDifference
    rw [hUnitBEq3, map_mul, map_pow, hu0 3, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  have hOEq : normalizedOcticDifference w c = w ((c 0 / c 1) ^ 8 - 1) := by
    unfold normalizedOcticDifference
    rw [hDiffEq15, map_mul, map_pow, hu0 1, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  obtain ⟨hRatioA, hRatioPowLt⟩ := valuation_of_four_lt_value w (c 2 / c 3) (hOEq2 ▸ hlt)
  obtain ⟨hFourthLe2, hRatioPowNe⟩ := valuation_of_four_lt_value w (c 0 / c 1) (hOEq ▸ hlt)
  have hValEq2 : w ((c 0 / c 1) ^ 4 - 1) = w ((c 2 / c 3) ^ 4 - 1) := by
    rw [← pow_left_inj₀ zero_le zero_le two_ne_zero, ← hRatioPowNe, ← hOEq, hOEq2, hRatioPowLt]
  have hdLtOne : w ((c 2 / c 3) ^ 4 - 1) < 1 := valuation_of_close_difference w _ hUMid
  have hdPos9 : 0 < w ((c 2 / c 3) ^ 4 - 1) := lt_of_le_of_lt zero_le hRatioA
  have hDefectNe : normalizedOcticDifference w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have hLamNe10 : lam D c ≠ 0 :=
    div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hLamNe9 : 0 < normalizedBracketSup D w c := by
    rw [← hLamNe8]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hLamNe10)
  have hFSqPos : 0 < normalizedBracketSup D w c ^ 2 := pow_pos hLamNe9 2
  have hLogDerivEq3 : lam D (swapPairs3 c) = - lam D c := by
    unfold lam derivativeBracket swapPairs3
    simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero]
    ring
  have hFSwapEq : normalizedBracketSup D w (swapPairs3 c) = normalizedBracketSup D w c := by
    rw [← hLamSwapNe, hLogDerivEq3, Valuation.map_neg, hLamNe8]
  have hX : X = normalizedBracketSup D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1) := by
    have hp : octicPairingBoundTerm D w c = normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c := by
      unfold octicPairingBoundTerm
      simp only [hRatioLeOne6, one_pow, one_mul, mul_one]
      rw [max_eq_left hlt.le, sq, mul_div_assoc, mul_div_cancel_right₀ _ hDefectNe]
    rw [hp, hOEq2, hRatioPowLt] at hpos
    have e : X ^ 2 = (normalizedBracketSup D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1)) ^ 2 := by
      rw [← hpos]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp e
  have hXPos16 : 0 < X := by rw [hX]; exact mul_pos hFSqPos hdPos9
  have hWSymLt : w (weightedSymbol D δ c) < X := (sq_lt_sq₀ zero_le zero_le).mp hSymbolSqLt
  have hEightLe9 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * (2 * 2) by norm_num, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)
  have hEightLe5 : w 8 ≤ 1 := le_trans hEightLe9 h2.le
  have hdiff : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) < X := by
    by_cases hTwoNe2 : (2 : F) = 0
    · rw [hTwoNe2, map_zero, zero_mul] at hcc
      exact lt_of_le_of_lt hcc hXPos16
    have h1 := hNonzero 1
    have h3 := hNonzero 3
    have hDiffNe8 : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
    have hWUnitB : w (octicDifference c) = normalizedOcticDifference w c * maxCoordValuation w c ^ 8 := by
      unfold normalizedOcticDifference
      rw [div_mul_cancel₀ _ (pow_ne_zero 8 hnA)]
    have hScaleEq33 : w 2 * w (scaledLambdaSquare D c) = normalizedBracketSup D w c ^ 2 * normalizedOcticDifference w c := by
      have e : scaledLambdaSquare D c * (2 * c 1 ^ 4 * c 3 ^ 4) = lam D c ^ 2 * octicDifference c := by
        unfold scaledLambdaSquare
        field_simp
      have e1 := congrArg w e
      simp only [map_mul, map_pow, hu0 1, hu0 3, hLamNe8, hWUnitB] at e1
      apply mul_right_cancel₀ (pow_ne_zero 8 hnA)
      calc w 2 * w (scaledLambdaSquare D c) * maxCoordValuation w c ^ 8 = w (scaledLambdaSquare D c) * (w 2 * maxCoordValuation w c ^ 4 * maxCoordValuation w c ^ 4) := by
            rw [show w 2 * maxCoordValuation w c ^ 4 * maxCoordValuation w c ^ 4 = w 2 * maxCoordValuation w c ^ 8 by
              rw [mul_assoc, ← pow_add]]
            ac_rfl
        _ = normalizedBracketSup D w c ^ 2 * (normalizedOcticDifference w c * maxCoordValuation w c ^ 8) := e1
        _ = normalizedBracketSup D w c ^ 2 * normalizedOcticDifference w c * maxCoordValuation w c ^ 8 := by rw [mul_assoc]
    have hG : octicDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [hUnitBEq3]
      field_simp
    have hDRatio : D (c 2 / c 3) * c 3 ^ 2 = derivativeBracket D c 3 2 := by
      unfold derivativeBracket
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have hDerivPow4 : D (octicDifference c / c 3 ^ 8) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [hG, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hwB : w (c 2 / c 3) = 1 := by
      rw [map_div₀, hu0 2, hu0 3, div_self hnA]
    have hDerivLe : w (D (c 2 / c 3)) ≤ normalizedBracketSup D w c := by
      have e := congrArg w hDRatio
      rw [map_mul, map_pow, hu0 3] at e
      have hle : w (derivativeBracket D c 3 2) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
        unfold normalizedBracketSup
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
        exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
          (Finset.mem_univ (3, 2))
      rw [← e] at hle
      exact (mul_le_mul_iff_left₀ (pow_pos hNormPos22 2)).mp hle
    set T := octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))
      with hTDef
    have eT : T * (2 * c 1 ^ 4) = lam D c * c 3 ^ 4 * D (octicDifference c / c 3 ^ 8) := by
      rw [hTDef]
      field_simp
    have hT : w 2 * w T ≤ w 8 * normalizedBracketSup D w c ^ 2 := by
      have e1 := congrArg w eT
      simp only [map_mul, map_pow, hu0 1, hu0 3, hLamNe8] at e1
      have e2 : w 2 * w T = normalizedBracketSup D w c * w (D (octicDifference c / c 3 ^ 8)) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hnA)
        calc w 2 * w T * maxCoordValuation w c ^ 4 = w T * (w 2 * maxCoordValuation w c ^ 4) := by ac_rfl
          _ = normalizedBracketSup D w c * maxCoordValuation w c ^ 4 * w (D (octicDifference c / c 3 ^ 8)) := e1
          _ = _ := by ac_rfl
      rw [e2, hDerivPow4, map_mul, map_mul, map_pow, hwB, one_pow, mul_one, sq]
      calc normalizedBracketSup D w c * (w 8 * w (D (c 2 / c 3))) ≤ normalizedBracketSup D w c * (w 8 * normalizedBracketSup D w c) := by
            gcongr
        _ = w 8 * (normalizedBracketSup D w c * normalizedBracketSup D w c) := by ac_rfl
    have hW2Lt : w 2 * w (scaledLambdaSquare D c) < X := by
      rw [hScaleEq33, hX, hOEq2, hRatioPowLt]
      apply mul_lt_mul_of_pos_left _ hFSqPos
      calc w ((c 2 / c 3) ^ 4 - 1) ^ 2 < w ((c 2 / c 3) ^ 4 - 1) * 1 := by
            rw [sq]
            exact mul_lt_mul_of_pos_left hdLtOne hdPos9
        _ = _ := mul_one _
    have hW2TLt : w 2 * w T < X := by
      refine lt_of_le_of_lt hT ?_
      rw [hX, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hEightLe9 hRatioA) hFSqPos
    have hL : w (T - 8 * scaledLambdaSquare D c) ≤ max (w T) (w (scaledLambdaSquare D c)) :=
      Valuation.map_sub_le w (le_max_left _ _)
        (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hEightLe5) (le_max_right _ _))
    have hmax : ∀ a b : Γ, w 2 * a < X → w 2 * b < X → w 2 * max a b < X := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    refine lt_of_le_of_lt hcc (hmax _ _ hW2Lt ?_)
    exact lt_of_le_of_lt (by gcongr) (hmax _ _ hW2TLt hW2Lt)
  have hWSymSwapLt : w (weightedSymbol D δ (swapPairs3 c)) < X := by
    have e : weightedSymbol D δ (swapPairs3 c) = (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) + weightedSymbol D δ c := by ring
    rw [e]
    exact Valuation.map_add_lt w hdiff hWSymLt
  have hRatio31Unit : w ((c 3 / c 1) ^ 4 * lam D c ^ 2) = normalizedBracketSup D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, hLamNe8]
  have hVal13 : w ((c 1 / c 3) ^ 4 * lam D (swapPairs3 c) ^ 2) = normalizedBracketSup D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, hLamSwapNe,
      hFSwapEq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro g (rfl | rfl)
  · refine ⟨hRatioA, hX, ?_⟩
    rw [hRatio31Unit, ← hX]
    exact hWSymLt
  · show w 2 < w ((c 0 / c 1) ^ 4 - 1) ∧ X = normalizedBracketSup D w (swapPairs3 c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ∧
      w (weightedSymbol D δ (swapPairs3 c)) < w ((c 1 / c 3) ^ 4 * lam D (swapPairs3 c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1)
    rw [hFSwapEq, hVal13, hValEq2, ← hX]
    exact ⟨hRatioA, rfl, hWSymSwapLt⟩

theorem derivation_linear_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0) :
    firstChartExpression D δ g = (g 1 * g 2 * g 3) ^ 2 * ((4 * deletedRowDerivativeMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) / g 0 ^ 7 := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  unfold firstChartExpression scaledDeletedRowMinor lam derivativeBracket
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem derivation_quadratic_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = maxCoordValuation w g) :
    chartBound5 D w δ g = w ((4 * deletedRowDerivativeMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) := by
  have hN : maxCoordValuation w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  unfold chartBound5
  rw [if_pos (hu 0), derivation_linear_error_bound D δ g hg, map_div₀, map_mul, map_pow, map_pow,
    map_mul, map_mul, hu 0, hu 1, hu 2, hu 3, mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN)]
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem derivation_combined_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = maxCoordValuation w g)
    (hm : w (deletedRowDerivativeMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (derivativeBracket D g 3 1) * w (g 2)) (w (g 1) * w (derivativeBracket D g 3 2))) :
    w (4 * deletedRowDerivativeMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * w 2 * w 2 * normalizedBracketSup D w g := by
  have hN : maxCoordValuation w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  have hP : g 1 * g 2 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hg 1) (hg 2)) (hg 3)
  have hsup : ∀ i j, w (derivativeBracket D g i j) ≤ normalizedBracketSup D w g * maxCoordValuation w g ^ 2 := by
    intro i j
    unfold normalizedBracketSup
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
      normalizedBracketSup D w g * maxCoordValuation w g ^ 2 * maxCoordValuation w g := by
    rw [hu 1, hu 2]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hsup 3 1) zero_le'
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup 3 2) zero_le'
  have hpos : 0 < maxCoordValuation w g * maxCoordValuation w g * maxCoordValuation w g := by
    have := zero_lt_iff.mpr hN
    positivity
  rw [e1, map_div₀, map_mul, map_mul, map_mul, map_mul, hu 1, hu 2, hu 3, div_le_iff₀ hpos]
  calc w 2 * w 2 * w (deletedRowDerivativeMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3))
      ≤ w 2 * w 2 * (w 2 * (normalizedBracketSup D w g * maxCoordValuation w g ^ 2 * maxCoordValuation w g)) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmax zero_le'))
          zero_le'
    _ = w 2 * w 2 * w 2 * normalizedBracketSup D w g * (maxCoordValuation w g * maxCoordValuation w g * maxCoordValuation w g) := by
        simp only [sq]; ac_rfl

theorem valuation_linear_residual_bound {F : Type} [Field F] (w : Valuation F Γ) (Y L μ m a : F)
    (e : Γ) (h2 : w 2 < 1) (hL : w L = e) (he : e ≠ 0) (hd : w 2 < w (Y ^ 4 - 1))
    (hQ : w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * w (Y ^ 4 - 1)))
    (hε : w (m - a * L) ≤ w 2 * w 2 * w 2 * e)
    (ha : w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1)) :
    w (μ + (Y ^ 8 - 1) * L) < w ((Y ^ 8 - 1) * L) := by
  set d := w (Y ^ 4 - 1) with hdDef
  have hdPos9 : 0 < d := lt_of_le_of_lt zero_le' hd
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
      _ < d * (e ^ 2 * d) := mul_lt_mul_of_pos_right hd (mul_pos (pow_pos he0 2) hdPos9)
      _ = d * d * (e * e) := by simp only [sq]; ac_rfl
  have t2 : w ((a ^ 2 - (Y ^ 8 - 1)) * L ^ 2) < d * d * (e * e) := by
    rw [map_mul, map_pow, hL, ← hV, ← sq e]
    exact mul_lt_mul_of_pos_right ha (pow_pos he0 2)
  have hCrossLt3 : w (2 * a * L * (m - a * L)) < d * d * (e * e) := by
    rw [map_mul, map_mul, map_mul, hL]
    calc w 2 * w a * e * w (m - a * L) ≤ w 2 * d * e * (w 2 * w 2 * w 2 * e) := by gcongr
      _ = (w 2 * w 2 * w 2 * w 2) * (d * (e * e)) := by ac_rfl
      _ ≤ (w 2 * w 2 * w 2) * (d * (e * e)) := by
          gcongr
          exact mul_le_of_le_one_right' h2.le
      _ < d * (d * (e * e)) := mul_lt_mul_of_pos_right hMulLe33 (mul_pos hdPos9 hee)
      _ = d * d * (e * e) := by ac_rfl
  have hSqLt4 : w ((m - a * L) ^ 2) < d * d * (e * e) := by
    rw [map_pow, sq]
    calc w (m - a * L) * w (m - a * L) ≤ (w 2 * w 2 * w 2 * e) * (w 2 * w 2 * w 2 * e) :=
          mul_le_mul' hε hε
      _ = ((w 2 * w 2 * w 2) * (w 2 * w 2 * w 2)) * (e * e) := by ac_rfl
      _ < (d * d) * (e * e) :=
          mul_lt_mul_of_pos_right (mul_self_lt_mul_self zero_le' hMulLe33) hee
  have hlt : w (L * (μ + (Y ^ 8 - 1) * L)) < w (L * ((Y ^ 8 - 1) * L)) := by
    rw [hR, hT]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ hSqLt4)
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ hCrossLt3)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt t1 t2)
  rw [map_mul, map_mul w L ((Y ^ 8 - 1) * L), hL] at hlt
  exact (mul_lt_mul_iff_right₀ he0).mp hlt

theorem derivation_linear_residual_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (X : Γ)
    (h2 : w 2 < 1) (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = maxCoordValuation w g)
    (hla : w (lam D g) = normalizedBracketSup D w g) (hLamNe8 : lam D g ≠ 0) (hTwoLt9 : w 2 < w ((g 2 / g 3) ^ 4 - 1))
    (hX : X = normalizedBracketSup D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1)) (hValEqX3 : chartBound5 D w δ g ≤ w 2 * X)
    (hm : w (deletedRowDerivativeMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (derivativeBracket D g 3 1) * w (g 2)) (w (g 1) * w (derivativeBracket D g 3 2)))
    (ha : w ((4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) ^ 2 - ((g 2 / g 3) ^ 8 - 1)) <
      w ((g 2 / g 3) ^ 8 - 1)) :
    w (D (g 2 / g 3) / (g 2 / g 3) + ((g 2 / g 3) ^ 8 - 1) * lam D g) <
      w (((g 2 / g 3) ^ 8 - 1) * lam D g) := by
  have hQ := derivation_quadratic_error_bound D w δ g hg hu
  rw [hQ, hX] at hValEqX3
  have hε := derivation_combined_error_bound D w δ g hg hu hm
  have hL : 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g * lam D g =
      4 * symbol D δ (g 2 / g 3) (g 1 / g 3) := div_mul_cancel₀ _ hLamNe8
  refine valuation_linear_residual_bound w (g 2 / g 3) (lam D g) (D (g 2 / g 3) / (g 2 / g 3))
    (4 * deletedRowDerivativeMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3))
    (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) (normalizedBracketSup D w g) h2 hla ?_ hTwoLt9 hValEqX3 ?_ ha
  · rw [← hla]; exact (Valuation.ne_zero_iff w).mpr hLamNe8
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

theorem four_coordinate_linear_identity {F : Type} [Field F] (c0 c1 c2 lastCoord firstLambda L1 L2 lastLambda : F)
    (h : c0 ^ 8 + lastCoord ^ 8 = c1 ^ 8 + c2 ^ 8)
    (hD : c0 ^ 8 * firstLambda + lastCoord ^ 8 * lastLambda = c1 ^ 8 * L1 + c2 ^ 8 * L2) :
    c2 ^ 8 * (L2 - lastLambda) - c0 ^ 8 * (firstLambda - L1) = (c0 ^ 8 - c1 ^ 8) * (L1 - lastLambda) := by
  linear_combination (-1 : F) * hD + lastLambda * h

theorem four_coordinate_pair_identity2 {F : Type} [Field F] (c0 c1 c2 lastCoord d0 d1 d2 d3 : F)
    (h2 : (2 : F) = 0) (hc3 : lastCoord = -(c0 + c1 + c2)) (hLastSum : d3 = -(d0 + d1 + d2)) :
    (lastCoord * d1 - c1 * d3) * (c2 - lastCoord) * (c0 - c1) - c1 * (lastCoord * d2 - c2 * d3) * (c0 - c1) +
      lastCoord * (c1 * d0 - c0 * d1) * (c2 - lastCoord) = 0 := by
  subst hc3 hLastSum
  linear_combination
    c1 * (c0 + c1 + c2) * (c0 * d1 + c0 * d2 - c1 * d0 - c1 * d2 - c2 * d0 + c2 * d1) * h2

theorem derivation_coordinate_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (h2 : w 2 < 1)
    (hB : w (c 2 / c 3 - 1) < 1) (hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1)
    (hLogDerivLt3 : w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) <
      w (((c 2 / c 3) ^ 8 - 1) * lam D c))
    (hSwapLt : w (D (swapPairs3 c 2 / swapPairs3 c 3) / (swapPairs3 c 2 / swapPairs3 c 3) +
        ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1) * lam D (swapPairs3 c)) <
      w (((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1) * lam D (swapPairs3 c))) :
    False := by
  have hNonzero := hs.ne
  have hc0 := hNonzero 0
  have hc1 := hNonzero 1
  have hc2Max := hNonzero 2
  have hc3 := hNonzero 3
  have hac : swapPairs3 c 2 / swapPairs3 c 3 = c 0 / c 1 := by simp [swapPairs3]
  have hLamNeg : lam D (swapPairs3 c) = - lam D c := by
    simp only [lam, derivativeBracket, swapPairs3]
    simp
    ring
  rw [hac, hLamNeg] at hSwapLt
  rw [hac] at hA
  have hLamEq9 : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam derivativeBracket
    field_simp
  obtain ⟨hB1, hRatioPowLt⟩ := valuation_of_small_difference w (c 2 / c 3) hB
  obtain ⟨hA1, hRatioPowNe⟩ := valuation_of_small_difference w (c 0 / c 1) hA
  by_cases hTwoZero : (2 : F) = 0
  · have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination x * y * hTwoZero
    have hFrobenius10 : ∀ x y : F, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
      have e : (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
      rw [e, hsq, hsq, hsq]
      ring
    have hSumPow8 : (c 0 + c 1 + c 2 + c 3) ^ 8 = 0 := by
      rw [hFrobenius10, hFrobenius10, hFrobenius10]
      linear_combination hs.eq + (c 1 ^ 8 + c 2 ^ 8) * hTwoZero
    have hs0 : c 0 + c 1 + c 2 + c 3 = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.1 hSumPow8
    have hC3Eq : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hs0
    have hDs : D (c 3) = -(D (c 0) + D (c 1) + D (c 2)) := by
      have h := congrArg D hs0
      simp only [map_add, map_zero] at h
      linear_combination h
    have hP := four_coordinate_pair_identity2 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
      (D (c 3)) hTwoZero hC3Eq hDs
    have hComboIdent2 : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) =
        D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
          -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) := by
      have e : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) -
          (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
            -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1))) =
          ((c 3 * D (c 1) - c 1 * D (c 3)) * (c 2 - c 3) * (c 0 - c 1) -
            c 1 * (c 3 * D (c 2) - c 2 * D (c 3)) * (c 0 - c 1) +
            c 3 * (c 1 * D (c 0) - c 0 * D (c 1)) * (c 2 - c 3)) / (c 1 * c 3) ^ 2 := by
        rw [hLamEq9, derivation_residual_scale_bound D _ _ hc2Max hc3, derivation_residual_scale_bound D _ _ hc0 hc1]
        field_simp
        ring
      rw [hP, zero_div] at e
      exact sub_eq_zero.mp e
    have hPow8Sub23 : (c 2 / c 3) ^ 8 - 1 = (c 2 / c 3 - 1) ^ 8 := by
      have h := hFrobenius10 (c 2 / c 3) (-1)
      linear_combination (-1 : F) * h - hTwoZero
    have hPow8Sub01 : (c 0 / c 1) ^ 8 - 1 = (c 0 / c 1 - 1) ^ 8 := by
      have h := hFrobenius10 (c 0 / c 1) (-1)
      linear_combination (-1 : F) * h - hTwoZero
    rw [hPow8Sub23] at hLogDerivLt3
    rw [hPow8Sub01] at hSwapLt
    have hLogDerivEq5 : w (D (c 2 / c 3) / (c 2 / c 3)) = w ((c 2 / c 3 - 1) ^ 8 * lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 2 / c 3 - 1) ^ 8 * lam D c))
        (y := D (c 2 / c 3) / (c 2 / c 3)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hLogDerivLt3)
      rwa [Valuation.map_neg] at h
    have hValEqX3 : w (D (c 0 / c 1) / (c 0 / c 1)) = w ((c 0 / c 1 - 1) ^ 8 * -lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 0 / c 1 - 1) ^ 8 * -lam D c))
        (y := D (c 0 / c 1) / (c 0 / c 1)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hSwapLt)
      rwa [Valuation.map_neg] at h
    have hNe23 : (c 2 / c 3 - 1) ^ 8 * lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' hLogDerivLt3)
    have hNe01 : (c 0 / c 1 - 1) ^ 8 * -lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' hSwapLt)
    have hYNe12 : c 2 / c 3 - 1 ≠ 0 := fun h => hNe23 (by rw [h]; ring)
    have hXPos16 : c 0 / c 1 - 1 ≠ 0 := fun h => hNe01 (by rw [h]; ring)
    have hLamNe8 : lam D c ≠ 0 := fun h => hNe23 (by rw [h]; ring)
    have hDataZ : 0 < w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) :=
      (Valuation.pos_iff w).2 (mul_ne_zero (mul_ne_zero hLamNe8 hYNe12) hXPos16)
    have hPow7Lt23 : w (c 2 / c 3 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hB (by norm_num)
    have hPow7Lt01 : w (c 0 / c 1 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hA (by norm_num)
    have t1 : w (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1)) =
        w (c 2 / c 3 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, hLogDerivEq5, hB1, map_mul, map_pow, map_mul, map_mul, pow_succ, mul_one]
      ac_rfl
    have t2 : w (D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) =
        w (c 0 / c 1 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, hValEqX3, hA1, map_mul, map_pow, Valuation.map_neg, map_mul, map_mul,
        pow_succ, mul_one]
      ac_rfl
    have hlt : w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) <
        w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      conv_lhs => rw [hComboIdent2]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [t1]
        exact mul_lt_of_lt_one_left hDataZ hPow7Lt23
      · rw [Valuation.map_neg, t2]
        exact mul_lt_of_lt_one_left hDataZ hPow7Lt01
    exact lt_irrefl _ hlt
  have hMulLe33 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 hTwoZero
  have hI : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) - c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1)) =
      octicDifference c * lam D c := by
    rw [derivation_residual_scale_bound D _ _ (hNonzero 2) (hNonzero 3),
      derivation_residual_scale_bound D _ _ (hNonzero 0) (hNonzero 1), hLamEq9]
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
  have hIdent23 : c 2 ^ 8 * ((c 2 / c 3) ^ 8 - 1) = (c 2 / c 3) ^ 8 * octicDifference c := by
    rw [hbe]
    field_simp
  have hIdent01 : c 0 ^ 8 * ((c 0 / c 1) ^ 8 - 1) = (c 0 / c 1) ^ 8 * octicDifference c := by
    unfold octicDifference
    field_simp
  have eB : c 2 ^ 8 * (((c 2 / c 3) ^ 8 - 1) * lam D c) = (c 2 / c 3) ^ 8 * (octicDifference c * lam D c) := by
    linear_combination lam D c * hIdent23
  have eA : c 0 ^ 8 * (((c 0 / c 1) ^ 8 - 1) * -lam D c) =
      -((c 0 / c 1) ^ 8 * (octicDifference c * lam D c)) := by
    linear_combination -lam D c * hIdent01
  have hp2 : 0 < w (c 2 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (hNonzero 2))
  have hp0 : 0 < w (c 0 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (hNonzero 0))
  have hw1 : w (c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c)) <
      w (octicDifference c * lam D c) := by
    calc _ = w (c 2 ^ 8) * w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) :=
          map_mul _ _ _
      _ < w (c 2 ^ 8) * w (((c 2 / c 3) ^ 8 - 1) * lam D c) := mul_lt_mul_of_pos_left hLogDerivLt3 hp2
      _ = w (octicDifference c * lam D c) := by
          rw [← map_mul, eB, map_mul, map_pow, hB1, one_pow, one_mul]
  have hTwoValNe5 : w (c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) <
      w (octicDifference c * lam D c) := by
    calc _ = w (c 0 ^ 8) * w (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c) :=
          map_mul _ _ _
      _ < w (c 0 ^ 8) * w (((c 0 / c 1) ^ 8 - 1) * -lam D c) := mul_lt_mul_of_pos_left hSwapLt hp0
      _ = w (octicDifference c * lam D c) := by
          rw [← map_mul, eA, Valuation.map_neg, map_mul, map_pow, hA1, one_pow, one_mul]
  have key : octicDifference c * lam D c =
      c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) +
      -(c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) +
      -((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (octicDifference c * lam D c)) := by
    linear_combination (-1 : F) * hI - lam D c * hIdent23 - lam D c * hIdent01
  have hpos : 0 < w (octicDifference c * lam D c) := lt_of_le_of_lt zero_le' hw1
  have hsum : w (2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) < 1 :=
    Valuation.map_add_lt w (Valuation.map_add_lt w h2 hRatioPowNe) hRatioPowLt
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
  have hOneLe3 : 1 ≤ w ((A + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  have hq : 1 ≤ w (A ^ 2 + 1) := by
    have := valuation_pair_of_one_le w _ _ hOneLe3 (t2 1)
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
    (hem : firstPairMaxRatio w c < 1) (hpn : normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c) (hB1 : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8) :
    w (c 0) = firstPairMaxRatio w c * maxCoordValuation w c ∧ w (c 1) = firstPairMaxRatio w c * maxCoordValuation w c ∧ w (c 2) = maxCoordValuation w c ∧
      w (c 3) = maxCoordValuation w c ∧ w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1 ∧
      w (lam D c) * firstPairMaxRatio w c = normalizedBracketSup D w c ∧
      w (D (c 2 / c 3) / (c 2 / c 3)) < firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c := by
  have hNonzero := hs.ne
  have hpos : ∀ i, 0 < w (c i) := fun i =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero i))
  have hle : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hMaxNe10 : 0 < maxCoordValuation w c := lt_of_lt_of_le (hpos 2) (hle 2)
  have hMN : max (w (c 0)) (w (c 1)) = firstPairMaxRatio w c * maxCoordValuation w c := by
    unfold firstPairMaxRatio
    rw [div_mul_cancel₀ _ hMaxNe10.ne']
  have hMaxLt6 : max (w (c 0)) (w (c 1)) < maxCoordValuation w c := by
    have h := hem
    unfold firstPairMaxRatio at h
    have := (div_lt_iff₀ hMaxNe10).mp h
    rwa [one_mul] at this
  have hbe : w (octicDifference c) < (firstPairMaxRatio w c * maxCoordValuation w c) ^ 8 := by
    have h := hB1
    unfold normalizedOcticDifference at h
    rw [mul_pow]
    exact (div_lt_iff₀ (pow_pos hMaxNe10 8)).mp h
  have hDiffEq16 : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold octicDifference
    linear_combination hs.eq
  have hWUnitLt : w (octicDifference c) < maxCoordValuation w c ^ 8 := by
    refine lt_trans hbe (pow_lt_pow_left₀ ?_ zero_le (by norm_num))
    rw [← hMN]
    exact hMaxLt6
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (c i))
  have hk' : maxCoordValuation w c = w (c k) := hk
  have h23 : w (c 2) = maxCoordValuation w c ∧ w (c 3) = maxCoordValuation w c := by
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hMaxLt6))
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hMaxLt6))
    · refine ⟨hk'.symm, valuation_pair_max_bound2 w (c 2) (c 3) _ hk'.symm (hle 3) ?_⟩
      rw [← hDiffEq16]
      exact hWUnitLt
    · refine ⟨valuation_pair_max_bound2 w (c 3) (c 2) _ hk'.symm (hle 2) ?_, hk'.symm⟩
      rw [Valuation.map_sub_swap, ← hDiffEq16]
      exact hWUnitLt
  have hMaxEq14 : w (c 0) = firstPairMaxRatio w c * maxCoordValuation w c ∧ w (c 1) = firstPairMaxRatio w c * maxCoordValuation w c := by
    have hb' : w (c 0 ^ 8 - c 1 ^ 8) < (firstPairMaxRatio w c * maxCoordValuation w c) ^ 8 := hbe
    rcases le_total (w (c 0)) (w (c 1)) with h | h
    · have e1 : w (c 1) = firstPairMaxRatio w c * maxCoordValuation w c := by rw [← hMN, max_eq_right h]
      refine ⟨valuation_pair_max_bound2 w (c 1) (c 0)                        _ e1 (by rw [← e1]; exact h) ?_, e1⟩
      rw [Valuation.map_sub_swap]
      exact hb'
    · have e0 : w (c 0) = firstPairMaxRatio w c * maxCoordValuation w c := by rw [← hMN, max_eq_left h]
      exact ⟨e0, valuation_pair_max_bound2 w (c 0) (c                        1) _ e0 (by rw [← e0]; exact h) hb'⟩
  have hRatioNe12 : 0 < firstPairMaxRatio w c * maxCoordValuation w c := by
    rw [← hMaxEq14.1]
    exact hpos 0
  have hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1 := by
    have hac : swapPairs3 c 2 / swapPairs3 c 3 = c 0 / c 1 := rfl
    rw [hac]
    apply dyadic_bound_for_a w _ h2
    · rw [map_div₀, hMaxEq14.1, hMaxEq14.2, div_self hRatioNe12.ne']
    · have hPowSplit18 : (c 0 / c 1) ^ 8 - 1 = octicDifference c / c 1 ^ 8 := by
        unfold octicDifference
        have := hNonzero 1
        field_simp
      rw [hPowSplit18, map_div₀, map_pow, hMaxEq14.2, div_lt_iff₀ (pow_pos hRatioNe12 8), one_mul]
      exact hbe
  have hComboEq : ∀ i j, derivativeBracket D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
    intro i j
    have := hNonzero i
    have := hNonzero j
    unfold derivativeBracket
    field_simp
  have hLamEq9 : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam
    rw [hComboEq]
    have := hNonzero 1
    have := hNonzero 3
    field_simp
  have hLogDerivEq5 : D (c 2 / c 3) / (c 2 / c 3) = D (c 2) / c 2 - D (c 3) / c 3 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    have := hNonzero 2
    have := hNonzero 3
    field_simp
  have hFrobenius10 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero hMulLe33 hMulLe33) hMulLe33
  have hPowMul : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := by
    intro i
    have := hNonzero i
    field_simp
  have hI : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    norm_num at hD
    rw [hPowMul, hPowMul, hPowMul, hPowMul]
    apply mul_left_cancel₀ hFrobenius10
    linear_combination hD
  have hI2 : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) =
      c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1) + octicDifference c * lam D c := by
    rw [hLogDerivEq5, hLamEq9]
    unfold octicDifference
    linear_combination (-1 : F) * hI + (D (c 3) / c 3) * hs.eq
  obtain ⟨hc2Max, hc3⟩ := h23
  obtain ⟨hc0, hc1⟩ := hMaxEq14
  have hN2 : 0 < maxCoordValuation w c ^ 2 := pow_pos hMaxNe10 2
  have hm0 : 0 < firstPairMaxRatio w c := by
    refine zero_lt_iff.mpr (fun h0 => ?_)
    rw [h0, zero_mul] at hRatioNe12
    exact lt_irrefl _ hRatioNe12
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) =
      normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ hN2.ne']
  have hComboLe2 : ∀ i j, w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := fun i j => by
    rw [← hS]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hLamEq : w (lam D c) * firstPairMaxRatio w c * maxCoordValuation w c ^ 2 = w (derivativeBracket D c 3 1) := by
    rw [hComboEq, map_mul, map_mul, hc3, hc1, ← hLamEq9, sq]
    ac_rfl
  have hLamLe : w (lam D c) * firstPairMaxRatio w c ≤ normalizedBracketSup D w c := by
    have := hComboLe2 3 1
    rw [← hLamEq, mul_le_mul_iff_left₀ hN2] at this
    exact this
  have hLamNe7 : 0 < w (lam D c) := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ?_)
    unfold lam
    exact div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hValEqX3 : w (D (c 0) / c 0 - D (c 1) / c 1) * firstPairMaxRatio w c < normalizedBracketSup D w c := by
    have h := hpn
    unfold normalizedFirstMinor at h
    rw [div_lt_iff₀ hN2, hComboEq, map_mul, map_mul, hc0, hc1, Valuation.map_sub_swap] at h
    have e1 : firstPairMaxRatio w c * maxCoordValuation w c * (firstPairMaxRatio w c * maxCoordValuation w c) * w (D (c 0) / c 0 - D (c 1) / c 1) =
        (w (D (c 0) / c 0 - D (c 1) / c 1) * firstPairMaxRatio w c) * (firstPairMaxRatio w c * maxCoordValuation w c ^ 2) := by
      rw [sq]
      ac_rfl
    have e2 : firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 2 = normalizedBracketSup D w c * (firstPairMaxRatio w c * maxCoordValuation w c ^ 2) := by ac_rfl
    rw [e1, e2, mul_lt_mul_iff_left₀ (mul_pos hm0 hN2)] at h
    exact h
  have hPow8Split : ∀ x : Γ, x ^ 8 = x * x ^ 7 := fun x => pow_succ' x 7
  have hLogDerivLt : w (D (c 2 / c 3) / (c 2 / c 3)) < firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c := by
    have T1 : w (c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1)) <
        firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c * maxCoordValuation w c ^ 8 := by
      rw [map_mul, map_pow, hc0]
      have e1 : (firstPairMaxRatio w c * maxCoordValuation w c) ^ 8 * w (D (c 0) / c 0 - D (c 1) / c 1) =
          (w (D (c 0) / c 0 - D (c 1) / c 1) * firstPairMaxRatio w c) * (firstPairMaxRatio w c ^ 7 * maxCoordValuation w c ^ 8) := by
        rw [mul_pow, hPow8Split (firstPairMaxRatio w c)]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      have e2 : firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c * maxCoordValuation w c ^ 8 =
          normalizedBracketSup D w c * (firstPairMaxRatio w c ^ 7 * maxCoordValuation w c ^ 8) := by ac_rfl
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right hValEqX3 (mul_pos (pow_pos hm0 7) (pow_pos hMaxNe10 8))
    have hProdLt : w (octicDifference c * lam D c) < firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c * maxCoordValuation w c ^ 8 := by
      rw [map_mul]
      calc w (octicDifference c) * w (lam D c) < (firstPairMaxRatio w c * maxCoordValuation w c) ^ 8 * w (lam D c) :=
            mul_lt_mul_of_pos_right hbe hLamNe7
        _ = (w (lam D c) * firstPairMaxRatio w c) * (firstPairMaxRatio w c ^ 7 * maxCoordValuation w c ^ 8) := by
            rw [mul_pow, hPow8Split (firstPairMaxRatio w c)]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ normalizedBracketSup D w c * (firstPairMaxRatio w c ^ 7 * maxCoordValuation w c ^ 8) := mul_le_mul_of_nonneg_right hLamLe zero_le
        _ = firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c * maxCoordValuation w c ^ 8 := by ac_rfl
    have h := Valuation.map_add_lt w T1 hProdLt
    rw [← hI2, map_mul, map_pow, hc2Max] at h
    have hValFactor : firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c * maxCoordValuation w c ^ 8 = maxCoordValuation w c ^ 8 * (firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c) := by
      ac_rfl
    rw [hValFactor, mul_lt_mul_iff_right₀ (pow_pos hMaxNe10 8)] at h
    exact h
  have hla : w (lam D c) * firstPairMaxRatio w c = normalizedBracketSup D w c := by
    refine le_antisymm hLamLe (not_lt.mp fun hlt => ?_)
    have he0 : 0 < normalizedBracketSup D w c := lt_of_le_of_lt zero_le hlt
    have hLogDerivLt2 : w (D (c 2 / c 3) / (c 2 / c 3)) < normalizedBracketSup D w c :=
      lt_of_lt_of_le hLogDerivLt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le))
    have hrep : ∀ i, ∃ x, D (c i) / c i = D (c 3) / c 3 + x ∧ w x * firstPairMaxRatio w c < normalizedBracketSup D w c := by
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨lam D c + (D (c 0) / c 0 - D (c 1) / c 1), by rw [hLamEq9]; ring, ?_⟩
        exact valuation_pair_error_estimate w _ _ _ _ hlt hValEqX3
      · exact ⟨lam D c, by rw [hLamEq9]; ring, hlt⟩
      · refine ⟨D (c 2 / c 3) / (c 2 / c 3), by rw [hLogDerivEq5]; ring, ?_⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hem.le) hLogDerivLt2
      · refine ⟨0, by ring, ?_⟩
        rw [map_zero, zero_mul]
        exact he0
    have hd : ∀ i j, w (D (c j) / c j - D (c i) / c i) * firstPairMaxRatio w c < normalizedBracketSup D w c := by
      intro i j
      obtain ⟨x, hx, hxw⟩ := hrep i
      obtain ⟨y, hy, hyw⟩ := hrep j
      rw [hx, hy, show D (c 3) / c 3 + y - (D (c 3) / c 3 + x) = y + -x by ring]
      exact valuation_pair_error_estimate w _ _ _ _ hyw (by rwa [Valuation.map_neg])
    have hA1 : ∀ i j, (i = 0 ∨ i = 1) → w (derivativeBracket D c i j) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
      intro i j hi
      have hci : w (c i) = firstPairMaxRatio w c * maxCoordValuation w c := by
        rcases hi with rfl | rfl <;> assumption
      rw [hComboEq, map_mul, map_mul, hci]
      calc firstPairMaxRatio w c * maxCoordValuation w c * w (c j) * w (D (c j) / c j - D (c i) / c i)
          ≤ firstPairMaxRatio w c * maxCoordValuation w c * maxCoordValuation w c * w (D (c j) / c j - D (c i) / c i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle j) zero_le) zero_le
        _ = (w (D (c j) / c j - D (c i) / c i) * firstPairMaxRatio w c) * maxCoordValuation w c ^ 2 := by
            rw [sq]
            ac_rfl
        _ < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := mul_lt_mul_of_pos_right (hd i j) hN2
    have hSymm19 : ∀ i j, w (derivativeBracket D c i j) = w (derivativeBracket D c j i) := by
      intro i j
      rw [show derivativeBracket D c i j = -derivativeBracket D c j i by unfold derivativeBracket; ring, Valuation.map_neg]
    have hComboLt3 : w (derivativeBracket D c 2 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
      rw [hComboEq, map_mul, map_mul, hc2Max, hc3, Valuation.map_sub_swap, ← hLogDerivEq5]
      have hPowEq44 : maxCoordValuation w c * maxCoordValuation w c * w (D (c 2 / c 3) / (c 2 / c 3)) =
          w (D (c 2 / c 3) / (c 2 / c 3)) * maxCoordValuation w c ^ 2 := by
        rw [sq]
        ac_rfl
      rw [hPowEq44]
      exact mul_lt_mul_of_pos_right hLogDerivLt2 hN2
    have hz : ∀ i, w (derivativeBracket D c i i) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
      intro i
      rw [show derivativeBracket D c i i = 0 by unfold derivativeBracket; ring, map_zero]
      exact mul_pos he0 hN2
    have key : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w (derivativeBracket D c q.1 q.2) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
      rintro ⟨i, j⟩ -
      show w (derivativeBracket D c i j) < _
      rcases h4 i with rfl | rfl | rfl | rfl
      · exact hA1 0 j (Or.inl rfl)
      · exact hA1 1 j (Or.inr rfl)
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hSymm19]
          exact hA1 0 2 (Or.inl rfl)
        · rw [hSymm19]
          exact hA1 1 2 (Or.inr rfl)
        · exact hz 2
        · exact hComboLt3
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hSymm19]
          exact hA1 0 3 (Or.inl rfl)
        · rw [hSymm19]
          exact hA1 1 3 (Or.inr rfl)
        · rw [hSymm19]
          exact hComboLt3
        · exact hz 3
    have hSupLt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (mul_pos he0 hN2))).mpr key
    rw [hS] at hSupLt
    exact lt_irrefl _ hSupLt
  exact ⟨hc0, hc1, hc2Max, hc3, hA, hla, hLogDerivLt⟩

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
  have hPowSplit18 : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  have hPowEq44 : (4 : F) = 2 * 2 := by norm_num
  have hd : w 2 < w (A ^ 4 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 : w ((A ^ 4 - 1) + 2) ≤ w 2 := w.map_add_le hle le_rfl
    have h2 : w (A ^ 8 - 1) ≤ w 4 := by
      rw [hPowSplit18, map_mul, hPowEq44, map_mul]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h2)
  refine ⟨hd, ?_⟩
  rw [hPowSplit18, map_mul, w.map_add_eq_of_lt_left hd, sq]


theorem derivation_square_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : firstPairMaxRatio w c < 1) (hc0 : w (c 0) = firstPairMaxRatio w c * maxCoordValuation w c)
    (hc1 : w (c 1) = firstPairMaxRatio w c * maxCoordValuation w c) (hc2Max : w (c 2) = maxCoordValuation w c) (hc3 : w (c 3) = maxCoordValuation w c)
    (hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1) (hla : w (lam D c) * firstPairMaxRatio w c = normalizedBracketSup D w c)
    (hLogDerivEq5 : w (D (c 2 / c 3) / (c 2 / c 3)) < firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c)
    (hpos : octicPairingBoundTerm D w c = X ^ 2) (hlt : w 4 * firstPairMaxRatio w c ^ 8 < normalizedOcticDifference w c)
    (hSymbolSqLt : w (weightedSymbol D δ c) ^ 2 < X ^ 2)
    (hcc : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) ≤ w 2 * max (w (scaledLambdaSquare D c))
      (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) -
        8 * scaledLambdaSquare D c))) :
    w 2 < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) ∧
      X = (normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 2 * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) ∧
      w (weightedSymbol D δ (swapPairs3 c)) < w ((swapPairs3 c 3 / swapPairs3 c 1) ^ 4 * lam D (swapPairs3 c) ^ 2) *
        w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) := by
  have hNonzero := hs.ne
  have hc0Eq := hNonzero 0
  have hc1Eq := hNonzero 1
  have hC2Ne := hNonzero 2
  have hC3Ne := hNonzero 3
  have e2 : swapPairs3 c 2 = c 0 := rfl
  have hValFactor : swapPairs3 c 3 = c 1 := rfl
  have e1 : swapPairs3 c 1 = c 3 := rfl
  rw [e2, hValFactor] at hA
  rw [e2, hValFactor, e1, derivation_pair_error_estimate]
  have hnA : maxCoordValuation w c ≠ 0 := by rw [← hc3]; exact (Valuation.ne_zero_iff w).mpr hC3Ne
  have hRatioNe11 : firstPairMaxRatio w c ≠ 0 := by
    intro h
    apply (Valuation.ne_zero_iff w).mpr hc1Eq
    rw [hc1, h, zero_mul]
  have hRatioLt5 : 0 < firstPairMaxRatio w c := lt_of_le_of_ne (zero_le ..) (Ne.symm hRatioNe11)
  have hVal13 : w (c 1 / c 3) = firstPairMaxRatio w c := by
    rw [map_div₀, hc1, hc3, mul_div_cancel_right₀ _ hnA]
  have hRatio31Unit : w (c 3 / c 1) * firstPairMaxRatio w c = 1 := by
    rw [← hVal13, ← map_mul, div_mul_div_comm, mul_comm (c 3) (c 1),
      div_self (mul_ne_zero hc1Eq hC3Ne), map_one]
  have hwB : w (c 2 / c 3) = 1 := by rw [map_div₀, hc2Max, hc3, div_self hnA]
  have hbe : octicDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [octicDifference, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 8 hc1Eq), mul_one]
  have hnb : normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    rw [normalizedOcticDifference, hbe, map_mul, map_pow, hc1, mul_pow, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 8 hnA)]
  have hMulLe33 : w 4 < w ((c 0 / c 1) ^ 8 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h := mul_le_mul_right hle (firstPairMaxRatio w c ^ 8)
    rw [← hnb, mul_comm] at h
    exact absurd hlt (not_lt.mpr h)
  obtain ⟨hd, hsq⟩ := valuation_bound_of_four_lt w (c 0 / c 1) hMulLe33
  have hdLtOne : w ((c 0 / c 1) ^ 4 - 1) < 1 := by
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
  have hLamNe10 : lam D c ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero hc1Eq hC3Ne)
  have hwl : 0 < w (lam D c) := (Valuation.pos_iff w).mpr hLamNe10
  have hep : normalizedBracketSup D w c = w (lam D c) * firstPairMaxRatio w c := hla.symm
  have hX : X = (normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    have hDefectNe : normalizedOcticDifference w c ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le ..) hlt)
    have hP : octicPairingBoundTerm D w c = ((normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) ^ 2 := by
      rw [octicPairingBoundTerm, max_eq_left hlt.le, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hRatioNe11) hDefectNe), hnb,
        hsq]
      simp only [pow_succ, pow_zero, one_mul, mul_pow]
      ac_rfl
    rw [hP] at hpos
    exact le_antisymm (sq_le_sq_iff.mp hpos.ge) (sq_le_sq_iff.mp hpos.le)
  have hdPos9 : 0 < w ((c 0 / c 1) ^ 4 - 1) := lt_of_le_of_lt (zero_le ..) hd
  have hDataZ : 0 < w (lam D c) ^ 2 * firstPairMaxRatio w c ^ 4 := mul_pos (pow_pos hwl 2) (pow_pos hRatioLt5 4)
  have hXZ : X = w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * firstPairMaxRatio w c ^ 4) := by
    rw [hX, hep]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  have hXPos16 : 0 < X := by rw [hXZ]; exact mul_pos hdPos9 hDataZ
  refine ⟨hd, hX, ?_⟩
  have hR : w ((c 1 / c 3) ^ 4 * (-lam D c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1) = X := by
    rw [hXZ, map_mul, map_pow, map_pow, Valuation.map_neg, hVal13]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  rw [hR]
  have hE : w (weightedSymbol D δ c) < X := sq_lt_sq_iff.mp hSymbolSqLt
  have hdiff : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) < X := by
    by_cases hTwoLt11 : (2 : F) = 0
    · have hTwoValNe5 : w 2 = 0 := by rw [hTwoLt11, map_zero]
      rw [hTwoValNe5, zero_mul] at hcc
      exact lt_of_le_of_lt hcc hXPos16
    have hW8Lt : w 8 < w ((c 0 / c 1) ^ 4 - 1) := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow, pow_succ']
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h2.le _)) hd
    have hEightLe9 : w 8 ≤ 1 := (hW8Lt.trans hdLtOne).le
    have hScaleEq33 : w 2 * w (scaledLambdaSquare D c) < X := by
      have e : 2 * scaledLambdaSquare D c = lam D c ^ 2 * (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [scaledLambdaSquare, octicDifference]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_pow, map_pow, hVal13, hsq]
      have e' : w (lam D c) ^ 2 * firstPairMaxRatio w c ^ 4 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 =
          X * w ((c 0 / c 1) ^ 4 - 1) := by
        rw [hXZ]
        simp only [pow_succ, pow_zero, one_mul, mul_pow]
        ac_rfl
      rw [e']
      exact mul_lt_of_lt_one_right hXPos16 hdLtOne
    have hDiffEq16 : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by rw [octicDifference]; linear_combination hs.eq
    have hDiffNe : c 2 ^ 8 - c 3 ^ 8 ≠ 0 := hDiffEq16 ▸ sub_ne_zero.mpr hs.off.1
    have hG : octicDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [hDiffEq16, div_pow, sub_div, div_self (pow_ne_zero 8 hC3Ne)]
    have hRatioDiffNe : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
      rw [← hG]
      exact div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero 8 hC3Ne)
    have hDerivPow4 : D ((c 2 / c 3) ^ 8 - 1) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
      ring
    have hT : w 2 * w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) < X := by
      have hDiffLt2 : octicDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
        rw [← hG, mul_div_cancel₀ _ (pow_ne_zero 8 hC3Ne)]
      have e : 2 * (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) =
          8 * lam D c * (c 3 / c 1) ^ 4 * (c 2 / c 3) ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) := by
        rw [hG, hDerivPow4, hDiffLt2]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hwB, one_pow,
        mul_one]
      calc w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * w (D (c 2 / c 3) / (c 2 / c 3))
          ≤ w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * (firstPairMaxRatio w c ^ 7 * normalizedBracketSup D w c) :=
            mul_le_mul_right hLogDerivEq5.le _
        _ = w 8 * (w (lam D c) ^ 2 * firstPairMaxRatio w c ^ 4) * (w (c 3 / c 1) * firstPairMaxRatio w c) ^ 4 := by
            rw [hep]
            simp only [pow_succ, pow_zero, one_mul, mul_pow]
            ac_rfl
        _ = w 8 * (w (lam D c) ^ 2 * firstPairMaxRatio w c ^ 4) := by rw [hRatio31Unit, one_pow, mul_one]
        _ < w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * firstPairMaxRatio w c ^ 4) :=
            mul_lt_mul_of_pos_right hW8Lt hDataZ
        _ = X := hXZ.symm
    have hWBound : w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) - 8 * scaledLambdaSquare D c) ≤
        max (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)))) (w (scaledLambdaSquare D c)) := by
      refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left' hEightLe9
    calc w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c)
        ≤ w 2 * max (w (scaledLambdaSquare D c)) (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)) - 8 * scaledLambdaSquare D c)) := hcc
      _ ≤ w 2 * max (w (scaledLambdaSquare D c)) (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)))) :=
          mul_le_mul_right (max_le (le_max_left _ _)
            (hWBound.trans (max_le (le_max_right _ _) (le_max_left _ _)))) _
      _ < X := by
          rcases max_choice (w (scaledLambdaSquare D c)) (w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8)))) with hm | hm <;> rw [hm]
          exacts [hScaleEq33, hT]
  have e : weightedSymbol D δ (swapPairs3 c) = weightedSymbol D δ c + (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hE hdiff)

theorem combine_ratio_bounds (n e p q d t z : Γ) (hn : n ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (he1 : e < 1) (hd : t < d)
    (hSqLe29 : z ^ 2 ≤ max (t * (e ^ 2 * p ^ 2 * d) * n ^ 6) (e * p * n ^ 4 * q))
    (hDerivBound17 : p * n ^ 11 * q ≤ max (max (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) (e ^ 7 * n ^ 7 * z ^ 2))
      (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13)) :
    z < e * p * d * n ^ 3 := by
  by_contra hc
  rw [not_lt] at hc
  have hdPos9 : d ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hM : 0 < e ^ 2 * p ^ 2 * d * n ^ 6 := zero_lt_iff.mpr (by simp [he, hp, hdPos9, hn])
  have hG : 0 < e * p * d * n ^ 3 := zero_lt_iff.mpr (by simp [he, hp, hdPos9, hn])
  have hSqEq2 : (e * p * d * n ^ 3) ^ 2 = d * (e ^ 2 * p ^ 2 * d * n ^ 6) := by
    simp only [mul_pow, ← pow_mul]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have ha : t * (e ^ 2 * p ^ 2 * d) * n ^ 6 < (e * p * d * n ^ 3) ^ 2 := by
    rw [hSqEq2, mul_assoc t]
    exact (mul_lt_mul_iff_left₀ hM).mpr hd
  have hz2 : (e * p * d * n ^ 3) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ zero_le hc 2
  have hzPos2 : 0 < z ^ 2 := lt_of_lt_of_le (pow_pos hG 2) hz2
  have hN7Pos : 0 < n ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  have hq : z ^ 2 ≤ e * p * n ^ 4 * q := by
    rcases le_max_iff.mp hSqLe29 with h | h
    · exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le ha hz2)) (lt_irrefl _)
    · exact h
  have hZSqLe : z ^ 2 * n ^ 7 ≤ e * (p * n ^ 11 * q) := by
    calc z ^ 2 * n ^ 7 ≤ e * p * n ^ 4 * q * n ^ 7 := by gcongr
      _ = e * (p * n ^ 11 * q) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
  have hLtZSq : e * (p * n ^ 11 * q) < z ^ 2 * n ^ 7 := by
    rcases le_max_iff.mp hDerivBound17 with h | h
    · rcases le_max_iff.mp h with h | h
      · calc e * (p * n ^ 11 * q) ≤ e * (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) := by gcongr
          _ ≤ t * (e ^ 2 * p ^ 2 * d) * n ^ 13 := mul_le_of_le_one_left' he1.le
          _ = t * (e ^ 2 * p ^ 2 * d) * n ^ 6 * n ^ 7 := by rw [mul_assoc _ (n ^ 6), ← pow_add]
          _ < z ^ 2 * n ^ 7 := (mul_lt_mul_iff_left₀ hN7Pos).mpr (lt_of_lt_of_le ha hz2)
      · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 7 * n ^ 7 * z ^ 2) := by gcongr
          _ = e ^ 8 * (z ^ 2 * n ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
          _ < z ^ 2 * n ^ 7 :=
            mul_lt_of_lt_one_left (mul_pos hzPos2 hN7Pos) (pow_lt_one₀ zero_le he1 (by norm_num))
    · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13) := by gcongr
        _ = e ^ 8 * ((e * p * d * n ^ 3) ^ 2 * n ^ 7) := by
          simp only [mul_pow, ← pow_mul]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
        _ < (e * p * d * n ^ 3) ^ 2 * n ^ 7 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hG 2) hN7Pos)
            (pow_lt_one₀ zero_le he1 (by norm_num))
        _ ≤ z ^ 2 * n ^ 7 := by gcongr
  exact absurd (lt_of_le_of_lt hZSqLe hLtZSq) (lt_irrefl _)

theorem derivation_ratio_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDeletedRowMinor D δ (swapPairs3 c) 0 = scaledDeletedRowMinor D δ c 2 := by
  unfold scaledDeletedRowMinor deletedRowDerivativeMinor
  congr 1
  simp [Matrix.det_fin_three, swapPairs3, Fin.succAbove]
  ring

theorem derivation_normalized_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : firstPairMaxRatio w c < 1) (hc0 : w (c 0) = firstPairMaxRatio w c * maxCoordValuation w c)
    (hc1 : w (c 1) = firstPairMaxRatio w c * maxCoordValuation w c) (hc2Max : w (c 2) = maxCoordValuation w c) (hc3 : w (c 3) = maxCoordValuation w c)
    (hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1) (hla : w (lam D c) * firstPairMaxRatio w c = normalizedBracketSup D w c)
    (hFourthLe2 : w 2 < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1))
    (hX : X = (normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 2 * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1))
    (hValBound31 : chartBound5 D w δ c ≤ w 2 * X) (hBoundSwap : chartBound5 D w δ (swapPairs3 c) ≤ w 2 * X) :
    w (scaledDeletedRowMinor D δ c 2) < firstPairMaxRatio w c * normalizedBracketSup D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * maxCoordValuation w c ^ 3 := by
  have hSwapRatio : swapPairs3 c 2 / swapPairs3 c 3 = c 0 / c 1 := rfl
  rw [hSwapRatio] at hFourthLe2 hX ⊢
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have hMaxNe9 : maxCoordValuation w c ≠ 0 := by rw [← hc2Max]; exact (Valuation.ne_zero_iff w).mpr h2'
  have he0 : firstPairMaxRatio w c ≠ 0 := by
    intro h; apply (Valuation.ne_zero_iff w).mpr h0; rw [hc0, h, zero_mul]
  have hnpos : 0 < maxCoordValuation w c := zero_lt_iff.mpr hMaxNe9
  have hC0NeMax : w (c 0) ≠ maxCoordValuation w c := by rw [hc0]; exact ne_of_lt (mul_lt_of_lt_one_left hnpos hem)
  have hnA : maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
    have hle : firstPairMaxRatio w c * maxCoordValuation w c ≤ maxCoordValuation w c := mul_le_of_le_one_left' hem.le
    have hBound156 : ∀ i, w (swapPairs3 c i) ≤ maxCoordValuation w c := by
      intro i; fin_cases i <;> simp [swapPairs3, hc0, hc1, hc2Max, hc3, hle]
    apply le_antisymm (Finset.sup_le fun i _ => hBound156 i)
    rw [← hc2Max]; exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 0)
  have hNormLe2 : maxCoordValuation w c * w (secondChartExpression D δ c) ≤ w 2 * X := by
    have e : chartBound5 D w δ c = maxCoordValuation w c * w (secondChartExpression D δ c) := by
      unfold chartBound5; rw [if_neg hC0NeMax, if_pos hc2Max]
    rwa [e] at hValBound31
  have hNormSwapLe : maxCoordValuation w c * w (firstChartExpression D δ (swapPairs3 c)) ≤ w 2 * X := by
    have e : chartBound5 D w δ (swapPairs3 c) = maxCoordValuation w c * w (firstChartExpression D δ (swapPairs3 c)) := by
      unfold chartBound5; rw [hnA, if_pos (show w (swapPairs3 c 0) = maxCoordValuation w c from hc2Max)]
    rwa [e] at hBoundSwap
  have hmi := derivation_ratio_comparison D δ c
  have hDigitSwap : derivativeBracket D (swapPairs3 c) 1 3 = derivativeBracket D c 3 1 := rfl
  have hComboSwap23_2 : derivativeBracket D (swapPairs3 c) 2 3 = derivativeBracket D c 0 1 := rfl
  have hT : firstChartExpression D δ (swapPairs3 c) * c 2 ^ 7 =
      scaledDeletedRowMinor D δ c 2 ^ 2 + c 3 * c 0 * derivativeBracket D c 3 1 * derivativeBracket D c 0 1 := by
    unfold firstChartExpression
    rw [hmi, hDigitSwap, hComboSwap23_2]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 h2')
  have hU : secondChartExpression D δ c * c 2 ^ 14 = c 0 ^ 7 * scaledDeletedRowMinor D δ c 2 ^ 2 +
      derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1 + octicDifference c * c 0 * derivativeBracket D c 1 3) := by
    unfold secondChartExpression
    exact div_mul_cancel₀ _ (pow_ne_zero 14 h2')
  have hComboEq : w (derivativeBracket D c 3 1) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    have e : derivativeBracket D c 3 1 = lam D c * (c 1 * c 3) := by
      unfold lam; field_simp
    rw [e, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hCombo13Eq2 : w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    rw [← hComboEq, show derivativeBracket D c 1 3 = - derivativeBracket D c 3 1 by unfold derivativeBracket; ring, Valuation.map_neg]
  have hbe : w (octicDifference c) = firstPairMaxRatio w c ^ 8 * maxCoordValuation w c ^ 8 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    have e : octicDifference c = c 1 ^ 8 * (((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2)) := by
      unfold octicDifference; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_add_eq_of_lt_left w hFourthLe2, map_pow, hc1, mul_pow, sq]
  have hX' : X = firstPairMaxRatio w c ^ 2 * normalizedBracketSup D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    rw [hX, mul_pow, mul_comm (normalizedBracketSup D w c ^ 2)]
  have hp0 : normalizedBracketSup D w c ≠ 0 := by
    rw [← hla]
    refine mul_ne_zero ((Valuation.ne_zero_iff w).mpr ?_) he0
    unfold lam
    exact div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero h1 h3)
  have hSqLe29 : w (scaledDeletedRowMinor D δ c 2) ^ 2 ≤ max (w 2 * (firstPairMaxRatio w c ^ 2 * normalizedBracketSup D w c ^ 2 *
      w ((c 0 / c 1) ^ 4 - 1)) * maxCoordValuation w c ^ 6) (firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 4 * w (derivativeBracket D c 0 1)) := by
    have e : scaledDeletedRowMinor D δ c 2 ^ 2 = (scaledDeletedRowMinor D δ c 2 ^ 2 + c 3 * c 0 * derivativeBracket D c 3 1 * derivativeBracket D c 0 1) -
        c 3 * c 0 * derivativeBracket D c 3 1 * derivativeBracket D c 0 1 := by ring
    rw [← map_pow, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ (le_of_eq ?_))
    · rw [← hT, map_mul, map_pow, hc2Max, ← hX']
      calc w (firstChartExpression D δ (swapPairs3 c)) * maxCoordValuation w c ^ 7 =
          maxCoordValuation w c * w (firstChartExpression D δ (swapPairs3 c)) * maxCoordValuation w c ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * maxCoordValuation w c ^ 6 := by gcongr
    · rw [map_mul, map_mul, map_mul, hc3, hc0, hComboEq]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  have hDerivBound17 : normalizedBracketSup D w c * maxCoordValuation w c ^ 11 * w (derivativeBracket D c 0 1) ≤
      max (max (w 2 * (firstPairMaxRatio w c ^ 2 * normalizedBracketSup D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) * maxCoordValuation w c ^ 13)
        (firstPairMaxRatio w c ^ 7 * maxCoordValuation w c ^ 7 * w (scaledDeletedRowMinor D δ c 2) ^ 2))
        (firstPairMaxRatio w c ^ 9 * normalizedBracketSup D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 * maxCoordValuation w c ^ 13) := by
    have e : derivativeBracket D c 1 3 * c 2 ^ 8 * c 3 * derivativeBracket D c 0 1 = (secondChartExpression D δ c * c 2 ^ 14 -
        c 0 ^ 7 * scaledDeletedRowMinor D δ c 2 ^ 2) - octicDifference c * c 0 * derivativeBracket D c 1 3 ^ 2 := by
      rw [hU]
      ring
    have lhs : w (derivativeBracket D c 1 3 * c 2 ^ 8 * c 3 * derivativeBracket D c 0 1) =
        normalizedBracketSup D w c * maxCoordValuation w c ^ 11 * w (derivativeBracket D c 0 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, hCombo13Eq2, hc2Max, hc3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [← lhs, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max (le_trans (Valuation.map_sub _ _ _)
      (max_le_max ?_ (le_of_eq ?_))) (le_of_eq ?_))
    · rw [map_mul, map_pow, hc2Max, ← hX']
      calc w (secondChartExpression D δ c) * maxCoordValuation w c ^ 14 = maxCoordValuation w c * w (secondChartExpression D δ c) * maxCoordValuation w c ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * maxCoordValuation w c ^ 13 := by gcongr
    · rw [map_mul, map_pow, map_pow, hc0, mul_pow]
    · rw [map_mul, map_mul, map_pow, hbe, hc0, hCombo13Eq2]
      simp only [mul_pow, ← pow_mul]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  exact combine_ratio_bounds (maxCoordValuation w c) (firstPairMaxRatio w c) (normalizedBracketSup D w c) (w (derivativeBracket D c 0 1))
    (w ((c 0 / c 1) ^ 4 - 1)) (w 2) (w (scaledDeletedRowMinor D δ c 2)) hMaxNe9 he0 hp0 hem hFourthLe2 hSqLe29 hDerivBound17

theorem derivation_normalized_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDeletedRowMinor D δ c 2 = 4 * deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 := by
  unfold scaledDeletedRowMinor
  congr 1
  unfold deletedRowDerivativeMinor swapPairs3
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem derivation_upper_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (h2 : w 2 < 1) (hem : firstPairMaxRatio w c < 1) (hc0 : w (c 0) = firstPairMaxRatio w c * maxCoordValuation w c)
    (hc1 : w (c 1) = firstPairMaxRatio w c * maxCoordValuation w c) (hc2Max : w (c 2) = maxCoordValuation w c) (hc3 : w (c 3) = maxCoordValuation w c)
    (hla : w (lam D c) * firstPairMaxRatio w c = normalizedBracketSup D w c) (hpn : normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c)
    (hA : w (swapPairs3 c 2 / swapPairs3 c 3 - 1) < 1) (hFourthLe2 : w 2 < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1))
    (hmi : w (scaledDeletedRowMinor D δ c 2) < firstPairMaxRatio w c * normalizedBracketSup D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * maxCoordValuation w c ^ 3)
    (hm : w (deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 - swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
        symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) ≤
      w 2 * max (w (derivativeBracket D (swapPairs3 c) 3 1) * w (swapPairs3 c 2)) (w (swapPairs3 c 1) * w (derivativeBracket D (swapPairs3 c) 3 2)))
    (ha : w ((4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) / lam D (swapPairs3 c)) ^ 2 -
        ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1)) < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1)) :
    False := by
  have hNonzero := hs.ne
  have hw1 : w (swapPairs3 c 1) = maxCoordValuation w c := hc3
  have hTwoValNe5 : w (swapPairs3 c 2) = firstPairMaxRatio w c * maxCoordValuation w c := hc0
  have hc3Val : w (swapPairs3 c 3) = firstPairMaxRatio w c * maxCoordValuation w c := hc1
  have hMaxNe10 : maxCoordValuation w c ≠ 0 := by rw [← hc2Max]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 2)
  have hl : lam D c * (c 1 * c 3) = derivativeBracket D c 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hC31Ne : w (derivativeBracket D c 3 1) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    rw [← hl, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have hCombo31Ne2 : derivativeBracket D c 3 1 ≠ 0 := hs.exists_nondegenerate_index 3 1 (by decide)
  have hP0 : normalizedBracketSup D w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hC31Ne; exact hCombo31Ne2 ((Valuation.zero_iff w).mp hC31Ne)
  have hNonzero75 : firstPairMaxRatio w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact hNonzero 0 ((Valuation.zero_iff w).mp hc0)
  have hComboSwap31 : derivativeBracket D (swapPairs3 c) 3 1 = -(derivativeBracket D c 3 1) := by simp [derivativeBracket, swapPairs3] <;> ring
  have hRatioBound20 : w (derivativeBracket D (swapPairs3 c) 3 1) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    rw [hComboSwap31, Valuation.map_neg, hC31Ne]
  have hComboLt2 : w (derivativeBracket D (swapPairs3 c) 3 2) < firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    have e1 : derivativeBracket D (swapPairs3 c) 3 2 = -(derivativeBracket D c 0 1) := by simp [derivativeBracket, swapPairs3] <;> ring
    have e2 : w (derivativeBracket D c 0 1) = normalizedFirstMinor D w c * maxCoordValuation w c ^ 2 := by
      unfold normalizedFirstMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNe10)]
    rw [e1, Valuation.map_neg, e2]
    exact mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 2 hMaxNe10))
  have hmax : max (w (derivativeBracket D (swapPairs3 c) 3 1) * w (swapPairs3 c 2))
      (w (swapPairs3 c 1) * w (derivativeBracket D (swapPairs3 c) 3 2)) ≤
      firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
    apply max_le
    · rw [hRatioBound20, hTwoValNe5]; apply le_of_eq
      simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
    · rw [hw1]
      calc maxCoordValuation w c * w (derivativeBracket D (swapPairs3 c) 3 2) ≤ maxCoordValuation w c * (firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 2) :=
            mul_le_mul_right hComboLt2.le _
        _ = firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
            simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
  have hm' := hm.trans (mul_le_mul_right hmax (w 2))
  have hXPos16 : firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hNonzero75 hP0) (pow_ne_zero 3 hMaxNe10)
  have hScaledEvalLt : w (4 * deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0) <
      firstPairMaxRatio w c * normalizedBracketSup D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * maxCoordValuation w c ^ 3 := by
    rw [← derivation_normalized_comparison]; exact hmi
  have h4 : w (4 : F) ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' h2.le h2.le
  have hT : w (4 * (swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
      symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3))) <
      firstPairMaxRatio w c * normalizedBracketSup D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * maxCoordValuation w c ^ 3 := by
    have e : 4 * (swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
        symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) =
        4 * deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 - 4 * (deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 -
          swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
            symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt hScaledEvalLt ?_)
    rw [map_mul]
    calc w 4 * w (deletedRowDerivativeMinor D (swapPairs3 c) (δ ∘ swapPairs3 c) 0 - swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
            symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) ≤
          1 * (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 3)) := mul_le_mul' h4 hm'
      _ = w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 3) := one_mul _
      _ < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * (firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 3) :=
          mul_lt_mul_of_pos_right hFourthLe2 (zero_lt_iff.mpr hXPos16)
      _ = firstPairMaxRatio w c * normalizedBracketSup D w c * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * maxCoordValuation w c ^ 3 := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hl' : lam D (swapPairs3 c) * (swapPairs3 c 1 * swapPairs3 c 3) = derivativeBracket D (swapPairs3 c) 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (hNonzero 3) (hNonzero 1))
  have hLamNe7 : lam D (swapPairs3 c) ≠ 0 := by
    intro h; rw [h, zero_mul, hComboSwap31, eq_comm, neg_eq_zero] at hl'; exact hCombo31Ne2 hl'
  have hLamSwapEq : w (lam D (swapPairs3 c)) * firstPairMaxRatio w c = normalizedBracketSup D w c := by
    have e := congrArg w hl'
    rw [map_mul, map_mul, hw1, hc3Val, hRatioBound20] at e
    refine mul_right_cancel₀ (pow_ne_zero 2 hMaxNe10) ?_
    rw [← e]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have eT : 4 * (swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
      symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3)) =
      swapPairs3 c 1 * swapPairs3 c 2 * swapPairs3 c 3 *
        (4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) / lam D (swapPairs3 c)) *
        lam D (swapPairs3 c) := by
    rw [mul_assoc _ (4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) /
      lam D (swapPairs3 c)), div_mul_cancel₀ _ hLamNe7]
    ring
  rw [eT, map_mul, map_mul, map_mul, map_mul, hw1, hTwoValNe5, hc3Val] at hT
  have hwa : w (4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) /
      lam D (swapPairs3 c)) < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) := by
    by_contra hle
    push_neg at hle
    refine absurd hT (not_lt.mpr ?_)
    rw [← hLamSwapEq]
    calc firstPairMaxRatio w c * (w (lam D (swapPairs3 c)) * firstPairMaxRatio w c) * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) *
          maxCoordValuation w c ^ 3 = (firstPairMaxRatio w c * (w (lam D (swapPairs3 c)) * firstPairMaxRatio w c) * maxCoordValuation w c ^ 3) *
          w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) := by
            simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (firstPairMaxRatio w c * (w (lam D (swapPairs3 c)) * firstPairMaxRatio w c) * maxCoordValuation w c ^ 3) *
          w (4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) /
            lam D (swapPairs3 c)) := mul_le_mul_right hle _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have hRatioSwapVal : w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1) =
      w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) := by
    have e : (swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1 =
        ((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) * (((swapPairs3 c 2 / swapPairs3 c 3) ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hFourthLe2]
  have hSymbolSwapBound : w ((4 * symbol D δ (swapPairs3 c 2 / swapPairs3 c 3) (swapPairs3 c 1 / swapPairs3 c 3) /
      lam D (swapPairs3 c)) ^ 2) < w ((swapPairs3 c 2 / swapPairs3 c 3) ^ 8 - 1) := by
    rw [map_pow, hRatioSwapVal, ← pow_two]
    exact pow_lt_pow_left₀ hwa zero_le' two_ne_zero
  rw [Valuation.map_sub_eq_of_lt_right w hSymbolSwapBound] at ha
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
  have hYVal3 : (g 2 / g 3) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hbe : octicDifference g = g 3 ^ 8 * ((g 2 / g 3) ^ 8 - 1) := by
    rw [← e]
    field_simp
  have hD : D (g 1 / g 3) = lam D g * (g 1 / g 3) := by
    unfold lam derivativeBracket
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hB0 : g 2 / g 3 ≠ 0 := div_ne_zero (hg 2) h3
  have hRatioNe10 : g 1 / g 3 ≠ 0 := div_ne_zero h1 h3
  unfold weightedSymbol
  rw [e, hbe]
  unfold symbol
  rw [hD, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ ((g 2 / g 3) ^ 8 - 1) = sg
  generalize δ (g 2 / g 3) = hBEstimate2
  generalize δ (g 1 / g 3) = hbStep
  generalize D (g 2 / g 3) = hErr6
  generalize g 2 / g 3 = Y at hYVal3 hB0 ⊢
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
  obtain ⟨hApproxFirst2, hEstimate64⟩ := approximation_fourth_power_estimate w δ hap _ _ hx hy
  have e1 : octicDifference c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = octicDifference c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at hApproxFirst2
  rw [inv_div] at hEstimate64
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

theorem frame_reduction_of_ratio_bounds (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 < normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)))
    (hnd : (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (hChartBound4 : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hem : ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < 1)
    (hR' : firstPairMaxRatio S.projectedUnitValuation (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) = 1 ∧ normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)) < 1 ∧
      normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ∧ normalizedCubicMinorSup D
        S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hTwoValNe5 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hap : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.generatorPencil2
  have hMatched13 : NondegenerateSolution D (selectedColumn a (algebraMap K F z) (i, s)) :=
    (choice4 K F D S.projectedUnitValuation S.δ0 a _ hTwoValNe5 hap hz' hs (i, s)).1
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize selectedColumn a (algebraMap K F z) (i, s) = c at *
  have hNonzero : ∀ k, c k ≠ 0 := hMatched13.ne
  have hSwapNe : ∀ k, swapPairs3 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [swapPairs3, hMatched13.ne]
  have hSwapSum2 : swapPairs3 c 0 ^ 8 + swapPairs3 c 3 ^ 8 = swapPairs3 c 1 ^ 8 + swapPairs3 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * hMatched13.eq
  have hSwapRatioNe : (swapPairs3 c 2 / swapPairs3 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNonzero 1))]
    exact hMatched13.off.1
  have hLamSwapNe : lam D (swapPairs3 c) ≠ 0 :=
    div_ne_zero (hMatched13.exists_nondegenerate_index 1 3 (by decide)) (mul_ne_zero (hNonzero 3) (hNonzero 1))
  have hcc := normalized_frame_reduction.derivation_final_error_bound D S.projectedUnitValuation S.δ0 c hMatched13 hTwoNe2 hap
  have hValBound31 : chartBound5 D S.projectedUnitValuation S.δ0 c ≤ S.projectedUnitValuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (Finset.mem_univ 0)) hChartBound4
  have hBoundSwap : chartBound5 D S.projectedUnitValuation S.δ0 (swapPairs3 c) ≤ S.projectedUnitValuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (Finset.mem_univ 2)) hChartBound4
  have hQuot5 := normalized_frame_reduction.derivation_scale_comparison_bound D S.δ0 (swapPairs3 c) hSwapNe hSwapSum2 hSwapRatioNe hLamSwapNe hTwoNe2
  have hFourthEst := normalized_frame_reduction.derivation_fourth_power_estimate D S.projectedUnitValuation S.δ0 (swapPairs3 c) hap (hSwapNe 1) (hSwapNe 2) (hSwapNe 3)
  have hRatioPowNe2 : (c 2 / c 3) ^ 8 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNonzero 3))]
    intro h
    apply hMatched13.off.1
    linear_combination hMatched13.eq + h
  have hl : lam D c ≠ 0 := div_ne_zero (hMatched13.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hu := normalized_frame_reduction.derivation_residual_comparison D S.projectedUnitValuation S.δ0 c hMatched13 hTwoValNe5 hem hR'
  have hf := normalized_frame_reduction.derivation_leading_term_bound D S.projectedUnitValuation S.δ0 c X hMatched13 hTwoValNe5 hem hu hpos hlt hB.2 hcc
  have hcMem : c ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)) := Set.mem_insert _ _
  have hSwapMem : swapPairs3 c ∈ ({c, swapPairs3 c} : Set (Fin 4 → F)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hu1, hYVal3, hUSpecC⟩ := hu c hcMem
  obtain ⟨hu2, hUPropSwap, hUSpec19⟩ := hu (swapPairs3 c) hSwapMem
  obtain ⟨hFirstC, hX1, hDerivBound17⟩ := hf c hcMem
  obtain ⟨h42, hX2, hSqLe29⟩ := hf (swapPairs3 c) hSwapMem
  have hMainEst := normalized_frame_reduction.derivation_scale_comparison_bound D S.δ0 c hNonzero hMatched13.eq hRatioPowNe2 hl hTwoNe2
  have a1 := normalized_frame_reduction.dyadic_residual_bound S.projectedUnitValuation _ _ _ _ _ hTwoValNe5 hYVal3 hFirstC
    ((translationBound K F S.projectedUnitValuation S.δ0 hTwoValNe5 hap).2 _ hYVal3) hDerivBound17 hMainEst
  have a2 := normalized_frame_reduction.dyadic_residual_bound S.projectedUnitValuation _ _ _ _ _ hTwoValNe5 hUPropSwap h42
    ((translationBound K F S.projectedUnitValuation S.δ0 hTwoValNe5 hap).2 _ hUPropSwap) hSqLe29 hQuot5
  have m1 := normalized_frame_reduction.derivation_fourth_power_estimate D S.projectedUnitValuation S.δ0 c hap (hNonzero 1) (hNonzero 2) (hNonzero 3)
  have r1 := normalized_frame_reduction.derivation_linear_residual_bound D S.projectedUnitValuation S.δ0 c X hTwoValNe5 hNonzero hu1 hUSpecC hl hFirstC hX1 hValBound31 m1 a1
  have r2 := normalized_frame_reduction.derivation_linear_residual_bound D S.projectedUnitValuation S.δ0 (swapPairs3 c) X hTwoValNe5 hSwapNe hu2 hUSpec19 hLamSwapNe h42 hX2
    hBoundSwap hFourthEst a2
  exact normalized_frame_reduction.derivation_coordinate_identity D S.projectedUnitValuation c hMatched13 hTwoValNe5 hYVal3 hUPropSwap r1 r2

theorem frame_reduction_of_scale_bounds (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 < normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s)))
    (hnd : (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (hChartBound4 : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hem : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < 1)
    (hR' : normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) *
      normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ∧
      normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) 2 < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) *
        normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hTwoValNe5 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hap : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.generatorPencil2
  have hMatched13 : NondegenerateSolution D (selectedColumn a (algebraMap K F z) (i, s)) :=
    (choice4 K F D S.projectedUnitValuation S.δ0 a _ hTwoValNe5 hap hz' hs (i, s)).1
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize selectedColumn a (algebraMap K F z) (i, s) = c at *
  have hNonzero : ∀ k, c k ≠ 0 := hMatched13.ne
  have hSwapNe : ∀ k, swapPairs3 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [swapPairs3, hMatched13.ne]
  have hSwapSum2 : swapPairs3 c 0 ^ 8 + swapPairs3 c 3 ^ 8 = swapPairs3 c 1 ^ 8 + swapPairs3 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * hMatched13.eq
  have hSwapRatioNe : (swapPairs3 c 2 / swapPairs3 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNonzero 1))]
    exact hMatched13.off.1
  have hLamSwapNe : lam D (swapPairs3 c) ≠ 0 :=
    div_ne_zero (hMatched13.exists_nondegenerate_index 1 3 (by decide)) (mul_ne_zero (hNonzero 3) (hNonzero 1))
  have hcc := normalized_frame_reduction.derivation_final_error_bound D S.projectedUnitValuation S.δ0 c hMatched13 hTwoNe2 hap
  have hValBound31 : chartBound5 D S.projectedUnitValuation S.δ0 c ≤ S.projectedUnitValuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (Finset.mem_univ 0)) hChartBound4
  have hBoundSwap : chartBound5 D S.projectedUnitValuation S.δ0 (swapPairs3 c) ≤ S.projectedUnitValuation 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (Finset.mem_univ 2)) hChartBound4
  have hQuot5 := normalized_frame_reduction.derivation_scale_comparison_bound D S.δ0 (swapPairs3 c) hSwapNe hSwapSum2 hSwapRatioNe hLamSwapNe hTwoNe2
  have hFourthEst := normalized_frame_reduction.derivation_fourth_power_estimate D S.projectedUnitValuation S.δ0 (swapPairs3 c) hap (hSwapNe 1) (hSwapNe 2) (hSwapNe 3)
  obtain ⟨hc0, hc1, hc2Max, hc3, hA', hla, hLogDerivEq5⟩ :=
    normalized_frame_reduction.derivation_identity_of_two_ne_zero hTwoNe2 D S.projectedUnitValuation c hMatched13 hTwoValNe5 hem hR'.1 hB.1
  obtain ⟨hFourthLe2, hX, hE⟩ := normalized_frame_reduction.derivation_square_comparison D S.projectedUnitValuation S.δ0 c X hMatched13 hTwoValNe5 hem hc0 hc1 hc2Max hc3
    hA' hla hLogDerivEq5 hpos hlt hB.2 hcc
  have a2 := normalized_frame_reduction.dyadic_residual_bound S.projectedUnitValuation _ _ _ _ _ hTwoValNe5 hA' hFourthLe2
    ((translationBound K F S.projectedUnitValuation S.δ0 hTwoValNe5 hap).2 _ hA') hE hQuot5
  have hmi := normalized_frame_reduction.derivation_normalized_error D S.projectedUnitValuation S.δ0 c X hMatched13 hTwoValNe5 hem hc0 hc1 hc2Max hc3 hA' hla
    hFourthLe2 hX hValBound31 hBoundSwap
  exact normalized_frame_reduction.derivation_upper_estimate D S.projectedUnitValuation S.δ0 c hMatched13 hTwoValNe5 hem hc0 hc1 hc2Max hc3 hla hR'.1 hA' hFourthLe2
    hmi hFourthEst a2

theorem normalized_frame_reduction (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) :
    normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8
      := by
  have hX : X ≠ 0 := by
    rintro rfl
    exact absurd hB.2 (by simp)
  have hem : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≠ 0 := by
    intro h0
    have := hB.1
    rw [h0] at this
    simp at this
  by_cases hd : X ^ 2 ≤ (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a
    (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · exact derivation_ratio_estimate D S.projectedUnitValuation _ X hX hpos hem hd
  by_contra hlt
  rw [not_le] at hlt hd
  have hChartBound4 : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X := by
    have e : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap
      K F z) (i, s)) := by
      unfold secondaryBound
      rw [h2, if_neg (not_le.mpr hd)]
    rw [← e]
    exact hN
  have hBadPrimes4 := hR
  unfold IsAdmissibleBlock at hBadPrimes4
  split_ifs at hBadPrimes4 with h1
  · exact frame_reduction_of_scale_bounds translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hlt hd
      hChartBound4 h1 hBadPrimes4
  · exact frame_reduction_of_ratio_bounds translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hlt hd
      hChartBound4 h1 hBadPrimes4

theorem quad_norm_max_formula {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  simp [maxCoordValuation, Finset.sup, Fin.univ_succ, max_assoc]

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
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} (hTwoValNe5 : w 2 < 1) (hs : NondegenerateSolution D b)
    (hR : IsAdmissibleBlock D w δ b) (hSqLt5 : normalizedOcticDifference w b ≤ w 4 * firstPairMaxRatio w b ^ 8) :
    w (b 0) = w (b 1) ∧ w (b 2) = maxCoordValuation w b ∧ w (b 3) = maxCoordValuation w b ∧ w (b 1) ≤ maxCoordValuation w b ∧
      w (octicDifference b) ≤ w 4 * w (b 1) ^ 8 ∧ w (derivativeBracket D b 0 1) * maxCoordValuation w b <
        w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hN := quad_norm_max_formula w b
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) with hE
  set N := maxCoordValuation w b with hNSpec
  have hNPos : 0 < N := by
    rw [hN]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hFourVal2 : w 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left hTwoValNe5.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := hTwoValNe5
  have hMaxLeN : max (w (b 0)) (w (b 1)) ≤ N := by rw [hN]; exact le_max_left _ _
  have hMaxPos2 : 0 < max (w (b 0)) (w (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_max_left _ _)
  have hbe : w (octicDifference b) ≤ w 4 * max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold normalizedOcticDifference firstPairMaxRatio at hSqLt5
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hNPos 8)] at hSqLt5
    exact hSqLt5
  have hUnitLt2 : w (b 0 ^ 8 - b 1 ^ 8) < max (w (b 0)) (w (b 1)) ^ 8 :=
    lt_of_le_of_lt hbe (mul_lt_of_lt_one_left (pow_pos hMaxPos2 8) hFourVal2)
  have hMaxEq14 := valuation_compare_of_close_powers w hUnitLt2
  rw [hMaxEq14, max_self] at hbe hMaxLeN hMaxPos2
  have hNonzero75 : 0 < E := by
    have hNonzero : w (derivativeBracket D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.exists_nondegenerate_index 0 1 (by decide))
    exact lt_of_lt_of_le (zero_lt_iff.mpr hNonzero)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (0, 1)))
  have key : max (w (b 2)) (w (b 3)) = N ∧ w (derivativeBracket D b 0 1) * N < w (b 1) * E := by
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · unfold firstPairMaxRatio at hem
      rw [hMaxEq14, max_self] at hem
      have hlt : w (b 1) < N := by
        rw [← div_lt_div_iff_of_pos_right hNPos, div_self hNPos.ne']; exact hem
      refine ⟨?_, ?_⟩
      · rw [hN, hMaxEq14, max_self] at *
        rcases le_total (w (b 1)) (max (w (b 2)) (w (b 3))) with h | h
        · exact (max_eq_right h).symm ▸ rfl
        · exact absurd (max_eq_left h ▸ hlt) (lt_irrefl _)
      · have h1 := hR.1
        unfold normalizedFirstMinor firstPairMaxRatio normalizedBracketSup at h1
        rw [hMaxEq14, max_self] at h1
        have h3 := mul_lt_mul_of_pos_right h1 (pow_pos hNPos 3)
        have e1 : w (derivativeBracket D b 0 1) / N ^ 2 * N ^ 3 = w (derivativeBracket D b 0 1) * N := by field_simp
        have e2 : w (b 1) / N * (E / N ^ 2) * N ^ 3 = w (b 1) * E := by field_simp
        rw [e1, e2] at h3
        exact h3
    · have hc1Lt2 : w (b 1) = N := by
        apply le_antisymm hMaxLeN
        unfold firstPairMaxRatio at hem
        rw [hMaxEq14, max_self, ← hNSpec, not_lt, le_div_iff₀ hNPos, one_mul] at hem
        exact hem
      refine ⟨?_, ?_⟩
      · have h1 := hR.1
        unfold firstPairMaxRatio at h1
        rw [quad_norm_max_formula] at h1
        simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
        have hden : max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hb 0))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [div_eq_one_iff_eq hden] at h1
        have hle : w (b 1) ≤ max (w (b 2)) (w (b 3)) := by
          rw [h1, ← hMaxEq14]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hN, hMaxEq14, max_self, max_eq_right hle]
      · have h1 := hR.2.2.1
        unfold normalizedBracketPairMax normalizedBracketSup at h1
        rw [div_lt_div_iff_of_pos_right (pow_pos hNPos 2)] at h1
        have h2 : w (derivativeBracket D b 0 1) < E := lt_of_le_of_lt (le_max_left _ _) h1
        rw [hc1Lt2, mul_comm N E]
        exact mul_lt_mul_of_pos_right h2 hNPos
  obtain ⟨hmax, hComboEq⟩ := key
  have hUnitBEq : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination hs.eq
  have hDiffPowLtB : w (b 2 ^ 8 - b 3 ^ 8) < max (w (b 2)) (w (b 3)) ^ 8 := by
    rw [← hUnitBEq, hmax]
    calc w (octicDifference b) ≤ w 4 * w (b 1) ^ 8 := hbe
      _ < w (b 1) ^ 8 := mul_lt_of_lt_one_left (pow_pos hMaxPos2 8) hFourVal2
      _ ≤ N ^ 8 := pow_le_pow_left₀ zero_le hMaxLeN 8
  have h23 := valuation_compare_of_close_powers w hDiffPowLtB
  rw [h23, max_self] at hmax
  exact ⟨hMaxEq14, h23.trans hmax, hmax, hMaxLeN, hbe, hComboEq⟩

theorem derivation_order_bound_char_zero {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : NondegenerateSolution D b) (hFourVal2 : w 4 < 1)
    (hMaxEq14 : w (b 0) = w (b 1)) (h2 : w (b 2) = w (b 3)) (hMN : w (b 1) ≤ w (b 3))
    (hbe : w (octicDifference b) ≤ w 4 * w (b 1) ^ 8)
    (hComboEq : w (derivativeBracket D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) :
    w (derivativeBracket D b 3 1) = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) := by
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) with hE
  set M := w (b 1) with hM
  set N := w (b 3) with hNormEq41
  have hb : ∀ i, 0 < w (b i) := fun i => zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne i))
  have hRatioNe12 : 0 < M := hb 1
  have hMaxNe10 : 0 < N := hb 3
  have hle : ∀ i j, w (derivativeBracket D b i j) ≤ E := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hSymm19 : ∀ i j, w (derivativeBracket D b i j) = w (derivativeBracket D b j i) := by
    intro i j; rw [show derivativeBracket D b i j = -derivativeBracket D b j i by unfold derivativeBracket; ring, Valuation.map_neg]
  have hNonzero75 : 0 < E := lt_of_lt_of_le (zero_lt_iff.mpr
    ((Valuation.ne_zero_iff w).mpr (hs.exists_nondegenerate_index 0 1 (by decide)))) (hle 0 1)
  by_contra hNonzero
  have h31 : w (derivativeBracket D b 3 1) < E := lt_of_le_of_ne (hle 3 1) hNonzero
  have hPow7Le : M ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ zero_le hMN 7
  have hCombo01Lt : w (derivativeBracket D b 0 1) < E := by
    apply lt_of_mul_lt_mul_right (a := N) _ zero_le
    calc w (derivativeBracket D b 0 1) * N < M * E := hComboEq
      _ ≤ N * E := mul_le_mul_of_nonneg_right hMN zero_le
      _ = E * N := mul_comm _ _
  have hCombo32Lt : w (derivativeBracket D b 3 2) < E := by
    have hComboIdent2 := derivation_power_estimate_char_zero D hs
    have hlhs : w (b 0 * b 1 * b 2 ^ 8 * derivativeBracket D b 3 2) = M * M * N ^ 8 * w (derivativeBracket D b 3 2) := by
      simp only [map_mul, map_pow]; rw [hMaxEq14, h2]
    have hProdLt4 : w (b 2 * b 3 * b 0 ^ 8 * derivativeBracket D b 1 0) < M * M * N ^ 8 * E := by
      simp only [map_mul, map_pow]; rw [hMaxEq14, h2, hSymm19 1 0]
      calc N * N * M ^ 8 * w (derivativeBracket D b 0 1) = N * M ^ 8 * (w (derivativeBracket D b 0 1) * N) := by field_simp
        _ < N * M ^ 8 * (M * E) := mul_lt_mul_of_pos_left hComboEq (mul_pos hMaxNe10 (pow_pos   hRatioNe12 8))
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left hPow7Le zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have hProdLt2 : w (b 0 * b 2 * octicDifference b * derivativeBracket D b 3 1) < M * M * N ^ 8 * E := by
      simp only [map_mul]; rw [hMaxEq14, h2]
      calc M * N * w (octicDifference b) * w (derivativeBracket D b 3 1) ≤ M * N * w (octicDifference b) * E :=
            mul_le_mul_of_nonneg_left (hle 3 1) zero_le
        _ ≤ M * N * (w 4 * M ^ 8) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe zero_le) zero_le
        _ < M * N * M ^ 8 * E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
            (mul_lt_of_lt_one_left (pow_pos hRatioNe12 8) hFourVal2) (mul_pos hRatioNe12 hMaxNe10)) hNonzero75
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left hPow7Le zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have h := lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt hProdLt4 hProdLt2)
    rw [← hComboIdent2, hlhs] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hCombo23Lt2 : w (derivativeBracket D b 2 3) < E := by rw [hSymm19]; exact hCombo32Lt
  have hCombo30Lt : w (derivativeBracket D b 3 0) < E := by
    have hc := congrArg w (derivation_power_comparison D b 3 0 1)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * derivativeBracket D b 3 1) < M * E by
        rw [map_mul, hMaxEq14]; exact mul_lt_mul_of_pos_left h31 hRatioNe12)
      (show w (b 3 * derivativeBracket D b 0 1) < M * E by
        rw [map_mul, mul_comm]; exact hComboEq))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hCombo21Lt : w (derivativeBracket D b 2 1) < E := by
    have hc := congrArg w (derivation_power_comparison D b 2 1 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 1 * derivativeBracket D b 2 3) < N * E by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left hCombo23Lt2 hMaxNe10))
      (show w (b 2 * derivativeBracket D b 1 3) < N * E by
        rw [map_mul, h2, hSymm19]; exact mul_lt_mul_of_pos_left h31 hMaxNe10))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hCombo20Lt : w (derivativeBracket D b 2 0) < E := by
    have hc := congrArg w (derivation_power_comparison D b 2 0 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * derivativeBracket D b 2 3) < N * E by
        rw [map_mul, hMaxEq14]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left hCombo23Lt2 hMaxNe10))
      (show w (b 2 * derivativeBracket D b 0 3) < N * E by
        rw [map_mul, h2, hSymm19]; exact mul_lt_mul_of_pos_left hCombo30Lt hMaxNe10))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hBound156 : ∀ i j, w (derivativeBracket D b i j) < E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact hCombo01Lt | exact hCombo23Lt2 | exact hCombo32Lt | exact hCombo30Lt | exact hCombo21Lt | exact hCombo20Lt
      | (rw [hSymm19]; first | exact hCombo01Lt | exact hCombo30Lt | exact hCombo21Lt | exact hCombo20Lt | exact h31)
      | (simp [derivativeBracket]; exact hNonzero75)
      | exact h31
  have hbot : (⊥ : Γ) < E := lt_of_le_of_lt bot_le hNonzero75
  exact lt_irrefl E ((Finset.sup_lt_iff hbot).mpr fun q _ => hBound156 q.1 q.2)

theorem derivation_scale_bound_char_zero {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ}
    (hTwoValNe5 : w 2 < 1) (hs : NondegenerateSolution D b) (hR : IsAdmissibleBlock D w δ b) (hpos : octicPairingBoundTerm D w b = X ^ 2)
    (hSqLt5 : normalizedOcticDifference w b ≤ w 4 * firstPairMaxRatio w b ^ 8) : w (scaledLambdaSquare D b) = X := by
  obtain ⟨hMaxEq14, hMDef, hNDef, hMN, hbe, hComboEq⟩ := derivation_value_bound hTwoValNe5 hs hR hSqLt5
  have hPowEq44 : w 4 = w 2 * w 2 := by rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have hFourVal2 : w 4 < 1 := by
    rw [hPowEq44]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left hTwoValNe5.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := hTwoValNe5
  have hB1LeB3 : w (b 1) ≤ w (b 3) := by rw [hNDef]; exact hMN
  have hCombo13Eq2 : w (derivativeBracket D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) := by
    rw [hNDef]; exact hComboEq
  have hE := derivation_order_bound_char_zero hs hFourVal2 hMaxEq14 (hMDef.trans hNDef.symm) hB1LeB3 hbe hCombo13Eq2
  have hPosUnfold := hpos
  unfold octicPairingBoundTerm at hPosUnfold
  rw [max_eq_right hSqLt5] at hPosUnfold
  unfold normalizedBracketSup firstPairMaxRatio normalizedOcticDifference at hPosUnfold
  rw [← hE, hMaxEq14, max_self, ← hNDef, hPowEq44] at hPosUnfold
  have hRatioNe12 : w (b 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hMaxNe10 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 3)
  have hTwoValNe6 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hsq : w (scaledLambdaSquare D b) ^ 2 = X ^ 2 := by
    rw [← hPosUnfold]
    unfold scaledLambdaSquare lam
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  exact (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn
    (show (0 : Γ) ≤ w (scaledLambdaSquare D b) from zero_le) (show (0 : Γ) ≤ X from zero_le) hsq

theorem frame_reduction_of_power_bounds (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hSqLt5 : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8) :
    S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoValNe5 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hMatched11 := (choice4 K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hTwoValNe5 S.generatorPencil2 hz' hs (i, s)).1
  exact derivation_scale_bound_char_zero hTwoValNe5 hMatched11 hR hpos hSqLt5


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
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordValuation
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
    maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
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
  have hDerivSum :
      b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3) = 0 := by
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    linear_combination (-1 : F) * hD
  have hSumEighth : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hb.eq
  have e1 : normalizedDerivationScale D b - derivationScale D b - 2 * scaledLambdaSquare D b = lam D b / (b 1 ^ 4 * b 3 ^ 4) *
      ((b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3)) +
        D (b 3) / b 3 * (b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8)) := by
    unfold normalizedDerivationScale derivationScale scaledLambdaSquare octicDifference lam derivativeBracket
    field_simp
    ring
  rw [hDerivSum, hSumEighth] at e1
  linear_combination e1

theorem derivation_orientation_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : NondegenerateSolution D b) : scaledLambdaSquare D (swapPairs3 b) = scaledLambdaSquare D b := by
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  have hbe : octicDifference (swapPairs3 b) = octicDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * hb.eq
  have hLamEq9 : lam D (swapPairs3 b) = - lam D b := by
    show derivativeBracket D (swapPairs3 b) 3 1 / (b 3 * b 1) = -(derivativeBracket D b 3 1 / (b 1 * b 3))
    simp only [derivativeBracket, swap_pairs_coordinates]
    field_simp
    ring
  unfold scaledLambdaSquare
  rw [hLamEq9, hbe]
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
    (hMaxEq14 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hR : IsAdmissibleBlock D w δ b) :
    w (b 1) ≤ w (b 3) := by
  by_contra hlt
  push_neg at hlt
  have hP : w (b 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb1
  have hN : maxCoordValuation w b = w (b 1) := by
    rw [quad_norm_coordinate_max, hMaxEq14, h23, max_self, max_self, max_eq_left hlt.le]
  have hem : firstPairMaxRatio w b = 1 := by rw [firstPairMaxRatio, hMaxEq14, max_self, hN, div_self hP]
  unfold IsAdmissibleBlock at hR
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)] at hR
  have he := hR.1
  rw [firstPairMaxRatio, quad_norm_swap_pairs, hN, div_eq_one_iff_eq hP] at he
  have hMaxEq2 : max (w (b 2)) (w (b 3)) = w (b 1) := he
  rw [h23, max_self] at hMaxEq2
  exact absurd hMaxEq2 (ne_of_lt hlt)

theorem derivation_oriented_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ) (g : F)
    (hb : NondegenerateSolution D b) (hX : X ≠ 0)
    (hMaxEq14 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hPQ : w (b 1) ≤ w (b 3))
    (hSqLt5 : w (octicDifference b) < w (4 * b 1 ^ 8))
    (hg : w g ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
    (hG : X ^ 2 < w ((2 * (b 1 / b 3 * (g / b 3 ^ 2)) ^ 2) ^ 2))
    (hx : primaryBoundSquared D w δ b ≤ X ^ 2) (hN : secondaryBound D w δ b ≤ w 2 * X) :
    w (scaledLambdaSquare D b) ≤ X ∧ w (derivationScale D b) ≤ w 2 * X ∧ w (normalizedDerivationScale D b) ≤ w 2 * X ∧
      (w (b 1) < w (b 3) → w (derivationScale D b) < w 2 * X) := by
  have hRatioNe10 := hb.ne 0
  have hb1 := hb.ne 1
  have hB3Ne := hb.ne 3
  have hQ : w (b 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hB3Ne
  have hTwoNe10 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN' : maxCoordValuation w b = w (b 3) := by
    rw [quad_norm_coordinate_max, hMaxEq14, h23, max_self, max_self, max_eq_right hPQ]
  have hem : firstPairMaxRatio w b = w (b 1 / b 3) := by
    rw [firstPairMaxRatio, hMaxEq14, max_self, hN', map_div₀]
  have hep : normalizedBracketSup D w b = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) /
      w (b 3) ^ 2 := by rw [normalizedBracketSup, hN']
  have hSupBound : ∀ x : F, w x ≤ (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) →
      w (x / b 3 ^ 2) ≤ normalizedBracketSup D w b := by
    intro x hx'
    rw [hep, map_div₀, map_pow]
    exact div_le_div_right4 _ hx'
  have hCombo31Le2 : w (derivativeBracket D b 3 1 / b 3 ^ 2) ≤ normalizedBracketSup D w b :=
    hSupBound _ (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (3, 1)))
  have hnb : normalizedOcticDifference w b = w (octicDifference b / b 3 ^ 8) := by rw [normalizedOcticDifference, hN', map_div₀, map_pow]
  have hFourScaled : w 4 * firstPairMaxRatio w b ^ 8 = w (4 * (b 1 / b 3) ^ 8) := by rw [hem, map_mul, map_pow]
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hr : w (octicDifference b / (4 * b 1 ^ 8)) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hSqLt5)).mpr hSqLt5
  have hOLtFour : normalizedOcticDifference w b < w 4 * firstPairMaxRatio w b ^ 8 := by
    have e : octicDifference b / b 3 ^ 8 = 4 * (b 1 / b 3) ^ 8 * (octicDifference b / (4 * b 1 ^ 8)) := by
      field_simp
    rw [hnb, hFourScaled, e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ?_) hr
    exact (Valuation.ne_zero_iff _).mpr (by simp [hb1, hB3Ne, h4])
  have hSqLeP : w (scaledLambdaSquare D b) ^ 2 ≤ octicPairingBoundTerm D w b := by
    rw [octicPairingBoundTerm, max_eq_right hOLtFour.le]
    have hSqEq : scaledLambdaSquare D b ^ 2 = (derivativeBracket D b 3 1 / b 3 ^ 2) ^ 4 * (octicDifference b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8)) := by
      unfold scaledLambdaSquare lam
      field_simp
      ring
    have hSqValEq : w ((derivativeBracket D b 3 1 / b 3 ^ 2) ^ 4 * (octicDifference b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8))) = w (derivativeBracket D b 3 1 / b 3 ^ 2) ^ 4 * normalizedOcticDifference w b ^ 2 /
        (firstPairMaxRatio w b ^ 4 * (w 4 * firstPairMaxRatio w b ^ 8)) := by
      rw [hnb, hem]
      simp only [map_mul, map_div₀, map_pow]
    rw [← map_pow, hSqEq, hSqValEq]
    exact div_le_div_right4 _ (mul_le_mul_left (pow_le_pow_left' hCombo31Le2 4) _)
  have hPLePrimary : octicPairingBoundTerm D w b ≤ primaryBoundSquared D w δ b := le_max_of_le_left (le_max_right _ _)
  have hScaleEq33 : w (scaledLambdaSquare D b) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ((hSqLeP.trans hPLePrimary).trans hx)
  have hPrimaryLe : primaryBoundSquared D w δ b ≤ (w 2 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) ^ 2 := by
    refine hx.trans (hG.le.trans ?_)
    rw [map_pow, map_mul, map_pow, map_mul, ← hem]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
      (mul_le_mul_right (hSupBound g hg) _) 2) _) 2
  have hNonzero : normalizedBracketPairMax D w b * normalizedBracketSup D w b ≤ w 2 * X := by
    have e : secondaryBound D w δ b = normalizedBracketPairMax D w b * normalizedBracketSup D w b := by rw [secondaryBound, if_pos hPrimaryLe]
    exact e ▸ hN
  have hCombo01Le : w (derivativeBracket D b 0 1 / b 3 ^ 2) ≤ normalizedBracketPairMax D w b := by
    rw [normalizedBracketPairMax, hN', map_div₀, map_pow]
    exact div_le_div_right4 _ (le_max_left _ _)
  have eT : derivationScale D b = derivativeBracket D b 0 1 / b 3 ^ 2 * (derivativeBracket D b 3 1 / b 3 ^ 2) * (b 0 / b 1) ^ 7 *
      (b 1 / b 3) * (-1) := by
    unfold derivationScale lam derivativeBracket
    field_simp
    ring
  have hT : w (derivationScale D b) ≤ w 2 * X * w (b 1 / b 3) := by
    have hb01 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, hMaxEq14, div_self ((Valuation.ne_zero_iff _).mpr hb1)]
    rw [eT, Valuation.map_mul, Valuation.map_neg, map_one, mul_one, Valuation.map_mul,
      Valuation.map_mul, map_pow, hb01, one_pow, mul_one, Valuation.map_mul]
    exact mul_le_mul_left ((mul_le_mul' hCombo01Le hCombo31Le2).trans hNonzero) _
  have hRatioBound20 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hQ)).mpr hPQ
  have hTwoXPos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero hTwoNe10 hX)
  have h12 : w (derivationScale D b) ≤ w 2 * X := hT.trans (mul_le_of_le_one_right' hRatioBound20)
  refine ⟨hScaleEq33, h12, ?_, fun hlt => hT.trans_lt (mul_lt_of_lt_one_right hTwoXPos ?_)⟩
  · rw [derivation_swap_pairs_char_zero D b hb]
    refine (Valuation.map_add _ _ _).trans (max_le h12 ?_)
    rw [map_mul]
    exact mul_le_mul_right hScaleEq33 _
  · rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.mpr hQ)).mpr hlt

theorem frame_reduction_of_orientation (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hSqLt5 : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (hlt : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (firstPairMaxRatio (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set ζ := algebraMap K F z with hζ
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  set c := selectedColumn a ζ (i, s) with hc
  have hTwoLt11 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hMatched13 : NondegenerateSolution D c := (choice4 K F D S.projectedUnitValuation S.δ0 a ζ hTwoLt11 S.generatorPencil2 hz' hs (i, s)).1
  have hc0 := hMatched13.ne 0
  have hc1 := hMatched13.ne 1
  have hc3 := hMatched13.ne 3
  have hX : X ≠ 0 := ht.1.1
  have hbe : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hMatched13.eq
  have h4 : ∀ w : Valuation F Γ, w 2 < 1 → w 4 ≤ 1 := by
    intro w hw
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  have hNormPos22 := quad_norm_coordinate_max S.projectedUnitValuation c
  have hNormNe : maxCoordValuation S.projectedUnitValuation c ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr hc0)) ?_)
    rw [hNormPos22]; exact le_max_of_le_left (le_max_left _ _)
  have hlt' : S.projectedUnitValuation (octicDifference c) < S.projectedUnitValuation 4 * max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 := by
    have h := hlt
    unfold normalizedOcticDifference firstPairMaxRatio at h
    rwa [div_pow, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 8 hNormNe))] at h
  have hValEq74 : S.projectedUnitValuation (c 0) = S.projectedUnitValuation (c 1) :=
    valuation_of_power_difference (lt_of_lt_of_le hlt' (mul_le_of_le_one_left' (h4 _ hTwoLt11)))
  have hRatioNe12 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = S.projectedUnitValuation (c 1) := by rw [hValEq74, max_self]
  have hMax23Eq : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = maxCoordValuation S.projectedUnitValuation c := by
    have hR' := hR
    unfold IsAdmissibleBlock at hR'
    split_ifs at hR' with hem
    · unfold firstPairMaxRatio at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hNormNe)] at hem
      rw [hNormPos22] at hem ⊢
      rcases le_total (max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1))) (max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hem; exact absurd hem (lt_irrefl _)
    · have he := hR'.1
      rw [firstPairMaxRatio, quad_norm_swap_pairs, div_eq_one_iff_eq hNormNe] at he
      exact he
  have hComboSwap : S.projectedUnitValuation (c 2) = S.projectedUnitValuation (c 3) := by
    apply valuation_of_power_difference
    rw [hbe, hMax23Eq]
    refine lt_of_lt_of_le hlt' ((mul_le_of_le_one_left' (h4 _ hTwoLt11)).trans
      (pow_le_pow_left' ?_ 8))
    rw [hNormPos22]; exact le_max_left _ _
  have hMaxNe10 : maxCoordValuation S.projectedUnitValuation c = S.projectedUnitValuation (c 3) := by rw [← hMax23Eq, hComboSwap, max_self]
  have h13 : S.projectedUnitValuation (c 1) ≤ S.projectedUnitValuation (c 3) := by
    rw [← hMaxNe10, hNormPos22]; exact le_max_of_le_left (le_max_right _ _)
  have hdLtOne : S.projectedUnitValuation (octicDifference c) < S.projectedUnitValuation (4 * c 1 ^ 8) := by rw [map_mul, map_pow, ← hRatioNe12]; exact hlt'
  have hLastSum : S.projectedUnitValuation (octicDifference c) < S.projectedUnitValuation (4 * c 3 ^ 8) := lt_of_lt_of_le hdLtOne (by
    rw [map_mul, map_pow, map_mul, map_pow]; exact mul_le_mul_right (pow_le_pow_left' h13 8) _)
  obtain ⟨q0, -, hSupEq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
  have hg0 : S.projectedUnitValuation (derivativeBracket D c q0.1 q0.2) ≠ 0 := by
    rw [← hSupEq]
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr
      (hMatched13.exists_nondegenerate_index 0 1 (by decide)))) ?_)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hgne : derivativeBracket D c q0.1 q0.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hg0
  have hXSqLt2 : X ^ 2 < S.projectedUnitValuation ((2 * (c 1 / c 3 * (derivativeBracket D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2) := by
    have hRatioNe11 : firstPairMaxRatio S.projectedUnitValuation c = S.projectedUnitValuation (c 1 / c 3) := by rw [firstPairMaxRatio, hRatioNe12, hMaxNe10, map_div₀]
    have hLamNe9 : normalizedBracketSup D S.projectedUnitValuation c = S.projectedUnitValuation (derivativeBracket D c q0.1 q0.2 / c 3 ^ 2) := by
      rw [normalizedBracketSup, hSupEq, hMaxNe10, map_div₀, map_pow]
    have hDefectNe : normalizedOcticDifference S.projectedUnitValuation c = S.projectedUnitValuation (octicDifference c / c 3 ^ 8) := by rw [normalizedOcticDifference, hMaxNe10, map_div₀, map_pow]
    rw [← hpos, octicPairingBoundTerm, max_eq_right hlt.le, hRatioNe11, hLamNe9, hDefectNe]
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
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hdLtOne)).mpr hdLtOne
  have hXSqLtSwap : X ^ 2 < S.projectedUnitValuation ((2 * (c 3 / c 1 * (derivativeBracket D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2) := by
    refine lt_of_lt_of_le hXSqLt2 ?_
    have e : (2 * (c 3 / c 1 * (derivativeBracket D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2 =
        (2 * (c 1 / c 3 * (derivativeBracket D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (c 3 / c 1) ^ 16 := by
      field_simp
    rw [e, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow]
    refine one_le_pow₀ ?_
    rw [map_div₀]
    exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc1))).mpr h13
  have hOrderZero18 : secondaryOrder (X ^ 2) = 0 := by rw [← hS0, ← map_pow]; exact S.real2 _
  intro d
  have hTwoValNe5 := derivation_dim_bound S d
  have hTwoLt10 : S.w d 2 < 1 := hTwoValNe5 ▸ hTwoLt11
  have hCompareBase := derivation_order_comparison S d hdLtOne
  have hCompareCube := derivation_order_comparison S d hLastSum
  have hValEq73 : S.w d (c 0) = S.w d (c 1) := by
    apply valuation_of_power_difference
    refine lt_of_lt_of_le hCompareBase ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ hTwoLt10)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have hValEq75 : S.w d (c 2) = S.w d (c 3) := by
    apply valuation_of_power_difference
    rw [hbe]
    refine lt_of_lt_of_le hCompareCube ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ hTwoLt10)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have hNormEq : maxCoordValuation (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
    rw [quad_norm_coordinate_max, hValEq73, hValEq75, max_self, max_self]
  obtain ⟨s', hR'⟩ := ((nondegeneracy3 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hch := exists_frame_of_choice choice4 S a ζ hz' hs d (i, s')
  have hChFst := hch.1
  obtain ⟨hx', hN', -⟩ := hch.2 hR'
  have hxd : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a ζ (i, s')) ≤ X ^ 2 := hx' ▸ ht.1.2.2.2 d
  have hNormEq41 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a ζ (i, s')) ≤ S.w d 2 * X := hN' ▸ ht.2.2.2 d
  have hP : S.w d (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have hQ : S.w d (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc3
  rcases orient_eq_of_swap_pairs s s' (reorderCoordinates ζ i a) with hs' | hs'
  ·
    have hcc : selectedColumn a ζ (i, s') = c := hs'
    rw [hcc] at hR' hxd hNormEq41
    have hPQ := derivation_oriented_comparison D (S.w d) (S.δ d) c hc1 hValEq73 hValEq75 hR'
    obtain ⟨h1, h2, h3, hBound155⟩ := derivation_oriented_power_bound D (S.w d) (S.δ d) c X (derivativeBracket D c q0.1 q0.2) hMatched13
      hX hValEq73 hValEq75 hPQ hCompareBase (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ q0)) (derivation_dim_comparison S d hOrderZero18 _ hXSqLt2) hxd hNormEq41
    rw [hTwoValNe5] at h2 h3 hBound155
    refine ⟨h1, h2, h3, fun hem => hBound155 ?_, fun hem => ?_⟩
    · by_contra hn
      have hle : S.w d (c 3) ≤ S.w d (c 1) := le_of_not_gt hn
      rw [firstPairMaxRatio, hValEq73, max_self, hNormEq, max_eq_left hle, div_self hP] at hem
      exact lt_irrefl _ hem
    · rw [firstPairMaxRatio, quad_norm_swap_pairs, hNormEq, max_eq_right hPQ] at hem
      have hRatioLt5 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [hValEq75, max_self, div_self hQ] at hRatioLt5
      exact absurd hRatioLt5 (lt_irrefl _)
  ·
    have hcc : selectedColumn a ζ (i, s') = swapPairs3 c := hs'
    rw [hcc] at hR' hxd hNormEq41 hChFst
    have hPQ := derivation_oriented_comparison D (S.w d) (S.δ d) (swapPairs3 c) hc3 hValEq75 hValEq73 hR'
    have hPQ' : S.w d (c 3) ≤ S.w d (c 1) := hPQ
    have hbx : octicDifference (swapPairs3 c) = octicDifference c := by rw [← hbe]; rfl
    obtain ⟨h1, h2, h3, hBound155⟩ := derivation_oriented_power_bound D (S.w d) (S.δ d) (swapPairs3 c) X
      (derivativeBracket D c q0.1 q0.2) hChFst hX hValEq75 hValEq73 hPQ (by rw [hbx]; exact hCompareCube)
      (derivation_swap_pairs D (S.w d) c q0.1 q0.2)
      (derivation_dim_comparison S d hOrderZero18 _ hXSqLtSwap) hxd hNormEq41
    rw [hTwoValNe5, derivation_orientation_bound D c hMatched13, Valuation.map_neg] at h2 hBound155
    rw [hTwoValNe5, derivation_swap_pairs_bound D c hMatched13, Valuation.map_neg] at h3
    rw [derivation_orientation_eq D c hMatched13] at h1
    refine ⟨h1, h3, h2, fun hem => ?_, fun hem => hBound155 ?_⟩
    · rw [firstPairMaxRatio, hValEq73, max_self, hNormEq, max_eq_left hPQ', div_self hP] at hem
      exact absurd hem (lt_irrefl _)
    · by_contra hn
      have hle : S.w d (c 1) ≤ S.w d (c 3) := le_of_not_gt hn
      rw [firstPairMaxRatio, quad_norm_swap_pairs, hNormEq, max_eq_right hle] at hem
      have hRatioLt5 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [hValEq75, max_self, div_self hQ] at hRatioLt5
      exact lt_irrefl _ hRatioLt5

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
    have hFrobenius10 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1)
        - c 2 ^ 7 * D (c 2)) = 0 := by
      norm_num at hMulLe33
      linear_combination hMulLe33
    rcases mul_eq_zero.mp hFrobenius10 with h | h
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
    (h12 : S.w d (derivationScale D c) ≤ S.projectedUnitValuation 2 * X) (hScaleBound49 : S.w d (normalizedDerivationScale D c) ≤ S.projectedUnitValuation 2 * X) :
    S.w d (scaledLambdaSquare D c) ≤ X := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hTwoValNe5 : S.w d 2 = S.projectedUnitValuation 2 := by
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
    rw [← map_mul, ← derivation_eighth_power_comparison D c hNonzero heq, hTwoValNe5]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hScaleBound49 h12)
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
    projectToDim (maxCoordValuation (S.w d) b) = maxCoordValuation S.projectedUnitValuation b := by
  unfold maxCoordValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ project_to_dim_monotone (map_zero _)]
  simp only [Function.comp_def, derivation_projected_value]

theorem derivation_projected_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    projectToDim (firstPairMaxRatio (S.w d) b) = firstPairMaxRatio S.projectedUnitValuation b := by
  unfold firstPairMaxRatio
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
  obtain ⟨hAddEq6, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := project_to_dim_monotone (hAddEq6 g h)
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
    maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b := by
  unfold maxCoordValuation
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
    (h : firstPairMaxRatio (S.w d) b = 1) : firstPairMaxRatio S.projectedUnitValuation b = 1 := by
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
    S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c ∧ S.projectedUnitValuation (c 3) = maxCoordValuation S.projectedUnitValuation c ∧ normalizedOcticDifference S.projectedUnitValuation c = S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation c ^ 8 ∧
    X = S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 ∧ S.projectedUnitValuation (scaledLambdaSquare D c) = X ∧
    normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c ≤ S.projectedUnitValuation 2 * X ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 c) < X

namespace ratio_defect_frame_reduction

theorem quad_norm_of_max_coordinate {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hmax : max (w (c 2)) (w (c 3)) = maxCoordValuation w c) (hlt : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordValuation w c ^ 8) :
    w (c 2) = maxCoordValuation w c ∧ w (c 3) = maxCoordValuation w c := by
  have h2 : w (c 2) ≤ maxCoordValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ maxCoordValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  rcases lt_or_eq_of_le h2 with hLt37 | e2
  · exfalso
    have hValFactor : w (c 3) = maxCoordValuation w c := by
      rcases max_choice (w (c 2)) (w (c 3)) with h | h <;> rw [h] at hmax
      · exact absurd hmax (ne_of_lt hLt37)
      · exact hmax
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, hValFactor]
      exact pow_lt_pow_left₀ hLt37 zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hl, map_pow, hValFactor] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨e2, ?_⟩
    rcases lt_or_eq_of_le h3 with hLt3 | hValFactor
    · exfalso
      have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
        rw [map_pow, map_pow, e2]
        exact pow_lt_pow_left₀ hLt3 zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, e2] at hlt
      exact lt_irrefl _ hlt
    · exact hValFactor


theorem derivation_ratio_defect_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hR : IsAdmissibleBlock D w δ c) :
    w (c 2) = maxCoordValuation w c ∧ w (c 3) = maxCoordValuation w c ∧ firstPairMaxRatio w (swapPairs3 c) = 1 ∧ firstPairMaxRatio w c ≤ 1 := by
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hs.eq
  have h0 : w (c 0) ≤ maxCoordValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ maxCoordValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  have h2 : w (c 2) ≤ maxCoordValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ maxCoordValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  have hN : 0 < maxCoordValuation w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) h0
  have hMaxEq13 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c ∧ w (c 2 ^ 8 - c 3 ^ 8) < maxCoordValuation w c ^ 8 := by
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · unfold firstPairMaxRatio at hem
      rw [div_lt_one₀ hN] at hem
      have hC0Lt2 : w (c 0) < maxCoordValuation w c := lt_of_le_of_lt (le_max_left _ _) hem
      have l1 : w (c 1) < maxCoordValuation w c := lt_of_le_of_lt (le_max_right _ _) hem
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (maxCoordValuation w c) (max (w (c 2)) (w (c 3))) with h | h
        · exact le_antisymm (max_le h2 h3) h
        · exfalso
          have hs' : maxCoordValuation w c < maxCoordValuation w c := by
            refine (Finset.sup_lt_iff hN).mpr fun j _ => ?_
            fin_cases j
            · exact hC0Lt2
            · exact l1
            · exact lt_of_le_of_lt (le_max_left _ _) h
            · exact lt_of_le_of_lt (le_max_right _ _) h
          exact lt_irrefl _ hs'
      · rw [hb]
        apply Valuation.map_sub_lt
        · rw [map_pow]
          exact pow_lt_pow_left₀ hC0Lt2 zero_le (by norm_num)
        · rw [map_pow]
          exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · obtain ⟨hA, hnb, -, -⟩ := hR
      unfold firstPairMaxRatio at hA
      rw [quad_norm_swap_invariant, div_eq_one_iff_eq hN.ne'] at hA
      refine ⟨hA, ?_⟩
      unfold normalizedOcticDifference octicDifference at hnb
      rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hN.ne'))] at hnb
      rw [hb]
      exact hnb
  obtain ⟨e2, hValFactor⟩ := quad_norm_of_max_coordinate w c hMaxEq13.1 hMaxEq13.2
  refine ⟨e2, hValFactor, ?_, ?_⟩
  · unfold firstPairMaxRatio
    rw [quad_norm_swap_invariant]
    show max (w (c 2)) (w (c 3)) / maxCoordValuation w c = 1
    rw [hMaxEq13.1, div_self hN.ne']
  · unfold firstPairMaxRatio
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
    normalizedBracketSup D w (swapPairs3 c) = normalizedBracketSup D w c := by
  unfold normalizedBracketSup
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
    normalizedBracketPairMax D w (swapPairs3 c) = normalizedBracketPairMax D w c := by
  unfold normalizedBracketPairMax
  rw [quad_norm_swap_invariant]
  show max (w (derivativeBracket D c 2 3)) (w (derivativeBracket D c 0 1)) / _ = _
  rw [max_comm]

theorem derivation_defect_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) :
    normalizedOcticDifference w (swapPairs3 c) = normalizedOcticDifference w c := by
  unfold normalizedOcticDifference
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
  unfold normalizedCubicMinor scaledDeletedRowMinor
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
    (hR : IsAdmissibleBlock D w δ c) (h1 : firstPairMaxRatio w c = 1) :
    IsAdmissibleBlock D w δ (swapPairs3 c) ∧ normalizedBracketSup D w (swapPairs3 c) = normalizedBracketSup D w c := by
  have hep := derivation_swap_pairs_twice D w c
  have hn1 : ¬ firstPairMaxRatio w c < 1 := by rw [h1]; exact lt_irrefl 1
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
    (hSqLt5 : primaryBoundSquared D w δ c ≤ (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2) :
    w (derivationScale D c) ≤ w 2 * X ∧ w (normalizedDerivationScale D c) ≤ w 2 * X ∧
      (firstPairMaxRatio w c < 1 → w (derivationScale D c) < w 2 * X) := by
  obtain ⟨hc2Max, hc3, -, hLeOne2⟩ := derivation_ratio_defect_eq D w δ c hs hR
  have hNonzero := hs.ne
  have hw : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNonzero i)
  have hRatioNe13 : maxCoordValuation w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hTwoValNe5 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hFourVal2 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hem : firstPairMaxRatio w c ≠ 0 := by
    unfold firstPairMaxRatio
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (le_max_left _ _))) hRatioNe13
  have hP : ∀ i j, w (derivativeBracket D c i j) / maxCoordValuation w c ^ 2 ≤ normalizedBracketSup D w c := fun i j => by
    unfold normalizedBracketSup
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j)))
      le_rfl
  have hep : normalizedBracketSup D w c ≠ 0 := by
    have hMaxEq14 : w (derivativeBracket D c 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.exists_nondegenerate_index 0 1 (by decide))
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (div_ne_zero hMaxEq14 (pow_ne_zero _ hRatioNe13))) (hP 0 1))
  have hpd : octicPairingBoundTerm D w c ≤ (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hSqLt5
  have hnb : normalizedOcticDifference w c ≤ w 4 * firstPairMaxRatio w c ^ 8 := by
    by_contra h
    rw [not_le] at h
    have hDefectNe : normalizedOcticDifference w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    unfold octicPairingBoundTerm at hpd
    rw [max_eq_left h.le] at hpd
    rw [hFourVal2] at h
    have e1 : normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c ^ 2 / (firstPairMaxRatio w c ^ 4 * normalizedOcticDifference w c) =
        normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c / firstPairMaxRatio w c ^ 4 := by
      field_simp
    have e2 : (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2 * firstPairMaxRatio w c ^ 4 =
        normalizedBracketSup D w c ^ 4 * (w 2 ^ 2 * firstPairMaxRatio w c ^ 8) := by
      field_simp
    rw [e1, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hem)), e2] at hpd
    have := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (pow_ne_zero 4 hep))
    exact absurd (lt_of_le_of_lt hpd this) (lt_irrefl _)
  have hDefectLt : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8 := by
    refine lt_of_le_of_lt hnb (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hem)) ?_)
    rw [hFourVal2]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hMaxEq14 : w (c 0) = w (c 1) := by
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
    have : normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8 := by
      unfold normalizedOcticDifference firstPairMaxRatio
      rw [hb, div_pow]
    exact absurd this (ne_of_lt hDefectLt)
  have hc1 : w (c 1) = firstPairMaxRatio w c * maxCoordValuation w c := by
    unfold firstPairMaxRatio
    rw [hMaxEq14, max_self, div_mul_cancel₀ _ hRatioNe13]
  have hc0 : w (c 0) = firstPairMaxRatio w c * maxCoordValuation w c := hMaxEq14.trans hc1
  have hScaleBound50 : normalizedBracketPairMax D w c * normalizedBracketSup D w c ≤ w 2 * X := by
    have e : secondaryBound D w δ c = normalizedBracketPairMax D w c * normalizedBracketSup D w c := by
      unfold secondaryBound
      simp only [hSqLt5, ite_true]
    rw [← e]
    exact hN
  have hCombo10Le : w (derivativeBracket D c 1 0) / maxCoordValuation w c ^ 2 ≤ normalizedBracketPairMax D w c := by
    have e : derivativeBracket D c 1 0 = -(derivativeBracket D c 0 1) := by
      unfold derivativeBracket
      ring
    unfold normalizedBracketPairMax
    rw [e, Valuation.map_neg, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h12 : w (derivationScale D c) ≤ w 2 * X * firstPairMaxRatio w c := by
    have e : w (derivationScale D c) =
        w (derivativeBracket D c 3 1) / maxCoordValuation w c ^ 2 * (w (derivativeBracket D c 1 0) / maxCoordValuation w c ^ 2) * firstPairMaxRatio w c := by
      simp only [derivationScale, lam, map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hc3]
      field_simp
    rw [e]
    refine mul_le_mul' (le_trans ?_ hScaleBound50) le_rfl
    rw [mul_comm (normalizedBracketPairMax D w c)]
    exact mul_le_mul' (hP 3 1) hCombo10Le
  have hpos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero hTwoValNe5 hX)
  have hScaleLe : w (derivationScale D c) ≤ w 2 * X :=
    le_trans h12 (mul_le_of_le_one_right zero_le hLeOne2)
  have hScaleEq33 : w (scaledLambdaSquare D c) ≤ X := by
    have hbe : w (octicDifference c) = normalizedOcticDifference w c * maxCoordValuation w c ^ 8 := by
      unfold normalizedOcticDifference
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hRatioNe13)]
    have e : w (scaledLambdaSquare D c) =
        (w (derivativeBracket D c 3 1) / maxCoordValuation w c ^ 2) ^ 2 * (normalizedOcticDifference w c / (w 2 * firstPairMaxRatio w c ^ 6)) := by
      simp only [scaledLambdaSquare, lam, map_mul, map_div₀, map_pow]
      rw [hbe, hc1, hc3]
      field_simp
    have hq : w (scaledLambdaSquare D c) ≤ normalizedBracketSup D w c ^ 2 * (normalizedOcticDifference w c / (w 2 * firstPairMaxRatio w c ^ 6)) := by
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (hP 3 1) 2) le_rfl
    have hPEq2 : octicPairingBoundTerm D w c = (normalizedBracketSup D w c ^ 2 * (normalizedOcticDifference w c / (w 2 * firstPairMaxRatio w c ^ 6))) ^ 2 := by
      unfold octicPairingBoundTerm
      rw [max_eq_right hnb, hFourVal2]
      field_simp
    have hz : octicPairingBoundTerm D w c ≤ X ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDataZ
    rw [hPEq2] at hz
    exact le_trans hq ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hz)
  refine ⟨hScaleLe, ?_, fun hlt => lt_of_le_of_lt h12 (mul_lt_of_lt_one_right hpos hlt)⟩
  have hsub := derivation_eighth_power_comparison D c hNonzero hs.eq
  have e : normalizedDerivationScale D c = 2 * scaledLambdaSquare D c + derivationScale D c := sub_eq_iff_eq_add.mp hsub
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hScaleLe)
  rw [map_mul]
  exact mul_le_mul' le_rfl hScaleEq33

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
    (hs : NondegenerateSolution D c) (h2 : w 2 < 1) (hR : IsAdmissibleBlock D w δ c) (hb : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8)
    (hDataZ : primaryBoundSquared D w δ c ≤ X ^ 2)
    (hnd : (w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2 < primaryBoundSquared D w δ c) :
    w (coordinateDerivationRatio D c * fourthPowerRatioDefect c) ≤ X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hTwoNe2 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨-, hc3, -, -⟩ := derivation_ratio_defect_eq D w δ c hs hR
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  have hb' : normalizedOcticDifference w c = w (octicDifference c) / w (c 3) ^ 8 := by unfold normalizedOcticDifference; rw [← hc3]
  have hRatioLt5 : firstPairMaxRatio w c = max (w (c 0)) (w (c 1)) / w (c 3) := by unfold firstPairMaxRatio; rw [← hc3]
  have hMaxEq14 : w (c 0) = w (c 1) := by
    by_contra hNonzero
    refine lt_irrefl (normalizedOcticDifference w c) (lt_of_lt_of_le hb (le_of_eq ?_))
    rw [hb', hRatioLt5, div_pow]
    congr 1
    unfold octicDifference
    rcases lt_or_gt_of_ne hNonzero with h | h
    · have hlt : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right w hlt, map_pow]
    · have hlt : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left w hlt, map_pow]
  have hem : firstPairMaxRatio w c = w (c 1 / c 3) := by rw [hRatioLt5, hMaxEq14, max_self, map_div₀]
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨Z, hZDef⟩ : ∃ Z : F, Z = (c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  have hnb : normalizedOcticDifference w c = w Y * w Z * firstPairMaxRatio w c ^ 8 := by
    have e := congrArg w (ratio_defect_clear_denominators c h1 h3)
    rw [← hY, ← hZDef] at e
    rw [hb', hem]
    simpa only [map_mul, map_div₀, map_pow] using e
  have hE : w (derivativeBracket D c 3 1 / c 3 ^ 2) ≤ normalizedBracketSup D w c := by
    unfold normalizedBracketSup
    rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 (hc3 ▸ hN)))).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hL : w (coordinateDerivationRatio D c * fourthPowerRatioDefect c) =
      (firstPairMaxRatio w c * w (derivativeBracket D c 3 1 / c 3 ^ 2)) ^ 2 * w Y := by
    rw [derivation_defect_comparison D c h1 h3 hTwoNe2, ← hY, hem]
    simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero]
  refine le_trans ?_ hDataZ
  rcases le_or_gt (w Y) (w 2) with hy | hy
  ·
    have hle : w (coordinateDerivationRatio D c * fourthPowerRatioDefect c) ≤
        w 2 * (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2 := by
      rw [hL, mul_comm (w 2)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hE) 2) hy
    exact (lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 2) hnd).le
  ·
    have hz : w Z = w Y := by
      have e : Z = Y + 2 := by rw [hZDef, hY]; field_simp; ring
      rw [e, Valuation.map_add_eq_of_lt_left w hy]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow w 2 2]; norm_num
    have hmax : max (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8) = normalizedOcticDifference w c := by
      apply max_eq_left
      rw [hnb, hz, h4, ← sq]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hy.le 2) le_rfl
    have hYNe12 : Y ≠ 0 := (Valuation.ne_zero_iff w).mp (ne_of_gt (lt_of_le_of_lt zero_le hy))
    have he0 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    have hOEq3 : normalizedOcticDifference w c = w (Y * Y * (c 1 / c 3) ^ 8) := by
      rw [hnb, hz, hem]; simp only [map_mul, map_pow]
    have hpos : octicPairingBoundTerm D w c = normalizedBracketSup D w c ^ 4 * (w Y * w Y * firstPairMaxRatio w c ^ 4) := by
      unfold octicPairingBoundTerm
      rw [hmax, mul_div_assoc, hOEq3, hem]
      congr 1
      simp only [← map_pow, ← map_mul, ← map_div₀]
      congr 1
      field_simp
    have hsq : w (coordinateDerivationRatio D c * fourthPowerRatioDefect c) ^ 2 =
        w (derivativeBracket D c 3 1 / c 3 ^ 2) ^ 4 * (w Y * w Y * firstPairMaxRatio w c ^ 4) := by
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

theorem frame_reduction_of_ratio_defect (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hSqLt5 : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (heq : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8) :
    ratioDefectCondition S (selectedColumn a (algebraMap K F z) (i, s)) X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hTwoValNe5 : S.projectedUnitValuation 2 < 1 := by
    have e : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [e]; exact S.small
  obtain ⟨⟨hXPos16, hOrderNonneg11, -⟩, -⟩ := ht
  set c := selectedColumn a (algebraMap K F z) (i, s) with hc
  have hMatched13 : NondegenerateSolution D c := (choice4 K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hTwoValNe5 S.generatorPencil2 hz' hs (i, s)).1
  obtain ⟨hc2Max, hc3, -, -⟩ := derivation_ratio_defect_eq D S.projectedUnitValuation S.δ0 c hMatched13 hR
  have hp0 : 0 < S.projectedUnitValuation (c 0) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((Valuation.ne_zero_iff _).mpr (hMatched13.ne 0)))
  have hnA : maxCoordValuation S.projectedUnitValuation c ≠ 0 := by
    refine (lt_of_lt_of_le hp0 ?_).ne'
    exact Finset.le_sup (f := fun j => S.projectedUnitValuation (c j)) (Finset.mem_univ 0)
  have hem : firstPairMaxRatio S.projectedUnitValuation c ≠ 0 := by
    unfold firstPairMaxRatio
    exact div_ne_zero (lt_of_lt_of_le hp0 (le_max_left _ _)).ne' hnA
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hTwoNe10 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hDefectNe : normalizedOcticDifference S.projectedUnitValuation c ≠ 0 := by
    rw [heq, h4]; exact mul_ne_zero (mul_ne_zero hTwoNe10 hTwoNe10) (pow_ne_zero _ hem)
  have hMaxEq14 : S.projectedUnitValuation (c 0) = S.projectedUnitValuation (c 1) := by
    by_contra hNonzero
    have hPowSplit18 : normalizedOcticDifference S.projectedUnitValuation c = firstPairMaxRatio S.projectedUnitValuation c ^ 8 := by
      unfold normalizedOcticDifference firstPairMaxRatio octicDifference
      rw [div_pow]
      congr 1
      rcases lt_or_gt_of_ne hNonzero with h | h
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      · rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    exact absurd hB.1 (by rw [hPowSplit18]; exact lt_irrefl _)
  have hX : X = S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 := by
    have hp := hpos
    unfold octicPairingBoundTerm at hp
    rw [← heq, max_self, div_eq_iff (mul_ne_zero (pow_ne_zero _ hem) hDefectNe), heq, h4,
      fourth_eighth_power_regroup] at hp
    have hValLt29 : firstPairMaxRatio S.projectedUnitValuation c ^ 4 * (S.projectedUnitValuation 2 * S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation c ^ 8) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hem) (mul_ne_zero (mul_ne_zero hTwoNe10 hTwoNe10) (pow_ne_zero _ hem))
    exact ((pow_left_inj₀ zero_le' zero_le' two_ne_zero).mp (mul_right_cancel₀ hValLt29 hp)).symm
  have hN' : normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c ≤ S.projectedUnitValuation 2 * X := by
    unfold secondaryBound at hN
    rwa [if_pos (le_of_eq (by rw [h2, hX]))] at hN
  exact ⟨hMatched13, hXPos16, hOrderNonneg11, hR, hMaxEq14, hc2Max, hc3, heq, hX, hS0, hN',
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
  have hInvPowNe : h⁻¹ ^ 8 ≠ 0 := pow_ne_zero 8 hk
  have hg' : g * h⁻¹ ^ 8 ≠ 0 := mul_ne_zero hg hInvPowNe
  have hSqLe29 := approximation_mul_estimate hap hh
  have hDerivBound17 : w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
    have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
        (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
          (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹)) +
          ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹ + δ h / h) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (approximation_sum_estimate hap hg hInvPowNe) (approximation_pow_estimate hap hk 8))) ?_)
    rw [map_mul]
    calc w ((8 : ℕ) : F) * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 :=
          mul_le_mul' (valuation_nat_cast_le_one8 w 8) hSqLe29
      _ = w 2 := one_mul _
  have key : symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h =
      -((δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h) +
        (δ h⁻¹ / h⁻¹ + δ h / h) * (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
    rw [derivation_constant_estimate D δ hg' hk, derivation_constant_estimate D δ hg hh,
      derivation_product_error D hg hk, derivation_sum_estimate D hh]
    ring
  rw [key, Valuation.map_neg]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
  · exact le_trans (mul_le_mul_left hDerivBound17 _) (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans (mul_le_mul_left hSqLe29 _) (mul_le_mul_right (le_max_right _ _) _)

theorem derivation_defect_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c = -(octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
      (symbol D δ (octicDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
        symbol D δ (octicDifference c / c 3 ^ 8) (c 1 / c 3)) := by
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  have hSwap1 : swapPairs3 c 1 = c 3 := rfl
  have hSwap3 : swapPairs3 c 3 = c 1 := rfl
  have hValFactor : octicDifference (swapPairs3 c) = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * heq
  have e1 : octicDifference (swapPairs3 c) / swapPairs3 c 3 ^ 8 = octicDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 := by
    rw [hValFactor, hSwap3]
    field_simp
  have e2 : swapPairs3 c 1 / swapPairs3 c 3 = (c 1 / c 3)⁻¹ := by
    rw [hSwap1, hSwap3, inv_div]
  have hPowEq44 : lam D (swapPairs3 c) = - lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp
    ring
  unfold weightedSymbol
  rw [e1, e2, hValFactor, hPowEq44, hSwap1, hSwap3]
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
    (hb : c 0 ^ 8 ≠ c 1 ^ 8) (hc : ∀ i, w (c i) = N) (hnA : maxCoordValuation w c = N)
    (hbe : w (octicDifference c) = w 4 * N ^ 8) (hXPos16 : X ≠ 0) (hX : X = w 2 * normalizedBracketSup D w c ^ 2)
    (hScaleEq33 : w (scaledLambdaSquare D c) = X) (hnn : normalizedBracketPairMax D w c * normalizedBracketSup D w c ≤ w 2 * X)
    (hSymbolVal2 : w (weightedSymbol D δ c) < X) :
    w (weightedSymbol D δ (swapPairs3 c)) < X := by
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  have hTwoValNe6 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hMaxNe10 : N ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 0)
  have hFourVal2 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hEightLe9 : w 8 = w 2 * w 2 * w 2 := by rw [← map_mul, ← map_mul]; norm_num
  have hLamEq9 : w (lam D c) ^ 2 * w 2 = X := by
    have e : scaledLambdaSquare D c = lam D c ^ 2 * (octicDifference c / (2 * c 1 ^ 4 * c 3 ^ 4)) := by
      unfold scaledLambdaSquare
      ring
    rw [← hScaleEq33, e, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow, map_pow, hc 1, hc 3,
      hbe, hFourVal2]
    congr 1
    field_simp
  have hep : w (lam D c) = normalizedBracketSup D w c := by
    have e : w (lam D c) ^ 2 * w 2 = normalizedBracketSup D w c ^ 2 * w 2 := by rw [hLamEq9, hX, mul_comm]
    exact pow_left_injective two_ne_zero (mul_right_cancel₀ hTwoValNe6 e)
  have hLamNe9 : normalizedBracketSup D w c ≠ 0 := by
    intro h
    apply hXPos16
    rw [hX, h]
    simp
  have hQ : w (8 * c 0 ^ 7 * derivativeBracket D c 1 0 / (c 1 * octicDifference c)) = w 2 * (w (derivativeBracket D c 1 0) / N ^ 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, hEightLe9, hc 0, hc 1, hbe, hFourVal2]
    field_simp
  have hComboEq : w (derivativeBracket D c 1 0) ≤ max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) := by
    have e : derivativeBracket D c 1 0 = - derivativeBracket D c 0 1 := by
      unfold derivativeBracket
      ring
    rw [e, Valuation.map_neg]
    exact le_max_left _ _
  have hCombo10LeN : w (derivativeBracket D c 1 0) / N ^ 2 ≤ normalizedBracketPairMax D w c := by
    unfold normalizedBracketPairMax
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left hComboEq _
  have hRatioBound22 : normalizedBracketPairMax D w c ≤ w 2 * w 2 * normalizedBracketSup D w c := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr hLamNe9)
    calc normalizedBracketPairMax D w c * normalizedBracketSup D w c ≤ w 2 * X := hnn
      _ = w 2 * w 2 * normalizedBracketSup D w c * normalizedBracketSup D w c := by rw [hX]; simp only [sq, mul_assoc]
  have hProdLt4 : w 2 ≤ 1 := le_of_lt h2
  have hLamLower : w (8 * c 0 ^ 7 * derivativeBracket D c 1 0 / (c 1 * octicDifference c)) ≤ w (lam D c) := by
    rw [hQ, hep]
    calc w 2 * (w (derivativeBracket D c 1 0) / N ^ 2) ≤ w 2 * (w 2 * w 2 * normalizedBracketSup D w c) :=
          mul_le_mul_right (le_trans hCombo10LeN hRatioBound22) _
      _ ≤ 1 * (1 * 1 * normalizedBracketSup D w c) :=
          mul_le_mul' hProdLt4 (mul_le_mul_left (mul_le_mul' hProdLt4 hProdLt4) _)
      _ = normalizedBracketSup D w c := by simp
  have hg : octicDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero 8 h3)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hSymm19 := derivation_power_error D hap hg hh
  rw [derivation_defect_upper_bound D c hNonzero, derivation_defect_lower_bound D c hNonzero hb, max_eq_left hLamLower] at hSymm19
  have hEssEq : scaledLambdaSquare D c = octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * lam D c := by
    unfold scaledLambdaSquare
    ring
  have hdiff : w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) ≤ w 2 * X := by
    rw [derivation_defect_error D δ c hNonzero heq, map_mul, Valuation.map_neg]
    calc w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
          w (symbol D δ (octicDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
            symbol D δ (octicDifference c / c 3 ^ 8) (c 1 / c 3))
        ≤ w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) * (w 2 * w (lam D c)) :=
          mul_le_mul_right hSymm19 _
      _ = w 2 * w (scaledLambdaSquare D c) := by rw [hEssEq, map_mul, mul_left_comm]
      _ = w 2 * X := by rw [hScaleEq33]
  have hlt : w 2 * X < X := by
    calc w 2 * X < 1 * X := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hXPos16)
      _ = X := one_mul X
  have e : weightedSymbol D δ (swapPairs3 c) = (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) + weightedSymbol D δ c := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hdiff hlt) hSymbolVal2)

theorem translation_defect_bound (translationBound : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X) (h1 : firstPairMaxRatio S.projectedUnitValuation c = 1)
    (hs' : NondegenerateSolution D (swapPairs3 c)) :
    ratioDefectCondition S (swapPairs3 c) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, hOrderNonneg11, hR, hMaxEq14, h2n, hPowLe2, hnb, hXe, hScaleEq33, hnn, hSymbolVal2⟩ := hC
  obtain ⟨-, -, hRatioEq17, -⟩ := derivation_ratio_defect_eq D S.projectedUnitValuation S.δ0 c hs hR
  obtain ⟨hBadPrimes5, hep⟩ := normalized_ratio_defect_bound D S.projectedUnitValuation S.δ0 c hs hR h1
  have hNonzero := hs.ne
  have hMaxNe11 := quad_norm_swap_invariant S.projectedUnitValuation c
  have hMaxNe10 : maxCoordValuation S.projectedUnitValuation c ≠ 0 := by rw [← h2n]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 2)
  have hmax : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = maxCoordValuation S.projectedUnitValuation c := by
    have e := h1
    unfold firstPairMaxRatio at e
    exact (div_eq_one_iff_eq hMaxNe10).mp e
  have hc0 : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c := by rw [← hmax, ← hMaxEq14, max_self]
  have hc1 : S.projectedUnitValuation (c 1) = maxCoordValuation S.projectedUnitValuation c := by rw [← hMaxEq14, hc0]
  have hValFactor : octicDifference (swapPairs3 c) = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hOSwap : normalizedOcticDifference S.projectedUnitValuation (swapPairs3 c) = normalizedOcticDifference S.projectedUnitValuation c := by unfold normalizedOcticDifference; rw [hValFactor, hMaxNe11]
  have hOSwap2 : normalizedBracketPairMax D S.projectedUnitValuation (swapPairs3 c) = normalizedBracketPairMax D S.projectedUnitValuation c := by
    show max (S.projectedUnitValuation (derivativeBracket D c 2 3)) (S.projectedUnitValuation (derivativeBracket D c 0 1)) / maxCoordValuation S.projectedUnitValuation (swapPairs3 c) ^ 2 = _
    rw [max_comm, hMaxNe11]
    rfl
  have hbe : S.projectedUnitValuation (octicDifference c) = S.projectedUnitValuation 4 * maxCoordValuation S.projectedUnitValuation c ^ 8 := by
    have e := hnb
    rw [h1, one_pow, mul_one] at e
    unfold normalizedOcticDifference at e
    exact (div_eq_iff (pow_ne_zero 8 hMaxNe10)).mp e
  have hci : ∀ i, S.projectedUnitValuation (c i) = maxCoordValuation S.projectedUnitValuation c := by
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2n
    · exact hPowLe2
  refine ⟨hs', hX, hOrderNonneg11, hBadPrimes5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.projectedUnitValuation (c 2) = S.projectedUnitValuation (c 3)
    rw [h2n, hPowLe2]
  · show S.projectedUnitValuation (c 0) = _
    rw [hMaxNe11, hc0]
  · show S.projectedUnitValuation (c 1) = _
    rw [hMaxNe11, hc1]
  · rw [hOSwap, hnb, hRatioEq17, h1]
  · rw [hXe, hRatioEq17, h1, hep]
  · rw [derivation_ratio_error D c hNonzero hs.eq, hScaleEq33]
  · rw [hOSwap2, hep]
    exact hnn
  · refine derivation_defect_estimate_char_zero D S.projectedUnitValuation S.δ0 S.generatorPencil2 S.small c X (maxCoordValuation S.projectedUnitValuation c) hNonzero hs.eq hs.off.1
      hci rfl hbe hX ?_ hScaleEq33 hnn hSymbolVal2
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

theorem translation_ratio_bound (translationBound : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0) (hDbNe2 : D b ≠ 0)
    (hA1 : w (A - 1) < 1) (hA2 : w (A ^ 2 - 1) < 1) (hE : w (A ^ 8 - 1) = w 4) :
    w ((A ^ 8 - 1) * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2)) < 1 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoLt11 : (2 : F) ≠ 0 := two_ne_zero
  have hFourNe4 : (4 : F) ≠ 0 := by norm_num
  have hValTwoPos : 0 < w 2 := (Valuation.pos_iff w).mpr hTwoLt11
  have hFourVal2 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hFourPos2 : 0 < w 4 := (Valuation.pos_iff w).mpr hFourNe4
  have hNonzero75 : A ^ 8 - 1 ≠ 0 := by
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
  have hDP : D P = 8 * b ^ 7 * D b := by
    rw [hPEq, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hDerivProd2 : D (P * E) = P * (8 * A ^ 7 * D A) + E * (8 * b ^ 7 * D b) := by
    rw [Derivation.leibniz, hDE, hDP, smul_eq_mul, smul_eq_mul]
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
  have hr := (translationBound K F w δ h2 hap).2 A hA1
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · apply valuation_div_of_ne_zero w hTwoLt11
    refine lt_of_le_of_lt hr (max_lt ?_ (max_lt ?_ ?_))
    · rw [map_mul]; exact mul_lt_of_lt_one_right hValTwoPos hA2
    · rw [hFourVal2]; exact mul_lt_of_lt_one_right hValTwoPos h2
    · rw [hE, hFourVal2]; exact mul_lt_of_lt_one_right hValTwoPos h2
  · apply valuation_div_of_ne_zero w (mul_ne_zero hFourNe4 hP0)
    have hm := hap.mul P E
    simp only [Nat.cast_ofNat] at hm
    refine lt_of_le_of_lt hm ?_
    rw [map_mul, hE]
    have hpos : 0 < w P * w 4 := mul_pos ((Valuation.pos_iff w).mpr hP0) hFourPos2
    calc w 2 * (w P * w 4) < w P * w 4 := mul_lt_of_lt_one_left hpos h2
      _ = w 4 * w P := mul_comm _ _
  · apply valuation_div_of_ne_zero w (mul_ne_zero hFourNe4 hP0)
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
    (hDbNe2 : D b ≠ 0) (hμ : w (D A / A) ≤ w 4 * w (D b / b)) :
    w (2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b)) < 1 := by
  have hLamNe8 : D b / b ≠ 0 := div_ne_zero hDbNe2 hb
  have hRatioPos : 0 < w (D b / b) := (Valuation.pos_iff w).mpr hLamNe8
  have hFourVal2 : w 4 ≤ 1 := by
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
      exact (div_le_one₀ hRatioPos).mpr (le_trans hμ (mul_le_of_le_one_left (zero_le') hFourVal2))
    refine mul_lt_one' ?_ (lt_of_le_of_lt (hq b hb) h2)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') hy) h2

theorem translation_error_bound (translationBound : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X) (d : S.Dir) :
    S.projectedUnitValuation (coordinateDerivationRatio D c * (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c)) < X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, hMaxEq14, -, hRatioBound21, hnb, -, hScaleEq33, hnn, hSymbolVal2⟩ := hC
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hTwoLt11 : (2 : F) ≠ 0 := two_ne_zero
  have hFourNe4 : (4 : F) ≠ 0 := by norm_num
  have hTwoValNe5 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hValTwoPos : 0 < S.projectedUnitValuation 2 := (Valuation.pos_iff _).mpr hTwoLt11
  have hFourVal2 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hFourPos2 : 0 < S.projectedUnitValuation 4 := (Valuation.pos_iff _).mpr hFourNe4
  have hFourLt2 : S.projectedUnitValuation 4 < 1 := by rw [hFourVal2]; exact mul_lt_one' hTwoValNe5 hTwoValNe5
  have hXPos17 : 0 < X := zero_lt_iff.mpr hX
  have hApprox : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.generatorPencil2
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have h := hφ g
    simp only [Nat.cast_ofNat] at h
    exact h
  have hnA : maxCoordValuation S.projectedUnitValuation c = S.projectedUnitValuation (c 3) := hRatioBound21.symm
  have hC1Pos : 0 < S.projectedUnitValuation (c 1) := (Valuation.pos_iff _).mpr h1
  have hC3Pos : 0 < S.projectedUnitValuation (c 3) := (Valuation.pos_iff _).mpr h3
  have hC1LeC3 : S.projectedUnitValuation (c 1) ≤ S.projectedUnitValuation (c 3) := by
    rw [← hnA]
    exact Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ 1)
  set A := c 0 / c 1 with hADef
  set b := c 1 / c 3 with hbDef
  have hRatioNe13 : A ≠ 0 := div_ne_zero h0 h1
  have hRatioNe10 : b ≠ 0 := div_ne_zero h1 h3
  have hAOne : S.projectedUnitValuation A = 1 := by rw [hADef, map_div₀, hMaxEq14, div_self (ne_of_gt hC1Pos)]
  have hwb : S.projectedUnitValuation b ≤ 1 := by
    rw [hbDef, map_div₀]
    exact (div_le_one₀ hC3Pos).mpr hC1LeC3
  have hc0Eq : c 0 = A * c 1 := by rw [hADef]; field_simp
  have hc1Eq : c 1 = b * c 3 := by rw [hbDef]; field_simp
  have hRatioDef3 : coordinateDerivationRatio D c = 2 * b ^ 4 * lam D c ^ 2 := rfl
  have hat : ∀ δ, derivationRatioDefect D δ c = 2 * symbol D δ A b / lam D c := fun δ => rfl
  have hSwapCoord2 : fourthPowerRatioDefect c = (A ^ 4 - 1) / 2 := rfl
  have hbe : octicDifference c / c 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    unfold octicDifference
    rw [hADef, hbDef]
    field_simp
  have hSymbolEq : weightedSymbol D S.δ0 c =
      octicDifference c * lam D c * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (2 * c 1 ^ 4 * c 3 ^ 4) := by
    unfold weightedSymbol
    rw [hbe]
  clear_value A b
  have hC31Ne : derivativeBracket D c 3 1 = c 3 ^ 2 * D b := by
    unfold derivativeBracket
    rw [hc1Eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hComboSymm : derivativeBracket D c 1 0 = c 1 ^ 2 * D A := by
    unfold derivativeBracket
    rw [hc0Eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hDbNe : D b ≠ 0 := by
    intro h
    apply hs.exists_nondegenerate_index 3 1 (by decide)
    rw [hC31Ne, h, mul_zero]
  have hDANe : D A ≠ 0 := by
    intro h
    apply hs.exists_nondegenerate_index 1 0 (by decide)
    rw [hComboSymm, h, mul_zero]
  have hLamEq9 : lam D c = D b / b := by
    unfold lam
    rw [hC31Ne, hc1Eq]
    field_simp
  rw [hLamEq9] at hRatioDef3 hat hSymbolEq
  have hE : S.projectedUnitValuation (A ^ 8 - 1) = S.projectedUnitValuation 4 := by
    have h := hnb
    unfold normalizedOcticDifference firstPairMaxRatio at h
    rw [hMaxEq14, max_self, hnA] at h
    have h' : S.projectedUnitValuation (b ^ 8 * (A ^ 8 - 1)) = S.projectedUnitValuation 4 * S.projectedUnitValuation (b ^ 8) := by
      rw [← hbe, map_div₀, map_pow, h, hbDef, map_pow, map_div₀]
    rw [map_mul, mul_comm (S.projectedUnitValuation 4)] at h'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 8 hRatioNe10)) h'
  have hSubOneLe : ∀ x : F, S.projectedUnitValuation x ≤ 1 → S.projectedUnitValuation (x - 1) ≤ 1 := fun x hx =>
    le_trans (Valuation.map_sub _ _ _) (max_le hx (le_of_eq (map_one _)))
  have hAddTwoEq : ∀ x : F, S.projectedUnitValuation 2 < S.projectedUnitValuation x → S.projectedUnitValuation (x + 2) = S.projectedUnitValuation x := fun x hx =>
    Valuation.map_add_eq_of_lt_left _ hx
  have hA1 : S.projectedUnitValuation (A - 1) < 1 := by
    by_contra hNonzero
    have e1 : S.projectedUnitValuation (A - 1) = 1 := le_antisymm (hSubOneLe A (le_of_eq hAOne)) (not_lt.mp hNonzero)
    have g : ∀ y : F, S.projectedUnitValuation y = 1 → S.projectedUnitValuation (y + 2) = 1 := fun y hy => by
      rw [hAddTwoEq y (by rw [hy]; exact hTwoValNe5), hy]
    have e2 : S.projectedUnitValuation (A ^ 2 - 1) = 1 := by
      rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul, e1, g _ e1, one_mul]
    have hPowEq44 : S.projectedUnitValuation (A ^ 4 - 1) = 1 := by
      rw [show A ^ 4 - 1 = (A ^ 2 - 1) * ((A ^ 2 - 1) + 2) by ring, map_mul, e2, g _ e2, one_mul]
    have hPowSplit18 : S.projectedUnitValuation (A ^ 8 - 1) = 1 := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, hPowEq44, g _ hPowEq44, one_mul]
    rw [hE] at hPowSplit18
    exact absurd hPowSplit18 (ne_of_lt hFourLt2)
  have hA2 : S.projectedUnitValuation (A ^ 2 - 1) < 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul]
    exact mul_lt_one' hA1 (Valuation.map_add_lt _ hA1 hTwoValNe5)
  have hFourthLe2 : S.projectedUnitValuation (A ^ 4 - 1) ≤ S.projectedUnitValuation 2 := by
    by_contra hNonzero
    have hgt := not_le.mp hNonzero
    have e : S.projectedUnitValuation (A ^ 8 - 1) = S.projectedUnitValuation (A ^ 4 - 1) * S.projectedUnitValuation (A ^ 4 - 1) := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, hAddTwoEq _ hgt]
    rw [hE, hFourVal2] at e
    have hlt : S.projectedUnitValuation 2 * S.projectedUnitValuation 2 < S.projectedUnitValuation (A ^ 4 - 1) * S.projectedUnitValuation (A ^ 4 - 1) :=
      mul_lt_mul'' hgt hgt zero_le' zero_le'
    exact absurd e (ne_of_lt hlt)
  have hValLeOne12 : S.projectedUnitValuation (fourthPowerRatioDefect c) ≤ 1 := by
    rw [hSwapCoord2, map_div₀]
    exact (div_le_one₀ hValTwoPos).mpr hFourthLe2
  have hμ : S.projectedUnitValuation (D A / A) ≤ S.projectedUnitValuation 4 * S.projectedUnitValuation (D b / b) := by
    have hn1 : S.projectedUnitValuation (derivativeBracket D c 0 1) / maxCoordValuation S.projectedUnitValuation c ^ 2 ≤ normalizedBracketPairMax D S.projectedUnitValuation c := by
      unfold normalizedBracketPairMax
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have he1 : S.projectedUnitValuation (derivativeBracket D c 3 1) / maxCoordValuation S.projectedUnitValuation c ^ 2 ≤ normalizedBracketSup D S.projectedUnitValuation c := by
      unfold normalizedBracketSup
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    have hNormLe := le_trans (mul_le_mul' hn1 he1) hnn
    rw [hnA, ← hScaleEq33] at hNormLe
    have hP : S.projectedUnitValuation (derivativeBracket D c 0 1 / c 3 ^ 2 * (derivativeBracket D c 3 1 / c 3 ^ 2)) ≤ S.projectedUnitValuation (2 * scaledLambdaSquare D c) := by
      rw [map_mul, map_mul, map_div₀, map_div₀, map_pow]
      exact hNormLe
    have hCombo01Eq : derivativeBracket D c 0 1 = - (c 1 ^ 2 * D A) := by
      rw [← hComboSymm]
      unfold derivativeBracket
      ring
    have hComboIdent2 : 2 * scaledLambdaSquare D c = -(derivativeBracket D c 0 1 / c 3 ^ 2 * (derivativeBracket D c 3 1 / c 3 ^ 2)) *
        (D b / b * (A ^ 8 - 1) * b / (A * (D A / A))) := by
      rw [hCombo01Eq, hC31Ne]
      unfold scaledLambdaSquare octicDifference
      rw [hLamEq9, hc0Eq, hc1Eq]
      field_simp
    have hP0 : 0 < S.projectedUnitValuation (derivativeBracket D c 0 1 / c 3 ^ 2 * (derivativeBracket D c 3 1 / c 3 ^ 2)) := by
      rw [Valuation.pos_iff, hCombo01Eq, hC31Ne]
      have n1 : c 1 ^ 2 * D A ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) hDANe
      have hProdNe2 : c 3 ^ 2 * D b ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) hDbNe
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n1) (pow_ne_zero _ h3))
        (div_ne_zero hProdNe2 (pow_ne_zero _ h3))
    generalize hQ : derivativeBracket D c 0 1 / c 3 ^ 2 * (derivativeBracket D c 3 1 / c 3 ^ 2) = Q at hP hComboIdent2 hP0
    generalize hDataZ : D b / b * (A ^ 8 - 1) * b / (A * (D A / A)) = Z at hComboIdent2
    rw [hComboIdent2, map_mul, Valuation.map_neg] at hP
    have hZGeOne : 1 ≤ S.projectedUnitValuation Z := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      exact hP
    rw [← hDataZ, map_div₀, map_mul, map_mul, map_mul, hAOne, one_mul, hE] at hZGeOne
    have hμp : 0 < S.projectedUnitValuation (D A / A) := (Valuation.pos_iff _).mpr (div_ne_zero hDANe hRatioNe13)
    rw [le_div_iff₀ hμp, one_mul] at hZGeOne
    calc S.projectedUnitValuation (D A / A) ≤ S.projectedUnitValuation (D b / b) * S.projectedUnitValuation 4 * S.projectedUnitValuation b := hZGeOne
      _ ≤ S.projectedUnitValuation (D b / b) * S.projectedUnitValuation 4 := mul_le_of_le_one_right zero_le' hwb
      _ = S.projectedUnitValuation 4 * S.projectedUnitValuation (D b / b) := mul_comm _ _
  have hRatioVal : S.projectedUnitValuation (coordinateDerivationRatio D c) = X := by
    have e : coordinateDerivationRatio D c * (A ^ 8 - 1) = 4 * scaledLambdaSquare D c := by
      rw [hRatioDef3]
      unfold scaledLambdaSquare octicDifference
      rw [hLamEq9, hc0Eq, hc1Eq]
      field_simp
      ring
    have e' := congrArg S.projectedUnitValuation e
    rw [map_mul, map_mul, hE, hScaleEq33, mul_comm] at e'
    exact mul_left_cancel₀ (ne_of_gt hFourPos2) e'
  have hm := translation_ratio_bound translationBound D S.projectedUnitValuation S.δ0 hTwoValNe5 hApprox A b hRatioNe13 hRatioNe10 hDbNe hA1 hA2 hE
  have hY : S.projectedUnitValuation ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) < 1 := by
    have e : weightedSymbol D S.δ0 c = coordinateDerivationRatio D c *
        ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) := by
      rw [hSymbolEq, hRatioDef3]
      generalize symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b = s
      unfold octicDifference
      rw [hc0Eq, hc1Eq]
      field_simp
      ring
    have h := hSymbolVal2
    rw [e, map_mul, hRatioVal] at h
    exact (mul_lt_mul_iff_right₀ hXPos17).mp (by rw [mul_one]; exact h)
  rw [← hat S.δ0] at hm
  rw [← hSwapCoord2] at hm
  have hValLt29 : S.projectedUnitValuation (A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) < 1 := by
    have e : A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c =
        (A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
          ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
            (A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hY hm
  have hDefectLe : S.projectedUnitValuation (derivationRatioDefect D S.δ0 c) ≤ 1 := by
    have e : A ^ 8 * derivationRatioDefect D S.δ0 c =
        (A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) - fourthPowerRatioDefect c := by ring
    have h := le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hValLt29) hValLeOne12)
    rw [← e, map_mul, map_pow, hAOne, one_pow, one_mul] at h
    exact h
  have hs0 : S.projectedUnitValuation (derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) < 1 := by
    have e : derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c =
        (A ^ 8 * derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) -
          (A ^ 8 - 1) * derivationRatioDefect D S.δ0 c := by ring
    rw [e]
    refine Valuation.map_sub_lt _ hValLt29 ?_
    rw [map_mul, hE]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' hDefectLe) hFourLt2
  have hdir := derivation_translation_error D S.projectedUnitValuation S.δ0 (S.δ d) φ hTwoValNe5 hc A b hRatioNe13 hRatioNe10 hDbNe hμ
  rw [← hat S.δ0, ← hat (S.δ d)] at hdir
  have hDefectLt3 : S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) < 1 := by
    have e : derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c =
        (derivationRatioDefect D S.δ0 c + fourthPowerRatioDefect c) +
          (derivationRatioDefect D (S.δ d) c - derivationRatioDefect D S.δ0 c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hs0 hdir
  rw [map_mul, hRatioVal]
  exact mul_lt_of_lt_one_right hXPos17 hDefectLt3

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

theorem translation_near_unit_bound (translationBound : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X) (d : S.Dir) :
    S.projectedUnitValuation (normalizedRatioDefect D (S.δ d) c) < X := by
  have hH := translation_error_bound translationBound D S c X hC d
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, hMaxEq14, hTwoBound8, hRatioBound21, hnb, hXe, hScaleEq33, hnn, -⟩ := hC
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
    have hm : scaledDeletedRowMinor D (S.δ d) (swapPairs3 c) 0 = 4 * deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 := by
      unfold scaledDeletedRowMinor
      rw [derivation_selected_quad_bound]
    have hDigitSwap2 : derivativeBracket D (swapPairs3 c) 1 3 = derivativeBracket D c 3 1 := rfl
    have hComboSwap23 : derivativeBracket D (swapPairs3 c) 2 3 = derivativeBracket D c 0 1 := rfl
    have hQPowLe : derivativeBracket D c 1 0 = - derivativeBracket D c 0 1 := by unfold derivativeBracket; ring
    have a0 : swapPairs3 c 0 = c 2 := rfl
    have a1 : swapPairs3 c 1 = c 3 := rfl
    have a2 : swapPairs3 c 2 = c 0 := rfl
    unfold normalizedRatioDefect firstChartExpression
    rw [hm, hDigitSwap2, hComboSwap23, a0, a1, a2]
    simp only [coordinateDerivationRatio, derivationRatioDefect, derivationScale, lam, hQPowLe]
    generalize deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 = normalizedCubicMinor
    generalize symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) = hyPolar
    generalize derivativeBracket D c 0 1 = Q
    generalize derivativeBracket D c 3 1 = P at hC31Ne ⊢
    field_simp
    ring
  have hMaxNe10 : maxCoordValuation S.projectedUnitValuation c ≠ 0 := by rw [← hRatioBound21]; exact (Valuation.ne_zero_iff _).mpr h3
  have hN : 0 < maxCoordValuation S.projectedUnitValuation c := zero_lt_iff.mpr hMaxNe10
  have ha0 : S.projectedUnitValuation (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hem : firstPairMaxRatio S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c = S.projectedUnitValuation (c 1) := by
    unfold firstPairMaxRatio
    rw [hMaxEq14, max_self, div_mul_cancel₀ _ hMaxNe10]
  have hep : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 := by
    intro i j
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNe10)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hnn' : S.projectedUnitValuation (derivativeBracket D c 1 0) ≤ normalizedBracketPairMax D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 := by
    have hQPowLe : derivativeBracket D c 1 0 = - derivativeBracket D c 0 1 := by unfold derivativeBracket; ring
    rw [hQPowLe, Valuation.map_neg]
    unfold normalizedBracketPairMax
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNe10)]
    exact le_max_left _ _
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, Valuation.map_pow]
  have hMulLe33 : S.projectedUnitValuation 8 = S.projectedUnitValuation 2 ^ 3 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, Valuation.map_pow]
  have hFourLt : S.projectedUnitValuation 4 < 1 := by
    rw [h4, sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ht.le) ht
  have hFourNe : S.projectedUnitValuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hbe : S.projectedUnitValuation (octicDifference c) = S.projectedUnitValuation 4 * S.projectedUnitValuation (c 1) ^ 8 := by
    have h := hnb
    unfold normalizedOcticDifference at h
    rw [div_eq_iff (pow_ne_zero 8 hMaxNe10)] at h
    rw [h, ← hem, mul_pow, mul_assoc]
  have hc1Lt2 : S.projectedUnitValuation (c 1) ≤ maxCoordValuation S.projectedUnitValuation c :=
    Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ 1)
  have he1 : firstPairMaxRatio S.projectedUnitValuation c ≤ 1 := by
    unfold firstPairMaxRatio
    rw [hMaxEq14, max_self, div_le_one₀ hN]
    exact hc1Lt2
  have hp0 : normalizedBracketSup D S.projectedUnitValuation c ≠ 0 := by
    intro h
    apply hX
    rw [hXe, h]
    simp
  have hOLeProd : normalizedBracketPairMax D S.projectedUnitValuation c ≤ firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c := by
    have h := mul_le_mul' hnn (le_refl (normalizedBracketSup D S.projectedUnitValuation c)⁻¹)
    rw [mul_inv_cancel_right₀ hp0, hXe] at h
    refine le_trans h ?_
    have e : S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2) * (normalizedBracketSup D S.projectedUnitValuation c)⁻¹ =
        (S.projectedUnitValuation 2 * S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation c) * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) *
          (normalizedBracketSup D S.projectedUnitValuation c * (normalizedBracketSup D S.projectedUnitValuation c)⁻¹) := by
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
  have hSwapCoord2 : S.projectedUnitValuation (fourthPowerRatioDefect c ^ 2 + fourthPowerRatioDefect c) = 1 := by
    rw [haI, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, hbe]
    exact div_self (mul_ne_zero hFourNe (pow_ne_zero 8 ha0))
  have hRatioDef3 : S.projectedUnitValuation (coordinateDerivationRatio D c) = X := by
    rw [← hScaleEq33, hEssFactor, Valuation.map_mul, hSwapCoord2, mul_one]
  have hRatioValLe : S.projectedUnitValuation (fourthPowerRatioDefect c) ≤ 1 := by
    by_contra hc
    push_neg at hc
    have e : fourthPowerRatioDefect c ^ 2 + fourthPowerRatioDefect c =
        fourthPowerRatioDefect c * (fourthPowerRatioDefect c + 1) := by ring
    have hAddEq6 : S.projectedUnitValuation (fourthPowerRatioDefect c + 1) = S.projectedUnitValuation (fourthPowerRatioDefect c) :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hc)
    rw [e, Valuation.map_mul, hAddEq6] at hSwapCoord2
    exact absurd hSwapCoord2 (ne_of_gt (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)))
  have hDefectLt2 : S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) < 1 := by
    rw [Valuation.map_mul, hRatioDef3] at hH
    by_contra hc
    push_neg at hc
    exact absurd hH (not_lt.mpr (le_mul_of_one_le_right' hc))
  have hat : S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ≤ 1 := by
    have e : derivationRatioDefect D (S.δ d) c =
        (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) - fourthPowerRatioDefect c := by ring
    rw [e]
    exact Valuation.map_sub_le _ hDefectLt2.le hRatioValLe
  have hAv : S.projectedUnitValuation (c 0 / c 1) = 1 := by rw [Valuation.map_div, hMaxEq14, div_self ha0]
  have hRatioPowNe : S.projectedUnitValuation ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = octicDifference c / c 1 ^ 8 := by unfold octicDifference; field_simp
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, mul_div_assoc,
      div_self (pow_ne_zero 8 ha0), mul_one]
    exact hFourLt
  have hA : S.projectedUnitValuation (c 0 / c 1 - 1) < 1 := dyadic_near_unit_fourth_power S.projectedUnitValuation ht hAv.le hRatioPowNe
  have hRatio23One : S.projectedUnitValuation (c 2 / c 3) = 1 := by
    rw [Valuation.map_div, hTwoBound8, hRatioBound21, div_self hMaxNe10]
  have hRatioPowLt : S.projectedUnitValuation ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = octicDifference c / c 3 ^ 8 := by
      unfold octicDifference
      field_simp
      linear_combination -hs.eq
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, hRatioBound21, div_lt_one₀ (pow_pos hN 8)]
    calc S.projectedUnitValuation 4 * S.projectedUnitValuation (c 1) ^ 8 ≤ S.projectedUnitValuation 4 * maxCoordValuation S.projectedUnitValuation c ^ 8 := by gcongr
      _ < maxCoordValuation S.projectedUnitValuation c ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) hFourLt
  have hB : S.projectedUnitValuation (c 2 / c 3 - 1) < 1 := dyadic_near_unit_fourth_power S.projectedUnitValuation ht hRatio23One.le hRatioPowLt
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
  have hTwoPos : 0 < S.projectedUnitValuation 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hK : S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3) ^ 2 = X * maxCoordValuation S.projectedUnitValuation c ^ 6 := by
    rw [hXe]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have hEvalLe : S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
      S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3) := by
    refine le_trans hE (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [hMaxEq14]
      calc S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 3 1) ≤ S.projectedUnitValuation (c 1) * (normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2) := by
            gcongr
            exact hep 3 1
        _ = firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
            rw [← hem]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [hRatioBound21]
      calc maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (derivativeBracket D c 1 0) ≤ maxCoordValuation S.projectedUnitValuation c * (normalizedBracketPairMax D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2) := by
            gcongr
        _ ≤ maxCoordValuation S.projectedUnitValuation c * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2) := by gcongr
        _ = firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have hDefectTermLe : S.projectedUnitValuation (2 * c 0 * derivativeBracket D c 3 1 * derivationRatioDefect D (S.δ d) c) ≤
      S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, hMaxEq14]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 3 1) * S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ≤
          S.projectedUnitValuation 2 * S.projectedUnitValuation (c 1) * (normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2) * 1 := by
          gcongr
          exact hep 3 1
      _ = S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul, mul_one]
          ac_rfl
  have hTermLt : S.projectedUnitValuation (coordinateDerivationRatio D c * derivationRatioDefect D (S.δ d) c ^ 2 *
      ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < X := by
    refine lt_of_le_mul_small hX ?_ hR
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hRatioDef3]
    calc X * S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ^ 2 *
          S.projectedUnitValuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) ≤
          X * 1 * S.projectedUnitValuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by
          gcongr
          exact pow_le_one' hat 2
      _ = X * S.projectedUnitValuation ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by rw [mul_one]
  have hEvalLt : S.projectedUnitValuation (8 * (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hMulLe33, hTwoBound8,
      div_lt_iff₀ (pow_pos hN 6)]
    refine lt_of_le_mul_small (mul_ne_zero hX (pow_ne_zero 6 hMaxNe10)) ?_ (htp 3)
    calc S.projectedUnitValuation 2 ^ 3 * S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 ≤
          S.projectedUnitValuation 2 ^ 3 * (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3)) ^ 2 := by
          gcongr
      _ = S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3) ^ 2 * S.projectedUnitValuation 2 ^ (3 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * maxCoordValuation S.projectedUnitValuation c ^ 6 * S.projectedUnitValuation 2 ^ (3 + 1) := by rw [hK]
  have hTorsionEq : S.projectedUnitValuation (4 * (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
      (2 * c 0 * derivativeBracket D c 3 1 * derivationRatioDefect D (S.δ d) c) / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h4, hTwoBound8,
      div_lt_iff₀ (pow_pos hN 6)]
    refine lt_of_le_mul_small (mul_ne_zero hX (pow_ne_zero 6 hMaxNe10)) ?_ (htp 2)
    calc S.projectedUnitValuation 2 ^ 2 * S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          S.projectedUnitValuation (2 * c 0 * derivativeBracket D c 3 1 * derivationRatioDefect D (S.δ d) c) ≤
          S.projectedUnitValuation 2 ^ 2 * (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3)) *
          (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3)) := by
          gcongr
      _ = S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3) ^ 2 * S.projectedUnitValuation 2 ^ (2 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * maxCoordValuation S.projectedUnitValuation c ^ 6 * S.projectedUnitValuation 2 ^ (2 + 1) := by rw [hK]
  have hScaleLt : S.projectedUnitValuation (derivationScale D c / 2 *
      (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1))) < X := by
    refine lt_of_le_mul_small hX ?_ hQ
    rw [Valuation.map_mul]
    refine mul_le_mul' ?_ le_rfl
    have e : derivationScale D c = derivativeBracket D c 3 1 * derivativeBracket D c 1 0 * c 0 ^ 7 / (c 1 ^ 6 * c 3 ^ 5) := by
      unfold derivationScale lam
      field_simp
    rw [Valuation.map_div, div_le_iff₀ hTwoPos, e, Valuation.map_div, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, hMaxEq14, hRatioBound21, div_le_iff₀ (mul_pos (pow_pos (zero_lt_iff.mpr ha0) 6)
        (pow_pos hN 5))]
    calc S.projectedUnitValuation (derivativeBracket D c 3 1) * S.projectedUnitValuation (derivativeBracket D c 1 0) * S.projectedUnitValuation (c 1) ^ 7 ≤
          (normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2) * (normalizedBracketPairMax D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2) * S.projectedUnitValuation (c 1) ^ 7 := by
          gcongr
          exact hep 3 1
      _ = normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * S.projectedUnitValuation (c 1) * (S.projectedUnitValuation (c 1) ^ 6 * maxCoordValuation S.projectedUnitValuation c ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ S.projectedUnitValuation 2 * X * maxCoordValuation S.projectedUnitValuation c * (S.projectedUnitValuation (c 1) ^ 6 * maxCoordValuation S.projectedUnitValuation c ^ 4) := by gcongr
      _ = X * S.projectedUnitValuation 2 * (S.projectedUnitValuation (c 1) ^ 6 * maxCoordValuation S.projectedUnitValuation c ^ 5) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
  rw [key]
  exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _ hTermLt hEvalLt) hTorsionEq) hScaleLt

theorem ratio_defect_field_identity {F : Type} [Field F] [CharZero F] (base13 secondTerm6 s scale38 a1 tt e1 offset25 : F)
    (hRatioDef3 : scale38 ≠ 0) (hsub : base13 - secondTerm6 = 2 * s) (hs : s = scale38 * (a1 ^ 2 + a1))
    (he : e1 = offset25 / 2 - scale38 * tt ^ 2 - secondTerm6 / 2) :
    base13 = 2 * (offset25 / 2 + scale38 * a1 + 2 * a1 * (scale38 * (tt + a1)) - (scale38 * (tt + a1)) ^ 2 / scale38 - e1) := by
  have h : (scale38 * (tt + a1)) ^ 2 / scale38 = scale38 * (tt + a1) ^ 2 := by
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


theorem translation_ratio_defect_bound (translationBound : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X)
    (d : S.Dir) (hR : IsAdmissibleBlock D (S.w d) (S.δ d) c)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : secondaryBound D (S.w d) (S.δ d) c ≤ S.projectedUnitValuation 2 * X)
    (hnd : (S.w d 2 * (firstPairMaxRatio (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2) ^ 2 < primaryBoundSquared D (S.w d) (S.δ d) c) :
    S.w d (normalizedDerivationScale D c) ≤ S.projectedUnitValuation 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hH := translation_error_bound translationBound D S c X hC d
  have hI := translation_near_unit_bound translationBound D S c X hC d
  obtain ⟨hs, hX, hOrderNonneg11, -, hMaxEq14, h2n, -, hnb, -, hScaleEq33, -, -⟩ := hC
  have hTwoValNe5 : S.w d 2 = S.projectedUnitValuation 2 := derivation_projected_scale S d
  have hTwoLt : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hTwoNe10 : S.projectedUnitValuation (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hTwoPos2 : 0 < S.projectedUnitValuation (2 : F) := lt_of_le_of_ne zero_le (Ne.symm hTwoNe10)
  have hXPos : 0 < X := lt_of_le_of_ne zero_le (Ne.symm hX)
  have hc : ∀ i, S.projectedUnitValuation (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hs.ne i)
  have hnA : maxCoordValuation S.projectedUnitValuation c ≠ 0 := by rw [← h2n]; exact hc 2
  have hmax : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = S.projectedUnitValuation (c 1) := by rw [hMaxEq14, max_self]
  have hbe : S.projectedUnitValuation (octicDifference c) = S.projectedUnitValuation 4 * S.projectedUnitValuation (c 1) ^ 8 := by
    have h := hnb
    unfold normalizedOcticDifference firstPairMaxRatio at h
    rw [hmax, div_pow, mul_div_assoc', div_left_inj' (pow_ne_zero 8 hnA)] at h
    exact h
  have hFourNe : S.projectedUnitValuation (4 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hRatioDef3 : coordinateDerivationRatio D c ≠ 0 := by
    simp [coordinateDerivationRatio, lam, hs.ne, hs.exists_nondegenerate_index 3 1 (by decide)]
  have hValX2 : S.projectedUnitValuation (coordinateDerivationRatio D c) = X := by
    have h := hScaleEq33
    rw [derivation_defect_field_identity D c (hs.ne 1) (hs.ne 3), map_mul,
      ratio_defect_denominator_identity c (hs.ne 1), map_div₀, map_mul, map_pow, hbe,
      div_self (mul_ne_zero hFourNe (pow_ne_zero 8 (hc 1))), mul_one] at h
    exact h
  have hComboIdent2 := ratio_defect_field_identity (normalizedDerivationScale D c) (derivationScale D c) (scaledLambdaSquare D c) (coordinateDerivationRatio D c)
    (fourthPowerRatioDefect c) (derivationRatioDefect D (S.δ d) c) (normalizedRatioDefect D (S.δ d) c)
    (c 2 * firstChartExpression D (S.δ d) (swapPairs3 c)) hRatioDef3 (derivation_eighth_power_comparison D c hs.ne hs.eq)
    (derivation_defect_field_identity D c (hs.ne 1) (hs.ne 3)) rfl
  have hSwapLe : S.w d (c 2 * firstChartExpression D (S.δ d) (swapPairs3 c)) ≤ S.projectedUnitValuation 2 * X := by
    have hA := (derivation_ratio_defect_eq D (S.w d) (S.δ d) c hs hR).1
    have hz : secondaryBound D (S.w d) (S.δ d) c = chartBoundSup D (S.w d) (S.δ d) c := by
      unfold secondaryBound
      rw [if_neg (not_le.mpr hnd)]
    have hle : chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 2 c) ≤ chartBoundSup D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (Finset.mem_univ 2)
    have hk : kleinFourPermute 2 c = swapPairs3 c := rfl
    have e0 : swapPairs3 c 0 = c 2 := rfl
    have hValEqX3 : chartBound5 D (S.w d) (S.δ d) (swapPairs3 c) = S.w d (c 2 * firstChartExpression D (S.δ d) (swapPairs3 c)) := by
      unfold chartBound5
      rw [quad_norm_swap_invariant, e0, if_pos hA, map_mul, hA]
    rw [← hValEqX3, ← hk]
    exact le_trans hle (hz ▸ hN)
  have hRatioLtPow : normalizedOcticDifference (S.w d) c < firstPairMaxRatio (S.w d) c ^ 8 := by
    by_contra hcon
    have h1 := project_to_dim_monotone (not_lt.mp hcon)
    have hpr : projectToDim (normalizedOcticDifference (S.w d) c) = normalizedOcticDifference S.projectedUnitValuation c := by
      unfold normalizedOcticDifference
      rw [map_div₀, map_pow, derivation_projected_value, derivation_projected_bound]
    rw [map_pow, derivation_projected_comparison, hpr, hnb] at h1
    have hem : firstPairMaxRatio S.projectedUnitValuation c ≠ 0 := by
      unfold firstPairMaxRatio
      rw [hmax]
      exact div_ne_zero (hc 1) hnA
    have h4 : S.projectedUnitValuation 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_lt_one' hTwoLt hTwoLt
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left
      (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hem)) 8) h4))
  have hD := derivation_ratio_defect_identity D (S.w d) (S.δ d) c X hs (derivation_value_comparison S d) hR hRatioLtPow hDataZ hnd
  have h3 : S.projectedUnitValuation (2 * fourthPowerRatioDefect c * (coordinateDerivationRatio D c *
      (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c))) < X := by
    have h1 : S.projectedUnitValuation ((c 0 / c 1) ^ 4 - 1) ≤ 1 := Valuation.map_sub_le _
      (by rw [map_pow, map_div₀, hMaxEq14, div_self (hc 1), one_pow]) (by rw [map_one])
    rw [map_mul, twice_fourth_power_ratio_defect]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hH
  have h4 : S.projectedUnitValuation ((coordinateDerivationRatio D c *
      (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c)) ^ 2 / coordinateDerivationRatio D c) < X := by
    rw [map_div₀, map_pow, hValX2, div_lt_iff₀ hXPos, pow_two]
    exact mul_lt_mul'' hH hH zero_le zero_le
  have hN2 : S.w d (c 2 * firstChartExpression D (S.δ d) (swapPairs3 c) / 2) ≤ X := by
    rw [map_div₀, hTwoValNe5, div_le_iff₀ hTwoPos2, mul_comm X]
    exact hSwapLe
  rw [hComboIdent2, map_mul, hTwoValNe5]
  gcongr
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ hN2 hD) (derivation_projected_norm S d _ hOrderNonneg11 h3).le)
    (derivation_projected_norm S d _ hOrderNonneg11 h4).le) (derivation_projected_norm S d _ hOrderNonneg11 hI).le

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
    projectToDim (normalizedOcticDifference (S.w d) b) = normalizedOcticDifference S.projectedUnitValuation b := by
  unfold normalizedOcticDifference
  rw [map_div₀, map_pow, derivation_projected_value, derivation_projected_bound]

theorem derivation_defect_power_identity {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    c 0 * secondChartExpression D δ c / 2 = c 0 ^ 8 * scaledDeletedRowMinor D δ c 2 ^ 2 / (2 * c 2 ^ 14) +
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
    c 0 ^ 8 * scaledDeletedRowMinor D δ c 2 ^ 2 / (2 * c 2 ^ 14) + scaledLambdaSquare D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) =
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
  unfold scaledDeletedRowMinor scaledLambdaSquare octicDifference coordinateDerivationRatio fourthPowerRatioDefect derivationRatioDefect
  generalize deletedRowDerivativeMinor D c (δ ∘ c) 2 = m
  generalize symbol D δ (c 0 / c 1) (c 1 / c 3) = y
  generalize hL : lam D c = L at hl ⊢
  field_simp
  ring

theorem translation_power_estimate (translationBound : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X)
    (d : S.Dir) (hR : IsAdmissibleBlock D (S.w d) (S.δ d) c)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : secondaryBound D (S.w d) (S.δ d) c ≤ S.projectedUnitValuation 2 * X)
    (hnd : (S.w d 2 * (firstPairMaxRatio (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2) ^ 2 < primaryBoundSquared D (S.w d) (S.δ d) c) (hV : firstPairMaxRatio (S.w d) c < 1) :
    S.w d (derivationScale D c) < S.projectedUnitValuation 2 * X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hCSpec2 := hC
  obtain ⟨hs, hX, hOrderX, hBadPrimes4, hMaxEq14, hTwoPow2, hPowLe, hDefectNe, hXe, hScaleEq33, hnn, hSymbolVal2⟩ := hC
  have hNonzero := hs.ne
  have hMaxNe11 : maxCoordValuation S.projectedUnitValuation c ≠ 0 := by rw [← hPowLe]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 3)
  have hTwoValNe5 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hTwoLt2 : S.projectedUnitValuation 2 < 1 := by rw [← derivation_projected_scale S d]; exact derivation_value_comparison S d
  have hXPos17 : 0 < X := zero_lt_iff.mpr hX
  have hep : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold normalizedBracketSup
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNe11)]
  obtain ⟨-, -, -, hRatioNe11⟩ := derivation_ratio_defect_eq D S.projectedUnitValuation S.δ0 c hs hBadPrimes4
  have hc0 : S.projectedUnitValuation (c 0) = firstPairMaxRatio S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c := by
    unfold firstPairMaxRatio; rw [← hMaxEq14, max_self, div_mul_cancel₀ _ hMaxNe11]
  have hc1 : S.projectedUnitValuation (c 1) = firstPairMaxRatio S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c := hMaxEq14 ▸ hc0
  rcases lt_or_eq_of_le hRatioNe11 with hlt | heq1
  ·
    apply derivation_defect_dim_bound S d _ hOrderX
    have hem : firstPairMaxRatio S.projectedUnitValuation c ≠ 0 := by
      intro h; rw [h, zero_mul] at hc0; exact (hNonzero 0) ((Valuation.zero_iff _).mp hc0)
    have hScaleEq : S.projectedUnitValuation (derivationScale D c) = firstPairMaxRatio S.projectedUnitValuation c * (S.projectedUnitValuation (derivativeBracket D c 3 1) / maxCoordValuation S.projectedUnitValuation c ^ 2) *
        (S.projectedUnitValuation (derivativeBracket D c 1 0) / maxCoordValuation S.projectedUnitValuation c ^ 2) := by
      unfold derivationScale lam
      simp only [map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hPowLe]
      field_simp
    have h31 : S.projectedUnitValuation (derivativeBracket D c 3 1) / maxCoordValuation S.projectedUnitValuation c ^ 2 ≤ normalizedBracketSup D S.projectedUnitValuation c := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hMaxNe11))]; exact hep 3 1
    have hCombo10Le2 : S.projectedUnitValuation (derivativeBracket D c 1 0) / maxCoordValuation S.projectedUnitValuation c ^ 2 ≤ normalizedBracketPairMax D S.projectedUnitValuation c := by
      have e : derivativeBracket D c 1 0 = - derivativeBracket D c 0 1 := by unfold derivativeBracket; ring
      unfold normalizedBracketPairMax
      rw [e, Valuation.map_neg, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 hMaxNe11))]
      exact le_max_left _ _
    calc S.projectedUnitValuation (derivationScale D c) ≤ firstPairMaxRatio S.projectedUnitValuation c * (normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) := by
          rw [hScaleEq, mul_assoc]
          exact mul_le_mul_right (by rw [mul_comm (normalizedBracketPairMax D S.projectedUnitValuation c)]; exact mul_le_mul' h31 hCombo10Le2) _
      _ ≤ firstPairMaxRatio S.projectedUnitValuation c * (S.projectedUnitValuation 2 * X) := mul_le_mul_right hnn _
      _ < S.projectedUnitValuation 2 * X := mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hTwoValNe5 hX)) hlt
  ·
    have hH := translation_error_bound translationBound D S c X hCSpec2 d
    rw [heq1, one_mul] at hc0 hc1
    rw [heq1, one_pow, mul_one] at hDefectNe
    rw [heq1, one_mul] at hXe
    have hFourVal2 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
    have hFourLt2 : S.projectedUnitValuation 4 < 1 := by
      rw [hFourVal2]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hTwoLt2.le) hTwoLt2
    have hFourNe2 : S.projectedUnitValuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
    have hEightLtOne2 : S.projectedUnitValuation 8 < 1 := by
      rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hFourLt2.le) hTwoLt2
    have hbe : S.projectedUnitValuation (octicDifference c) = S.projectedUnitValuation 4 * maxCoordValuation S.projectedUnitValuation c ^ 8 := by
      unfold normalizedOcticDifference at hDefectNe; rwa [div_eq_iff (pow_ne_zero 8 hMaxNe11)] at hDefectNe
    have hRatioPowNe : S.projectedUnitValuation ((c 0 / c 1) ^ 8 - 1) = S.projectedUnitValuation 4 := by
      have e : (c 0 / c 1) ^ 8 - 1 = octicDifference c / c 1 ^ 8 := by
        have := hNonzero 1
        unfold octicDifference; field_simp
      rw [e, map_div₀, map_pow, hbe, hc1]
      field_simp
    have hRatioDef3 : S.projectedUnitValuation (coordinateDerivationRatio D c) = X := by
      have e : scaledLambdaSquare D c = coordinateDerivationRatio D c * (((c 0 / c 1) ^ 8 - 1) / 4) := by
        have := hNonzero 1
        have := hNonzero 3
        unfold scaledLambdaSquare octicDifference coordinateDerivationRatio; field_simp; ring
      rw [e, map_mul, map_div₀, hRatioPowNe, div_self hFourNe2, mul_one] at hScaleEq33
      exact hScaleEq33
    have hSwapCoord2 : S.projectedUnitValuation (fourthPowerRatioDefect c) ≤ 1 := by
      have e : fourthPowerRatioDefect c * (fourthPowerRatioDefect c + 1) = ((c 0 / c 1) ^ 8 - 1) / 4 := by
        unfold fourthPowerRatioDefect; ring
      have h1 : S.projectedUnitValuation (fourthPowerRatioDefect c * (fourthPowerRatioDefect c + 1)) = 1 := by
        rw [e, map_div₀, hRatioPowNe, div_self hFourNe2]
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
      rw [map_mul, hRatioDef3] at h
      exact (mul_lt_mul_iff_right₀ hXPos17).mp (by rwa [mul_one])
    have htA : S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ≤ 1 := by
      have e : derivationRatioDefect D (S.δ d) c =
          (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) - fourthPowerRatioDefect c := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hk.le hSwapCoord2)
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
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' hTwoLt2.le hSwapCoord2)) hH
      · rw [map_mul, map_mul, hRatioPowNe, map_mul, hRatioDef3]
        calc S.projectedUnitValuation 4 * (X * S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c)) *
              S.projectedUnitValuation (derivationRatioDefect D (S.δ d) c) ≤ S.projectedUnitValuation 4 * X := by
              rw [mul_assoc]
              exact mul_le_mul_right (le_trans (mul_le_of_le_one_right' htA)
                (mul_le_of_le_one_right' htA)) _
          _ < X := mul_lt_of_lt_one_left hXPos17 hFourLt2
    have hP0 : S.projectedUnitValuation (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hc0, hc1, hTwoPow2, hPowLe]
      field_simp
    have hProjNorm := derivation_projected_norm S d (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (coordinateDerivationRatio D c * (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) *
            (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c) -
          2 * fourthPowerRatioDefect c *
            (coordinateDerivationRatio D c * (derivationRatioDefect D (S.δ d) c + fourthPowerRatioDefect c)) +
          ((c 0 / c 1) ^ 8 - 1) * (coordinateDerivationRatio D c * derivationRatioDefect D (S.δ d) c) *
            derivationRatioDefect D (S.δ d) c)) hOrderX (by rw [map_mul, hP0, one_mul]; exact hT)
    have hNonzero75 := derivation_defect_scale_bound D S.projectedUnitValuation (S.δ d) c (derivation_projected_error S d) (hNonzero 0) (hNonzero 1)
      (hNonzero 3)
    have hM : maxCoordValuation S.projectedUnitValuation c * (normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2) =
        maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c := by
      rw [pow_two]; ac_rfl
    have hε : S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
        S.projectedUnitValuation 2 * (maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) := by
      rw [← hM]
      refine le_trans hNonzero75 (mul_le_mul_right (max_le ?_ ?_) _)
      · rw [hc0]; exact mul_le_mul_right (hep 3 1) _
      · rw [hPowLe]; exact mul_le_mul_right (hep 1 0) _
    have hLamEq9 : S.projectedUnitValuation (lam D c) ≤ normalizedBracketSup D S.projectedUnitValuation c := by
      unfold lam
      rw [map_div₀, map_mul, hc1, hPowLe, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hMaxNe11 hMaxNe11)),
        ← pow_two]
      exact hep 3 1
    have hDefectProdLe : S.projectedUnitValuation (c 0 * c 1 * c 3 * lam D c * derivationRatioDefect D (S.δ d) c) ≤
        maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c := by
      simp only [map_mul]
      rw [hc0, hc1, hPowLe]
      exact le_trans (mul_le_mul' (mul_le_mul_right hLamEq9 _) htA) (le_of_eq (mul_one _))
    have hε2 : S.projectedUnitValuation (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
        c 0 * c 1 * c 3 * lam D c * derivationRatioDefect D (S.δ d) c) ≤
        maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hε (mul_le_of_le_one_left' hTwoLt2.le)) hDefectProdLe)
    have hEvalPowLe : S.projectedUnitValuation (8 * c 0 ^ 8 * (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
        (deletedRowDerivativeMinor D c (S.δ d ∘ c) 2 + c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * derivationRatioDefect D (S.δ d) c) / c 2 ^ 14) < X := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hc0, hTwoPow2]
      calc _ ≤ S.projectedUnitValuation 8 * maxCoordValuation S.projectedUnitValuation c ^ 8 *
            (S.projectedUnitValuation 2 * (maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c)) *
            (maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) / maxCoordValuation S.projectedUnitValuation c ^ 14 := by
            rw [div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 14 hMaxNe11))]
            exact mul_le_mul' (mul_le_mul_right hε _) hε2
        _ = S.projectedUnitValuation 8 * X := by rw [hXe]; field_simp
        _ < X := mul_lt_of_lt_one_left hXPos17 hEightLtOne2
    have hProjNormX := derivation_projected_norm S d _ hOrderX hEvalPowLe
    obtain ⟨hTwoLt10, hc3Pos2, -, -⟩ := derivation_ratio_defect_eq D (S.w d) (S.δ d) c hs hR
    have hn : maxCoordValuation (S.w d) c ≠ 0 := by rw [← hc3Pos2]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 3)
    have hRatioLtPow : normalizedOcticDifference (S.w d) c < firstPairMaxRatio (S.w d) c ^ 8 := by
      by_contra hc
      have h := project_to_dim_monotone (not_lt.mp hc)
      rw [map_pow, derivation_projected_comparison, heq1, one_pow, derivation_defect_order_bound, hDefectNe] at h
      exact absurd h (not_le.mpr hFourLt2)
    have hcd : S.w d (c 0) = S.w d (c 1) := by
      by_contra hc
      have h : normalizedOcticDifference (S.w d) c = firstPairMaxRatio (S.w d) c ^ 8 := by
        unfold normalizedOcticDifference firstPairMaxRatio octicDifference
        rw [div_pow]
        congr 1
        rcases lt_or_gt_of_ne hc with hl | hl
        · rw [Valuation.map_sub_eq_of_lt_right _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_right hl.le]
        · rw [Valuation.map_sub_eq_of_lt_left _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_left hl.le]
      exact absurd h (ne_of_lt hRatioLtPow)
    have hC0Eq : S.w d (c 0) = firstPairMaxRatio (S.w d) c * maxCoordValuation (S.w d) c := by
      unfold firstPairMaxRatio; rw [← hcd, max_self, div_mul_cancel₀ _ hn]
    have hC1Val : S.w d (c 1) = firstPairMaxRatio (S.w d) c * maxCoordValuation (S.w d) c := hcd ▸ hC0Eq
    have he : firstPairMaxRatio (S.w d) c ≠ 0 := by
      intro h; rw [h, zero_mul] at hC0Eq; exact (hNonzero 0) ((Valuation.zero_iff _).mp hC0Eq)
    have hC0NeMax : S.w d (c 0) ≠ maxCoordValuation (S.w d) c := by
      rw [hC0Eq]; exact ne_of_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr hn) hV)
    have hValEqX3 : maxCoordValuation (S.w d) c * S.w d (secondChartExpression D (S.δ d) c) ≤ S.projectedUnitValuation 2 * X := by
      have hz : secondaryBound D (S.w d) (S.δ d) c = chartBoundSup D (S.w d) (S.δ d) c := by
        unfold secondaryBound; rw [if_neg (not_le.mpr hnd)]
      have h1 : chartBound5 D (S.w d) (S.δ d) c ≤ chartBoundSup D (S.w d) (S.δ d) c := by
        unfold chartBoundSup
        exact Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (Finset.mem_univ 0)
      unfold chartBound5 at h1
      rw [if_neg hC0NeMax, if_pos hTwoLt10] at h1
      exact le_trans h1 (hz ▸ hN)
    have hBound := derivation_ratio_defect_identity D (S.w d) (S.δ d) c X hs (derivation_value_comparison S d) hR hRatioLtPow hDataZ hnd
    have hProdLt4 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 *
        (coordinateDerivationRatio D c * fourthPowerRatioDefect c)) < X := by
      have hMonoEq : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14) = firstPairMaxRatio (S.w d) c ^ 8 := by
        simp only [map_div₀, map_mul, map_pow]
        rw [hC0Eq, hC1Val, hTwoLt10, hc3Pos2]
        field_simp
      rw [map_mul, hMonoEq]
      exact lt_of_le_of_lt (mul_le_mul_right hBound _)
        (mul_lt_of_lt_one_left hXPos17 (pow_lt_one₀ zero_le' hV (by norm_num)))
    have hHalfLt : S.w d (c 0 * secondChartExpression D (S.δ d) c / 2) < X := by
      rw [map_div₀, map_mul, hC0Eq, derivation_projected_scale, mul_assoc]
      calc firstPairMaxRatio (S.w d) c * (maxCoordValuation (S.w d) c * S.w d (secondChartExpression D (S.δ d) c)) / S.projectedUnitValuation 2 ≤
            firstPairMaxRatio (S.w d) c * (S.projectedUnitValuation 2 * X) / S.projectedUnitValuation 2 :=
            (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hTwoValNe5)).mpr (mul_le_mul_right hValEqX3 _)
        _ = firstPairMaxRatio (S.w d) c * X := by field_simp
        _ < X := mul_lt_of_lt_one_left hXPos17 hV
    have hRemLt2 : S.w d (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hC0Eq, hC1Val, hTwoLt10, hc3Pos2]
      field_simp
    have hl : lam D c ≠ 0 := div_ne_zero (hs.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
    have hComboIdent2 := derivation_defect_power_identity D (S.δ d) c hNonzero
    have hIdentity := derivation_defect_power_estimate D (S.δ d) c hNonzero hl
    have e1 : derivationScale D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) =
        c 0 * secondChartExpression D (S.δ d) c / 2 - (c 0 ^ 8 * scaledDeletedRowMinor D (S.δ d) c 2 ^ 2 / (2 * c 2 ^ 14) +
          scaledLambdaSquare D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14)) := by
      rw [hComboIdent2]; ring
    have hlt : S.w d (derivationScale D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6))) < X := by
      rw [e1, hIdentity]
      exact Valuation.map_sub_lt _ hHalfLt (Valuation.map_add_lt _ (Valuation.map_add_lt _ hProdLt4 hProjNorm) hProjNormX)
    rw [map_mul, hRemLt2, mul_one] at hlt
    have e2 : derivationScale D c = 2 * (derivationScale D c / 2) := by ring
    rw [e2, map_mul, derivation_projected_scale]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hTwoValNe5)

end ratio_defect_frame_reduction

theorem translation_defect_comparison (translationBound : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : ratioDefectCondition S c X)
    (hSwapReduce : firstPairMaxRatio S.projectedUnitValuation c = 1 → ratioDefectCondition S (swapPairs3 c) X)
    (d : S.Dir) (hR : IsAdmissibleBlock D (S.w d) (S.δ d) c) (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) c ≤ X ^ 2)
    (hN : secondaryBound D (S.w d) (S.δ d) c ≤ S.projectedUnitValuation 2 * X)
    (hBadPrimes5 : firstPairMaxRatio (S.w d) c = 1 → primaryBoundSquared D (S.w d) (S.δ d) (swapPairs3 c) = primaryBoundSquared D (S.w d) (S.δ d) c ∧
      secondaryBound D (S.w d) (S.δ d) (swapPairs3 c) = secondaryBound D (S.w d) (S.δ d) c) :
    S.w d (derivationScale D c) ≤ S.projectedUnitValuation 2 * X ∧ S.w d (normalizedDerivationScale D c) ≤ S.projectedUnitValuation 2 * X ∧
      (firstPairMaxRatio (S.w d) c < 1 → S.w d (derivationScale D c) < S.projectedUnitValuation 2 * X) ∧
      (firstPairMaxRatio (S.w d) (swapPairs3 c) < 1 → S.w d (normalizedDerivationScale D c) < S.projectedUnitValuation 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : NondegenerateSolution D c := hC.1
  have hX : X ≠ 0 := hC.2.1
  have hTwoValNe5 := derivation_projected_scale S d
  obtain ⟨-, -, hRatioEq17, hem⟩ := ratio_defect_frame_reduction.derivation_ratio_defect_eq D (S.w d) (S.δ d) c hs hR
  have hna : ¬ firstPairMaxRatio (S.w d) (swapPairs3 c) < 1 := by rw [hRatioEq17]; exact lt_irrefl 1
  by_cases hSqLt5 : primaryBoundSquared D (S.w d) (S.δ d) c ≤ (S.w d 2 * (firstPairMaxRatio (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2) ^ 2
  · obtain ⟨t1, t2, hCrossLt3⟩ := ratio_defect_frame_reduction.derivation_defect_char_zero D (S.w d) (S.δ d) c X hs
      (derivation_value_comparison S d) hX hR hDataZ (by rw [hTwoValNe5]; exact hN) hSqLt5
    rw [hTwoValNe5] at t1 t2 hCrossLt3
    exact ⟨t1, t2, hCrossLt3, fun h => absurd h hna⟩
  · push_neg at hSqLt5
    have t2 := ratio_defect_frame_reduction.translation_ratio_defect_bound translationBound D S c X hC d hR hDataZ hN hSqLt5
    have hCrossLt3 := fun h => ratio_defect_frame_reduction.translation_power_estimate translationBound D S c X hC d hR hDataZ hN hSqLt5 h
    refine ⟨?_, t2, hCrossLt3, fun h => absurd h hna⟩
    rcases lt_or_eq_of_le hem with h | h
    · exact le_of_lt (hCrossLt3 h)
    · have hReduce := hSwapReduce (derivation_selection_comparison S d c h)
      obtain ⟨hBoxMem4, hep⟩ := ratio_defect_frame_reduction.normalized_ratio_defect_bound D (S.w d) (S.δ d) c hs hR h
      obtain ⟨hz2, hScaleBound50⟩ := hBadPrimes5 h
      have hPrimarySwapLt : (S.w d 2 * (firstPairMaxRatio (S.w d) (swapPairs3 c) * normalizedBracketSup D (S.w d) (swapPairs3 c)) ^ 2) ^ 2 <
          primaryBoundSquared D (S.w d) (S.δ d) (swapPairs3 c) := by
        rw [hRatioEq17, hep, hz2, ← h]
        exact hSqLt5
      have := ratio_defect_frame_reduction.translation_ratio_defect_bound translationBound D S (swapPairs3 c) X hReduce d hBoxMem4
        (by rw [hz2]; exact hDataZ) (by rw [hScaleBound50]; exact hN) hPrimarySwapLt
      rwa [derivation_ratio_scale D c hs.ne, Valuation.map_neg] at this

theorem derivation_defect_final_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : NondegenerateSolution D (swapPairs3 c))
    (hR : IsAdmissibleBlock D (S.w d) (S.δ d) (swapPairs3 c)) : firstPairMaxRatio S.projectedUnitValuation c = 1 := by
  obtain ⟨h2, -, -, -⟩ := ratio_defect_frame_reduction.derivation_ratio_defect_eq D (S.w d) (S.δ d) (swapPairs3 c) hs hR
  have h0 : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c := by
    rw [← derivation_projected_value S d, ← derivation_projected_bound S d, ← quad_norm_swap_invariant]
    exact congrArg projectToDim h2
  have hNonzero : maxCoordValuation S.projectedUnitValuation c ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 2)
  have hm : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = maxCoordValuation S.projectedUnitValuation c := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun j => S.projectedUnitValuation (c j)) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun j => S.projectedUnitValuation (c j)) (Finset.mem_univ 1))
    · rw [← h0]; exact le_max_left _ _
  unfold firstPairMaxRatio
  rw [hm, div_self hNonzero]

theorem ratio_defect_frame_reduction (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hSqLt5 : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (heq : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (firstPairMaxRatio (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hC := ratio_defect_frame_reduction.frame_reduction_of_ratio_defect translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA
    hB hpos hSqLt5 hS0 heq
  intro d
  have hMatched11 : ∀ q, NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := fun q =>
    (exists_frame_of_choice choice4 S a (algebraMap K F z) hz' hs d q).1
  have hTwoValNe5 := derivation_projected_scale S d
  have hcd : ∀ s', IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) →
      primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) ≤ X ^ 2 ∧
      secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) ≤ S.projectedUnitValuation 2 * X := by
    intro s' h
    obtain ⟨hx2, hxEq8, -⟩ := (exists_frame_of_choice choice4 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    refine ⟨by rw [← hx2]; exact ht.1.2.2.2 d, ?_⟩
    rw [← hxEq8, ← hTwoValNe5]
    exact ht.2.2.2 d
  have hBadPrimes5 : ∀ s', IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) →
      firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (i, s')) = 1 →
      primaryBoundSquared D (S.w d) (S.δ d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s'))) =
        primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) ∧
      secondaryBound D (S.w d) (S.δ d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s'))) =
        secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s')) := by
    intro s' h h1
    have hR' := (ratio_defect_frame_reduction.normalized_ratio_defect_bound D (S.w d) (S.δ d) _ (hMatched11 _) h h1).1
    rw [← selected_quad_orientation] at hR' ⊢
    obtain ⟨e1, e2, -⟩ := (exists_frame_of_choice choice4 S a (algebraMap K F z) hz' hs d (i, !s')).2 hR'
    obtain ⟨f1, f2, -⟩ := (exists_frame_of_choice choice4 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have hSwapReduce : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = 1 →
      ratioDefectCondition S (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) X := fun h1 =>
    ratio_defect_frame_reduction.translation_defect_bound translationBound D S _ X hC h1
      (by rw [← selected_quad_orientation]; exact hMatched11 _)
  obtain ⟨s', hR'⟩ := ((nondegeneracy3 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hNonzero := (hMatched11 (i, s)).ne
  have heqs := (hMatched11 (i, s)).eq
  rcases Bool.eq_or_eq_not s' s with e | e
  · subst e
    obtain ⟨t1, t2, hCrossLt3, hSqLt4⟩ := translation_defect_comparison translationBound D S _ X hC hSwapReduce d hR' (hcd _ hR').1
      (hcd _ hR').2 (hBadPrimes5 _ hR')
    exact ⟨derivation_eighth_power_order S d _ X hNonzero heqs t1 t2, t1, t2, hCrossLt3, hSqLt4⟩
  · subst e
    rw [selected_quad_orientation] at hR'
    have hCdApp := hcd _ (by rw [selected_quad_orientation]; exact hR')
    rw [selected_quad_orientation] at hCdApp
    have h1 : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = 1 :=
      derivation_defect_final_bound S d _ (by rw [← selected_quad_orientation]; exact hMatched11 _) hR'
    have hBoxMem4 := hBadPrimes5 (!s) (by rw [selected_quad_orientation]; exact hR')
    rw [selected_quad_orientation] at hBoxMem4
    obtain ⟨t1, t2, hCrossLt3, hSqLt4⟩ := translation_defect_comparison translationBound D S _ X (hSwapReduce h1)
      (fun _ => by rw [swap_pairs_twice]; exact hC) d hR' hCdApp.1 hCdApp.2 hBoxMem4
    rw [derivation_ratio_identity D _ hNonzero, Valuation.map_neg] at t1 hCrossLt3
    rw [derivation_ratio_scale D _ hNonzero, Valuation.map_neg] at t2 hSqLt4
    rw [swap_pairs_twice] at hSqLt4
    exact ⟨derivation_eighth_power_order S d _ X hNonzero heqs t2 t1, t2, t1, hSqLt4, hCrossLt3⟩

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
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (g : F) {B : Γ} (hB : B ≠ 0) (hOrderZero17 : secondaryOrder B = 0)
    (hle : ∀ d, S.w d g ≤ B) (d0 : S.Dir) (hlt : S.w d0 g < B) : S.projectedUnitValuation g < B := by
  by_contra hNotLt13
  push_neg at hNotLt13
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hNotLt13
    exact hB (le_antisymm hNotLt13 zero_le')
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  rcases lt_trichotomy (size2 B) (size2 (S.projectedUnitValuation g)) with h1 | h1 | h1
  · have : B < S.w d0 g :=
      (lt_iff_dim_lt_or_order_lt hB (hd d0)).mpr (Or.inl (by rw [S.size]; exact h1))
    exact absurd (hle d0) (not_le.mpr this)
  · have hOrderNonneg11 : ∀ d, 0 ≤ secondaryOrder (S.w d g) := fun d => by
      have := (le_iff_valuation_order_ge_of_dim_eq (hd d) hB (by rw [S.size]; exact h1.symm)).mp (hle d)
      omega
    have h2 := derivation_bound_at_prime S g hOrderNonneg11 d0
    have heq : S.w d0 g = B :=
      eq_of_dim_eq_of_valuation_order_eq7 (hd d0) hB (by rw [S.size]; exact h1.symm) (by rw [h2, hOrderZero17])
    exact absurd heq (ne_of_lt hlt)
  · have : S.projectedUnitValuation g < B := (lt_iff_dim_lt_or_order_lt h0 hB).mpr (Or.inl h1)
    exact absurd hNotLt13 (not_le.mpr this)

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
  have hAddEq6 : ∀ A : F, 1 ≤ w A → w (A + 2) = w A := fun A hA =>
    w.map_add_eq_of_lt_left (lt_of_lt_of_le h2 hA)
  have hm : ∀ A B : F, 1 ≤ w A → 1 ≤ w B → 1 ≤ w (A * B) := fun A B hA hB => by
    rw [map_mul]
    exact one_le_mul hA hB
  have a1 : 1 ≤ w (x - 1 + 2) := by rw [hAddEq6 _ hx]; exact hx
  have a2 := hm _ _ hx a1
  have a3 : 1 ≤ w ((x - 1) * (x - 1 + 2) + 2) := by rw [hAddEq6 _ a2]; exact a2
  have hMApp := hm _ _ a2 a3
  have hOneLe : 1 ≤ w ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by
    rw [hAddEq6 _ hMApp]; exact hMApp
  have hFactorBound := hm _ _ hMApp hOneLe
  have e : x ^ 8 - 1 = (x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) *
      ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by ring
  rw [e] at h
  exact absurd h (not_lt.mpr hFactorBound)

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
    (hy : ∃ κ : K, w (y - algebraMap K F κ) < 1) (hxl : w x ≤ 1) (hyLeOne2 : w y ≤ 1) :
    ∃ κ : K, w (x * y - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨κ * l, ?_⟩
  have hL : w (algebraMap K F l) ≤ 1 := by
    have e : algebraMap K F l = y - (y - algebraMap K F l) := by ring
    rw [e]
    exact w.map_sub_le hyLeOne2 hl.le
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
  have hcSpec11 : algebraMap K F κ ≠ 0 := by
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
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem algebra_valuation_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) (h3 : w (c 3) = maxCoordValuation w c)
    (hR : ∀ j, ∃ κ : K, w (c j / c 3 - algebraMap K F κ) < 1) :
    ∀ i j, w (c i) = maxCoordValuation w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1 := by
  have hn : maxCoordValuation w c ≠ 0 := by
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
    (hc : ∀ i j, w (c i) = maxCoordValuation w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1) :
    ∀ i j, w (a i) = maxCoordValuation w a → ∃ κ : K, w (a j / a i - algebraMap K F κ) < 1 := by
  intro i j hi
  obtain ⟨i', u, hu, hcEqUnit⟩ := hac i
  obtain ⟨j', u', hu', hcjEqUnit⟩ := hac j
  have hci : w (c i') = w (a i) := by rw [hcEqUnit, map_mul, hu, one_mul]
  have htop : w (c i') = maxCoordValuation w c := by
    apply le_antisymm (Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ i'))
    apply Finset.sup_le
    intro k _
    obtain ⟨idxK, hcSpec11⟩ := hca k
    show w (c k) ≤ w (c i')
    rw [hcSpec11, hci, hi]
    exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ idxK)
  obtain ⟨κ, hk⟩ := hc i' j' htop
  refine ⟨u' / u * κ, ?_⟩
  have e : a j / a i - algebraMap K F (u' / u * κ) =
      algebraMap K F (u' / u) * (c j' / c i' - algebraMap K F κ) := by
    rw [hcEqUnit, hcjEqUnit, map_mul, map_div₀]
    ring
  rw [e, map_mul, map_div₀ (algebraMap K F), map_div₀ w, hu, hu', div_one, one_mul]
  exact hk

theorem algebra_valuation_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (hzPos2 : z ≠ 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧
      a k = algebraMap K F u * selectedColumn a (algebraMap K F z) q k') ∧
    ∀ k', ∃ k, w (selectedColumn a (algebraMap K F z) q k') = w (a k) := by
  have h1 : w (algebraMap K F 1) = 1 := by simp
  have hi : w (algebraMap K F z⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hz, inv_one]
  have hZNe : algebraMap K F z ≠ 0 := (map_ne_zero _).mpr hzPos2
  obtain ⟨i, s⟩ := q
  constructor
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, 1, h1, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; done)
      | (refine ⟨1, 1, h1, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; done)
      | (refine ⟨2, 1, h1, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; done)
      | (refine ⟨3, 1, h1, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; done)
      | (refine ⟨1, z⁻¹, hi, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hZNe]; done)
      | (refine ⟨3, z⁻¹, hi, ?_⟩; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hZNe]; done)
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

theorem frame_reduction_of_pair_comparison (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hSqLt5 : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (firstPairMaxRatio (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X)) :
    ¬ HasNonconstantReduction S a := by
  set c := selectedColumn a (algebraMap K F z) (i, s) with hc
  have hTwoValNe5 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hZPow : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hMatched13 : NondegenerateSolution D c := (choice4 K F D S.projectedUnitValuation S.δ0 a _ hTwoValNe5 S.generatorPencil2 hZPow hs (i, s)).1
  have hNonzero := hMatched13.ne
  have hTwoLt11 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have hzPos2 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hζ1 : S.projectedUnitValuation (algebraMap K F z) = 1 := by
    have hMulLe33 : S.projectedUnitValuation (algebraMap K F z) ^ 8 = 1 := by
      rw [← map_pow, hZPow, Valuation.map_neg, map_one]
    rcases lt_trichotomy (S.projectedUnitValuation (algebraMap K F z)) 1 with h | h | h
    · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
    · exact h
    · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  suffices hP : ∀ i j, S.projectedUnitValuation (c i) = maxCoordValuation S.projectedUnitValuation c →
      ∃ κ : K, S.projectedUnitValuation (c j / c i - algebraMap K F κ) < 1 by
    obtain ⟨hac, hca⟩ := algebra_valuation_scale_bound S.projectedUnitValuation a z hζ1 hzPos2 (i, s)
    have hPa := algebra_valuation_power_bound S.projectedUnitValuation a c hac hca hP
    rintro ⟨i0, hi0Mem, hSupEq10, hno⟩
    obtain ⟨κ, hk⟩ := hPa i0 hi0Mem hSupEq10
    exact hno κ hk
  have hWitness : ∀ k, S.projectedUnitValuation (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hNonzero k)
  have hnA := quad_norm_pair_max S.projectedUnitValuation c
  have hnpos : 0 < maxCoordValuation S.projectedUnitValuation c := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hWitness 3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMaxNe9 : maxCoordValuation S.projectedUnitValuation c ≠ 0 := ne_of_gt hnpos
  have heq : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hMatched13.eq
  have hb01 : S.projectedUnitValuation (c 0 ^ 8 - c 1 ^ 8) ≤ max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 := by
    apply S.projectedUnitValuation.map_sub_le <;> rw [map_pow] <;>
      exact pow_le_pow_left₀ zero_le' (by simp) 8
  by_cases hem : firstPairMaxRatio S.projectedUnitValuation c < 1
  · have hMaxEq14 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < maxCoordValuation S.projectedUnitValuation c := (div_lt_one₀ hnpos).mp hem
    have h23 : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = maxCoordValuation S.projectedUnitValuation c := by
      rw [hnA] at hMaxEq14 ⊢
      rcases le_total (max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1))) (max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3))) with
        h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hMaxEq14
        exact absurd hMaxEq14 (lt_irrefl _)
    have hDefectLt : S.projectedUnitValuation (c 2 ^ 8 - c 3 ^ 8) < max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) ^ 8 := by
      rw [heq, h23]
      exact lt_of_le_of_lt hb01 (pow_lt_pow_left₀ hMaxEq14 zero_le' (by norm_num))
    have hProdBound10 := dyadic_pair_comparison S.projectedUnitValuation hTwoValNe5 (hNonzero 3) hDefectLt
    have hValIneq := valuation_pair_comparison S.projectedUnitValuation (hNonzero 3) hProdBound10
    have h3 : S.projectedUnitValuation (c 3) = maxCoordValuation S.projectedUnitValuation c := by rw [← h23, hValIneq, max_self]
    apply algebra_valuation_pair_bound S.projectedUnitValuation c hNonzero h3
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      show S.projectedUnitValuation (c 0 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_left _ _) hMaxEq14
    · refine ⟨0, ?_⟩
      show S.projectedUnitValuation (c 1 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_right _ _) hMaxEq14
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
    obtain ⟨hRFst, hnb, -, -⟩ := hR'
    have hMaxEq14 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = maxCoordValuation S.projectedUnitValuation c := by
      have hle : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ≤ maxCoordValuation S.projectedUnitValuation c := by
        rw [hnA]
        exact le_max_left _ _
      exact le_antisymm hle (not_lt.mp fun h => hem ((div_lt_one₀ hnpos).mpr h))
    have hA : maxCoordValuation S.projectedUnitValuation (swapPairs3 c) = maxCoordValuation S.projectedUnitValuation c := by
      rw [quad_norm_pair_max, quad_norm_pair_max]
      exact max_comm _ _
    have h23 : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = maxCoordValuation S.projectedUnitValuation c := by
      unfold firstPairMaxRatio at hRFst
      rw [hA, div_eq_one_iff_eq hMaxNe9] at hRFst
      exact hRFst
    have hb : S.projectedUnitValuation (c 0 ^ 8 - c 1 ^ 8) < maxCoordValuation S.projectedUnitValuation c ^ 8 := by
      unfold normalizedOcticDifference octicDifference at hnb
      rwa [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    have hTransfer := dyadic_pair_comparison S.projectedUnitValuation hTwoValNe5 (hNonzero 1) (by rw [hMaxEq14]; exact hb)
    have hProdBound10 := dyadic_pair_comparison S.projectedUnitValuation hTwoValNe5 (hNonzero 3) (by rw [h23, heq]; exact hb)
    have hComp1 := valuation_pair_comparison S.projectedUnitValuation (hNonzero 1) hTransfer
    have hValIneq := valuation_pair_comparison S.projectedUnitValuation (hNonzero 3) hProdBound10
    have h1 : S.projectedUnitValuation (c 1) = maxCoordValuation S.projectedUnitValuation c := by rw [← hMaxEq14, hComp1, max_self]
    have h3 : S.projectedUnitValuation (c 3) = maxCoordValuation S.projectedUnitValuation c := by rw [← h23, hValIneq, max_self]
    have hg1 : S.projectedUnitValuation (c 1 / c 3) = 1 := by rw [map_div₀, h1, h3, div_self hMaxNe9]
    by_cases hApprox72 : ∃ κ : K, S.projectedUnitValuation (c 1 / c 3 - algebraMap K F κ) < 1
    · apply algebra_valuation_pair_bound S.projectedUnitValuation c hNonzero h3
      intro j
      fin_cases j
      · show ∃ κ : K, S.projectedUnitValuation (c 0 / c 3 - algebraMap K F κ) < 1
        have e : c 0 / c 3 = c 0 / c 1 * (c 1 / c 3) := by
          have := hNonzero 1
          have := hNonzero 3
          field_simp
        rw [e]
        refine algebra_valuation_bound S.projectedUnitValuation ⟨1, by rw [map_one]; exact hTransfer⟩ hApprox72 ?_ hg1.le
        rw [map_div₀, hComp1, div_self (hWitness 1)]
      · exact hApprox72
      · refine ⟨1, ?_⟩
        show S.projectedUnitValuation (c 2 / c 3 - algebraMap K F 1) < 1
        rw [map_one]
        exact hProdBound10
      · refine ⟨1, ?_⟩
        show S.projectedUnitValuation (c 3 / c 3 - algebraMap K F 1) < 1
        rw [div_self (hNonzero 3), map_one, sub_self, map_zero]
        exact zero_lt_one
    · exfalso
      have hNoApprox : ¬ ∃ κ : K, S.projectedUnitValuation (c 3 / c 1 - algebraMap K F κ) < 1 := by
        intro h
        apply hApprox72
        have := algebra_valuation_comparison S.projectedUnitValuation h (by rw [map_div₀, h1, h3, div_self hMaxNe9])
        rwa [inv_div] at this
      obtain ⟨d1, hdLtOne⟩ : ∃ d, 1 < S.w d (c 1 / c 3) := by
        by_contra hn
        push_neg at hn
        exact hApprox72 (S.regular _ hn)
      obtain ⟨d2, hdSqPos⟩ : ∃ d, 1 < S.w d (c 3 / c 1) := by
        by_contra hn
        push_neg at hn
        exact hNoApprox (S.regular _ hn)
      have hpos : ∀ d k, 0 < S.w d (c k) := fun d k =>
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero k))
      have hEq01 : ∀ d, S.w d (c 0) = S.w d (c 1) := fun d =>
        valuation_pair_comparison (S.w d) (hNonzero 1) (derivation_comparison_at_prime S hTransfer d)
      have hEq23 : ∀ d, S.w d (c 2) = S.w d (c 3) := fun d =>
        valuation_pair_comparison (S.w d) (hNonzero 3) (derivation_comparison_at_prime S hProdBound10 d)
      have l1 : S.w d1 (c 3) < S.w d1 (c 1) := by
        rwa [map_div₀, one_lt_div₀ (hpos d1 3)] at hdLtOne
      have hLt37 : S.w d2 (c 1) < S.w d2 (c 3) := by
        rwa [map_div₀, one_lt_div₀ (hpos d2 1)] at hdSqPos
      have hRatioLt : firstPairMaxRatio (S.w d2) c < 1 := by
        have hC3Le : S.w d2 (c 3) ≤ maxCoordValuation (S.w d2) c :=
          Finset.le_sup (f := fun k => S.w d2 (c k)) (Finset.mem_univ 3)
        unfold firstPairMaxRatio
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d2 3) hC3Le), hEq01, max_self]
        exact lt_of_lt_of_le hLt37 hC3Le
      have hSwapRatioLt : firstPairMaxRatio (S.w d1) (swapPairs3 c) < 1 := by
        have hLeOne2 : S.w d1 (c 1) ≤ maxCoordValuation (S.w d1) (swapPairs3 c) :=
          Finset.le_sup (f := fun k => S.w d1 (swapPairs3 c k)) (Finset.mem_univ 3)
        unfold firstPairMaxRatio
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d1 1) hLeOne2)]
        show max (S.w d1 (c 2)) (S.w d1 (c 3)) < maxCoordValuation (S.w d1) (swapPairs3 c)
        rw [hEq23, max_self]
        exact lt_of_lt_of_le l1 hLeOne2
      have hB : S.projectedUnitValuation 2 * X ≠ 0 := mul_ne_zero ((Valuation.ne_zero_iff _).mpr hTwoLt11) ht.1.1
      have hOrderZero17 : secondaryOrder (S.projectedUnitValuation 2 * X) = 0 := by
        rw [valuation_order_mul18 ((Valuation.ne_zero_iff _).mpr hTwoLt11) ht.1.1, S.real2, ht.1.2.1]
        rfl
      have hDimScale := derivation_dim_at_prime S (derivationScale D c) hB hOrderZero17 (fun d => (hreg d).2.1) d2
        ((hreg d2).2.2.2.1 hRatioLt)
      have hDimOther := derivation_dim_at_prime S (normalizedDerivationScale D c) hB hOrderZero17 (fun d => (hreg d).2.2.1) d1
        ((hreg d1).2.2.2.2 hSwapRatioLt)
      have hlt : S.projectedUnitValuation (2 * scaledLambdaSquare D c) < S.projectedUnitValuation 2 * X := by
        rw [← derivation_algebra_valuation_bound D c hMatched13 hTwoLt11]
        exact S.projectedUnitValuation.map_sub_lt hDimOther hDimScale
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
    eraseValuationOrder2 (maxCoordValuation (S.w d) b) = maxCoordValuation S.projectedUnitValuation b := by
  unfold maxCoordValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ erase_valuation_order_monotone (map_zero _)]
  simp only [Function.comp_def, derivation_erase_order_value]

theorem derivation_erase_order_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    eraseValuationOrder2 (normalizedOcticDifference (S.w d) b) = normalizedOcticDifference S.projectedUnitValuation b := by
  unfold normalizedOcticDifference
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
    (hMatched11 : NondegenerateSolution D b) (hTwoNe2 : (2 : F) ≠ 0) (hScaleEq33 : S.projectedUnitValuation (scaledLambdaSquare D b) = X)
    (hT : S.projectedUnitValuation 2 * S.projectedUnitValuation (octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
      (D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8))) < X)
    (hX : S.projectedUnitValuation (weightedSymbol D (S.δ d) b) = X) : S.projectedUnitValuation (weightedSymbol D S.δ0 b) = X := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hbe : octicDifference b ≠ 0 := sub_ne_zero.mpr hMatched11.off.1
  have hd := derivation_coarse_norm_bound D S.δ0 (S.δ d) φ b (hMatched11.ne 1) (hMatched11.ne 3) hbe hTwoNe2
  have hXPos16 : 0 < X := lt_of_le_of_lt zero_le hT
  have hg : S.projectedUnitValuation (octicDifference b / b 3 ^ 8) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero hbe (pow_ne_zero _ (hMatched11.ne 3)))
  have hh : S.projectedUnitValuation (b 1 / b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero (hMatched11.ne 1) (hMatched11.ne 3))
  have e1 := div_le_of_le_mul₀ zero_le zero_le (hφ (octicDifference b / b 3 ^ 8))
  have e2 := div_le_of_le_mul₀ zero_le zero_le (hφ (b 1 / b 3))
  simp only [Nat.cast_ofNat] at e1 e2
  have t1 : S.projectedUnitValuation (scaledLambdaSquare D b * ((S.δ d (octicDifference b / b 3 ^ 8) - S.δ0 (octicDifference b / b 3 ^ 8) -
      φ * D (octicDifference b / b 3 ^ 8)) / (octicDifference b / b 3 ^ 8))) < X := by
    rw [map_mul, map_div₀, hScaleEq33]
    calc X * (S.projectedUnitValuation (S.δ d (octicDifference b / b 3 ^ 8) - S.δ0 (octicDifference b / b 3 ^ 8) - φ * D (octicDifference b / b 3 ^ 8)) /
          S.projectedUnitValuation (octicDifference b / b 3 ^ 8)) ≤ X * S.projectedUnitValuation 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right hXPos16 S.small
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
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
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
    (hB : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8) (hR : IsAdmissibleBlock D w δ c) :
    w (c 0) = w (c 1) ∧ w (c 3) = maxCoordValuation w c := by
  have hnA := quad_norm_coarse_bound w c
  have h0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hC0Le : w (c 0) ≤ maxCoordValuation w c := by rw [hnA]; exact le_max_of_le_left (le_max_left _ _)
  have hNormPos22 : maxCoordValuation w c ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) hC0Le).ne'
  have hM : max (w (c 0)) (w (c 1)) ≤ maxCoordValuation w c := by rw [hnA]; exact le_max_left _ _
  have hbe : w (octicDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    by_contra hc
    replace hc := not_lt.mp hc
    refine absurd hB (not_lt.mpr ?_)
    simp only [normalizedOcticDifference, firstPairMaxRatio, div_eq_mul_inv, mul_pow, inv_pow]
    exact mul_le_mul_left hc _
  have hDiffEq15 : w (octicDifference c) < maxCoordValuation w c ^ 8 :=
    lt_of_lt_of_le hbe (pow_le_pow_left' hM 8)
  have hComboSwap : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold octicDifference; linear_combination hs.eq
  refine ⟨?_, ?_⟩
  · by_contra h
    have := valuation_difference_of_ne w (c 0) (c 1) h
    rw [← octicDifference] at this
    exact absurd hbe (by rw [this]; exact lt_irrefl _)
  ·
    have h23 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
      unfold IsAdmissibleBlock at hR
      split_ifs at hR with hem
      · have hlt : max (w (c 0)) (w (c 1)) < maxCoordValuation w c := by
          by_contra hc
          replace hc := not_lt.mp hc
          refine absurd hem (not_lt.mpr ?_)
          unfold firstPairMaxRatio
          rw [← div_self hNormPos22]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left hc _
        rw [hnA] at hlt ⊢
        rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
      · have hx := hR.1
        have hSwapEq4 : maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
          rw [quad_norm_coarse_bound, hnA]; simp [swapPairs3, max_comm]
        unfold firstPairMaxRatio at hx
        rw [hSwapEq4, div_eq_one_iff_eq hNormPos22] at hx
        simpa [swapPairs3] using hx
    by_contra h3
    have hC3Lt : w (c 3) < maxCoordValuation w c := lt_of_le_of_ne (h23 ▸ le_max_right _ _) h3
    have h2 : w (c 2) = maxCoordValuation w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rwa [max_eq_left h] at h23
    have hNonzero : w (c 2) ≠ w (c 3) := by rw [h2]; exact hC3Lt.ne'
    have := valuation_difference_of_ne w (c 2) (c 3) hNonzero
    rw [← hComboSwap, h23] at this
    exact absurd hDiffEq15 (by rw [this]; exact lt_irrefl _)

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
    (h2 : w 2 < 1) (hA : (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 < X ^ 2) (hMaxEq14 : w (c 0) = w (c 1))
    (h3 : w (c 3) = maxCoordValuation w c) (hScaleEq33 : w (scaledLambdaSquare D c) = X) :
    w 2 * w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) < X := by
  have hXPos16 : 0 < X := by
    have h := lt_of_le_of_lt zero_le hA
    exact zero_lt_iff.mpr (fun h0 => by simp [h0] at h)
  by_cases hTwoNe2 : (2 : F) = 0
  · rw [hTwoNe2, map_zero, zero_mul]
    exact hXPos16
  have hNonzero : normalizedBracketPairMax D w c * normalizedBracketSup D w c < X := by
    by_contra hc
    exact absurd hA (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 3)
  have hc1Lt2 : w (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 1)
  rw [← map_mul, derivation_coarse_error D c hs hTwoNe2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ hNonzero
    have hPowSplit18 : w 8 ≤ 1 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
      exact pow_le_one' h2.le 3
    have hRatioLe : w (c 1 / c 3) ≤ 1 := by
      rw [map_div₀]
      refine (div_le_one₀ (zero_lt_iff.mpr hN)).mpr ?_
      rw [h3]
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
    have hRatioPow7 : w (c 0 / c 1) ^ 7 = 1 := by
      rw [map_div₀, hMaxEq14, div_self hc1Lt2, one_pow]
    have hCombo10Le3 : w (derivativeBracket D c 1 0 / c 3 ^ 2) ≤ normalizedBracketPairMax D w c := by
      unfold normalizedBracketPairMax
      rw [map_div₀, map_pow, h3, show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by unfold derivativeBracket; ring,
        Valuation.map_neg]
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have hCombo31Le : w (derivativeBracket D c 3 1 / c 3 ^ 2) ≤ normalizedBracketSup D w c := by
      unfold normalizedBracketSup
      rw [map_div₀, map_pow, h3]
      simp only [div_eq_mul_inv]
      exact mul_le_mul'
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
          (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    rw [map_mul, map_pow, hRatioPow7, mul_one, map_mul, map_mul, map_mul]
    calc w 8 * w (c 1 / c 3) * w (derivativeBracket D c 1 0 / c 3 ^ 2) * w (derivativeBracket D c 3 1 / c 3 ^ 2)
        ≤ 1 * 1 * normalizedBracketPairMax D w c * normalizedBracketSup D w c := mul_le_mul' (mul_le_mul' (mul_le_mul' hPowSplit18 hRatioLe) hCombo10Le3) hCombo31Le
      _ = normalizedBracketPairMax D w c * normalizedBracketSup D w c := by rw [one_mul, one_mul]
  · rw [map_mul, hScaleEq33, map_pow]
    exact mul_lt_of_lt_one_left hXPos16 (pow_lt_one' h2 (by norm_num))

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
    (hs : NondegenerateSolution D c) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hScaleEq33 : w (scaledLambdaSquare D c) = X)
    (hT : w 2 * w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
      (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) < X) :
    w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) < X := by
  have hXPos16 : 0 < X := lt_of_le_of_lt zero_le hT
  have hTwoNe2 : (2 : F) ≠ 0 := by
    intro h0
    have e0 : scaledLambdaSquare D c = 0 := by unfold scaledLambdaSquare; rw [h0]; simp
    rw [e0, map_zero] at hScaleEq33
    rw [← hScaleEq33] at hXPos16
    exact lt_irrefl _ hXPos16
  have hx : octicDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨hApproxFirst2, hEstimate64⟩ := approximation_coarse_power w δ hap _ _ hx hy
  have e1 : octicDifference c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = octicDifference c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at hApproxFirst2
  rw [inv_div] at hEstimate64
  have hMulLe33 : w 8 ≤ 1 := by
    have hPowSplit18 : (8 : F) = 2 ^ 3 := by norm_num
    rw [hPowSplit18, map_pow]
    exact pow_le_one' h2.le 3
  rw [derivation_coarse_upper_bound D δ c hs hTwoNe2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hScaleEq33]
    calc X * _ ≤ X * w 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right hXPos16 h2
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
          rw [map_mul, hScaleEq33]
          exact mul_le_of_le_one_left' hMulLe33
        _ < X := mul_lt_of_lt_one_right hXPos16 h2
    · rw [max_eq_left hle] at hm
      calc _ ≤ w (octicDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8))) * w 2 := by gcongr
        _ < X := by rw [mul_comm]; exact hT

theorem derivation_coarse_final_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) := by
  have hp := fun x => derivation_erase_order_value S d x
  obtain ⟨hAddEq6, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := erase_valuation_order_monotone (hAddEq6 g h)
    rwa [map_mul, erase_valuation_order_monotone.map_max, hp, hp, hp, hp] at this
  · have := erase_valuation_order_monotone (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := erase_valuation_order_monotone hpr
    rwa [map_mul, hp, hp] at this

end coarse_valuation_frame_reduction


theorem coarse_valuation_frame_reduction (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X) :
    ∀ d, ¬ ValuationAdmissibility D (S.w d) (S.δ d) (reorderCoordinates (algebraMap K F z) i a) X := by
  intro d hd2
  have hScaleBd := derivation_scale_bound hDataZ hF
  rcases hd2.2 with h | h
  · apply hScaleBd.1
    have := congrArg eraseValuationOrder2 h
    rwa [derivation_erase_order_comparison, map_pow, derivation_erase_order_scale] at this
  · have hX : S.projectedUnitValuation (weightedSymbol D (S.δ d) (reorderCoordinates (algebraMap K F z) i a)) = X := by
      have := congrArg eraseValuationOrder2 h
      rwa [derivation_erase_order_value, erase_valuation_order_eq_self ht.1.2.1] at this
    have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have hMatched11 : NondegenerateSolution D (selectedColumn a (algebraMap K F z) (i, s)) := (exists_frame_of_choice choice4 S a _ hz' hs d (i, s)).1
    have hTwoNe2 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    have hTwoLtOne3 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
    have hA := dyadic_frame_reduction translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN
    have hB := frame_reduction_of_error_bounds translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN
    have hpos := normalized_derivation_scale_eq D S.projectedUnitValuation S.δ0 _ X h2 hA hB.1 hB.2
    have hSqLt5 := normalized_frame_reduction translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos
    have hS0 := frame_reduction_of_power_bounds translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hpos hSqLt5
    have hP := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction.derivation_coarse_difference D S.projectedUnitValuation S.δ0 _ hMatched11 hB.1 hR
    have hT := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction.derivation_coarse_power_bound D S.projectedUnitValuation _ X hMatched11 hTwoLtOne3 hA
      hP.1 hP.2 hS0
    have hSymbolEqX : S.projectedUnitValuation (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (i, s))) = X := by
      cases s
      · simpa [selectedColumn, homogeneous_vanish_of_generic] using hX
      · have hE := ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction.derivation_coarse_lower_bound D S.projectedUnitValuation (S.δ d) _ X
          hMatched11 hTwoLtOne3 (ArithmeticCore.OcticBounds.frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction.derivation_coarse_final_bound S d) hS0 hT
        have hb : swapPairs3 (selectedColumn a (algebraMap K F z) (i, true)) = reorderCoordinates (algebraMap K F z) i a := by
          funext k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, swapPairs3]
        rw [hb] at hE
        have := S.projectedUnitValuation.map_sub_eq_of_lt_left (x := weightedSymbol D (S.δ d) (reorderCoordinates (algebraMap K F z) i a))
          (y := weightedSymbol D (S.δ d) (reorderCoordinates (algebraMap K F z) i a) -
            weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (i, true))) (by rw [hX]; exact hE)
        rwa [sub_sub_cancel, hX] at this
    have h0 := derivation_coarse_comparison S d _ X hMatched11 hTwoNe2 hS0 hT hSymbolEqX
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
  by_cases hgZero7 : g = 0
  · rw [hgZero7, map_zero]; exact zero_lt_one
  have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgZero7
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgZero7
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
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · have l : ∀ k, w (c k) ≤ Finset.univ.sup fun k => w (c k) := fun k =>
      Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
    exact max_le (max_le (l 0) (l 1)) (max_le (l 2) (l 3))

theorem quad_norm_of_coordinate_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    normalizedOcticDifference w c ≤ w 4 * firstPairMaxRatio w c ^ 8 ↔ w (octicDifference c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8 := by
  have hA : 0 < maxCoordValuation w c ^ 8 := by
    rw [quad_norm_max_bound]
    exact pow_pos (lt_max_of_lt_left (lt_max_of_lt_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0))))) 8
  unfold normalizedOcticDifference firstPairMaxRatio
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
    (∀ k, w (b' k) = w (b (σ k))) ∧ maxCoordValuation w b' = maxCoordValuation w b ∧ normalizedBracketSup D w b' = normalizedBracketSup D w b := by
  have hw : ∀ k, w (b' k) = w (b (σ k)) := fun k => by rw [hb, map_mul, (hu k).1, one_mul]
  have hComboEq : ∀ i j, w (derivativeBracket D b' i j) = w (derivativeBracket D b (σ i) (σ j)) := by
    intro i j
    have e : derivativeBracket D b' i j = u i * u j * derivativeBracket D b (σ i) (σ j) := by
      simp only [derivativeBracket, hb, Derivation.leibniz, (hu i).2, (hu j).2, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, (hu i).1, (hu j).1, one_mul, one_mul]
  have hA : maxCoordValuation w b' = maxCoordValuation w b := by
    unfold maxCoordValuation
    apply le_antisymm
    · exact Finset.sup_le fun k _ =>
        (hw k).trans_le (Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ _))
    · refine Finset.sup_le fun k _ => ?_
      calc w (b k) = w (b' (τ k)) := by rw [hw, hστ]
        _ ≤ _ := Finset.le_sup (f := fun k => w (b' k)) (Finset.mem_univ _)
  refine ⟨hw, hA, ?_⟩
  unfold normalizedBracketSup
  rw [hA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (hComboEq q.1 q.2).trans_le
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    calc w (derivativeBracket D b q.1 q.2) = w (derivativeBracket D b' (τ q.1) (τ q.2)) := by rw [hComboEq, hστ, hστ]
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
      maxCoordValuation w (selectedColumn a ζ q) = maxCoordValuation w a ∧ normalizedBracketSup D w (selectedColumn a ζ q) = normalizedBracketSup D w a := by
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
    maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b ∧ normalizedBracketSup D w (swapPairs3 b) = normalizedBracketSup D w b ∧ pairMaxRatio w (swapPairs3 b) = pairMaxRatio w b ∧
      firstPairMaxRatio w (swapPairs3 b) = max (w (b 2)) (w (b 3)) / maxCoordValuation w b := by
  obtain ⟨-, h2, h3⟩ := derivation_eighth_root_bound D w b (swapPairs3 b) (fun _ => 1) ![2, 3, 0, 1]
    ![2, 3, 0, 1] (by intro k; fin_cases k <;> rfl) (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)
    (by intro k; fin_cases k <;> simp [swapPairs3])
  refine ⟨h2, h3, ?_, ?_⟩
  · show min (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) / maxCoordValuation w (swapPairs3 b) = _
    rw [h2, min_comm]
    rfl
  · show max (w (b 2)) (w (b 3)) / maxCoordValuation w (swapPairs3 b) = _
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
    (hComboEq : derivativeBracket D c 3 1 ≠ 0) (hMaxEq14 : w (c 0) = w (c 1)) (h23 : w (c 2) = w (c 3))
    (h13 : w (c 1) ≤ w (c 3)) (hh : w (octicDifference c) ≤ w 4 * w (c 1) ^ 8) :
    maxCoordValuation w c = w (c 3) ∧ firstPairMaxRatio w c = w (c 1) / w (c 3) ∧ pairMaxRatio w c = w (c 1) / w (c 3) ∧
      w (scaledLambdaSquare D c) ^ 2 ≤ octicPairingBoundTerm D w c ∧ (w (scaledLambdaSquare D c) ^ 2 = octicPairingBoundTerm D w c →
        w (scaledLambdaSquare D c) = w 2 * (normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 2 * (w (octicDifference c) / (w 2 ^ 2 * w (c 1) ^ 8))) := by
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hc k)
  have hTwoValNe5 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hwb : w (octicDifference c) ≠ 0 := (Valuation.ne_zero_iff w).mpr hbe
  have hwp : w (derivativeBracket D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hComboEq
  have hw1 := hw 1
  have hc3Val := hw 3
  have hnA : maxCoordValuation w c = w (c 3) := by
    rw [quad_norm_max_bound, hMaxEq14, h23, max_self, max_self, max_eq_right h13]
  have hem : firstPairMaxRatio w c = w (c 1) / w (c 3) := by unfold firstPairMaxRatio; rw [hnA, hMaxEq14, max_self]
  have hMatched13 : pairMaxRatio w c = w (c 1) / w (c 3) := by
    unfold pairMaxRatio; rw [hnA, hMaxEq14, h23, max_self, max_self, min_eq_left h13]
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hnb : normalizedOcticDifference w c = w (octicDifference c) / w (c 3) ^ 8 := by unfold normalizedOcticDifference; rw [hnA]
  have hc3Pos : 0 < w (c 3) := zero_lt_iff.mpr hc3Val
  have hP : w (derivativeBracket D c 3 1) / w (c 3) ^ 2 ≤ normalizedBracketSup D w c := by
    unfold normalizedBracketSup; rw [hnA]
    exact (div_le_div_iff_of_pos_right (pow_pos hc3Pos 2)).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hmax : max (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8) = w 4 * firstPairMaxRatio w c ^ 8 := by
    apply max_eq_right
    rw [hnb, hem, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos hc3Pos 8)).mpr hh
  have hPEqAlt : octicPairingBoundTerm D w c = (w 2 * (normalizedBracketSup D w c * (w (c 1) / w (c 3))) ^ 2 *
      (w (octicDifference c) / (w 2 ^ 2 * w (c 1) ^ 8))) ^ 2 := by
    unfold octicPairingBoundTerm; rw [hmax, hnb, hem, h4]; field_simp
  have hScaleEq33 : w (scaledLambdaSquare D c) = w 2 * (w (derivativeBracket D c 3 1) / w (c 3) ^ 2 * (w (c 1) / w (c 3))) ^ 2 *
      (w (octicDifference c) / (w 2 ^ 2 * w (c 1) ^ 8)) := by
    unfold scaledLambdaSquare lam; simp only [map_div₀, map_mul, map_pow]; field_simp
  refine ⟨hnA, hem, hMatched13, ?_, ?_⟩
  · rw [hScaleEq33, hPEqAlt]
    apply pow_le_pow_left₀ zero_le'
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact pow_le_pow_left₀ zero_le' (mul_le_mul_left hP _) 2
  · intro heq
    rw [hem]
    exact pow_left_injective (M := Γ) (n := 2) two_ne_zero (heq.trans hPEqAlt)


theorem frame_reduction_of_selected_quad (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hSqLt5 : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (firstPairMaxRatio (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X))
    (hM : ¬ HasNonconstantReduction S a)
    (hOrderNonneg12 : ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a) * normalizedBracketSup D (S.w d) a)) :
    ∀ d, X ^ 2 ≤ selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) := by
  set ζ : F := algebraMap K F z with hζ
  set c := selectedColumn a ζ (i, s) with hcEq
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  have hDz : D ζ = 0 := D.map_algebraMap z
  have hTwoLt11 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hMatched11 : NondegenerateSolution D c := (choice4 K F D S.projectedUnitValuation S.δ0 a ζ hTwoLt11 S.generatorPencil2 hz' hs (i, s)).1
  have hc0 : ∀ k, c k ≠ 0 := hMatched11.ne
  have hbe : octicDifference c ≠ 0 := sub_ne_zero.mpr hMatched11.off.1
  have hComboEq : derivativeBracket D c 3 1 ≠ 0 := hMatched11.exists_nondegenerate_index 3 1 (by decide)
  have hTwoNe2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have hFourNe3 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have hDiffLt2 : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold octicDifference; linear_combination hMatched11.eq
  have hDiffEq15 : octicDifference (swapPairs3 c) = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -hMatched11.eq
  have hXPos16 : X ≠ 0 := ht.1.1
  have hOrderZero18 : secondaryOrder X = 0 := ht.1.2.1
  have hE : ∀ d, S.w d (scaledLambdaSquare D c) = X := by
    have hNonzero : scaledLambdaSquare D c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hS0; exact hXPos16 hS0.symm
    have hnd : ∀ d, S.w d (scaledLambdaSquare D c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hNonzero
    have hlg : ∀ d, size2 (S.w d (scaledLambdaSquare D c)) = size2 X := fun d => by rw [S.size, hS0]
    have hOrderNonneg11 : ∀ d, 0 ≤ secondaryOrder (S.w d (scaledLambdaSquare D c)) := fun d => by
      have h := (le_iff_valuation_order_ge_of_dim_eq (hnd d) hXPos16 (hlg d)).mp (hreg d).1
      rwa [hOrderZero18] at h
    intro d
    exact eq_of_dim_eq_of_valuation_order_eq7 (hnd d) hXPos16 (hlg d) (by rw [derivation_bound_at_prime S _ hOrderNonneg11 d, hOrderZero18])
  have hDivLeIff : ∀ w : Valuation F Γ,
      w (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 ↔ w (octicDifference c) ≤ w 4 * w (c 1) ^ 8 := by
    intro w
    have hp : 0 < w 4 * w (c 1) ^ 8 := zero_lt_iff.mpr (mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr hFourNe3) (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hc0 1))))
    rw [map_div₀, map_mul, map_pow, div_le_one₀ hp]
  have hFourNe4 : S.projectedUnitValuation 4 < 1 := valuation_four_lt_one S.projectedUnitValuation hTwoLt11
  have hdPos9 : S.projectedUnitValuation (octicDifference c) ≤ S.projectedUnitValuation 4 * max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 :=
    (quad_norm_of_coordinate_bound S.projectedUnitValuation c hc0).mp hSqLt5
  have hC0EqC1 : S.projectedUnitValuation (c 0) = S.projectedUnitValuation (c 1) := quad_norm_of_coordinate_comparison S.projectedUnitValuation c hc0 hFourNe4 hdPos9
  have hDivLe : S.projectedUnitValuation (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
    rw [hDivLeIff]; rw [hC0EqC1, max_self] at hdPos9; exact hdPos9
  have hNormLemma := quad_norm_max_bound S.projectedUnitValuation c
  have hRatioNe12 : 0 < max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) :=
    lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 0)))
  have hUnitLt3 : S.projectedUnitValuation (octicDifference c) < max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 := by
    refine hdPos9.trans_lt ?_
    calc S.projectedUnitValuation 4 * max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8
        < 1 * max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) ^ 8 := mul_lt_mul_of_pos_right hFourNe4 (pow_pos hRatioNe12 8)
      _ = _ := one_mul _
  have hAllPlaces : ∀ d, S.w d (c 2) = S.w d (c 3) ∧ S.w d (c 1) ≤ S.w d (c 3) ∧
      S.w d (c 0) ≤ S.w d (c 3) := by
    by_cases hA : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < maxCoordValuation S.projectedUnitValuation c
    · rw [hNormLemma] at hA
      have hlt : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) := by
        rcases lt_max_iff.mp hA with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have hComboSwap : S.projectedUnitValuation (c 2) = S.projectedUnitValuation (c 3) := valuation_power_difference_bound S.projectedUnitValuation (c 2) (c 3) (by
        rw [← hDiffLt2]; exact hUnitLt3.trans (pow_lt_pow_left₀ hlt zero_le' (by norm_num)))
      rw [hComboSwap, max_self] at hlt
      have hc3Pos : 0 < S.projectedUnitValuation (c 3) := lt_of_le_of_lt zero_le' hlt
      have hRatio03Lt : S.projectedUnitValuation (c 0 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ hc3Pos]; exact (le_max_left _ _).trans_lt hlt
      have r1 : S.projectedUnitValuation (c 1 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ hc3Pos]; exact (le_max_right _ _).trans_lt hlt
      intro d
      have hc3Pos2 : 0 < S.w d (c 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 3))
      have d0 := derivation_order_estimate2 S hRatio03Lt d
      have d1 := derivation_order_estimate2 S r1 d
      rw [map_div₀, div_lt_one₀ hc3Pos2] at d0 d1
      have hb : S.w d (c 2 ^ 8 - c 3 ^ 8) < max (S.w d (c 2)) (S.w d (c 3)) ^ 8 := by
        rw [← hDiffLt2]
        calc S.w d (octicDifference c) ≤ max (S.w d (c 0 ^ 8)) (S.w d (c 1 ^ 8)) := Valuation.map_sub _ _ _
          _ < S.w d (c 3) ^ 8 := by
            rw [map_pow, map_pow]
            exact max_lt (pow_lt_pow_left₀ d0 zero_le' (by norm_num))
              (pow_lt_pow_left₀ d1 zero_le' (by norm_num))
          _ ≤ _ := pow_le_pow_left₀ zero_le' (le_max_right _ _) 8
      exact ⟨valuation_power_difference_bound (S.w d) _ _ hb, d1.le, d0.le⟩
    · have hSwapRatio : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = maxCoordValuation S.projectedUnitValuation c :=
        le_antisymm (by rw [hNormLemma]; exact le_max_left _ _) (not_lt.mp hA)
      have hNormPos22 : 0 < maxCoordValuation S.projectedUnitValuation c := hSwapRatio ▸ hRatioNe12
      have hRatioLeOne6 : ¬ firstPairMaxRatio S.projectedUnitValuation c < 1 := by unfold firstPairMaxRatio; rw [div_lt_one₀ hNormPos22]; exact hA
      have hBadPrimes5 := hR
      unfold IsAdmissibleBlock at hBadPrimes5
      rw [if_neg hRatioLeOne6] at hBadPrimes5
      have hac := hBadPrimes5.1
      rw [(derivation_selected_quad_scale D S.projectedUnitValuation c).2.2.2, div_eq_one_iff_eq hNormPos22.ne'] at hac
      have hComboSwap : S.projectedUnitValuation (c 2) = S.projectedUnitValuation (c 3) := valuation_power_difference_bound S.projectedUnitValuation (c 2) (c 3) (by
        rw [← hDiffLt2, hac, ← hSwapRatio]; exact hUnitLt3)
      have hAllEqNorm : ∀ k, S.projectedUnitValuation (c k) = maxCoordValuation S.projectedUnitValuation c := by
        intro k
        rw [hC0EqC1, max_self] at hSwapRatio
        rw [hComboSwap, max_self] at hac
        fin_cases k
        · exact hC0EqC1.trans hSwapRatio
        · exact hSwapRatio
        · exact hComboSwap.trans hac
        · exact hac
      obtain ⟨-, hSelLeft, hSelRight, -⟩ := derivation_selected_quad_eq D S.projectedUnitValuation a hz' hDz (i, s)
      rw [← hcEq] at hSelLeft hSelRight
      have ha : ∀ k, S.projectedUnitValuation (a k) = maxCoordValuation S.projectedUnitValuation a := by
        intro k; obtain ⟨k', hk'⟩ := hSelLeft k; rw [hk', hAllEqNorm, hSelRight]
      have hMUnfold := hM
      unfold HasNonconstantReduction at hMUnfold
      push_neg at hMUnfold
      intro d
      have hj : ∀ j, S.w d (a j) = S.w d (a 0) := by
        intro j
        obtain ⟨k, hk⟩ := hMUnfold 0 j (ha 0)
        have ha0 : S.projectedUnitValuation (a 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
        have hq : S.projectedUnitValuation (a j / a 0) = 1 := by
          rw [map_div₀, ha j, ← ha 0]; exact div_self ha0
        have hKOne : S.projectedUnitValuation (algebraMap K F k) = 1 := by
          rw [← hq]
          exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hq]; exact hk)
        have hKOneD : S.w d (algebraMap K F k) = 1 := by rw [derivation_order_at_prime S d k, hKOne]
        have hd := derivation_order_estimate2 S hk d
        have e : S.w d (a j / a 0) = 1 := by
          rw [← hKOneD]; exact Valuation.map_eq_of_sub_lt _ (by rw [hKOneD]; exact hd)
        rwa [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hs.ne 0))] at e
      obtain ⟨hw1, -, -, -⟩ := derivation_selected_quad_eq D (S.w d) a hz' hDz (i, s)
      rw [← hcEq] at hw1
      have hcd : ∀ k, S.w d (c k) = S.w d (a 0) := by
        intro k; obtain ⟨k', hk'⟩ := hw1 k; rw [hk', hj]
      exact ⟨(hcd 2).trans (hcd 3).symm, ((hcd 1).trans (hcd 3).symm).le,
        ((hcd 0).trans (hcd 3).symm).le⟩
  have hDivImp : ∀ d, S.w d (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 →
      X ^ 2 ≤ octicPairingBoundTerm D (S.w d) c ∧ octicPairingBoundTerm D (S.w d) c ≤ selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ ∧
      (X ^ 2 = octicPairingBoundTerm D (S.w d) c → X = S.w d 2 * (normalizedBracketSup D (S.w d) c * firstPairMaxRatio (S.w d) c) ^ 2 *
        (S.w d (octicDifference c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8))) ∧
      pairMaxRatio (S.w d) c = firstPairMaxRatio (S.w d) c := by
    intro d hle
    obtain ⟨hValEq75, f1, hFRel⟩ := hAllPlaces d
    have hb := (hDivLeIff (S.w d)).mp hle
    have hComp := valuation_four_lt_one (S.w d) (derivation_value_comparison S d)
    have hValEq73 : S.w d (c 0) = S.w d (c 1) := quad_norm_of_coordinate_comparison (S.w d) c hc0 hComp
      (hb.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' (le_max_right _ _) 8) _))
    obtain ⟨hnA, hem, hMatched13, hRelB, heq2⟩ :=
      derivation_selection_orientation D (S.w d) c hc0 hTwoNe2 hbe hComboEq hValEq73 hValEq75 f1 hb
    rw [hE d] at hRelB heq2
    refine ⟨hRelB, ?_, heq2, by rw [hMatched13, hem]⟩
    obtain ⟨s', hR'⟩ : ∃ s', IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ (i, s')) :=
      ((nondegeneracy3 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
    have hx := ((exists_frame_of_choice choice4 S a ζ hz' hs d (i, s')).2 hR').1
    have hz2 : octicPairingBoundTerm D (S.w d) (selectedColumn a ζ (i, s')) ≤ selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ := by
      rw [hx]; unfold primaryBoundSquared; exact le_max_of_le_left (le_max_right _ _)
    by_cases hss : s' = s
    · rw [hss] at hz2; exact hz2
    · rw [selected_quad_change_orientation a ζ i s s' hss, ← hcEq] at hR' hz2
      obtain ⟨hA', hASwap, -, hRatioLt5⟩ := derivation_selected_quad_scale D (S.w d) c
      have hRatioLeOne6 : firstPairMaxRatio (S.w d) (swapPairs3 c) = 1 := by
        rw [hRatioLt5, hnA, hValEq75, max_self, div_self ((Valuation.ne_zero_iff _).mpr (hc0 3))]
      unfold IsAdmissibleBlock at hR'
      rw [if_neg (by rw [hRatioLeOne6]; exact lt_irrefl 1)] at hR'
      have hcc : swapPairs3 (swapPairs3 c) = c := by funext k; fin_cases k <;> rfl
      have hRatioOne2 : firstPairMaxRatio (S.w d) c = 1 := by rw [← hcc]; exact hR'.1
      have hp : octicPairingBoundTerm D (S.w d) (swapPairs3 c) = octicPairingBoundTerm D (S.w d) c := by
        unfold octicPairingBoundTerm normalizedOcticDifference; rw [hASwap, hA', hDiffEq15, hRatioLeOne6, hRatioOne2]
      rw [hp] at hz2; exact hz2
  have hNonzero : octicDifference c / (4 * c 1 ^ 8) ≠ 0 :=
    div_ne_zero hbe (mul_ne_zero hFourNe3 (pow_ne_zero _ (hc0 1)))
  have hBound156 : ∀ d, S.w d (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
    rcases hDivLe.lt_or_eq with hlt | heq
    · exact fun d => (derivation_order_estimate2 S hlt d).le
    · have hnd : ∀ d, S.w d (octicDifference c / (4 * c 1 ^ 8)) ≠ 0 :=
        fun d => (Valuation.ne_zero_iff _).mpr hNonzero
      have hDivNe : S.projectedUnitValuation (octicDifference c / (4 * c 1 ^ 8)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hNonzero
      have hOrderNonneg11 : ∀ d, secondaryOrder (S.w d (octicDifference c / (4 * c 1 ^ 8))) ≤ 0 := by
        intro d
        by_contra hpos
        push_neg at hpos
        have hle : S.w d (octicDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
          rw [← heq]
          exact (le_iff_valuation_order_ge_of_dim_eq (hnd d) hDivNe (S.size d _)).mpr (by rw [S.real2]; exact hpos.le)
        obtain ⟨p1, p2, hBndA, hBndB⟩ := hDivImp d hle
        have hx : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ = X ^ 2 := le_antisymm (ht.1.2.2.2 d) (p1.trans p2)
        have hY := hBndA (le_antisymm p1 (p2.trans hx.le))
        have hT := hOrderNonneg12 d hx
        obtain ⟨-, -, -, hSelLast⟩ := derivation_selected_quad_eq D (S.w d) a hz' hDz (i, s)
        rw [← hcEq] at hSelLast
        have hDegEq : pairMaxRatio (S.w d) (reorderCoordinates ζ i a) = pairMaxRatio (S.w d) c :=
          (derivation_selected_quad_comparison D (S.w d) (reorderCoordinates ζ i a) s).symm
        rw [hDegEq, ← hSelLast, hBndB, mul_comm] at hT
        have hFourSq : S.w d 4 = S.w d 2 ^ 2 := by rw [← map_pow]; norm_num
        have hDivVal : S.w d (octicDifference c / (4 * c 1 ^ 8)) =
            S.w d (octicDifference c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8) := by
          rw [map_div₀, map_mul, map_pow, hFourSq]
        rw [← hDivVal] at hY
        have hX' := hXPos16
        rw [hY] at hX'
        have hA1 := left_ne_zero_of_mul hX'
        have hW := right_ne_zero_of_mul hX'
        have hTwoValNe5 := left_ne_zero_of_mul hA1
        have hFNe2 := right_ne_zero_of_mul hA1
        have hProdNe3 : normalizedBracketSup D (S.w d) c * firstPairMaxRatio (S.w d) c ≠ 0 := fun h0 => hFNe2 (by rw [h0]; simp)
        have e := congrArg secondaryOrder hY
        rw [valuation_order_mul12 hA1 hW, valuation_order_mul12 hTwoValNe5 hFNe2,
          valuation_order_pow11 hProdNe3] at e
        have hOrdTwo : secondaryOrder (S.w d 2) = 0 := by
          have h := S.const d 2
          rwa [map_ofNat] at h
        push_cast at e
        linarith
      have hzPos2 : ∀ d, secondaryOrder (S.w d (octicDifference c / (4 * c 1 ^ 8))) = 0 := by
        have hinv := derivation_bound_at_prime S (octicDifference c / (4 * c 1 ^ 8))⁻¹ (fun d => by
          rw [map_inv₀, valuation_order_inv8 (hnd d)]; linarith [hOrderNonneg11 d])
        intro d
        have h := hinv d
        rw [map_inv₀, valuation_order_inv8 (hnd d)] at h
        linarith
      intro d
      exact (eq_of_dim_eq_of_valuation_order_eq7 (hnd d) hDivNe (S.size d _) (by rw [hzPos2 d, S.real2])).trans_le hDivLe
  intro d
  obtain ⟨p1, p2, -⟩ := hDivImp d (hBound156 d)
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
    maxCoordValuation (v.map coarsenValue coarsen_value_monotone) b = coarsenValue (maxCoordValuation v b) := by
  unfold maxCoordValuation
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
    normalizedBracketSup D (v.map coarsenValue coarsen_value_monotone) b = coarsenValue (normalizedBracketSup D v b) := by
  unfold normalizedBracketSup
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
    maxCoordValuation v b = max (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) := by
  unfold maxCoordValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert, max_assoc]

theorem eighth_root_valuation_bound {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1)
    (i : Fin 3)
    (a : Fin 4 → F) : maxCoordValuation v (reorderCoordinates ζ i a) = maxCoordValuation v a := by
  have hu := valuation_eighth_root_of_unity v ζ hz
  rw [quad_norm_selection_bound, quad_norm_selection_bound]
  fin_cases i <;> simp [reorderCoordinates, hu] <;> simp only [max_comm, max_left_comm]

theorem quad_condition_selection {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    pairMaxRatio v b = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) / maxCoordValuation v b ^ 2 := by
  unfold pairMaxRatio
  rw [quad_norm_selection_bound]
  set x := max (v (b 0)) (v (b 1))
  set y := max (v (b 2)) (v (b 3))
  rcases eq_or_ne (max x y) 0 with h0 | h0
  · have hx : x = 0 := le_antisymm (h0 ▸ le_max_left x y) zero_le
    have hy : y = 0 := le_antisymm (h0 ▸ le_max_right x y) zero_le
    simp [hx, hy]
  rw [← min_mul_max x y, sq, ← div_div, mul_div_assoc, div_self h0, mul_one]

theorem frame_reduction_of_coarsening (translationBound : DyadicOcticApproximationBounds) (choice4 : Choice) (nondegeneracy3 : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hDataZ : AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X)
    (hF : ¬ ValuationAdmissibility D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X) (s : Bool)
    (hR : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)))
    (h2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : secondaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 2 * X)
    (hA : (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8 ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2) (hSqLt5 : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.projectedUnitValuation (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (scaledLambdaSquare D (selectedColumn a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) ≤ S.projectedUnitValuation 2 * X ∧
      (firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X) ∧
      (firstPairMaxRatio (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (i, s))) < 1 →
        S.w d (normalizedDerivationScale D (selectedColumn a (algebraMap K F z) (i, s))) < S.projectedUnitValuation 2 * X))
    (hM : ¬ HasNonconstantReduction S a)
    (hOrderNonneg12 : ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a) * normalizedBracketSup D (S.w d) a))
    (hx : ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2) :
    ∀ d, secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a) * normalizedBracketSup D (S.w d) a) = 0 := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  set b := reorderCoordinates (algebraMap K F z) i a with hbDef
  have hMatched12 : NondegenerateSolution D b := by
    have := (choice4 K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) S.small S.generatorPencil2 hz' hs (i, false)).1
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  have hnA : ∀ v : Valuation F Γ, maxCoordValuation v b = maxCoordValuation v a := fun v =>
    eighth_root_valuation_bound v _ hz' i a
  obtain ⟨i0, -, hSupEq10⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.projectedUnitValuation (a k))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  obtain ⟨j, hj0, hj⟩ : ∃ j, S.projectedUnitValuation (b j) = max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) ∧
      ∀ v : Valuation F Γ, v (b j) ≤ max (v (b 0)) (v (b 1)) := by
    rcases le_total (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨0, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  obtain ⟨k, hcSpec11, hk⟩ : ∃ k, S.projectedUnitValuation (b k) = max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) ∧
      ∀ v : Valuation F Γ, v (b k) ≤ max (v (b 2)) (v (b 3)) := by
    rcases le_total (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have hNormAt : ∀ d, maxCoordValuation (S.w d) a = S.w d (a i0) := by
    intro d
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.le_sup (f := fun k => S.w d (a k))
      (Finset.mem_univ i0))
    have hNonzero : a i0 ≠ 0 := hs.ne i0
    obtain ⟨κ, hκ⟩ : ∃ κ : K, S.projectedUnitValuation (a l / a i0 - algebraMap K F κ) < 1 := by
      by_contra hc
      exact hM ⟨i0, l, hSupEq10.symm, fun c h => hc ⟨c, h⟩⟩
    have hy0 : S.projectedUnitValuation (a l / a i0) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hNonzero)),
        ← hSupEq10]
      exact Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ l)
    have hKappaLe : S.projectedUnitValuation (algebraMap K F κ) ≤ 1 := by
      have e : algebraMap K F κ = a l / a i0 - (a l / a i0 - algebraMap K F κ) := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hy0 hκ.le)
    have hRatioLe2 : S.w d (a l / a i0) ≤ 1 := by
      have e : a l / a i0 = (a l / a i0 - algebraMap K F κ) + algebraMap K F κ := by ring
      rw [e]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (derivation_coarsen_bound_at_prime S d _ hκ).le (by rw [derivation_order_at_prime S d κ]; exact hKappaLe))
    have e : a l = a l / a i0 * a i0 := (div_mul_cancel₀ _ hNonzero).symm
    show S.w d (a l) ≤ S.w d (a i0)
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hRatioLe2
  have hMaxNe9 : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a i0) := hSupEq10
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
    div_ne_zero (mul_ne_zero (mul_ne_zero (hMatched12.ne j) (hMatched12.ne k)) hComboNe3) (pow_ne_zero _ (hs.ne i0))
  have hP : ∀ v : Valuation F Γ, maxCoordValuation v a = v (a i0) →
      pairMaxRatio v b * normalizedBracketSup D v a = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) *
        (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D a q.1 q.2)) / v (a i0) ^ 4 := by
    intro v hWitness
    rw [quad_condition_selection, normalizedBracketSup, hnA, hWitness, div_mul_div_comm, ← pow_add]
  have hg : ∀ v : Valuation F Γ,
      v g = v (b j) * v (b k) * v (derivativeBracket D a q.1 q.2) / v (a i0) ^ 4 := by
    intro v
    simp only [hgDef, map_div₀, map_mul, map_pow]
  have hg0 : S.projectedUnitValuation g = pairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation a := by
    rw [hP S.projectedUnitValuation hMaxNe9, hg, hj0, hcSpec11, hq]
  have hgd : ∀ d, S.w d g ≤ pairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) a := by
    intro d
    rw [hP (S.w d) (hNormAt d), hg]
    apply div_le_div_of_nonneg_right _ zero_le
    exact mul_le_mul' (mul_le_mul' (hj _) (hk _))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2)) (Finset.mem_univ q))
  have hlg : ∀ d, size2 (pairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) a) = size2 (S.w d g) := by
    intro d
    have hfl : coarsenValue (pairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) a) =
        coarsenValue (pairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation a) := by
      rw [map_mul, map_mul, ← quad_condition_coarsen, ← quad_condition_coarsen, ← derivation_coarsen,
        ← derivation_coarsen, derivation_coarsen_at_prime]
    calc size2 (pairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) a)
        = size2 (coarsenValue (pairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) a)) := (dim_coarsen_value _).symm
      _ = size2 (coarsenValue (pairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation a)) := by rw [hfl]
      _ = size2 (S.projectedUnitValuation g) := by rw [dim_coarsen_value, hg0]
      _ = size2 (S.w d g) := (S.size d g).symm
  have hOrderNonneg11 : ∀ d, secondaryOrder (pairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) a) ≤ secondaryOrder (S.w d g) := by
    intro d
    have hGNe : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgne
    have hProdNe : pairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) a ≠ 0 := fun h =>
      hGNe (le_antisymm (h ▸ hgd d) zero_le)
    exact (le_iff_valuation_order_ge_of_dim_eq hGNe hProdNe (hlg d).symm).mp (hgd d)
  have hnn : ∀ d, 0 ≤ secondaryOrder (S.w d g) := fun d => le_trans (hOrderNonneg12 d (hx d)) (hOrderNonneg11 d)
  intro d
  exact le_antisymm (derivation_bound_at_prime S g hnn d ▸ hOrderNonneg11 d) (hOrderNonneg12 d (hx d))

end frame_reduction_non_full_dichotomy

theorem frame_reduction_non_full_dichotomy : Hypotheses2 NonFullDichotomy := by
  intro translationBound choice4 nondegeneracy3 K F _ _ _ _ _ D S a z X hz hs ht i hDataZ hF
  obtain ⟨s, hR, h2, hN⟩ := id hDataZ
  have hA := frame_reduction_non_full_dichotomy.dyadic_frame_reduction translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN
  have hB := frame_reduction_non_full_dichotomy.frame_reduction_of_error_bounds translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN
  have hpos := frame_reduction_non_full_dichotomy.normalized_derivation_scale_eq D S.projectedUnitValuation S.δ0 _ X h2 hA hB.1 hB.2
  have hSqLt5 := frame_reduction_non_full_dichotomy.normalized_frame_reduction translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos
  have hS0 := frame_reduction_non_full_dichotomy.frame_reduction_of_power_bounds translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hpos hSqLt5
  have hreg := (lt_or_eq_of_le hSqLt5).elim
    (fun hlt => frame_reduction_non_full_dichotomy.frame_reduction_of_orientation translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hSqLt5 hS0 hlt)
    (fun heq => frame_reduction_non_full_dichotomy.ratio_defect_frame_reduction translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hSqLt5 hS0 heq)
  have hM := frame_reduction_non_full_dichotomy.frame_reduction_of_pair_comparison translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hSqLt5 hS0 hreg
  refine ⟨hM, frame_reduction_non_full_dichotomy.coarse_valuation_frame_reduction translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN, fun hOrderNonneg12 => ?_⟩
  have hx : ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := fun d =>
    le_antisymm (ht.1.2.2.2 d)
      (frame_reduction_non_full_dichotomy.frame_reduction_of_selected_quad translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hSqLt5 hS0 hreg hM hOrderNonneg12 d)
  exact fun d => ⟨hx d,
    frame_reduction_non_full_dichotomy.frame_reduction_of_coarsening translationBound choice4 nondegeneracy3 D S a z X hz hs ht i hDataZ hF s hR h2 hN hA hB hpos hSqLt5 hS0 hreg hM hOrderNonneg12 hx d⟩

end ArithmeticCore.OcticBounds
