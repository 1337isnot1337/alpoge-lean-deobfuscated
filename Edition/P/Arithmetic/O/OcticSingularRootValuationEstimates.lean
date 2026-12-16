/- Reading edition
Develops valuation estimates on a lexicographic real-by-integer value group for points on
the octic a0⁸ + a3⁸ = a1⁸ + a2⁸ under a derivation, and assembles several case reductions
into the translation-gives-selection statement.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

def realPartHom : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).1, map_zero' := rfl, map_add' := fun _ _ => rfl }

def realPart : Γ →*₀ WithZero (Multiplicative ℝ) := WithZero.map' realPartHom

def intPartHom : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).2, map_zero' := rfl, map_add' := fun _ _ => rfl }

def intPart : Γ →*₀ WithZero (Multiplicative ℤ) := WithZero.map' intPartHom

namespace translation_selection

local notation "L" => realPart
local notation "O" => intPart

lemma monotone_L : Monotone L := by
  apply WithZero.map'_mono
  intro x y h
  change (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).1 h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

lemma realPart_max (x y : Γ) : L (max x y) = max (L x) (L y) := monotone_L.map_max

lemma realPart_finset_sup {β : Type*} (s : Finset β) (f : β → Γ) : L (s.sup f) = s.sup (fun b => L (f b)) := by
  have := Finset.apply_sup_eq_sup_comp (s := s) (f := f) (L : Γ → WithZero (Multiplicative ℝ))
    (fun x y => realPart_max x y) (map_zero L)
  exact this

lemma realPart_eq_zero_iff {x : Γ} : L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe u => simp [realPart] at h
  · rintro rfl; exact map_zero L

def Z (x : Γ) : Prop := O x = 0 ∨ O x = 1

lemma isReal_zero : Z 0 := Or.inl (map_zero O)
lemma isReal_one : Z 1 := Or.inr (map_one O)
lemma isReal_mul {x y : Γ} (hx : Z x) (hy : Z y) : Z (x * y) := by
  unfold Z at *; rw [map_mul]
  rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
lemma isReal_inv {x : Γ} (hx : Z x) : Z x⁻¹ := by
  unfold Z at *; rw [map_inv₀]
  rcases hx with h | h <;> simp [h]
lemma isReal_div {x y : Γ} (hx : Z x) (hy : Z y) : Z (x / y) := by
  rw [div_eq_mul_inv]; exact isReal_mul hx (isReal_inv hy)
lemma isReal_pow {x : Γ} (hx : Z x) (n : ℕ) : Z (x ^ n) := by
  induction n with
  | zero => simpa using isReal_one
  | succ n ih => rw [pow_succ]; exact isReal_mul ih hx
lemma isReal_max {x y : Γ} (hx : Z x) (hy : Z y) : Z (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
lemma isReal_finset_sup {β : Type*} (s : Finset β) (f : β → Γ) (h : ∀ b, Z (f b)) : Z (s.sup f) :=
  Finset.sup_induction isReal_zero (fun _ h1 _ h2 => isReal_max h1 h2) (fun b _ => h b)

lemma isReal_of_order_eq_zero {x : Γ} (h : secondaryOrder x = 0) : Z x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact isReal_zero
  | coe u =>
    right
    simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    simp only [intPart, WithZero.map'_coe]
    congr 1

lemma realPart_lt_of_isReal_lt {x y : Γ} (hx : Z x) (hy : Z y) (h : x < y) : L x < L y := by
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd h (not_lt_zero (a := x))
  | coe v =>
    induction x using WithZero.recZeroCoe with
    | zero =>
      rw [map_zero]
      exact zero_lt_iff.mpr (fun h0 => by simpa using realPart_eq_zero_iff.mp h0)
    | coe u =>
      simp only [realPart, WithZero.map'_coe, WithZero.coe_lt_coe]
      rw [WithZero.coe_lt_coe] at h
      rcases hx with hx | hx
      · simp [intPart] at hx
      rcases hy with hy | hy
      · simp [intPart] at hy
      simp only [intPart, WithZero.map'_coe] at hx hy
      have hx' : intPartHom u = 1 := by exact_mod_cast hx
      have hy' : intPartHom v = 1 := by exact_mod_cast hy
      have h' : Multiplicative.toAdd u < Multiplicative.toAdd v := h
      rcases Prod.Lex.lt_iff.1 h' with h1 | ⟨_, h2⟩
      · exact h1
      · exfalso
        have e1 : (ofLex (Multiplicative.toAdd u)).2 = 0 := congrArg Multiplicative.toAdd hx'
        have e2 : (ofLex (Multiplicative.toAdd v)).2 = 0 := congrArg Multiplicative.toAdd hy'
        rw [e1, e2] at h2; exact lt_irrefl _ h2

lemma lt_of_realPart_lt {x y : Γ} (h : L x < L y) : x < y := by
  by_contra h'
  exact absurd (monotone_L (not_lt.mp h')) (not_le.mpr h)

lemma realPart_eq_of_dim_eq {x y : Γ} (h0 : x = 0 ↔ y = 0) (h : size2 x = size2 y) : L x = L y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [h0.mp rfl]
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (WithZero.coe_ne_zero)
    | coe v =>
      simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
      simp only [realPart, WithZero.map'_coe]
      congr 1

end translation_selection

namespace translation_selection

local notation "L" => realPart

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma realPart_coordinateSup_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (maxCoordValuation w' a) = L (maxCoordValuation w a) := by
  simp only [maxCoordValuation, realPart_finset_sup, H]

lemma realPart_normalizedMinorSup_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (normalizedBracketSup D w' a) = L (normalizedBracketSup D w a) := by
  simp only [normalizedBracketSup, map_div₀, map_pow, realPart_finset_sup, H, realPart_coordinateSup_congr w w' H]

lemma realPart_withinPairMinorSup_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (normalizedBracketPairMax D w' a) = L (normalizedBracketPairMax D w a) := by
  simp only [normalizedBracketPairMax, map_div₀, map_pow, realPart_max, H, realPart_coordinateSup_congr w w' H]

lemma realPart_unitA_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (firstPairMaxRatio w' a) = L (firstPairMaxRatio w a) := by
  simp only [firstPairMaxRatio, map_div₀, realPart_max, H, realPart_coordinateSup_congr w w' H]

lemma realPart_unitB_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (normalizedOcticDifference w' a) = L (normalizedOcticDifference w a) := by
  simp only [normalizedOcticDifference, map_div₀, map_pow, H, realPart_coordinateSup_congr w w' H]

lemma realPart_dominanceBound_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (normalizedFirstMinor D w' a) = L (normalizedFirstMinor D w a) := by
  simp only [normalizedFirstMinor, map_div₀, map_pow, H, realPart_coordinateSup_congr w w' H]

lemma realPart_ratioBound_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (octicPairingBoundTerm D w' a) = L (octicPairingBoundTerm D w a) := by
  simp only [octicPairingBoundTerm, map_div₀, map_mul, map_pow, realPart_max, realPart_normalizedMinorSup_congr w w' H, realPart_unitB_congr w w' H, realPart_unitA_congr w w' H, H]

variable (w : Valuation F Γ) (hw : ∀ g, Z (w g))
include hw

lemma isReal_coordinateSup (a : Fin 4 → F) : Z (maxCoordValuation w a) := isReal_finset_sup _ _ fun _ => hw _
lemma isReal_normalizedMinorSup (a : Fin 4 → F) : Z (normalizedBracketSup D w a) :=
  isReal_div (isReal_finset_sup _ _ fun _ => hw _) (isReal_pow (isReal_coordinateSup w hw a) _)
lemma isReal_withinPairMinorSup (a : Fin 4 → F) : Z (normalizedBracketPairMax D w a) := isReal_div (isReal_max (hw _) (hw _)) (isReal_pow (isReal_coordinateSup w hw a) _)
lemma isReal_unitA (a : Fin 4 → F) : Z (firstPairMaxRatio w a) := isReal_div (isReal_max (hw _) (hw _)) (isReal_coordinateSup w hw a)
lemma isReal_unitB (a : Fin 4 → F) : Z (normalizedOcticDifference w a) := isReal_div (hw _) (isReal_pow (isReal_coordinateSup w hw a) _)
lemma isReal_dominanceBound (a : Fin 4 → F) : Z (normalizedFirstMinor D w a) := isReal_div (hw _) (isReal_pow (isReal_coordinateSup w hw a) _)
lemma isReal_generatorRatio (δ : F → F) (a : Fin 4 → F) (k : Fin 4) : Z (normalizedCubicMinor D w δ a k) :=
  isReal_div (hw _) (isReal_pow (isReal_coordinateSup w hw a) _)
lemma isReal_generatorSup (δ : F → F) (a : Fin 4 → F) : Z (normalizedCubicMinorSup D w δ a) := isReal_finset_sup _ _ fun k => isReal_generatorRatio w hw δ a k

end

end translation_selection

namespace translation_selection

local notation "L" => realPart

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma realPart_generatorRatio_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F)
    (k : Fin 4) : L (normalizedCubicMinor D w' δ a k) = L (normalizedCubicMinor D w δ a k) := by
  simp only [normalizedCubicMinor, map_div₀, map_pow, H, realPart_coordinateSup_congr w w' H]

lemma realPart_generatorSup_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F) :
    L (normalizedCubicMinorSup D w' δ a) = L (normalizedCubicMinorSup D w δ a) := by
  simp only [normalizedCubicMinorSup, realPart_finset_sup, realPart_generatorRatio_congr w w' H]

def σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma swap_pairs_apply (b : Fin 4 → F) (i : Fin 4) : swapPairs3 b i = b (σ i) := by
  fin_cases i <;> rfl

lemma swapIndex_swapIndex (i : Fin 4) : σ (σ i) = i := by fin_cases i <;> rfl

lemma swap_pairs_swap_pairs4 (b : Fin 4 → F) : swapPairs3 (swapPairs3 b) = b := by
  funext i; rw [swap_pairs_apply, swap_pairs_apply, swapIndex_swapIndex]

lemma coordinate_sup_swap_pairs (w : Valuation F Γ) (b : Fin 4 → F) : maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      rw [swap_pairs_apply]; exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · exact Finset.sup_le fun i _ => by
      have : b i = swapPairs3 b (σ i) := by rw [swap_pairs_apply, swapIndex_swapIndex]
      rw [this]; exact Finset.le_sup (f := fun i => w (swapPairs3 b i)) (Finset.mem_univ _)

lemma minor_swap_pairs (b : Fin 4 → F) (i j : Fin 4) : derivativeBracket D (swapPairs3 b) i j = derivativeBracket D b (σ i) (σ j) := by
  simp only [derivativeBracket, swap_pairs_apply]

lemma normalized_minor_sup_swap_pairs (w : Valuation F Γ) (b : Fin 4 → F) : normalizedBracketSup D w (swapPairs3 b) = normalizedBracketSup D w b := by
  unfold normalizedBracketSup
  rw [coordinate_sup_swap_pairs]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [minor_swap_pairs]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · exact Finset.sup_le fun q _ => by
      have : derivativeBracket D b q.1 q.2 = derivativeBracket D (swapPairs3 b) (σ q.1) (σ q.2) := by rw [minor_swap_pairs, swapIndex_swapIndex, swapIndex_swapIndex]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 b) q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))

lemma generator_swap_pairs_two (δ : F → F) (b : Fin 4 → F) : scaledDeletedRowMinor D δ (swapPairs3 b) 2 = scaledDeletedRowMinor D δ b 0 := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, swapPairs3, Fin.succAbove]
  ring_nf
  try simp

lemma generator_sub_eq_linear (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    scaledDeletedRowMinor D δ' a k - scaledDeletedRowMinor D δ a k = 4 * deletedRowDerivativeMinor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
  fin_cases k <;> simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring

lemma cofactor_expansion (a e : Fin 4 → F) (k : Fin 4) : deletedRowDerivativeMinor D a e k =
    e (k.succAbove 0) * derivativeBracket D a (k.succAbove 1) (k.succAbove 2) -
    e (k.succAbove 1) * derivativeBracket D a (k.succAbove 0) (k.succAbove 2) +
    e (k.succAbove 2) * derivativeBracket D a (k.succAbove 0) (k.succAbove 1) := by
  simp [deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket]
  ring

end

end translation_selection

namespace translation_selection

local notation "L" => realPart

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma coordinate_le_sup2 (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) : w (a i) ≤ maxCoordValuation w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

lemma coordinate_sup_ne_zero (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) : maxCoordValuation w a ≠ 0 := by
  intro h
  have := coordinate_le_sup2 w a 0
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact ha 0 this

lemma minor_le_normalized_bound_mul_sq2 (w : Valuation F Γ) (a : Fin 4 → F) (hn : maxCoordValuation w a ≠ 0) (i j : Fin 4) :
    w (derivativeBracket D a i j) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
  unfold normalizedBracketSup
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))

lemma unitA_le_one (w : Valuation F Γ) (a : Fin 4 → F) : firstPairMaxRatio w a ≤ 1 := by
  unfold firstPairMaxRatio
  by_cases hn : maxCoordValuation w a = 0
  · rw [hn, div_zero]; exact zero_le
  · rw [div_le_one₀ (zero_lt_iff.mpr hn)]
    exact max_le (coordinate_le_sup2 w a 0) (coordinate_le_sup2 w a 1)

lemma div_le_div_right_of_le {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

lemma dominanceBound_le_withinPair (w : Valuation F Γ) (a : Fin 4 → F) : normalizedFirstMinor D w a ≤ normalizedBracketPairMax D w a :=
  div_le_div_right_of_le (le_max_left _ _)

lemma dominanceBound_swap_le_withinPair (w : Valuation F Γ) (b : Fin 4 → F) : normalizedFirstMinor D w (swapPairs3 b) ≤ normalizedBracketPairMax D w b := by
  unfold normalizedFirstMinor normalizedBracketPairMax
  rw [coordinate_sup_swap_pairs, minor_swap_pairs]
  exact div_le_div_right_of_le (le_max_right _ _)

lemma generatorRatio_le (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    normalizedCubicMinor D w δ a k ≤ normalizedCubicMinorSup D w δ a :=
  Finset.le_sup (f := normalizedCubicMinor D w δ a) (Finset.mem_univ k)

lemma generatorRatio_swap_pairs (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    normalizedCubicMinor D w δ (swapPairs3 b) 2 = normalizedCubicMinor D w δ b 0 := by
  unfold normalizedCubicMinor; rw [generator_swap_pairs_two, coordinate_sup_swap_pairs]

lemma div_le_max_div_of_le_max {x y c n : Γ} (hn : n ≠ 0) (h : x ≤ max y (c * n)) : x / n ≤ max (y / n) c := by
  rcases le_max_iff.mp h with h | h
  · exact le_trans (div_le_div_right_of_le h) (le_max_left _ _)
  · refine le_trans (div_le_div_right_of_le h) ?_
    rw [mul_div_cancel_right₀ _ hn]; exact le_max_right _ _

lemma valuation_eight_eq (w : Valuation F Γ) : w 8 = w 4 * w 2 := by
  rw [← map_mul]; norm_num

lemma cubic_minor_le_max_of_approx_translation (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordValuation w a ≠ 0) (k : Fin 4) :
    w (scaledDeletedRowMinor D δ' a k) ≤ max (w (scaledDeletedRowMinor D δ a k)) (w 8 * normalizedBracketSup D w a * maxCoordValuation w a ^ 3) := by
  have e := generator_sub_eq_linear (D := D) δ δ' φ a k
  have e' : scaledDeletedRowMinor D δ' a k =
      scaledDeletedRowMinor D δ a k + 4 * deletedRowDerivativeMinor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, cofactor_expansion]
  have hb : ∀ i j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * derivativeBracket D a j l) ≤
      w 2 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) := by
    intro i j l
    rw [map_mul]
    calc _ ≤ (w 2 * maxCoordValuation w a) * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (coordinate_le_sup2 w a i) _)) (minor_le_normalized_bound_mul_sq2 w a hn j l)
      _ = w 2 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
  calc w 4 * _ ≤ w 4 * (w 2 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _))
          (hb _ _ _)) _
    _ = w 8 * normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by rw [valuation_eight_eq]; ac_rfl

lemma generatorRatio_perturb_le (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordValuation w a ≠ 0) (k : Fin 4) :
    normalizedCubicMinor D w δ' a k ≤ max (normalizedCubicMinor D w δ a k) (w 8 * normalizedBracketSup D w a) := by
  unfold normalizedCubicMinor
  apply div_le_max_div_of_le_max (pow_ne_zero _ hn)
  exact cubic_minor_le_max_of_approx_translation w δ δ' φ hc a hn k

lemma generatorSup_perturb_le (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordValuation w a ≠ 0) :
    normalizedCubicMinorSup D w δ' a ≤ max (normalizedCubicMinorSup D w δ a) (w 8 * normalizedBracketSup D w a) :=
  Finset.sup_le fun k _ => le_trans (generatorRatio_perturb_le w δ δ' φ hc a hn k)
    (max_le_max (generatorRatio_le w δ a k) le_rfl)

lemma cofactor_expansion_two (a e : Fin 4 → F) :
    deletedRowDerivativeMinor D a e 2 = e 0 * derivativeBracket D a 1 3 - e 1 * derivativeBracket D a 0 3 + e 3 * derivativeBracket D a 0 1 := by
  rw [cofactor_expansion]; rfl

lemma normalized_cubic_minor_perturb_le (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordValuation w a ≠ 0) :
    normalizedCubicMinor D w δ' a 2 ≤ max (normalizedCubicMinor D w δ a 2) (w 8 * max (firstPairMaxRatio w a * normalizedBracketSup D w a) (normalizedFirstMinor D w a)) := by
  unfold normalizedCubicMinor
  apply div_le_max_div_of_le_max (pow_ne_zero _ hn)
  have e := generator_sub_eq_linear (D := D) δ δ' φ a 2
  have e' : scaledDeletedRowMinor D δ' a 2 =
      scaledDeletedRowMinor D δ a 2 + 4 * deletedRowDerivativeMinor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) 2 := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, cofactor_expansion_two]
  set M := max (firstPairMaxRatio w a * normalizedBracketSup D w a) (normalizedFirstMinor D w a)
  have hem : firstPairMaxRatio w a * maxCoordValuation w a = max (w (a 0)) (w (a 1)) := by unfold firstPairMaxRatio; rw [div_mul_cancel₀ _ hn]
  have hpn : normalizedFirstMinor D w a * maxCoordValuation w a ^ 2 = w (derivativeBracket D a 0 1) := by
    unfold normalizedFirstMinor; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hs : ∀ i, i = 0 ∨ i = 1 → ∀ j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * derivativeBracket D a j l) ≤
      w 2 * (M * maxCoordValuation w a ^ 3) := by
    intro i hi j l
    rw [map_mul]
    have hai : w (a i) ≤ firstPairMaxRatio w a * maxCoordValuation w a := by
      rw [hem]; rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc _ ≤ (w 2 * (firstPairMaxRatio w a * maxCoordValuation w a)) * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right hai _)) (minor_le_normalized_bound_mul_sq2 w a hn j l)
      _ = w 2 * ((firstPairMaxRatio w a * normalizedBracketSup D w a) * maxCoordValuation w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * maxCoordValuation w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
  have h3 : w ((δ' (a 3) - δ (a 3) - φ * D (a 3)) * derivativeBracket D a 0 1) ≤ w 2 * (M * maxCoordValuation w a ^ 3) := by
    rw [map_mul, ← hpn]
    calc _ ≤ (w 2 * maxCoordValuation w a) * (normalizedFirstMinor D w a * maxCoordValuation w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (coordinate_le_sup2 w a 3) _)) le_rfl
      _ = w 2 * (normalizedFirstMinor D w a * maxCoordValuation w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * maxCoordValuation w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  calc w 4 * _ ≤ w 4 * (w 2 * (M * maxCoordValuation w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hs 0 (Or.inl rfl) _ _)
          (hs 1 (Or.inr rfl) _ _)) h3) _
    _ = w 8 * M * maxCoordValuation w a ^ 3 := by rw [valuation_eight_eq]; ac_rfl

end

end translation_selection

namespace translation_selection

local notation "L" => realPart

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma valuation_eight_lt_one (w : Valuation F Γ) (h2 : w 2 < 1) : w 8 < 1 := by
  have : (8 : F) = 2 ^ 3 := by norm_num
  rw [this, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)

lemma admissible_block_or_swap_of_translation (projectedUnitValuation w' : Valuation F Γ) (δ0 δ' : F → F) (φ : F) (hDataZ : ∀ g, Z (projectedUnitValuation g))
    (H : ∀ g, L (w' g) = L (projectedUnitValuation g)) (hc : ∀ g, projectedUnitValuation (δ' g - δ0 g - φ * D g) ≤ projectedUnitValuation 2 * projectedUnitValuation g)
    (h2 : projectedUnitValuation 2 < 1) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (R : IsAdmissibleBlock D projectedUnitValuation δ0 b) :
    IsAdmissibleBlock D w' δ' b ∨ (¬ firstPairMaxRatio projectedUnitValuation b < 1 ∧ IsAdmissibleBlock D w' δ' (swapPairs3 b)) := by
  have hn : maxCoordValuation projectedUnitValuation b ≠ 0 := coordinate_sup_ne_zero projectedUnitValuation b hb
  have hMulLe33 := valuation_eight_lt_one projectedUnitValuation h2
  unfold IsAdmissibleBlock at R
  split_ifs at R with hem
  · obtain ⟨r1, r2⟩ := R
    left; unfold IsAdmissibleBlock
    have hBaseRatio : firstPairMaxRatio w' b < 1 := by
      apply lt_of_realPart_lt
      rw [realPart_unitA_congr projectedUnitValuation w' H, map_one]
      simpa using realPart_lt_of_isReal_lt (isReal_unitA projectedUnitValuation hDataZ b) isReal_one hem
    rw [if_pos hBaseRatio]
    have hpos : 0 < firstPairMaxRatio projectedUnitValuation b * normalizedBracketSup D projectedUnitValuation b := lt_of_le_of_lt zero_le r1
    refine ⟨?_, ?_⟩
    · apply lt_of_realPart_lt
      rw [realPart_dominanceBound_congr projectedUnitValuation w' H, map_mul, realPart_unitA_congr projectedUnitValuation w' H, realPart_normalizedMinorSup_congr projectedUnitValuation w' H, ← map_mul]
      exact realPart_lt_of_isReal_lt (isReal_dominanceBound projectedUnitValuation hDataZ b) (isReal_mul (isReal_unitA projectedUnitValuation hDataZ b) (isReal_normalizedMinorSup projectedUnitValuation hDataZ b)) r1
    · have hm : normalizedCubicMinor D projectedUnitValuation δ' b 2 < firstPairMaxRatio projectedUnitValuation b * normalizedBracketSup D projectedUnitValuation b := by
        refine lt_of_le_of_lt (normalized_cubic_minor_perturb_le projectedUnitValuation δ0 δ' φ hc b hn) (max_lt r2 ?_)
        rw [max_eq_left r1.le]
        exact mul_lt_of_lt_one_left hpos hMulLe33
      apply lt_of_realPart_lt
      rw [realPart_generatorRatio_congr projectedUnitValuation w' H, map_mul, realPart_unitA_congr projectedUnitValuation w' H, realPart_normalizedMinorSup_congr projectedUnitValuation w' H, ← map_mul]
      exact realPart_lt_of_isReal_lt (isReal_generatorRatio projectedUnitValuation hDataZ δ' b 2) (isReal_mul (isReal_unitA projectedUnitValuation hDataZ b) (isReal_normalizedMinorSup projectedUnitValuation hDataZ b)) hm
  · obtain ⟨hEqOne2, r1, r2, hQuotLe4⟩ := R
    have e1 : firstPairMaxRatio projectedUnitValuation b = 1 := le_antisymm (unitA_le_one _ _) (not_lt.mp hem)
    have hep : 0 < normalizedBracketSup D projectedUnitValuation b := lt_of_le_of_lt zero_le r2
    have hjm : normalizedCubicMinorSup D projectedUnitValuation δ' b < normalizedBracketSup D projectedUnitValuation b :=
      lt_of_le_of_lt (generatorSup_perturb_le projectedUnitValuation δ0 δ' φ hc b hn) (max_lt hQuotLe4 (mul_lt_of_lt_one_left hep hMulLe33))
    have hLOne : L (firstPairMaxRatio w' b) = 1 := by rw [realPart_unitA_congr projectedUnitValuation w' H, e1, map_one]
    have hLOneSwap : L (firstPairMaxRatio w' (swapPairs3 b)) = 1 := by rw [realPart_unitA_congr projectedUnitValuation w' H, hEqOne2, map_one]
    have hLogComponentEq : L (normalizedBracketPairMax D w' b) < L (normalizedBracketSup D w' b) := by
      rw [realPart_withinPairMinorSup_congr projectedUnitValuation w' H, realPart_normalizedMinorSup_congr projectedUnitValuation w' H]; exact realPart_lt_of_isReal_lt (isReal_withinPairMinorSup projectedUnitValuation hDataZ b) (isReal_normalizedMinorSup projectedUnitValuation hDataZ b) r2
    have hLogCVarBound : L (normalizedCubicMinorSup D w' δ' b) < L (normalizedBracketSup D w' b) := by
      rw [realPart_generatorSup_congr projectedUnitValuation w' H, realPart_normalizedMinorSup_congr projectedUnitValuation w' H]; exact realPart_lt_of_isReal_lt (isReal_generatorSup projectedUnitValuation hDataZ δ' b) (isReal_normalizedMinorSup projectedUnitValuation hDataZ b) hjm
    have hLogLe30 : L (normalizedFirstMinor D w' b) ≤ L (normalizedBracketPairMax D w' b) := monotone_L (dominanceBound_le_withinPair w' b)
    have hLogLeW : L (normalizedCubicMinor D w' δ' b 2) ≤ L (normalizedCubicMinorSup D w' δ' b) := monotone_L (generatorRatio_le w' δ' b 2)
    by_cases hb1 : firstPairMaxRatio w' b < 1
    · left; unfold IsAdmissibleBlock; rw [if_pos hb1]
      constructor
      · apply lt_of_realPart_lt; rw [map_mul, hLOne, one_mul]; exact lt_of_le_of_lt hLogLe30 hLogComponentEq
      · apply lt_of_realPart_lt; rw [map_mul, hLOne, one_mul]; exact lt_of_le_of_lt hLogLeW hLogCVarBound
    · by_cases hx1 : firstPairMaxRatio w' (swapPairs3 b) = 1
      · left; unfold IsAdmissibleBlock; rw [if_neg hb1]
        refine ⟨hx1, ?_, lt_of_realPart_lt hLogComponentEq, lt_of_realPart_lt hLogCVarBound⟩
        apply lt_of_realPart_lt
        rw [realPart_unitB_congr projectedUnitValuation w' H, map_one]
        simpa using realPart_lt_of_isReal_lt (isReal_unitB projectedUnitValuation hDataZ b) isReal_one r1
      · right
        refine ⟨hem, ?_⟩
        have hx : firstPairMaxRatio w' (swapPairs3 b) < 1 := lt_of_le_of_ne (unitA_le_one _ _) hx1
        unfold IsAdmissibleBlock; rw [if_pos hx, normalized_minor_sup_swap_pairs]
        constructor
        · apply lt_of_realPart_lt; rw [map_mul, hLOneSwap, one_mul]
          exact lt_of_le_of_lt (monotone_L (dominanceBound_swap_le_withinPair w' b)) hLogComponentEq
        · apply lt_of_realPart_lt; rw [map_mul, hLOneSwap, one_mul, generatorRatio_swap_pairs]
          exact lt_of_le_of_lt (monotone_L (generatorRatio_le w' δ' b 0)) hLogCVarBound

end

end translation_selection

namespace translation_selection

local notation "L" => realPart

lemma dim_eq_of_realPart_eq {x y : Γ} (h : L x = L y) : size2 x = size2 y := by
  induction x using WithZero.recZeroCoe with
  | zero =>
    induction y using WithZero.recZeroCoe with
    | zero => rfl
    | coe v => exact absurd (realPart_eq_zero_iff.mp (by rw [← h, map_zero])) WithZero.coe_ne_zero
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (realPart_eq_zero_iff.mp (by rw [h, map_zero])) WithZero.coe_ne_zero
    | coe v =>
      simp only [realPart, WithZero.map'_coe, WithZero.coe_inj] at h
      simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
      exact congrArg Multiplicative.toAdd h

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma selectCoordinateBlock_flip (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    selectedColumn a ζ (i, !s) = swapPairs3 (selectedColumn a ζ (i, s)) := by
  cases s
  · rfl
  · simp only [selectedColumn, homogeneous_vanish_of_generic, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [swap_pairs_swap_pairs4]

lemma generator_swap_pairs_apply (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    scaledDeletedRowMinor D δ (swapPairs3 b) k = scaledDeletedRowMinor D δ b (σ k) := by
  fin_cases k <;> simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, swapPairs3, Fin.succAbove, σ] <;> ring_nf <;>
    try simp

lemma generatorSup_swap_pairs (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    normalizedCubicMinorSup D w δ (swapPairs3 b) = normalizedCubicMinorSup D w δ b := by
  have e : ∀ k, normalizedCubicMinor D w δ (swapPairs3 b) k = normalizedCubicMinor D w δ b (σ k) := by
    intro k; unfold normalizedCubicMinor; rw [generator_swap_pairs_apply, coordinate_sup_swap_pairs]
  unfold normalizedCubicMinorSup
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact generatorRatio_le w δ b _
  · exact Finset.sup_le fun k _ => by
      rw [← swapIndex_swapIndex k, ← e]; exact generatorRatio_le w δ (swapPairs3 b) _

lemma normalized_pair_minor_max_swap_pairs (w : Valuation F Γ) (b : Fin 4 → F) : normalizedBracketPairMax D w (swapPairs3 b) = normalizedBracketPairMax D w b := by
  unfold normalizedBracketPairMax; rw [coordinate_sup_swap_pairs, minor_swap_pairs, minor_swap_pairs, max_comm]; rfl

lemma normalized_octic_diff_swap_pairs (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    normalizedOcticDifference w (swapPairs3 b) = normalizedOcticDifference w b := by
  unfold normalizedOcticDifference; rw [coordinate_sup_swap_pairs]
  congr 2
  unfold octicDifference
  simp only [swap_pairs_apply]
  change b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination -hb

lemma generatorSup_swap_of_octic (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (R : IsAdmissibleBlock D w δ b) (hem : ¬ firstPairMaxRatio w b < 1) :
    IsAdmissibleBlock D w δ (swapPairs3 b) := by
  unfold IsAdmissibleBlock at R ⊢
  rw [if_neg hem] at R
  obtain ⟨hEqOne2, r1, r2, hQuotLe4⟩ := R
  rw [if_neg (by rw [hEqOne2]; exact lt_irrefl 1), swap_pairs_swap_pairs4, normalized_octic_diff_swap_pairs w b hb, normalized_pair_minor_max_swap_pairs,
    normalized_minor_sup_swap_pairs, generatorSup_swap_pairs]
  exact ⟨le_antisymm (unitA_le_one _ _) (not_lt.mp hem), r1, r2, hQuotLe4⟩

lemma normalized_pair_minor_max_ne_zero (w : Valuation F Γ) (b : Fin 4 → F) (hs : NondegenerateSolution D b) : normalizedBracketPairMax D w b ≠ 0 := by
  unfold normalizedBracketPairMax
  refine div_ne_zero ?_ (pow_ne_zero _ (coordinate_sup_ne_zero w b hs.ne))
  intro h
  have := le_max_left (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3))
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact hs.exists_nondegenerate_index 0 1 (by decide) this

lemma dominanceBound_ne_zero (w : Valuation F Γ) (b : Fin 4 → F) (hs : NondegenerateSolution D b) : normalizedFirstMinor D w b ≠ 0 := by
  unfold normalizedFirstMinor
  refine div_ne_zero ?_ (pow_ne_zero _ (coordinate_sup_ne_zero w b hs.ne))
  rw [Ne, Valuation.zero_iff]; exact hs.exists_nondegenerate_index 0 1 (by decide)

lemma normalizedMinorSup_ne_zero (w : Valuation F Γ) (b : Fin 4 → F) (hs : NondegenerateSolution D b) : normalizedBracketSup D w b ≠ 0 := by
  intro h
  have := minor_le_normalized_bound_mul_sq2 (D := D) w b (coordinate_sup_ne_zero w b hs.ne) 0 1
  rw [h, zero_mul, le_zero_iff, Valuation.zero_iff] at this
  exact hs.exists_nondegenerate_index 0 1 (by decide) this

lemma defectInvariant_ne_zero (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : NondegenerateSolution D b) :
    primaryBoundSquared D w δ b ≠ 0 := by
  have h : (normalizedBracketPairMax D w b * normalizedBracketSup D w b) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (normalized_pair_minor_max_ne_zero w b hs) (normalizedMinorSup_ne_zero w b hs))
  have hle : (normalizedBracketPairMax D w b * normalizedBracketSup D w b) ^ 2 ≤ primaryBoundSquared D w δ b := by
    unfold primaryBoundSquared; exact le_trans (le_max_left _ _) (le_max_left _ _)
  intro h0
  rw [h0, le_zero_iff] at hle
  exact h hle

lemma selected_generator_bound (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (ha : NondegenerateSolution D a)
    (hs : ∀ q, NondegenerateSolution D (selectedColumn a ζ q)) : selectedPrimaryBoundSquared D w δ a ζ ≠ 0 := by
  unfold selectedPrimaryBoundSquared
  split_ifs with h1 h2
  · exact defectInvariant_ne_zero w δ _ (hs _)
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (mul_ne_zero (dominanceBound_ne_zero w _ (hs _)) (normalizedMinorSup_ne_zero w a ha))
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (normalizedMinorSup_ne_zero w a ha)

end

end translation_selection

namespace translation_selection

local notation "L" => realPart

def AdmissibleBlockPrimaryBoundDimEq : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool),
  z ^ 8 = -1 → NondegenerateSolution D a → DyadicOcticApproximationBounds → Choice →
  IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) → IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) →
  normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) q) < firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) ^ 8 →
  size2 (primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) =
    size2 (primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))

def SelectedBoundDimEqOfNoAdmissibleBlock : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → NondegenerateSolution D a → DyadicOcticApproximationBounds → Choice →
  (¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) →
  size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z))

theorem reduce (hI : AdmissibleBlockPrimaryBoundDimEq) (hO : SelectedBoundDimEqOfNoAdmissibleBlock) : TranslationGivesSelection := by
  intro hTransl hC K F _ _ _ _ _ D S a z X hz ha
  show _ ∧ _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ d g, L (S.w d g) = L (S.projectedUnitValuation g) := fun d g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hTwoLt12 : ∀ d, S.w d 2 < 1 := fun d => lt_of_realPart_lt (by
    rw [H d, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  have hCMain := hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) h2 S.generatorPencil2 hζ ha
  have hCFamily := fun d => hC K F D (S.w d) (S.δ d) a (algebraMap K F z) (hTwoLt12 d) (S.ap d) hζ ha
  have hs : ∀ q, NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := fun q => (hCMain q).1
  have hcomp : ∀ d, ∃ φ : F, ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro d
    obtain ⟨φ, hφ⟩ := S.compat d
    exact ⟨φ, fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this⟩
  refine ⟨selected_generator_bound _ _ a _ ha hs, fun d => ⟨selected_generator_bound _ _ a _ ha hs, ?_, ?_⟩⟩
  · obtain ⟨φ, hc⟩ := hcomp d
    have key : ∀ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) →
        IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) →
        size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) =
          size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
      intro q hEqOne2 hRigid5
      rw [((hCFamily d) q).2 hRigid5 |>.1, (hCMain q).2 hEqOne2 |>.1]
      by_cases hnb :
          normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) q) < firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) ^ 8
      · exact hI K F D S a z d q hz ha hTransl hC hEqOne2 hRigid5 hnb
      · have hNotOrderLt :
            ¬ normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 8 := by
          intro h
          apply hnb
          apply lt_of_realPart_lt
          rw [realPart_unitB_congr _ _ (H d), map_pow, realPart_unitA_congr _ _ (H d), ← map_pow]
          exact realPart_lt_of_isReal_lt (isReal_unitB _ hDataZ _) (isReal_pow (isReal_unitA _ hDataZ _) 8) h
        apply dim_eq_of_realPart_eq
        unfold primaryBoundSquared
        rw [if_neg hnb, if_neg hNotOrderLt]
        simp only [realPart_max, map_pow, map_mul, map_zero, realPart_withinPairMinorSup_congr _ _ (H d), realPart_normalizedMinorSup_congr _ _ (H d),
          realPart_ratioBound_congr _ _ (H d)]
    by_cases hR : ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := hR
      rcases admissible_block_or_swap_of_translation S.projectedUnitValuation (S.w d) S.δ0 (S.δ d) φ hDataZ (H d) hc h2 _ (hs _).ne hq with h1 | ⟨hem, h1⟩
      · exact key _ hq h1
      · have hq' : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, !s)) := by
          rw [selectCoordinateBlock_flip]; exact generatorSup_swap_of_octic _ _ _ (hs _).eq hq hem
        have hBadBound : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, !s)) := by
          rw [selectCoordinateBlock_flip]; exact h1
        exact key _ hq' hBadBound
    · exact hO K F D S a z d hz ha hTransl hC hR
  · rintro i ⟨s, hs0⟩
    obtain ⟨φ, hc⟩ := hcomp d
    rcases admissible_block_or_swap_of_translation S.projectedUnitValuation (S.w d) S.δ0 (S.δ d) φ hDataZ (H d) hc h2 _ (hs _).ne hs0 with h1 | ⟨_, h1⟩
    · exact ⟨s, h1⟩
    · exact ⟨!s, by rw [selectCoordinateBlock_flip]; exact h1⟩

end translation_selection

namespace translation_selection

local notation "L" => realPart

def ContractedFlatCase : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → NondegenerateSolution D a → DyadicOcticApproximationBounds → Choice →
  (¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) →
  (∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) →
  size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z))

def SelectedBoundDimEqOfNoContractedBlock : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → NondegenerateSolution D a → DyadicOcticApproximationBounds → Choice →
  (¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) →
  (¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) →
  (∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) →
  size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma generator_perturb_combined_bound (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F)
    (hn : maxCoordValuation w a ≠ 0) : max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ' a) = max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) := by
  have hMulLe33 : w 8 ≤ 1 := (valuation_eight_lt_one w h2).le
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have hle : ∀ x y : Γ, x ≤ max y (w 8 * normalizedBracketSup D w a) → max (normalizedBracketSup D w a) x ≤ max (normalizedBracketSup D w a) y := by
    intro x y h
    refine max_le (le_max_left _ _) (le_trans h (max_le (le_max_right _ _) ?_))
    exact le_trans (mul_le_of_le_one_left zero_le hMulLe33) (le_max_left _ _)
  exact le_antisymm (hle _ _ (generatorSup_perturb_le w δ δ' φ hc a hn)) (hle _ _ (generatorSup_perturb_le w δ' δ (-φ) hc' a hn))

end

theorem overlap_case_of_flat_and_threshold (hR : ContractedFlatCase) (hC : SelectedBoundDimEqOfNoContractedBlock) : SelectedBoundDimEqOfNoAdmissibleBlock := by
  intro K F _ _ _ _ _ D S a z d hz ha hTransl hChoiceAx hNoBadBase
  by_cases hBadAtD : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)
  · exact hR K F D S a z d hz ha hTransl hChoiceAx hNoBadBase hBadAtD
  by_cases hRatioLt6 : ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1
  · exact hC K F D S a z d hz ha hTransl hChoiceAx hNoBadBase hBadAtD hRatioLt6
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have hNoSmall : ¬ ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 := by
    rintro ⟨q, hq⟩
    apply hRatioLt6
    refine ⟨q, lt_of_realPart_lt ?_⟩
    rw [realPart_unitA_congr _ _ H, map_one]
    simpa using realPart_lt_of_isReal_lt (isReal_unitA _ hDataZ _) isReal_one hq
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  unfold selectedPrimaryBoundSquared
  rw [dif_neg hBadAtD, dif_neg hRatioLt6, dif_neg hNoBadBase, dif_neg hNoSmall]
  apply dim_eq_of_realPart_eq
  rw [map_pow, map_pow, realPart_max, realPart_max, realPart_normalizedMinorSup_congr _ _ H, realPart_generatorSup_congr _ _ H, ← realPart_max, ← realPart_max,
    generator_perturb_combined_bound S.projectedUnitValuation S.δ0 (S.δ d) φ hc h2 a (coordinate_sup_ne_zero _ a ha.ne)]

theorem translation_selection_of_three_cases (hI : AdmissibleBlockPrimaryBoundDimEq) (hR : ContractedFlatCase) (hC : SelectedBoundDimEqOfNoContractedBlock) : TranslationGivesSelection := reduce hI (overlap_case_of_flat_and_threshold hR hC)

end translation_selection

namespace translation_selection

local notation "L" => realPart

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma valuation_eighth_root_neg_one2 (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

lemma coordinateSup_eq_max (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (max_le (coordinate_le_sup2 w b 0) (coordinate_le_sup2 w b 1)) (max_le (coordinate_le_sup2 w b 2) (coordinate_le_sup2 w b 3))

def P : Fin 3 × Bool → Fin 4 × Fin 4
  | (0, false) => (0, 1) | (0, true) => (2, 3) | (1, false) => (0, 2) | (1, true) => (1, 3)
  | (2, false) => (0, 3) | (2, true) => (2, 1)

lemma coordinate_sup_select_coordinate_block (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) :
    maxCoordValuation w (selectedColumn a ζ q) = maxCoordValuation w a := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  obtain ⟨i, s⟩ := q
  rw [coordinateSup_eq_max, coordinateSup_eq_max]
  fin_cases i <;> cases s <;>
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, h1, max_comm, max_left_comm]

lemma rootTwist_coordinateSup_eq (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hn : maxCoordValuation w a ≠ 0)
    (q : Fin 3 × Bool) :
    firstPairMaxRatio w (selectedColumn a ζ q) < 1 ↔ w (a (P q).1) < maxCoordValuation w a ∧ w (a (P q).2) < maxCoordValuation w a := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  unfold firstPairMaxRatio
  rw [coordinate_sup_select_coordinate_block w a ζ hζ, div_lt_one₀ (zero_lt_iff.mpr hn), max_lt_iff]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, h1, P]

lemma fin4_distinct_complement (i j k l m : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i)
    (hlj : l ≠ j) (hlk : l ≠ k) (hm : m ≠ l) : m = i ∨ m = j ∨ m = k := by
  revert i j k l m; decide

lemma not_three_coordinates_lt_sup (w : Valuation F Γ) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hn : maxCoordValuation w a ≠ 0) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : w (a i) < maxCoordValuation w a) (h2 : w (a j) < maxCoordValuation w a) (h3 : w (a k) < maxCoordValuation w a) : False := by
  have hl : ∃ l, w (a l) = maxCoordValuation w a ∧ ∀ m, m ≠ l → w (a m) < maxCoordValuation w a := by
    have hex := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
      (fun i => w (a i))
    obtain ⟨l, -, hl⟩ := hex
    refine ⟨l, hl.symm, fun m hm => ?_⟩
    have hli : l ≠ i := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h1)
    have hlj : l ≠ j := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h2)
    have hlk : l ≠ k := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h3)
    have : m = i ∨ m = j ∨ m = k := fin4_distinct_complement i j k l m hij hik hjk hli hlj hlk hm
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨l, hl, hm⟩ := hl
  have p : ∀ m, m ≠ l → w (a m ^ 8) < maxCoordValuation w a ^ 8 := fun m h => by
    rw [map_pow]; exact pow_lt_pow_left₀ (hm m h) zero_le (by norm_num)
  have hValPow8 : w (a l ^ 8) = maxCoordValuation w a ^ 8 := by rw [map_pow, hl]
  fin_cases l
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 3 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 3 (by decide))
    simp only [Fin.zero_eta, Fin.isValue] at hValPow8
    rw [← e, hValPow8] at this; exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 2 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 2 (by decide))
    simp only [Fin.mk_one, Fin.isValue] at hValPow8
    rw [← e, hValPow8] at this; exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 1 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 1 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at hValPow8
    rw [← e, hValPow8] at this; exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 0 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 0 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at hValPow8
    rw [← e, hValPow8] at this; exact lt_irrefl _ this

lemma rootTwist_octic_relation (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : maxCoordValuation w a ≠ 0) (q q' : Fin 3 × Bool)
    (h : firstPairMaxRatio w (selectedColumn a ζ q) < 1) (h' : firstPairMaxRatio w (selectedColumn a ζ q') < 1) : q = q' := by
  rw [rootTwist_coordinateSup_eq w a ζ hζ hn] at h h'
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;> simp only [P] at h1 h2 h3 h4 <;>
    first
    | rfl
    | exact (not_three_coordinates_lt_sup w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h3).elim
    | exact (not_three_coordinates_lt_sup w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h3 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h2 h3 h4).elim

end

end translation_selection

namespace translation_selection

local notation "L" => realPart

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma twist_derivative_minor_eq (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (derivativeBracket D (selectedColumn a ζ (2, false)) 0 1) = w (derivativeBracket D a 0 3) := by
  have e : derivativeBracket D (selectedColumn a ζ (2, false)) 0 1 = ζ * derivativeBracket D a 0 3 := by
    simp [derivativeBracket, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, Derivation.leibniz, hD]; ring
  rw [e, map_mul, valuation_eighth_root_neg_one2 w ζ hζ, one_mul]

lemma twist_derivative_generator_eq (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (derivativeBracket D (selectedColumn a ζ (2, true)) 0 1) = w (derivativeBracket D a 2 1) := by
  have e : derivativeBracket D (selectedColumn a ζ (2, true)) 0 1 = ζ * derivativeBracket D a 2 1 := by
    simp [derivativeBracket, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Derivation.leibniz, hD]; ring
  rw [e, map_mul, valuation_eighth_root_neg_one2 w ζ hζ, one_mul]

lemma twist_derivative_unit_eq (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : w (derivativeBracket D (selectedColumn a ζ q) 0 1) = w (derivativeBracket D a (P q).1 (P q).2) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  all_goals first
    | (simp [derivativeBracket, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, P]; done)
    | exact twist_derivative_minor_eq w a ζ hζ hD
    | exact twist_derivative_generator_eq w a ζ hζ hD

lemma normalized_first_minor_selected_column_le (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : maxCoordValuation w a ≠ 0) (q : Fin 3 × Bool) : normalizedFirstMinor D w (selectedColumn a ζ q) ≤ normalizedBracketSup D w a := by
  unfold normalizedFirstMinor
  rw [coordinate_sup_select_coordinate_block w a ζ hζ, twist_derivative_unit_eq w a ζ hζ hD, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact minor_le_normalized_bound_mul_sq2 w a hn _ _

lemma max_sq_eq_of_mutual_le_max {X m m' E : Γ} (h1 : m' ≤ max m E) (h2 : m ≤ max m' E) (hE : E ^ 2 ≤ X) :
    max X (m' ^ 2) = max X (m ^ 2) := by
  have one : ∀ x y : Γ, y ≤ max x E → max X (y ^ 2) ≤ max X (x ^ 2) := by
    intro x y h
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp h with h | h
    · exact le_trans (pow_le_pow_left₀ zero_le h 2) (le_max_right _ _)
    · exact le_trans (le_trans (pow_le_pow_left₀ zero_le h 2) hE) (le_max_left _ _)
  exact le_antisymm (one _ _ h1) (one _ _ h2)

lemma generator_perturb_max_bound (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordValuation w a ≠ 0) (q : Fin 3 × Bool)
    (hs : NondegenerateSolution D (selectedColumn a ζ q)) (he : firstPairMaxRatio w (selectedColumn a ζ q) < 1) (hR : ¬ IsAdmissibleBlock D w δ (selectedColumn a ζ q)) :
    max (normalizedFirstMinor D w (selectedColumn a ζ q) * normalizedBracketSup D w a) (normalizedCubicMinor D w δ' (selectedColumn a ζ q) 2 ^ 2) =
      max (normalizedFirstMinor D w (selectedColumn a ζ q) * normalizedBracketSup D w a) (normalizedCubicMinor D w δ (selectedColumn a ζ q) 2 ^ 2) := by
  set c := selectedColumn a ζ q
  have hnc : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hs.ne
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have e1 := normalized_cubic_minor_perturb_le w δ δ' φ hc c hnc
  have e2 := normalized_cubic_minor_perturb_le w δ' δ (-φ) hc' c hnc
  have hMulLe33 := valuation_eight_lt_one w h2
  unfold IsAdmissibleBlock at hR
  rw [if_pos he, not_and_or, not_lt, not_lt] at hR
  rcases le_or_gt (firstPairMaxRatio w c * normalizedBracketSup D w c) (normalizedFirstMinor D w c) with hA | hB
  · rw [max_eq_right hA] at e1 e2
    refine max_sq_eq_of_mutual_le_max e1 e2 ?_
    calc (w 8 * normalizedFirstMinor D w c) ^ 2 ≤ normalizedFirstMinor D w c ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le hMulLe33.le) 2
      _ = normalizedFirstMinor D w c * normalizedFirstMinor D w c := sq _
      _ ≤ normalizedFirstMinor D w c * normalizedBracketSup D w a := mul_le_mul_right (normalized_first_minor_selected_column_le w a ζ hζ hD hn q) _
  · rw [max_eq_left hB.le] at e1 e2
    have hpos : 0 < firstPairMaxRatio w c * normalizedBracketSup D w c := lt_of_le_of_lt zero_le hB
    have hm0 : firstPairMaxRatio w c * normalizedBracketSup D w c ≤ normalizedCubicMinor D w δ c 2 := by
      rcases hR with h | h
      · exact absurd h (not_le.mpr hB)
      · exact h
    have hE : w 8 * (firstPairMaxRatio w c * normalizedBracketSup D w c) < normalizedCubicMinor D w δ c 2 :=
      lt_of_lt_of_le (mul_lt_of_lt_one_left hpos hMulLe33) hm0
    have hle : normalizedCubicMinor D w δ c 2 ≤ normalizedCubicMinor D w δ' c 2 := by
      rcases le_max_iff.mp e2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hE)
    have hCombLe : normalizedCubicMinor D w δ' c 2 ≤ normalizedCubicMinor D w δ c 2 := le_trans e1 (max_le le_rfl hE.le)
    rw [le_antisymm hCombLe hle]

end

lemma defect_valuation_congr {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a c : Fin 4 → F) :
    L (max (normalizedFirstMinor D w' c * normalizedBracketSup D w' a) (normalizedCubicMinor D w' δ c 2 ^ 2) ^ 2) =
      L (max (normalizedFirstMinor D w c * normalizedBracketSup D w a) (normalizedCubicMinor D w δ c 2 ^ 2) ^ 2) := by
  simp only [map_pow, realPart_max, map_mul, realPart_dominanceBound_congr w w' H, realPart_normalizedMinorSup_congr w w' H, realPart_generatorRatio_congr w w' H]

def DirectionalValuationBounds : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → NondegenerateSolution D a → DyadicOcticApproximationBounds → Choice →
  (¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) →
  (¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) →
  (¬ ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) →
  (∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) →
  size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z))

theorem threshold_case_of_valuation_case (hV : DirectionalValuationBounds) : SelectedBoundDimEqOfNoContractedBlock := by
  intro K F _ _ _ _ _ D S a z d hz ha hTransl hChoiceAx hNoBadBase hBadAtD hRatioLt6
  by_cases hNoSmall : ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1
  swap
  · exact hV K F D S a z d hz ha hTransl hChoiceAx hNoBadBase hBadAtD hNoSmall hRatioLt6
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hTwoLt12 : S.w d 2 < 1 := lt_of_realPart_lt (by
    rw [H, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  have hs : ∀ q, NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := fun q =>
    (hChoiceAx K F D S.projectedUnitValuation S.δ0 a _ h2 S.generatorPencil2 hζ ha q).1
  have hSpec := hNoSmall.choose_spec
  have hChoice10 := hRatioLt6.choose_spec
  have hRealLt : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) hNoSmall.choose) < 1 := by
    apply lt_of_realPart_lt
    rw [realPart_unitA_congr _ _ H, map_one]
    simpa using realPart_lt_of_isReal_lt (isReal_unitA _ hDataZ _) isReal_one hSpec
  have heq : hRatioLt6.choose = hNoSmall.choose :=
    rootTwist_octic_relation (S.w d) a _ hζ ha.eq (coordinate_sup_ne_zero _ a ha.ne) _ _ hChoice10 hRealLt
  unfold selectedPrimaryBoundSquared
  rw [dif_neg hBadAtD, dif_pos hRatioLt6, dif_neg hNoBadBase, dif_pos hNoSmall, heq]
  apply dim_eq_of_realPart_eq
  rw [defect_valuation_congr S.projectedUnitValuation (S.w d) H,
    generator_perturb_max_bound S.projectedUnitValuation S.δ0 (S.δ d) φ hc h2 a _ hζ hD (coordinate_sup_ne_zero _ a ha.ne) _ (hs _) hSpec
    (fun h => hNoBadBase ⟨_, h⟩)]

theorem translation_selection_of_cases (hI : AdmissibleBlockPrimaryBoundDimEq) (hR : ContractedFlatCase) (hV : DirectionalValuationBounds) : TranslationGivesSelection := translation_selection_of_three_cases hI hR (threshold_case_of_valuation_case hV)

end translation_selection

namespace translation_selection

local notation "L" => realPart

lemma derivation_minor_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hr : IsAdmissibleBlock D w δ c)
    (hnb : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8) : w (c 0) = w (c 1) ∧ w (c 3) = maxCoordValuation w c := by
  have hN := coordinate_sup_ne_zero w c hs.ne
  have hMaxPowPos2 : 0 < maxCoordValuation w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hUnitBLt : w (octicDifference c) < maxCoordValuation w c ^ 8 := by
    have h1 : normalizedOcticDifference w c < 1 := lt_of_lt_of_le hnb (pow_le_one₀ zero_le (unitA_le_one w c))
    unfold normalizedOcticDifference at h1; rwa [div_lt_one₀ hMaxPowPos2] at h1
  have hEqZeroOne2 : w (c 0) = w (c 1) := by
    by_contra hNonzero
    have key : w (octicDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold octicDifference
      rcases lt_or_gt_of_ne hNonzero with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    have : normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8 := by unfold normalizedOcticDifference firstPairMaxRatio; rw [key, div_pow]
    exact absurd this (ne_of_lt hnb)
  have hm : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
    unfold IsAdmissibleBlock at hr
    split_ifs at hr with hem
    · have h4 := coordinateSup_eq_max w c
      have hlt : max (w (c 0)) (w (c 1)) < maxCoordValuation w c := by
        unfold firstPairMaxRatio at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hN)] at hem
      apply le_antisymm (max_le (coordinate_le_sup2 w c 2) (coordinate_le_sup2 w c 3))
      rw [h4] at hlt ⊢
      rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
    · have h1 := hr.1
      unfold firstPairMaxRatio at h1
      rw [coordinate_sup_swap_pairs, div_eq_one_iff_eq hN] at h1
      simpa [swapPairs3] using h1
  have h23 : w (c 2) = w (c 3) := by
    by_contra hNonzero
    have e : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold octicDifference; linear_combination hs.eq
    have key : w (octicDifference c) = maxCoordValuation w c ^ 8 := by
      rw [e, ← hm]
      rcases lt_or_gt_of_ne hNonzero with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    exact absurd key (ne_of_lt hUnitBLt)
  refine ⟨hEqZeroOne2, ?_⟩
  rw [← hm, h23, max_self]

lemma derivation_generator_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (p r : F) (hc : ∀ i, c i ≠ 0)
    (hbe : octicDifference c ≠ 0) (h2 : (2 : F) ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) :
    weightedSymbol D δ' c - weightedSymbol D δ c =
      octicDifference c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (derivativeBracket D c 3 1 / p) ^ 2 *
        ((δ' (octicDifference c / c 3 ^ 8) - δ (octicDifference c / c 3 ^ 8) - φ * D (octicDifference c / c 3 ^ 8)) /
          (2 * (octicDifference c / c 3 ^ 8))) -
      8 * ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) *
        (octicDifference c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (derivativeBracket D c 3 1 / p) ^ 2 -
          derivativeBracket D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (derivativeBracket D c 0 1 / r)) *
            (r / c 3 ^ 2 * (p / c 3 ^ 2))) := by
  have hMulLe33 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := fun x => by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have hDerivDiv : D (c 1 / c 3) = (c 3 * D (c 1) - c 1 * D (c 3)) / c 3 ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hDiffDeriv : D (octicDifference c) = 8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1) := by
    unfold octicDifference; rw [map_sub, hMulLe33, hMulLe33]
  have hDerivPow5 : D (octicDifference c / c 3 ^ 8) = (c 3 ^ 8 * (8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1)) -
      octicDifference c * (8 * c 3 ^ 7 * D (c 3))) / (c 3 ^ 8) ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hDiffDeriv, hMulLe33]
    field_simp
  unfold weightedSymbol symbol lam
  rw [hDerivPow5, hDerivDiv]
  generalize δ' (octicDifference c / c 3 ^ 8) = x1
  generalize δ (octicDifference c / c 3 ^ 8) = scaled_C_zero_add_beta_le_C_zero_aux
  generalize δ' (c 1 / c 3) = cubic_constant_bound_le_n
  generalize δ (c 1 / c 3) = Delta_le_v_zero_mul_two_pow_T
  have hDiffEighth : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := hbe
  unfold octicDifference derivativeBracket
  field_simp
  ring

theorem derivation_generator_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (hs : NondegenerateSolution D c) (hr : IsAdmissibleBlock D w δ c)
    (hnb : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8) :
    w (weightedSymbol D δ' c - weightedSymbol D δ c) ^ 2 ≤ max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c) := by
  by_cases hTwoNe12 : (2 : F) = 0
  · have e : ∀ d : F → F, weightedSymbol D d c = 0 := fun d => by simp [weightedSymbol, hTwoNe12]
    rw [e δ', e δ, sub_zero, map_zero, zero_pow two_ne_zero]; exact zero_le
  have hNonzero := hs.ne
  have hbe : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hw0 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => by rw [Ne, Valuation.zero_iff]; exact hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.mpr (hw0 hx)
  obtain ⟨hEqZeroOne2, h3⟩ := derivation_minor_valuation_bound D w δ c hs hr hnb
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (derivativeBracket D c q.1 q.2))
  have hMaxEntry : ∀ i j, w (derivativeBracket D c i j) ≤ w (derivativeBracket D c q.1 q.2) := fun i j => by
    rw [← hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  set p := derivativeBracket D c q.1 q.2 with hpDef
  have hEntryNe : w (derivativeBracket D c 0 1) ≠ 0 := hw0 (hs.exists_nondegenerate_index 0 1 (by decide))
  have hp0 : p ≠ 0 := by
    intro h
    have := hMaxEntry 0 1
    rw [h, map_zero, le_zero_iff] at this
    exact hEntryNe this
  obtain ⟨r, hrv⟩ : ∃ r, w r = max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) := by
    rcases le_total (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  have hEntryLe : w (derivativeBracket D c 0 1) ≤ w r := hrv ▸ le_max_left _ _
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero, le_zero_iff] at hEntryLe
    exact hEntryNe hEntryLe
  have hem : firstPairMaxRatio w c = w (c 1 / c 3) := by unfold firstPairMaxRatio; rw [hEqZeroOne2, max_self, map_div₀, h3]
  have hOEq : normalizedOcticDifference w c = w (octicDifference c / c 3 ^ 8) := by unfold normalizedOcticDifference; rw [map_div₀, map_pow, h3]
  have hFEq : normalizedBracketSup D w c = w (p / c 3 ^ 2) := by unfold normalizedBracketSup; rw [hq, map_div₀, map_pow, h3]
  have hRVal : normalizedBracketPairMax D w c = w (r / c 3 ^ 2) := by unfold normalizedBracketPairMax; rw [← hrv, map_div₀, map_pow, h3]
  set A := r / c 3 ^ 2 * (p / c 3 ^ 2) with hAEq14
  set B := octicDifference c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 with hBDef
  have hEightLe : w 8 ≤ 1 := (valuation_eight_lt_one w h2).le
  have hs1 : w (derivativeBracket D c 3 1 / p) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos hp0)]; exact hMaxEntry 3 1
  have h13 : w (c 1 / c 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (hNonzero 3)), h3]; exact coordinate_le_sup2 w c 1
  have hProdLe : w ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (derivativeBracket D c 0 1 / r)) ≤ 1 := by
    rw [map_mul, map_mul, map_pow, map_div₀, hEqZeroOne2, div_self (hw0 (hNonzero 1)), one_pow, one_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' h13 (by rw [map_div₀, div_le_one₀ (hpos hr0)]; exact hEntryLe)
      _ = 1 := one_mul 1
  have hG : octicDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (hNonzero 3))
  have hH : c 1 / c 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hu1 : w ((δ' (octicDifference c / c 3 ^ 8) - δ (octicDifference c / c 3 ^ 8) - φ * D (octicDifference c / c 3 ^ 8)) /
      (2 * (octicDifference c / c 3 ^ 8))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero hTwoNe12 hG)), map_mul]; exact hc _
  have hu2 : w ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero hTwoNe12 hH)), map_mul]; exact hc _
  have hBs : w (B * (derivativeBracket D c 3 1 / p) ^ 2) ≤ w B := by
    rw [map_mul, map_pow]
    calc _ ≤ w B * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hs1)
      _ = w B := mul_one _
  have hAs : w (derivativeBracket D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (derivativeBracket D c 0 1 / r)) * A) ≤ w A := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * 1 * w A := mul_le_mul' (mul_le_mul' hs1 hProdLe) le_rfl
      _ = w A := by rw [one_mul, one_mul]
  have hX : w (weightedSymbol D δ' c - weightedSymbol D δ c) ≤ max (w A) (w B) := by
    rw [derivation_generator_shift D δ δ' φ c p r hNonzero hbe hTwoNe12 hp0 hr0, ← hBDef, ← hAEq14]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · refine le_trans ?_ (le_max_right _ _)
      rw [map_mul]
      calc _ ≤ w B * 1 := mul_le_mul' hBs hu1
        _ = w B := mul_one _
    · rw [map_mul, map_mul]
      have hDiffLe8 : w (B * (derivativeBracket D c 3 1 / p) ^ 2 -
          derivativeBracket D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (derivativeBracket D c 0 1 / r)) * A) ≤
          max (w A) (w B) :=
        le_trans (Valuation.map_sub _ _ _)
          (max_le (le_trans hBs (le_max_right _ _)) (le_trans hAs (le_max_left _ _)))
      calc _ ≤ 1 * 1 * max (w A) (w B) := mul_le_mul' (mul_le_mul' hEightLe hu2) hDiffLe8
        _ = max (w A) (w B) := by rw [one_mul, one_mul]
  have h4 : w 4 ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le h2.le
  have hRatioNe14 : firstPairMaxRatio w c ≠ 0 := by rw [hem]; exact hw0 hH
  have hNotOrderLt : normalizedOcticDifference w c ≠ 0 := by rw [hOEq]; exact hw0 hG
  have hBoundP : normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c ^ 2 / (firstPairMaxRatio w c ^ 4 * firstPairMaxRatio w c ^ 8) ≤ octicPairingBoundTerm D w c := by
    unfold octicPairingBoundTerm
    apply div_le_div_of_nonneg_left zero_le
    · exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hRatioNe14)
        (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hNotOrderLt) (le_max_left _ _))))
    · refine mul_le_mul' le_rfl (max_le hnb.le ?_)
      calc w 4 * firstPairMaxRatio w c ^ 8 ≤ 1 * firstPairMaxRatio w c ^ 8 := mul_le_mul' h4 le_rfl
        _ = firstPairMaxRatio w c ^ 8 := one_mul _
  have hValBSq : w B ^ 2 = normalizedBracketSup D w c ^ 4 * normalizedOcticDifference w c ^ 2 / (firstPairMaxRatio w c ^ 4 * firstPairMaxRatio w c ^ 8) := by
    rw [hFEq, hOEq, hem, ← map_pow]
    have e : B ^ 2 = (p / c 3 ^ 2) ^ 4 * (octicDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (c 1 / c 3) ^ 8) := by rw [hBDef]; ring
    rw [e]; simp only [map_pow, map_mul, map_div₀]
  have hValA : w A = normalizedBracketPairMax D w c * normalizedBracketSup D w c := by rw [hRVal, hFEq, hAEq14, map_mul]
  have hsq := pow_le_pow_left₀ zero_le hX 2
  rcases le_total (w A) (w B) with h | h
  · rw [max_eq_right h, hValBSq] at hsq
    exact le_trans hsq (le_trans hBoundP (le_max_right _ _))
  · rw [max_eq_left h, hValA] at hsq
    exact le_trans hsq (le_max_left _ _)

lemma approx_valuation_mul_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma approx_valuation_add_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := approx_valuation_mul_bound w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma approx_valuation_pow_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := approx_valuation_add_bound w δ hap h2 x (δ x) (by simp)
  have s2 := approx_valuation_add_bound w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have hApproxSq := approx_valuation_add_bound w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have hValFactor : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, hValFactor] at hApproxSq
  exact hApproxSq

lemma small_valuation_sq_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (hMulLe33 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have hSqAddUnit : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have hFourSubUnit : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, hSqAddUnit, one_mul]
  have hFourAddUnit : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ hFourSubUnit
  have hEightSubUnit : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, hFourSubUnit, hFourAddUnit, one_mul]
  rw [hEightSubUnit] at hMulLe33
  exact lt_irrefl _ hMulLe33

lemma derivation_minor_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hTwoNe12 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (hEightSubLt : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := small_valuation_sq_bound w h2 A hA hEightSubLt
  have hTwoLe31 : w 2 ≤ 1 := h2.le
  have hFourLe17 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hTwoLe31 hTwoLe31
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have hhPos3 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have hRA2 := hR A hA1
  have hInverseApprox := approx_valuation_pow_bound w δ hap h2 h
  set G := A ^ 8 - 1 with hGEq2
  have hGLe25 : w G ≤ 1 := hEightSubLt.le
  have hOnePlus := approx_valuation_mul_bound w δ hap (h ^ 8) G
  have hApproxHA := approx_valuation_mul_bound w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [hGEq2, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hLeibniz8 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, hLeibniz8]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = hValFactor at hApproxHA
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at hRA2
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at hInverseApprox
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at hOnePlus
  have r1 : w (4 * A ^ 7 * hValFactor / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hhPos3, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w hValFactor ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' hFourLe17 hApproxHA
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' hTwoLe31 le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans hRA2 (max_le ?_ (max_le hFourLe17 hGLe25))
      rw [map_mul]
      exact mul_le_one' hTwoLe31 (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have hQuotLe4 : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero hTwoNe12 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' hGLe25 hInverseApprox
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := hOnePlus
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hGLe25)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have hSumLe61 : w (-(4 * A ^ 7 * hValFactor / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) hQuotLe4
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) hSumLe61
      _ = w h ^ 2 * T ^ 2 := mul_one _

theorem flat_case_main_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hTransl : DyadicOcticApproximationBounds)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hs : NondegenerateSolution D c) (hr : IsAdmissibleBlock D w δ c) (hem : firstPairMaxRatio w c < 1)
    (hnb : normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8) :
    w (weightedSymbol D δ c) ^ 2 ≤ max (max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c)) ((firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 4) := by
  have hn : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hs.ne
  have hnp : 0 < maxCoordValuation w c := zero_lt_iff.mpr hn
  have hTwoNe12 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have hMaxLt7 : max (w (c 0)) (w (c 1)) < maxCoordValuation w c := by
    have := hem; unfold firstPairMaxRatio at this; rwa [div_lt_one₀ hnp] at this
  have hbe : w (octicDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb; unfold normalizedOcticDifference firstPairMaxRatio at this
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
  have hEqZeroOne2 : w (c 0) = w (c 1) := by
    rcases lt_trichotomy (w (c 0)) (w (c 1)) with hlt | heq | hgt
    · exfalso
      have e : w (octicDifference c) = w (c 1) ^ 8 := by
        unfold octicDifference
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_right hlt.le] at hbe; exact lt_irrefl _ hbe
    · exact heq
    · exfalso
      have e : w (octicDifference c) = w (c 0) ^ 8 := by
        unfold octicDifference
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_left hgt.le] at hbe; exact lt_irrefl _ hbe
  have h3 : w (c 3) = maxCoordValuation w c := by
    apply le_antisymm (coordinate_le_sup2 w c 3)
    by_contra hTLe
    have hlt := not_le.mp hTLe
    have hApprox73 := coordinateSup_eq_max w c
    have h2n : w (c 2) = maxCoordValuation w c := by
      apply le_antisymm (coordinate_le_sup2 w c 2)
      by_contra h2'
      have := max_lt hMaxLt7 (max_lt (not_le.mp h2') hlt)
      rw [← hApprox73] at this; exact lt_irrefl _ this
    have eq : c 3 ^ 8 - c 2 ^ 8 = -(octicDifference c) := by unfold octicDifference; linear_combination hs.eq
    have hWitness : w (c 3 ^ 8 - c 2 ^ 8) = maxCoordValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2n]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow, h2n]
    rw [eq, Valuation.map_neg] at hWitness
    have hp : max (w (c 0)) (w (c 1)) ^ 8 < maxCoordValuation w c ^ 8 := pow_lt_pow_left₀ hMaxLt7 zero_le (by norm_num)
    rw [hWitness] at hbe; exact lt_irrefl _ (lt_trans hbe hp)
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, hcOneEq⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have hhNe5 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [hcOneEq, mul_zero])
  obtain ⟨A, hcZeroEq2⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have hcOneVal : w (c 1) = w (c 3) * w h := by rw [hcOneEq, map_mul]
  have hBaseRatio : firstPairMaxRatio w c = w h := by
    unfold firstPairMaxRatio; rw [hEqZeroOne2, max_self, ← h3, hcOneVal, mul_div_cancel_left₀ _ hN]
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 := hEqZeroOne2
      rw [hcZeroEq2, hcOneEq, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr hhNe5)) e
  have hPowSubEq : A ^ 8 - 1 = octicDifference c / (c 3 * h) ^ 8 := by
    unfold octicDifference; rw [hcZeroEq2, hcOneEq]; field_simp
  have hEightSubNe : A ^ 8 - 1 ≠ 0 := by
    rw [hPowSubEq]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 hhNe5))
    unfold octicDifference; exact sub_ne_zero.mpr hs.off.1
  have hEightSubLt : w (A ^ 8 - 1) < 1 := by
    rw [hPowSubEq, map_div₀, map_pow, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _
      ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hc3 hhNe5)))), ← hcOneEq]
    rwa [hEqZeroOne2, max_self] at hbe
  have hSymbolEq2 : weightedSymbol D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : octicDifference c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold octicDifference; rw [hcZeroEq2, hcOneEq]; field_simp
    have hq : c 1 / c 3 = h := by rw [hcOneEq]; field_simp
    unfold weightedSymbol symbol lam derivativeBracket
    rw [hg, hq]
    unfold octicDifference
    rw [hcZeroEq2, hcOneEq, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hBad := hr
  unfold IsAdmissibleBlock at hBad
  rw [if_pos hem] at hBad
  have hmn := hBad.2
  have hT : w (D h) ≤ normalizedBracketSup D w c := by
    have e : derivativeBracket D c 3 1 = c 3 ^ 2 * D h := by
      unfold derivativeBracket; rw [hcOneEq, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := minor_le_normalized_bound_mul_sq2 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (normalizedBracketSup D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hDerivLe2 : w (D (h * A)) ≤ normalizedBracketSup D w c := by
    have e : derivativeBracket D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold derivativeBracket; rw [hcZeroEq2, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := minor_le_normalized_bound_mul_sq2 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (normalizedBracketSup D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * normalizedBracketSup D w c := by
    have hIdent : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(scaledDeletedRowMinor D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold scaledDeletedRowMinor
      rw [cofactor_expansion_two]
      simp only [Function.comp_apply]
      unfold derivativeBracket
      rw [hcZeroEq2, hcOneEq, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (scaledDeletedRowMinor D δ c 2) ≤ w (c 3) ^ 3 * (w h * normalizedBracketSup D w c) := by
      have e : w (scaledDeletedRowMinor D δ c 2) = normalizedCubicMinor D w δ c 2 * maxCoordValuation w c ^ 3 := by
        unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, ← hBaseRatio]; exact mul_le_mul' le_rfl hmn.le
    have hApprox73 := approx_valuation_mul_bound w δ hap (c 3) (h * A)
    have hApproxCH := approx_valuation_mul_bound w δ hap (c 3) h
    have hTwoLe31 : w 2 ≤ 1 := h2.le
    have hFourLe17 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hTwoLe31 hTwoLe31
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at hApprox73
    have hTermLe18 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤ w (c 3) ^ 3 * (w h * normalizedBracketSup D w c) := by
      rw [map_mul, map_mul, map_pow]
      have hDiffLe8 : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * normalizedBracketSup D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' hApprox73 hT
        · rw [map_mul]; exact mul_le_mul' hApproxCH hDerivLe2
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * normalizedBracketSup D w c) :=
            mul_le_mul' (mul_le_mul' hFourLe17 le_rfl) (le_trans hDiffLe8
              (mul_le_mul' (mul_le_mul' hTwoLe31 le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * normalizedBracketSup D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have hEntriesLt : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * normalizedBracketSup D w c) := by
      rw [hIdent]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) hTermLe18
    rw [map_mul, map_pow] at hEntriesLt
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hEntriesLt
  have hbound := derivation_minor_ratio_bound D w δ hap h2 hTwoNe12 ((hTransl K F w δ h2 hap).2) h A hhNe5 hA hEightSubLt
    (normalizedBracketSup D w c) hT hY
  rw [← hSymbolEq2, ← hBaseRatio] at hbound
  calc w (weightedSymbol D δ c) ^ 2 ≤ ((firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 2) ^ 2 := pow_le_pow_left' hbound 2
    _ = (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

lemma le_of_realPart_le {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (realPart_lt_of_isReal_lt hy hx (not_le.mp h')))

lemma defect_twist_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a c : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ k, ∃ i, π i = k)
    (hn : maxCoordValuation w c = maxCoordValuation w a) (hp : ∀ i j, w (derivativeBracket D c i j) = w (derivativeBracket D a (π i) (π j))) :
    normalizedBracketSup D w c = normalizedBracketSup D w a := by
  unfold normalizedBracketSup
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (π q.1, π q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, hi⟩ := hπ q.1
    obtain ⟨j, hj⟩ := hπ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e := hp i j
    rw [hi, hj] at e
    exact le_trans e.symm.le this

lemma defect_twist_ratio_lower {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i, D (u i) = 0) (i j : Fin 4) :
    w (derivativeBracket D (fun k => u k * a (π k)) i j) = w (derivativeBracket D a (π i) (π j)) := by
  have e : derivativeBracket D (fun k => u k * a (π k)) i j = u i * u j * derivativeBracket D a (π i) (π j) := by
    simp only [derivativeBracket, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]

lemma defect_twist_ratio_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a ζ q) = normalizedBracketSup D w a := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have key : ∃ (u : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ k, ∃ i, π i = k) ∧
      (∀ i, w (u i) = 1) ∧ (∀ i, D (u i) = 0) ∧ selectedColumn a ζ q = fun k => u k * a (π k) := by
    have hOnesVal : ∀ i : Fin 4, w ((fun _ => (1 : F)) i) = 1 := fun _ => map_one w
    have hOnesDeriv : ∀ i : Fin 4, D ((fun _ => (1 : F)) i) = 0 := fun _ => D.map_one_eq_zero
    have hValVec : ∀ i : Fin 4, w (![1, ζ, 1, ζ] i) = 1 := fun i => by
      fin_cases i <;> simp [h1]
    have hDerivVec : ∀ i : Fin 4, D (![1, ζ, 1, ζ] i) = 0 := fun i => by
      fin_cases i <;> simp [hD]
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨_, ![0, 1, 2, 3], by decide, hOnesVal, hOnesDeriv, by
        funext k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨_, ![2, 3, 0, 1], by decide, hOnesVal, hOnesDeriv, by
        funext k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
    · exact ⟨_, ![0, 2, 1, 3], by decide, hOnesVal, hOnesDeriv, by
        funext k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨_, ![1, 3, 0, 2], by decide, hOnesVal, hOnesDeriv, by
        funext k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
    · exact ⟨_, ![0, 3, 2, 1], by decide, hValVec, hDerivVec, by
        funext k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨_, ![2, 1, 0, 3], by decide, hValVec, hDerivVec, by
        funext k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  obtain ⟨u, π, hπ, hu, huConst, hc⟩ := key
  refine defect_twist_ratio_bound w a _ π hπ (coordinate_sup_select_coordinate_block w a ζ hζ q) fun i j => ?_
  rw [hc]
  exact defect_twist_ratio_lower w a u π hu huConst i j

lemma eight_mul_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 * b 2 ^ 7 * derivativeBracket D b 2 3 = b 3 * b 1 ^ 7 * derivativeBracket D b 0 1 + octicDifference b * derivativeBracket D b 0 3 ∧
    b 1 * b 3 ^ 7 * derivativeBracket D b 2 3 = b 2 * b 0 ^ 7 * derivativeBracket D b 0 1 + octicDifference b * derivativeBracket D b 1 2 := by
  have R : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hb
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
    norm_num at hd
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    linear_combination hd
  constructor
  · unfold derivativeBracket octicDifference; linear_combination (b 0 * b 3) * R - (b 0 * D (b 3)) * hb
  · unfold derivativeBracket octicDifference; linear_combination (b 1 * b 2) * R - (b 1 * D (b 2)) * hb

lemma two_mul_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (w : Valuation F Γ) (b : Fin 4 → F) (hs : NondegenerateSolution D b)
    (he : firstPairMaxRatio w b < 1) : normalizedBracketPairMax D w b ≤ max (normalizedFirstMinor D w b) (firstPairMaxRatio w b * normalizedBracketSup D w b) := by
  have hn : maxCoordValuation w b ≠ 0 := coordinate_sup_ne_zero w b hs.ne
  have hMaxPos7 : 0 < maxCoordValuation w b := zero_lt_iff.mpr hn
  have hP : ∀ i j, w (derivativeBracket D b i j) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 2 := minor_le_normalized_bound_mul_sq2 w b hn
  have hpn : w (derivativeBracket D b 0 1) = normalizedFirstMinor D w b * maxCoordValuation w b ^ 2 := by
    unfold normalizedFirstMinor; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hMulEqMax : firstPairMaxRatio w b * maxCoordValuation w b = max (w (b 0)) (w (b 1)) := by
    unfold firstPairMaxRatio; rw [div_mul_cancel₀ _ hn]
  have hMaxLt : max (w (b 0)) (w (b 1)) < maxCoordValuation w b := by
    have := he; unfold firstPairMaxRatio at this; rwa [div_lt_one₀ hMaxPos7] at this
  have hbe : w (octicDifference b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
    calc w (octicDifference b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
      _ ≤ _ := by
        rw [map_pow, map_pow]
        exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
          (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
  set n := maxCoordValuation w b with hnEq2
  set M := max (normalizedFirstMinor D w b) (firstPairMaxRatio w b * normalizedBracketSup D w b) with hM
  set t := max (w (b 0)) (w (b 1)) with ht
  have h0 : w (b 0) < n := lt_of_le_of_lt (le_max_left _ _) hMaxLt
  have h1 : w (b 1) < n := lt_of_le_of_lt (le_max_right _ _) hMaxLt
  have h2 : w (b 2) = n := le_antisymm (coordinate_le_sup2 w b 2) (not_lt.mp fun h =>
    not_three_coordinates_lt_sup w b hs.eq hn 0 1 2 (by decide) (by decide) (by decide) h0 h1 h)
  have h3 : w (b 3) = n := le_antisymm (coordinate_le_sup2 w b 3) (not_lt.mp fun h =>
    not_three_coordinates_lt_sup w b hs.eq hn 0 1 3 (by decide) (by decide) (by decide) h0 h1 h)
  have hp1 : w (derivativeBracket D b 0 1) ≤ M * n ^ 2 := by
    rw [hpn]; exact mul_le_mul' (le_max_left _ _) le_rfl
  have hnt : n * t ^ 7 ≤ t * n ^ 7 := by
    calc n * t ^ 7 = t * (n * t ^ 6) := by rw [(pow_succ t 6 : t ^ 7 = t ^ 6 * t)]; ac_rfl
      _ ≤ t * (n * n ^ 6) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hMaxLt.le 6))
      _ = t * n ^ 7 := by rw [(pow_succ' n 6 : n ^ 7 = n * n ^ 6)]
  have key : ∀ x y : Γ, x ≤ max (n * t ^ 7 * w (derivativeBracket D b 0 1)) (t ^ 8 * y) →
      y ≤ normalizedBracketSup D w b * n ^ 2 → x ≤ t * n ^ 7 * (M * n ^ 2) := by
    intro x y hx hy
    refine le_trans hx (max_le ?_ ?_)
    · calc n * t ^ 7 * w (derivativeBracket D b 0 1) ≤ n * t ^ 7 * (M * n ^ 2) := mul_le_mul' le_rfl hp1
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
    · calc t ^ 8 * y ≤ t ^ 8 * (normalizedBracketSup D w b * n ^ 2) := mul_le_mul' le_rfl hy
        _ = t ^ 7 * (firstPairMaxRatio w b * n) * (normalizedBracketSup D w b * n ^ 2) := by
          rw [hMulEqMax, (pow_succ t 7 : t ^ 8 = t ^ 7 * t)]
        _ = n * t ^ 7 * ((firstPairMaxRatio w b * normalizedBracketSup D w b) * n ^ 2) := by ac_rfl
        _ ≤ n * t ^ 7 * (M * n ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (le_max_right _ _) le_rfl)
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
  have htne : t ≠ 0 := by
    intro hContra
    have := le_max_left (w (b 0)) (w (b 1))
    rw [← ht, hContra, le_zero_iff, Valuation.zero_iff] at this
    exact hs.ne 0 this
  have hPos : 0 < t * n ^ 7 := zero_lt_iff.mpr (mul_ne_zero htne (pow_ne_zero _ hn))
  obtain ⟨e1, e2⟩ := eight_mul_derivation_bound (D := D) b hs.eq
  have hEntry23Le : w (derivativeBracket D b 2 3) ≤ M * n ^ 2 := by
    apply le_of_mul_le_mul_left _ hPos
    rcases le_total (w (b 1)) (w (b 0)) with h | h
    · have htEq6 : t = w (b 0) := max_eq_left h
      apply key _ (w (derivativeBracket D b 0 3)) _ (hP 0 3)
      calc t * n ^ 7 * w (derivativeBracket D b 2 3) = w (b 0 * b 2 ^ 7 * derivativeBracket D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h2, htEq6]
        _ = w (b 3 * b 1 ^ 7 * derivativeBracket D b 0 1 + octicDifference b * derivativeBracket D b 0 3) := by rw [e1]
        _ ≤ max (w (b 3 * b 1 ^ 7 * derivativeBracket D b 0 1)) (w (octicDifference b * derivativeBracket D b 0 3)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h3]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_right _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
    · have htEq6 : t = w (b 1) := max_eq_right h
      apply key _ (w (derivativeBracket D b 1 2)) _ (hP 1 2)
      calc t * n ^ 7 * w (derivativeBracket D b 2 3) = w (b 1 * b 3 ^ 7 * derivativeBracket D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h3, htEq6]
        _ = w (b 2 * b 0 ^ 7 * derivativeBracket D b 0 1 + octicDifference b * derivativeBracket D b 1 2) := by rw [e2]
        _ ≤ max (w (b 2 * b 0 ^ 7 * derivativeBracket D b 0 1)) (w (octicDifference b * derivativeBracket D b 1 2)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h2]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_left _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
  unfold normalizedBracketPairMax
  rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact max_le hp1 hEntry23Le

lemma coordinateSup_attained {F : Type} [Field F]
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordValuation w b ≠ 0) : normalizedOcticDifference w b ≤ firstPairMaxRatio w b ^ 8 := by
  unfold normalizedOcticDifference firstPairMaxRatio
  rw [div_pow, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (octicDifference b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ _ := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma matched_defect_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordValuation w b ≠ 0) :
    octicPairingBoundTerm D w b ≤ (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 4 := by
  unfold octicPairingBoundTerm
  set E := firstPairMaxRatio w b
  set P := normalizedBracketSup D w b
  set N := normalizedOcticDifference w b
  set m := max N (w 4 * E ^ 8)
  by_cases h0 : E ^ 4 * m = 0
  · rw [h0, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr h0)]
  have hN : N ≤ E ^ 8 := coordinateSup_attained w b hn
  calc P ^ 4 * N ^ 2 = (P ^ 4 * N) * N := by rw [sq, mul_assoc]
    _ ≤ (P ^ 4 * E ^ 8) * m := mul_le_mul' (mul_le_mul' le_rfl hN) (le_max_left _ _)
    _ = (E * P) ^ 4 * (E ^ 4 * m) := by
      rw [mul_pow, (pow_add E 4 4 : E ^ 8 = E ^ 4 * E ^ 4)]
      simp only [mul_assoc, mul_comm, mul_left_comm]

theorem contracted_flat_main (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hTransl : DyadicOcticApproximationBounds) (hChoiceAx : Choice)
    (hNoBadBase : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hBadAtD : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsApproximateDerivation2 2 w δ → NondegenerateSolution D c →
      IsAdmissibleBlock D w δ c → firstPairMaxRatio w c < 1 → normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8 →
      w (weightedSymbol D δ c) ^ 2 ≤ max (max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c)) ((firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 4))
    (hNoSmall : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (hp : ¬ normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) :
    size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hTwoLt12 : S.w d 2 < 1 := lt_of_realPart_lt (by
    rw [H, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  have hs : NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := (hChoiceAx K F D S.projectedUnitValuation S.δ0 a _ h2 S.generatorPencil2 hζ ha q).1
  have hn : maxCoordValuation S.projectedUnitValuation a ≠ 0 := coordinate_sup_ne_zero _ a ha.ne
  have hnc : maxCoordValuation S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ≠ 0 := coordinate_sup_ne_zero _ _ hs.ne
  have hxd : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) =
      primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) :=
    ((hChoiceAx K F D (S.w d) (S.δ d) a _ hTwoLt12 (S.ap d) hζ ha q).2 hBadAtD).1
  have hExistsSmall2 : ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 := ⟨q, hNoSmall⟩
  have hch : hExistsSmall2.choose = q := rootTwist_octic_relation S.projectedUnitValuation a _ hζ ha.eq hn _ _ hExistsSmall2.choose_spec hNoSmall
  have hx0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      max (normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation a)
        (normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) 2 ^ 2) ^ 2 := by
    unfold selectedPrimaryBoundSquared; rw [dif_neg hNoBadBase, dif_pos hExistsSmall2, hch]
  have hRatioLt6 : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 := lt_of_realPart_lt (by
    rw [realPart_unitA_congr _ _ H, map_one]; simpa using realPart_lt_of_isReal_lt (isReal_unitA _ hDataZ _) isReal_one hNoSmall)
  have hNumEq := hBadAtD
  unfold IsAdmissibleBlock at hNumEq
  rw [if_pos hRatioLt6] at hNumEq
  obtain ⟨r1, r2⟩ := hNumEq
  set c := selectedColumn a (algebraMap K F z) q with hcDef15
  set E := firstPairMaxRatio S.projectedUnitValuation c with hEEq
  set P := normalizedBracketSup D S.projectedUnitValuation c with hPEq
  have hZProd : Z (E * P) := isReal_mul (isReal_unitA _ hDataZ _) (isReal_normalizedMinorSup _ hDataZ _)
  have hP : normalizedBracketSup D S.projectedUnitValuation a = P := (defect_twist_ratio_eq S.projectedUnitValuation a _ hζ hD q).symm
  have hpn : normalizedFirstMinor D S.projectedUnitValuation c = E * P := by
    refine le_antisymm (le_of_realPart_le (isReal_dominanceBound _ hDataZ _) hZProd ?_) (not_lt.mp hp)
    have := monotone_L r1.le
    rwa [realPart_dominanceBound_congr _ _ H, map_mul, realPart_unitA_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, ← map_mul] at this
  have hm : normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 ≤ E * P := by
    have hCombBound : normalizedCubicMinor D S.projectedUnitValuation (S.δ d) c 2 ≤ E * P := by
      refine le_of_realPart_le (isReal_generatorRatio _ hDataZ _ _ _) hZProd ?_
      have := monotone_L r2.le
      rwa [realPart_generatorRatio_congr _ _ H, map_mul, realPart_unitA_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, ← map_mul] at this
    have := normalized_cubic_minor_perturb_le S.projectedUnitValuation (S.δ d) S.δ0 (-φ) hc c hnc
    rw [hpn, max_self] at this
    exact le_trans this (max_le hCombBound (mul_le_of_le_one_left zero_le (valuation_eight_lt_one _ h2).le))
  have hN : normalizedBracketPairMax D S.projectedUnitValuation c = E * P := by
    refine le_antisymm ?_ (hpn ▸ dominanceBound_le_withinPair _ _)
    have := two_mul_derivation_bound S.projectedUnitValuation c hs hNoSmall
    rwa [hpn, max_self] at this
  have hELe19 : E ≤ 1 := unitA_le_one _ _
  have hEPLe : E * P ≤ P := mul_le_of_le_one_left zero_le hELe19
  set T := (normalizedBracketPairMax D S.projectedUnitValuation c * P) ^ 2 with hT
  have hEq : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = T := by
    rw [hx0, hP, hpn, hT, hN]
    congr 1
    apply max_eq_left
    calc normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 ^ 2 ≤ (E * P) ^ 2 := pow_le_pow_left₀ zero_le hm 2
      _ = (E * P) * (E * P) := sq _
      _ ≤ E * P * P := mul_le_mul' le_rfl hEPLe
  have hProdPow3 : (E * P) ^ 4 ≤ T := by
    rw [hT, hN]
    calc (E * P) ^ 4 = ((E * P) * (E * P)) ^ 2 := by rw [← sq, ← pow_mul]
      _ ≤ (E * P * P) ^ 2 := pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hEPLe) 2
  have hpos : octicPairingBoundTerm D S.projectedUnitValuation c ≤ T := le_trans (matched_defect_bound S.projectedUnitValuation c hnc) hProdPow3
  have hA : L (max ((normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2) (octicPairingBoundTerm D (S.w d) c)) = L T := by
    rw [realPart_max, map_pow, map_mul, realPart_withinPairMinorSup_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, realPart_ratioBound_congr _ _ H, ← map_mul, ← map_pow,
      ← realPart_max, max_eq_left hpos]
  rw [hxd, hEq]
  apply dim_eq_of_realPart_eq
  unfold primaryBoundSquared
  split_ifs with hOrderLt3
  · have hb := hB (S.w d) (S.δ d) c hTwoLt12 (S.ap d) hs hBadAtD hRatioLt6 hOrderLt3
    have hb' : L (S.w d (weightedSymbol D (S.δ d) c) ^ 2) ≤ L T := by
      have := monotone_L hb
      have hApprox73 : L ((firstPairMaxRatio (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 4) = L ((E * P) ^ 4) := by
        rw [map_pow, map_pow, map_mul, map_mul, realPart_unitA_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H]
      rw [realPart_max, hA, hApprox73, ← realPart_max, max_eq_left hProdPow3] at this
      exact this
    rw [realPart_max, hA, max_eq_left hb']
  · rw [max_eq_left (zero_le : (0 : Γ) ≤ _), hA]

lemma eight_ne_zero_of_charZero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma derivation_eighth_power {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * derivativeBracket D a 2 3 = a 1 ^ 7 * derivativeBracket D a 3 1 - a 0 ^ 7 * derivativeBracket D a 3 0 := by
  have h := congrArg D ha
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have hMulLe33 := eight_ne_zero_of_charZero (K := K) (F := F)
  have hD : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hMulLe33
    · exact h'
  unfold derivativeBracket
  linear_combination a 3 * hD - D (a 3) * ha

lemma valuation_sub_lt_of_two_small {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  rw [not_lt] at hx
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hpos : 0 < w (x - 1) := lt_of_lt_of_le zero_lt_one hx
  have h3 : w (2 * (x - 1)) < w (x - 1) := by
    rw [map_mul]; exact mul_lt_of_lt_one_left hpos h2
  have h4 : w ((x ^ 2 - 1) - 2 * (x - 1)) < w (x - 1) :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_lt_of_le h hx) h3)
  have h5 : w (x - 1) ≤ w (x - 1) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left zero_le hx
  rw [← e, map_pow] at h4
  exact absurd (lt_of_le_of_lt h5 h4) (lt_irrefl _)

lemma approx_mul_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1)
    (y u : F) (hu : w (δ y - u) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * u) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * u = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - u) := by
    rw [sq]; ring
  rw [e]
  refine Valuation.map_add_le _ (by simpa [sq] using hm y y) ?_
  rw [map_mul, map_mul]
  calc w 2 * w y * w (δ y - u) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul_right hu _
    _ = w 2 * (w 2 * w y ^ 2) := by rw [sq]; ac_rfl
    _ ≤ 1 * (w 2 * w y ^ 2) := mul_le_mul_left h2 _
    _ = _ := one_mul _

lemma approx_add_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1) (x : F) :
    w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have h1 := approx_mul_bound w δ hm h2 x (δ x) (by simp)
  have h3 := approx_mul_bound w δ hm h2 (x ^ 2) (2 * x * δ x)
    (by rw [Valuation.map_pow w x 2]; exact h1)
  have h4 := approx_mul_bound w δ hm h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [Valuation.map_pow w (x ^ 2) 2]; exact h3)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  rw [e1, e2] at h4
  simpa only [map_pow, ← pow_mul, Nat.reduceMul] using h4

lemma le_of_mul_le_mul_right_ne_zero2 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := mul_le_mul_left h c⁻¹
  simpa [mul_inv_cancel_right₀ hc] using this

lemma lt_of_mul_lt_mul_right_val {x y c : Γ} (h : x * c < y * c) : x < y := by
  rw [mul_comm x, mul_comm y] at h; exact lt_of_mul_lt_mul_left' h

lemma octic_coordinateSup_attained_twice {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : maxCoordValuation w a ≠ 0) (hem : firstPairMaxRatio w a < 1) :
    w (a 0) < maxCoordValuation w a ∧ w (a 1) < maxCoordValuation w a ∧ w (a 2) = maxCoordValuation w a ∧ w (a 3) = maxCoordValuation w a := by
  have hEqZeroOne2 : max (w (a 0)) (w (a 1)) < maxCoordValuation w a := by
    unfold firstPairMaxRatio at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h0 := lt_of_le_of_lt (le_max_left _ _) hEqZeroOne2
  have h1 := lt_of_le_of_lt (le_max_right _ _) hEqZeroOne2
  refine ⟨h0, h1, ?_, ?_⟩
  · by_contra h
    exact not_three_coordinates_lt_sup w a ha hn 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (coordinate_le_sup2 w a 2) h)
  · by_contra h
    exact not_three_coordinates_lt_sup w a ha hn 0 1 3 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (coordinate_le_sup2 w a 3) h)

lemma unitB_lt_imp {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hnb : normalizedOcticDifference w a < firstPairMaxRatio w a ^ 8) : w (a 0) = w (a 1) := by
  by_contra h
  apply ne_of_lt hnb
  unfold normalizedOcticDifference firstPairMaxRatio
  rw [div_pow]
  congr 1
  unfold octicDifference
  rcases lt_or_gt_of_ne h with h | h
  · rw [Valuation.map_sub_eq_of_lt_right _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [Valuation.map_sub_eq_of_lt_left _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

lemma derivation_minor_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (derivativeBracket D a j i) = w (derivativeBracket D a i j) := by
  rw [show derivativeBracket D a j i = -derivativeBracket D a i j by unfold derivativeBracket; ring, Valuation.map_neg]

lemma derivation_octic_identity2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : maxCoordValuation w a ≠ 0)
    (hEqZeroOne2 : w (a 0) = w (a 1)) (hm : w (a 1) < maxCoordValuation w a) (hm0 : 0 < w (a 1))
    (h2 : w (a 2) = maxCoordValuation w a) (h3 : w (a 3) = maxCoordValuation w a)
    (hp : w (derivativeBracket D a 0 1) * maxCoordValuation w a < w (a 1) * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2)) :
    w (derivativeBracket D a 3 1) = normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
  set N := maxCoordValuation w a with hN
  set m := w (a 1) with hmDef
  set P := normalizedBracketSup D w a * N ^ 2 with hPEq
  have hMaxPowPos2 : 0 < N := zero_lt_iff.mpr hn
  have hAllLe : ∀ i j, w (derivativeBracket D a i j) ≤ P := fun i j => minor_le_normalized_bound_mul_sq2 w a hn i j
  have hPp : 0 < P := by
    have := lt_of_le_of_lt zero_le hp
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    exact zero_lt_iff.mpr hP0
  by_contra hNonzero
  have hE31Lt : w (derivativeBracket D a 3 1) < P := lt_of_le_of_ne (hAllLe 3 1) hNonzero
  have hE13Lt : w (derivativeBracket D a 1 3) < P := by rw [derivation_minor_bound]; exact hE31Lt
  have hE01Lt : w (derivativeBracket D a 0 1) < P := by
    refine lt_of_mul_lt_mul_right_val (c := N) (lt_of_lt_of_le hp ?_)
    rw [mul_comm P]; exact mul_le_mul_left hm.le _
  have hE03Lt : w (derivativeBracket D a 0 3) < P := by
    have e : a 1 * derivativeBracket D a 0 3 = -(a 0 * derivativeBracket D a 3 1 + a 3 * derivativeBracket D a 1 0) := by unfold derivativeBracket; ring
    have hb : w (a 1 * derivativeBracket D a 0 3) < m * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, hEqZeroOne2]; exact mul_lt_mul_of_pos_left hE31Lt hm0
      · rw [map_mul, h3, derivation_minor_bound, mul_comm]; exact hp
    rw [map_mul] at hb
    exact lt_of_mul_lt_mul_left' hb
  have hE23Lt : w (derivativeBracket D a 2 3) < P := by
    have e := derivation_eighth_power D a ha
    have hb : w (a 2 ^ 7 * derivativeBracket D a 2 3) < m ^ 7 * P := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_lt_mul_of_pos_left hE31Lt (pow_pos hm0 7)
      · rw [map_mul, map_pow, hEqZeroOne2, derivation_minor_bound]
        exact mul_lt_mul_of_pos_left hE03Lt (pow_pos hm0 7)
    rw [map_mul, map_pow, h2] at hb
    have : N ^ 7 * w (derivativeBracket D a 2 3) < N ^ 7 * P :=
      lt_of_lt_of_le hb (mul_le_mul_left (pow_le_pow_left₀ zero_le hm.le 7) _)
    exact lt_of_mul_lt_mul_left' this
  have hE02Lt : w (derivativeBracket D a 0 2) < P := by
    have e : a 3 * derivativeBracket D a 0 2 = -(a 0 * derivativeBracket D a 2 3 + a 2 * derivativeBracket D a 3 0) := by unfold derivativeBracket; ring
    have hb : w (a 3 * derivativeBracket D a 0 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, hEqZeroOne2]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hE23Lt hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2, derivation_minor_bound]; exact mul_lt_mul_of_pos_left hE03Lt hMaxPowPos2
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have hE12Lt : w (derivativeBracket D a 1 2) < P := by
    have e : a 3 * derivativeBracket D a 1 2 = -(a 1 * derivativeBracket D a 2 3 + a 2 * derivativeBracket D a 3 1) := by unfold derivativeBracket; ring
    have hb : w (a 3 * derivativeBracket D a 1 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hE23Lt hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2]; exact mul_lt_mul_of_pos_left hE31Lt hMaxPowPos2
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have hEntriesLt : ∀ q : Fin 4 × Fin 4, w (derivativeBracket D a q.1 q.2) < P := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | (simp [derivativeBracket]; exact hPp)
      | exact hE01Lt | exact hE02Lt | exact hE03Lt | exact hE12Lt | exact hE13Lt | exact hE23Lt
      | (rw [derivation_minor_bound]; exact hE01Lt) | (rw [derivation_minor_bound]; exact hE02Lt)
      | (rw [derivation_minor_bound]; exact hE03Lt) | (rw [derivation_minor_bound]; exact hE12Lt)
      | (rw [derivation_minor_bound]; exact hE13Lt) | (rw [derivation_minor_bound]; exact hE23Lt)
  have hsup : normalizedBracketSup D w a * N ^ 2 < P := by
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    exact (Finset.sup_lt_iff hPp).mpr fun q _ => hEntriesLt q
  exact lt_irrefl _ hsup

lemma generator_derivation_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (b G : F) (hb : b = a 1 / a 3) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hg : octicDifference a / a 3 ^ 8 = b ^ 8 * G) (hEightSubNe : G ≠ 0) (hDbNe : D b ≠ 0)
    (hMinorEq : derivativeBracket D a 3 1 = D b * a 3 ^ 2) (hTwoNe2 : (2 : F) ≠ 0) :
    weightedSymbol D δ a * (2 * a 1 ^ 6) =
      a 3 ^ 6 * D b ^ 2 * (δ (b ^ 8 * G) - δ b * D (b ^ 8 * G) / D b) := by
  have hDiffEighth : octicDifference a = b ^ 8 * G * a 3 ^ 8 := by rw [← hg]; field_simp
  unfold weightedSymbol lam symbol
  rw [hg, ← hb, hDiffEighth, hMinorEq]
  generalize δ (b ^ 8 * G) = u
  generalize δ b = v
  generalize D (b ^ 8 * G) = Dg
  generalize D b = hScaled3 at hDbNe ⊢
  subst hb
  field_simp

lemma two_ne_zero_of_charZero2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma algebraMap_root_valuation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (hTransl : DyadicOcticApproximationBounds) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hs : NondegenerateSolution D a) (hem : firstPairMaxRatio w a < 1)
    (hpn : normalizedFirstMinor D w a < firstPairMaxRatio w a * normalizedBracketSup D w a) (hmn : firstPairMaxRatio w a * normalizedBracketSup D w a ≤ normalizedCubicMinor D w δ a 2)
    (hnb : normalizedOcticDifference w a < firstPairMaxRatio w a ^ 8) :
    (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2 ≤ w (weightedSymbol D δ a) := by
  have hn : maxCoordValuation w a ≠ 0 := coordinate_sup_ne_zero w a hs.ne
  obtain ⟨-, h1l, hN2, hCubePos⟩ := octic_coordinateSup_attained_twice w a hs.eq hn hem
  have hEqZeroOne2 := unitB_lt_imp w a hnb
  have hNonzero : ∀ i, a i ≠ 0 := hs.ne
  have hm0 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 1))
  have hTwoNe12 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr (two_ne_zero_of_charZero2 (K := K))
  have h2p : 0 < w 2 := zero_lt_iff.mpr hTwoNe12
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  obtain ⟨N, hNDef16⟩ : ∃ N, N = maxCoordValuation w a := ⟨_, rfl⟩
  obtain ⟨m, hCombBound⟩ : ∃ m, m = w (a 1) := ⟨_, rfl⟩
  rw [← hNDef16] at hn hN2 hCubePos h1l
  rw [← hCombBound] at hEqZeroOne2 hm0 h1l
  have hMaxPowPos2 : 0 < N := zero_lt_iff.mpr hn
  have hBaseRatio : firstPairMaxRatio w a = m / N := by unfold firstPairMaxRatio; rw [hEqZeroOne2, ← hCombBound, max_self, hNDef16]
  have hValFactor : N ^ 3 = N ^ 2 * N := pow_succ N 2
  have hp : w (derivativeBracket D a 0 1) * N < m * (normalizedBracketSup D w a * N ^ 2) := by
    have := mul_lt_mul_of_pos_right hpn (pow_pos hMaxPowPos2 3)
    unfold normalizedFirstMinor at this
    rw [hBaseRatio, ← hNDef16] at this
    calc w (derivativeBracket D a 0 1) * N = w (derivativeBracket D a 0 1) / N ^ 2 * N ^ 3 := by
          rw [hValFactor, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      _ < m / N * normalizedBracketSup D w a * N ^ 3 := this
      _ = m * (normalizedBracketSup D w a * N ^ 2) := by
          rw [hValFactor, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
  have hE31Eq : w (derivativeBracket D a 3 1) = normalizedBracketSup D w a * N ^ 2 := by
    subst hNDef16 hCombBound; exact derivation_octic_identity2 D w a hs.eq hn hEqZeroOne2 h1l hm0 hN2 hCubePos hp
  obtain ⟨P, hPEq2⟩ : ∃ P, P = normalizedBracketSup D w a * N ^ 2 := ⟨_, rfl⟩
  rw [← hPEq2] at hp hE31Eq
  have hMinorNe2 : normalizedBracketSup D w a ≠ 0 := normalizedMinorSup_ne_zero w a hs
  have hPp : 0 < P := by
    rw [hPEq2]; exact zero_lt_iff.mpr (mul_ne_zero hMinorNe2 (pow_ne_zero _ hn))

  have hmi : m * P ≤ w 4 * w (deletedRowDerivativeMinor D a (δ ∘ a) 2) := by
    have := mul_le_mul_left hmn (N ^ 3)
    unfold normalizedCubicMinor scaledDeletedRowMinor at this
    rw [hBaseRatio, ← hNDef16, div_mul_cancel₀ _ (pow_ne_zero _ hn), map_mul] at this
    calc m * P = m / N * normalizedBracketSup D w a * N ^ 3 := by
          rw [hPEq2, hValFactor, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
      _ ≤ _ := this
  obtain ⟨A, hA⟩ : ∃ A, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a 1 / a 3 := ⟨_, rfl⟩
  have hValAOne : w A = 1 := by rw [hA, Valuation.map_div, hEqZeroOne2, ← hCombBound, div_self hm0.ne']
  have hbw : w b = m / N := by rw [hb, Valuation.map_div, ← hCombBound, hCubePos]
  have hRatioEq : firstPairMaxRatio w a = w b := by rw [hBaseRatio, hbw]
  have hMulN : w b * N = m := by rw [hbw, div_mul_cancel₀ _ hn]
  have hValBNe : w b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hMulN; exact hm0.ne' hMulN.symm
  have hbe : octicDifference a = a 1 ^ 8 * (A ^ 8 - 1) := by
    rw [hA]; unfold octicDifference; have := hNonzero 1; field_simp
  have hEightSubNe : A ^ 8 - 1 ≠ 0 := by
    intro h0; apply hs.off.1
    have := hbe; rw [h0, mul_zero] at this; unfold octicDifference at this; exact sub_eq_zero.mp this
  have hA8Lt : w (A ^ 8 - 1) < 1 := by
    have := mul_lt_mul_of_pos_right hnb (pow_pos hMaxPowPos2 8)
    unfold normalizedOcticDifference at this
    rw [hBaseRatio, ← hNDef16, div_mul_cancel₀ _ (pow_ne_zero _ hn), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn), hbe, map_mul, map_pow, ← hCombBound] at this
    exact lt_of_mul_lt_mul_left' (by rwa [mul_one])
  have hA4Lt : w (A ^ 4 - 1) < 1 := valuation_sub_lt_of_two_small w h2 (A ^ 4) (by rw [← pow_mul]; exact hA8Lt)
  have hA2 : w (A ^ 2 - 1) < 1 := valuation_sub_lt_of_two_small w h2 (A ^ 2) (by rw [← pow_mul]; exact hA4Lt)
  have hA1 : w (A - 1) < 1 := valuation_sub_lt_of_two_small w h2 A hA2
  have hR := (hTransl K F w δ h2 hap).2 A hA1
  have hCombLt : w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ hA8Lt))
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hA2.le) h2
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hDB : D b = derivativeBracket D a 3 1 / a 3 ^ 2 := by
    rw [hb, Derivation.leibniz_div]; unfold derivativeBracket; simp only [smul_eq_mul]
    have := hNonzero 3; field_simp
  have hDA : D A = derivativeBracket D a 1 0 / a 1 ^ 2 := by
    rw [hA, Derivation.leibniz_div]; unfold derivativeBracket; simp only [smul_eq_mul]
    have := hNonzero 1; field_simp
  have hValDB : w (D b) = normalizedBracketSup D w a := by
    rw [hDB, Valuation.map_div, map_pow, hCubePos, hE31Eq, hPEq2,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have hDbNe : D b ≠ 0 := fun h => hMinorNe2 (by rw [← hValDB, h, map_zero])

  have he : w (δ (a 0) - A * δ (a 1) - a 1 * δ A) ≤ w 2 * m := by
    have := hm A (a 1)
    have e : A * a 1 = a 0 := by rw [hA]; have := hNonzero 1; field_simp
    rwa [e, hValAOne, one_mul, ← hCombBound] at this
  have hCorrBound : w (δ (a 1) - b * δ (a 3) - a 3 * δ b) ≤ w 2 * m := by
    have := hm b (a 3)
    have e : b * a 3 = a 1 := by rw [hb]; have := hNonzero 3; field_simp
    rwa [e, hCubePos, hMulN] at this
  have hCrossEq : (δ A * D b - δ b * D A) * (a 1 ^ 2 * a 3 ^ 2) = -(a 1 * deletedRowDerivativeMinor D a (δ ∘ a) 2) +
      (a 3 * derivativeBracket D a 1 0 * (δ (a 1) - b * δ (a 3) - a 3 * δ b) -
        a 1 * derivativeBracket D a 3 1 * (δ (a 0) - A * δ (a 1) - a 1 * δ A)) := by
    rw [cofactor_expansion_two, hDB, hDA]
    simp only [Function.comp_apply]
    have h1 := hNonzero 1; have h3 := hNonzero 3
    subst hA hb; unfold derivativeBracket; field_simp; ring
  have hValNe : w (deletedRowDerivativeMinor D a (δ ∘ a) 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmi
    exact absurd (lt_of_lt_of_le (mul_pos hm0 hPp) hmi) (lt_irrefl _)
  have hDataZ : w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2) = m * w (deletedRowDerivativeMinor D a (δ ∘ a) 2) := by
    have h := congrArg w hCrossEq
    rw [map_mul, map_mul, map_pow, map_pow, hCubePos, ← hCombBound] at h
    rw [h, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_mul, ← hCombBound]
    rw [Valuation.map_neg, map_mul, ← hCombBound]
    have hE : m * P * (w 2 * m) < m * w (deletedRowDerivativeMinor D a (δ ∘ a) 2) := by
      calc m * P * (w 2 * m) ≤ w 4 * w (deletedRowDerivativeMinor D a (δ ∘ a) 2) * (w 2 * m) :=
            mul_le_mul_left hmi _
        _ = w 8 * (m * w (deletedRowDerivativeMinor D a (δ ∘ a) 2)) := by rw [valuation_eight_eq]; ac_rfl
        _ < m * w (deletedRowDerivativeMinor D a (δ ∘ a) 2) :=
            mul_lt_of_lt_one_left (mul_pos hm0 (zero_lt_iff.mpr hValNe)) (valuation_eight_lt_one w h2)
    refine lt_of_le_of_lt (Valuation.map_sub_le _ ?_ ?_) hE
    · rw [map_mul, map_mul, hCubePos, derivation_minor_bound D w a 0 1]
      calc N * w (derivativeBracket D a 0 1) * w (δ (a 1) - b * δ (a 3) - a 3 * δ b)
          ≤ N * w (derivativeBracket D a 0 1) * (w 2 * m) := mul_le_mul_right hCorrBound _
        _ ≤ m * P * (w 2 * m) := mul_le_mul_left (by rw [mul_comm]; exact hp.le) _
    · rw [map_mul, map_mul, ← hCombBound, hE31Eq]
      exact mul_le_mul_right he _

  have hDerivPow5 : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have hDeltaEq : δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b =
      8 * A ^ 7 * (δ A * D b - δ b * D A) / D b +
        2 * ((A ^ 4 - 1) + (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) := by
    have hTwoNe2 : (2 : F) ≠ 0 := two_ne_zero_of_charZero2 (K := K)
    rw [hDerivPow5]; field_simp; ring
  have hk : w 2 * normalizedBracketSup D w a ≤ w 8 * w (δ A * D b - δ b * D A) := by
    refine le_of_mul_le_mul_right_ne_zero2 (mul_ne_zero (pow_ne_zero 2 hm0.ne') (pow_ne_zero 2 hn)) ?_
    calc w 2 * normalizedBracketSup D w a * (m ^ 2 * N ^ 2) = w 2 * m * (m * P) := by rw [hPEq2, sq]; ac_rfl
      _ ≤ w 2 * m * (w 4 * w (deletedRowDerivativeMinor D a (δ ∘ a) 2)) := mul_le_mul_right hmi _
      _ = w 8 * (w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2)) := by rw    [hDataZ, valuation_eight_eq]; ac_rfl
      _ = _ := (mul_assoc _ _ _).symm
  have hTwoLeTwist : w 2 ≤ w (8 * A ^ 7 * (δ A * D b - δ b * D A) / D b) := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hValAOne, one_pow, mul_one, hValDB,
      le_div_iff₀ (zero_lt_iff.mpr hMinorNe2)]
    exact hk
  have hQ : w 2 ≤ w (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) := by
    rw [hDeltaEq, Valuation.map_add_eq_of_lt_left]
    · exact hTwoLeTwist
    · refine lt_of_lt_of_le ?_ hTwoLeTwist
      rw [map_mul]
      refine mul_lt_of_lt_one_right h2p
        (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA4Lt hCombLt))
  have hDeltaB := approx_add_bound w δ hm h2.le b
  have he1 := hm (b ^ 8) (A ^ 8 - 1)
  have hDerivEq38 : D (b ^ 8 * (A ^ 8 - 1)) = 8 * b ^ 7 * D b * (A ^ 8 - 1) + b ^ 8 * D (A ^ 8 - 1) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have hDeltaProd : δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b =
      b ^ 8 * (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) +
        ((A ^ 8 - 1) * (δ (b ^ 8) - 8 * b ^ 7 * δ b) +
          (δ (b ^ 8 * (A ^ 8 - 1)) - b ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (b ^ 8))) := by
    rw [hDerivEq38]; field_simp; ring
  have hY : w b ^ 8 * w 2 ≤ w (δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b) := by
    rw [hDeltaProd, Valuation.map_add_eq_of_lt_left]
    · rw [map_mul, map_pow]; exact mul_le_mul_right hQ _
    · rw [map_mul, map_pow]
      have hx : 0 < w 2 * w b ^ 8 := mul_pos h2p (pow_pos (zero_lt_iff.mpr hValBNe) 8)
      refine lt_of_lt_of_le ?_ (mul_le_mul_right hQ _)
      refine lt_of_le_of_lt (Valuation.map_add_le _ ?_ ?_)
        (by rw [mul_comm (w b ^ 8) (w 2)]; exact mul_lt_of_lt_one_right hx hA8Lt :
          w 2 * w b ^ 8 * w (A ^ 8 - 1) < w b ^ 8 * w 2)
      · rw [map_mul]
        calc w (A ^ 8 - 1) * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w (A ^ 8 - 1) * (w 2 * w b ^ 8) :=
              mul_le_mul_right hDeltaB _
          _ = w 2 * w b ^ 8 * w (A ^ 8 - 1) := by ac_rfl
      · rw [map_pow] at he1; rw [mul_assoc]; exact he1

  have hg : octicDifference a / a 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    rw [hbe, hb]; have := hNonzero 3; field_simp
  have hGeneratorFormula := generator_derivation_formula D δ a b (A ^ 8 - 1) hb (hNonzero 1) (hNonzero 3) hg hEightSubNe hDbNe
    (by rw [hDB]; have := hNonzero 3; field_simp) (two_ne_zero_of_charZero2 (K := K))
  have hw := congrArg w hGeneratorFormula
  simp only [map_mul, map_pow] at hw
  rw [hCubePos, hValDB, ← hCombBound] at hw
  rw [hRatioEq]
  refine le_of_mul_le_mul_right_ne_zero2 (mul_ne_zero hTwoNe12 (pow_ne_zero 6 hm0.ne')) ?_
  rw [hw]
  calc (w b * normalizedBracketSup D w a) ^ 2 * (w 2 * m ^ 6) = N ^ 6 * normalizedBracketSup D w a ^ 2 * (w b ^ 8 * w 2) := by
        rw [← hMulN, mul_pow, mul_pow, show w b ^ 8 = w b ^ 2 * w b ^ 6 by rw [← pow_add]]
        ac_rfl
    _ ≤ _ := mul_le_mul_right hY _

lemma derivation_octic_relation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hs : NondegenerateSolution D a)
    (hem : firstPairMaxRatio w a < 1) : normalizedBracketPairMax D w a ≤ max (normalizedFirstMinor D w a) (firstPairMaxRatio w a ^ 7 * normalizedBracketSup D w a) := by
  have hn := coordinate_sup_ne_zero w a hs.ne
  obtain ⟨-, -, hN2, -⟩ := octic_coordinateSup_attained_twice w a hs.eq hn hem
  have hM : ∀ i, i = 0 ∨ i = 1 → w (a i) ≤ firstPairMaxRatio w a * maxCoordValuation w a := by
    intro i hi; unfold firstPairMaxRatio; rw [div_mul_cancel₀ _ hn]
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : w (derivativeBracket D a 2 3) ≤ firstPairMaxRatio w a ^ 7 * normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
    have e := derivation_eighth_power D a hs.eq
    have hb : w (a 2 ^ 7 * derivativeBracket D a 2 3) ≤ (firstPairMaxRatio w a * maxCoordValuation w a) ^ 7 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) := by
      rw [e]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul, map_pow] <;>
        exact mul_le_mul' (pow_le_pow_left₀ zero_le (hM _ (by simp)) 7) (minor_le_normalized_bound_mul_sq2 w a hn _ _)
    rw [map_mul, map_pow, hN2] at hb
    apply le_of_mul_le_mul_right_ne_zero2 (pow_ne_zero 7 hn)
    calc w (derivativeBracket D a 2 3) * maxCoordValuation w a ^ 7 = maxCoordValuation w a ^ 7 * w (derivativeBracket D a 2 3) := mul_comm _ _
      _ ≤ _ := hb
      _ = _ := by rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  unfold normalizedBracketPairMax normalizedFirstMinor
  exact div_le_max_div_of_le_max (pow_ne_zero _ hn) (max_le_max le_rfl h23)

lemma unitB_le_one {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    normalizedOcticDifference w a ≤ firstPairMaxRatio w a ^ 8 := by
  unfold normalizedOcticDifference firstPairMaxRatio; rw [div_pow]
  apply div_le_div_right_of_le
  unfold octicDifference
  exact Valuation.map_sub_le _
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma minor_valuation_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) : octicPairingBoundTerm D w a ≤ (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 4 := by
  have hnb := unitB_le_one w a
  unfold octicPairingBoundTerm
  by_cases hY : firstPairMaxRatio w a ^ 4 * max (normalizedOcticDifference w a) (w 4 * firstPairMaxRatio w a ^ 8) = 0
  · rw [hY, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr hY)]
  calc normalizedBracketSup D w a ^ 4 * normalizedOcticDifference w a ^ 2
      ≤ normalizedBracketSup D w a ^ 4 * (firstPairMaxRatio w a ^ 8 * max (normalizedOcticDifference w a) (w 4 * firstPairMaxRatio w a ^ 8)) :=
        mul_le_mul_right (by rw [sq]; exact mul_le_mul' hnb (le_max_left _ _)) _
    _ = (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 4 * (firstPairMaxRatio w a ^ 4 * max (normalizedOcticDifference w a) (w 4 * firstPairMaxRatio w a ^ 8)) := by
        rw [mul_pow, show firstPairMaxRatio w a ^ 8 = firstPairMaxRatio w a ^ 4 * firstPairMaxRatio w a ^ 4 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]

lemma octic_pairing_bound_term_eq_pow_four {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h4 : w 4 ≤ 1) (hm : firstPairMaxRatio w a ≠ 0)
    (ht : normalizedOcticDifference w a = firstPairMaxRatio w a ^ 8) : octicPairingBoundTerm D w a = (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 4 := by
  unfold octicPairingBoundTerm
  rw [ht, max_eq_left (mul_le_of_le_one_left zero_le h4),
    div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
  simp only [mul_pow, ← pow_mul, ← pow_add]
  rw [mul_comm (firstPairMaxRatio w a ^ 4), mul_assoc, ← pow_add]

lemma exists_pair_projection {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π : Fin 4 → Fin 4, Function.Surjective π ∧ ∃ u : Fin 4 → F, (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, selectedColumn a ζ q i = u i * a (π i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨![2, 3, 0, 1], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 2, 1, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨![1, 3, 0, 2], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩

lemma derivation_minor_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a ζ q) = normalizedBracketSup D w a := by
  obtain ⟨π, hπ, u, hu, hc⟩ := exists_pair_projection a ζ q
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact map_one w
    · rw [h]; exact valuation_eighth_root_neg_one2 w ζ hζ
  have huConst : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact D.map_one_eq_zero
    · rw [h]; exact hD
  have hMinorEq : ∀ i j, w (derivativeBracket D (selectedColumn a ζ q) i j) = w (derivativeBracket D a (π i) (π j)) := by
    intro i j
    have e : derivativeBracket D (selectedColumn a ζ q) i j = u i * u j * derivativeBracket D a (π i) (π j) := by
      unfold derivativeBracket; rw [hc i, hc j, Derivation.leibniz, Derivation.leibniz, huConst i, huConst j]
      simp only [smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold normalizedBracketSup; rw [coordinate_sup_select_coordinate_block w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun r _ => by
      rw [hMinorEq]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (derivativeBracket D a r.1 r.2))
        (Finset.mem_univ (π r.1, π r.2))
  · exact Finset.sup_le fun r _ => by
      obtain ⟨i, hi⟩ := hπ r.1
      obtain ⟨j, hj⟩ := hπ r.2
      have : w (derivativeBracket D a r.1 r.2) = w (derivativeBracket D (selectedColumn a ζ q) i j) := by rw [hMinorEq, hi, hj]
      rw [this]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (derivativeBracket D (selectedColumn a ζ q) r.1 r.2))
        (Finset.mem_univ (i, j))

lemma realPart_le_imp_le {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (realPart_lt_of_isReal_lt hy hx (not_le.mp h')))

lemma base_valuation_compare {F : Type} [Field F] (projectedUnitValuation w' : Valuation F Γ) (hDataZ : ∀ g, Z (projectedUnitValuation g))
    (H : ∀ g, L (w' g) = L (projectedUnitValuation g)) (δ : F → F) (hap : IsApproximateDerivation2 2 w' δ) : IsApproximateDerivation2 2 projectedUnitValuation δ where
  add g h := realPart_le_imp_le (hDataZ _) (isReal_mul (hDataZ _) (isReal_max (hDataZ _) (hDataZ _))) (by
    have := monotone_L (hap.add g h); simp only [map_mul, realPart_max, H] at this
    simpa only [map_mul, realPart_max] using this)
  mul g h := realPart_le_imp_le (hDataZ _) (isReal_mul (hDataZ _) (isReal_mul (hDataZ _) (hDataZ _))) (by
    have := monotone_L (hap.mul g h); simp only [map_mul, H] at this
    simpa only [map_mul] using this)
  prime := realPart_le_imp_le (hDataZ _) (isReal_mul (hDataZ _) (hDataZ _)) (by
    have := monotone_L hap.prime; simp only [map_mul, H] at this
    simpa only [map_mul] using this)

theorem rigid_case_main (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hTransl : DyadicOcticApproximationBounds) (hChoiceAx : Choice)
    (hNoBadBase : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hBadAtD : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsApproximateDerivation2 2 w δ → NondegenerateSolution D c →
      IsAdmissibleBlock D w δ c → firstPairMaxRatio w c < 1 → normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8 →
      w (weightedSymbol D δ c) ^ 2 ≤ max (max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c)) ((firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 4))
    (hNoSmall : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (hp : normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) :
    size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
  obtain ⟨ζ, hZetaDef5⟩ : ∃ ζ, ζ = algebraMap K F z := ⟨_, rfl⟩
  rw [← hZetaDef5] at hNoBadBase hBadAtD hNoSmall hp ⊢
  have hζ : ζ ^ 8 = -1 := by rw [hZetaDef5, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := by rw [hZetaDef5]; exact D.map_algebraMap z
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hTwoLt12 : S.w d 2 < 1 := lt_of_realPart_lt (by rw [H, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.projectedUnitValuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hMatched14 : NondegenerateSolution D (selectedColumn a ζ q) := (hChoiceAx K F D S.projectedUnitValuation S.δ0 a ζ h2 S.generatorPencil2 hζ ha q).1
  have hxd : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ = primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a ζ q) :=
    ((hChoiceAx K F D (S.w d) (S.δ d) a ζ hTwoLt12 (S.ap d) hζ ha q).2 hBadAtD).1
  have hExistsSmall2 : ∃ q', firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ q') < 1 := ⟨q, hNoSmall⟩
  have hx0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ =
      max (normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a ζ q) * normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a ζ q) 2 ^ 2) ^ 2 := by
    unfold selectedPrimaryBoundSquared
    rw [dif_neg hNoBadBase, dif_pos hExistsSmall2,
      rootTwist_octic_relation S.projectedUnitValuation a ζ hζ ha.eq (coordinate_sup_ne_zero _ a ha.ne) _ _ hExistsSmall2.choose_spec hNoSmall]
  have hBlockExcluded : ¬ IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a ζ q) := fun h => hNoBadBase ⟨q, h⟩
  rw [hxd, hx0, ← derivation_minor_estimate D S.projectedUnitValuation a ζ hζ hD q]
  generalize selectedColumn a ζ q = c at hMatched14 hBadAtD hNoSmall hp hBlockExcluded ⊢
  have hMaxPos7 : maxCoordValuation S.projectedUnitValuation c ≠ 0 := coordinate_sup_ne_zero _ c hMatched14.ne
  have hRatioLt : firstPairMaxRatio (S.w d) c < 1 := lt_of_realPart_lt (by
    rw [realPart_unitA_congr _ _ H, map_one]; simpa using realPart_lt_of_isReal_lt (isReal_unitA _ hDataZ _) isReal_one hNoSmall)
  have hRatioNe14 : firstPairMaxRatio S.projectedUnitValuation c ≠ 0 := by
    unfold firstPairMaxRatio
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _))) hMaxPos7
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hMatched14.ne 0))
  have hMinorNe2 : normalizedBracketSup D S.projectedUnitValuation c ≠ 0 := normalizedMinorSup_ne_zero _ c hMatched14
  have hee : 0 < firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c := zero_lt_iff.mpr (mul_ne_zero hRatioNe14 hMinorNe2)
  have hMulLe33 := valuation_eight_lt_one S.projectedUnitValuation h2
  have hmn0 : firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c ≤ normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 := by
    have := hBlockExcluded; unfold IsAdmissibleBlock at this; rw [if_pos hNoSmall, not_and_or, not_lt, not_lt] at this
    rcases this with h | h
    · exact absurd hp (not_lt.mpr h)
    · exact h
  have e1 := normalized_cubic_minor_perturb_le S.projectedUnitValuation S.δ0 (S.δ d) φ hc c hMaxPos7
  have e2 := normalized_cubic_minor_perturb_le S.projectedUnitValuation (S.δ d) S.δ0 (-φ) hc' c hMaxPos7
  rw [max_eq_left hp.le] at e1 e2
  have hCombLe2 : normalizedCubicMinor D S.projectedUnitValuation (S.δ d) c 2 ≤ firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c := by
    have hr := hBadAtD; unfold IsAdmissibleBlock at hr; rw [if_pos hRatioLt] at hr
    apply realPart_le_imp_le (isReal_generatorRatio _ hDataZ _ _ _) (isReal_mul (isReal_unitA _ hDataZ _) (isReal_normalizedMinorSup _ hDataZ _))
    have := monotone_L hr.2.le
    rwa [realPart_generatorRatio_congr _ _ H, map_mul, realPart_unitA_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, ← map_mul] at this
  have hGeneratorTwoEq : normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 = firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c :=
    le_antisymm (le_trans e2 (max_le hCombLe2 (mul_le_of_le_one_left zero_le hMulLe33.le))) hmn0
  have hmn' : firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c ≤ normalizedCubicMinor D S.projectedUnitValuation (S.δ d) c 2 := by
    rcases le_max_iff.mp (le_trans hmn0 e2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h (mul_lt_of_lt_one_left hee hMulLe33)) (lt_irrefl _)
  rw [hGeneratorTwoEq]
  apply dim_eq_of_realPart_eq
  have hsq : ∀ x y : Γ, max x y ^ 2 = max (x ^ 2) (y ^ 2) := fun x y =>
    (show Monotone (fun t : Γ => t ^ 2) from fun s t h => pow_le_pow_left₀ zero_le h 2).map_max
  have h4 : S.projectedUnitValuation 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hnn := derivation_octic_relation D S.projectedUnitValuation c hMatched14 hNoSmall
  have hpos := minor_valuation_le D S.projectedUnitValuation c
  have hZBound : Z (octicPairingBoundTerm D S.projectedUnitValuation c) :=
    isReal_div (isReal_mul (isReal_pow (isReal_normalizedMinorSup _ hDataZ _) 4) (isReal_pow (isReal_unitB _ hDataZ _) 2))
      (isReal_mul (isReal_pow (isReal_unitA _ hDataZ _) 4) (isReal_max (isReal_unitB _ hDataZ _) (isReal_mul (hDataZ 4) (isReal_pow (isReal_unitA _ hDataZ _) 8))))
  obtain ⟨X, hX⟩ : ∃ X, X = max (normalizedFirstMinor D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ((firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hX]
  have hProductSqLeXSq : (normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 ≤ X ^ 2 := by
    apply pow_le_pow_left₀ zero_le
    rw [hX]
    rcases le_max_iff.mp hnn with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · refine le_max_of_le_right (le_trans (mul_le_mul_left h _) ?_)
      calc firstPairMaxRatio S.projectedUnitValuation c ^ 7 * normalizedBracketSup D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c
          = firstPairMaxRatio S.projectedUnitValuation c ^ 5 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 := by
            rw [mul_pow, show firstPairMaxRatio S.projectedUnitValuation c ^ 7 = firstPairMaxRatio S.projectedUnitValuation c ^ 5 * firstPairMaxRatio S.projectedUnitValuation c ^ 2 by rw [← pow_add],
              sq (normalizedBracketSup D S.projectedUnitValuation c)]
            simp only [mul_assoc]
        _ ≤ 1 * (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 :=
            mul_le_mul_left (pow_le_one₀ zero_le (unitA_le_one _ _)) _
        _ = _ := one_mul _
  have hUnitProductFourthBound : (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 4 ≤ X ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ zero_le (by rw [hX]; exact le_max_right _ _) 2
  have hSqLe : (normalizedFirstMinor D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 ≤ (normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 :=
    pow_le_pow_left₀ zero_le (mul_le_mul_left (dominanceBound_le_withinPair _ _) _) 2
  have hX2 : X ^ 2 = max ((normalizedFirstMinor D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2) ((firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 4) := by
    rw [hX, hsq, ← pow_mul]
  have hStrictTransfer : normalizedOcticDifference S.projectedUnitValuation c < firstPairMaxRatio S.projectedUnitValuation c ^ 8 → normalizedOcticDifference (S.w d) c < firstPairMaxRatio (S.w d) c ^ 8 := fun h =>
    lt_of_realPart_lt (by
      rw [realPart_unitB_congr _ _ H, map_pow, realPart_unitA_congr _ _ H, ← map_pow]
      exact realPart_lt_of_isReal_lt (isReal_unitB _ hDataZ _) (isReal_pow (isReal_unitA _ hDataZ _) 8) h)
  have hFourthOfNotLt : ¬ normalizedOcticDifference S.projectedUnitValuation c < firstPairMaxRatio S.projectedUnitValuation c ^ 8 → octicPairingBoundTerm D S.projectedUnitValuation c = (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 4 :=
    fun h => octic_pairing_bound_term_eq_pow_four D S.projectedUnitValuation c h4 hRatioNe14
      (le_antisymm (unitB_le_one _ _) (not_lt.mp h))
  unfold primaryBoundSquared
  by_cases hOrderLt3 : normalizedOcticDifference (S.w d) c < firstPairMaxRatio (S.w d) c ^ 8
  · rw [if_pos hOrderLt3]
    have hL : L (max (max ((normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2) (octicPairingBoundTerm D (S.w d) c))
        (S.w d (weightedSymbol D (S.δ d) c) ^ 2)) = L (max (max ((normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2)
          (octicPairingBoundTerm D S.projectedUnitValuation c)) (S.projectedUnitValuation (weightedSymbol D (S.δ d) c) ^ 2)) := by
      simp only [realPart_max, map_pow, map_mul, realPart_withinPairMinorSup_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, realPart_ratioBound_congr _ _ H, H]
    rw [hL]
    congr 1
    have hMaxSqLe2 : S.projectedUnitValuation (weightedSymbol D (S.δ d) c) ^ 2 ≤
        max (max ((normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2) (octicPairingBoundTerm D S.projectedUnitValuation c))
          ((firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 4) := by
      have hb := hB (S.w d) (S.δ d) c hTwoLt12 (S.ap d) hMatched14 hBadAtD hRatioLt hOrderLt3
      apply realPart_le_imp_le (isReal_pow (hDataZ _) 2) (isReal_max (isReal_max (isReal_pow (isReal_mul (isReal_withinPairMinorSup _ hDataZ _)
        (isReal_normalizedMinorSup _ hDataZ _)) 2) hZBound) (isReal_pow (isReal_mul (isReal_unitA _ hDataZ _) (isReal_normalizedMinorSup _ hDataZ _)) 4))
      have := monotone_L hb
      simp only [realPart_max, map_pow, map_mul, realPart_withinPairMinorSup_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, realPart_ratioBound_congr _ _ H, realPart_unitA_congr _ _ H,
        H] at this
      simpa only [realPart_max, map_pow, map_mul] using this
    apply le_antisymm
    · exact max_le (max_le hProductSqLeXSq (hpos.trans hUnitProductFourthBound))
        (hMaxSqLe2.trans (max_le (max_le hProductSqLeXSq (hpos.trans hUnitProductFourthBound)) hUnitProductFourthBound))
    · rw [hX2]
      refine max_le (hSqLe.trans (le_trans (le_max_left _ _) (le_max_left _ _))) ?_
      by_cases hNotOrderLt : normalizedOcticDifference S.projectedUnitValuation c < firstPairMaxRatio S.projectedUnitValuation c ^ 8
      · have hRigid6 := algebraMap_root_valuation D S.projectedUnitValuation (S.δ d) c hTransl h2
          (base_valuation_compare S.projectedUnitValuation (S.w d) hDataZ H (S.δ d) (S.ap d)) hMatched14 hNoSmall hp hmn' hNotOrderLt
        refine le_trans ?_ (le_max_right _ _)
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        exact pow_le_pow_left₀ zero_le hRigid6 2
      · rw [← hFourthOfNotLt hNotOrderLt]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [if_neg hOrderLt3]
    have hNotOrderLt : ¬ normalizedOcticDifference S.projectedUnitValuation c < firstPairMaxRatio S.projectedUnitValuation c ^ 8 := fun h => hOrderLt3 (hStrictTransfer h)
    have hL : L (max (max ((normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2) (octicPairingBoundTerm D (S.w d) c)) 0) =
        L (max (max ((normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2) (octicPairingBoundTerm D S.projectedUnitValuation c)) 0) := by
      simp only [realPart_max, map_pow, map_mul, realPart_withinPairMinorSup_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, realPart_ratioBound_congr _ _ H, map_zero]
    rw [hL]
    congr 1
    rw [max_eq_left zero_le, hFourthOfNotLt hNotOrderLt]
    refine le_antisymm (max_le hProductSqLeXSq hUnitProductFourthBound) ?_
    rw [hX2]
    exact max_le (hSqLe.trans (le_max_left _ _)) (le_max_right _ _)


lemma twisted_minor_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a s : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : Function.Surjective π)
    (hs : ∀ i, w (s i) = 1) (hDs : ∀ i, D (s i) = 0) :
    normalizedBracketSup D w (fun i => s i * a (π i)) = normalizedBracketSup D w a := by
  have hnA : maxCoordValuation w (fun i => s i * a (π i)) = maxCoordValuation w a := by
    unfold maxCoordValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [map_mul, hs, one_mul]
        exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
    · exact Finset.sup_le fun i _ => by
        obtain ⟨j, rfl⟩ := hπ i
        have : w (a (π j)) = w (s j * a (π j)) := by rw [map_mul, hs, one_mul]
        rw [this]
        exact Finset.le_sup (f := fun i => w (s i * a (π i))) (Finset.mem_univ j)
  have hMinorEq : ∀ i j, w (derivativeBracket D (fun i => s i * a (π i)) i j) = w (derivativeBracket D a (π i) (π j)) := by
    intro i j
    have e : derivativeBracket D (fun i => s i * a (π i)) i j = s i * s j * derivativeBracket D a (π i) (π j) := by
      simp only [derivativeBracket, Derivation.leibniz, hDs, smul_eq_mul, mul_zero, add_zero]; ring
    rw [e, map_mul, map_mul, hs, hs, one_mul, one_mul]
  unfold normalizedBracketSup
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hMinorEq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      obtain ⟨i, hi⟩ := hπ q.1
      obtain ⟨j, hj⟩ := hπ q.2
      have : w (derivativeBracket D a q.1 q.2) = w (derivativeBracket D (fun i => s i * a (π i)) i j) := by rw [hMinorEq, hi, hj]
      rw [this]
      exact Finset.le_sup
        (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (fun i => s i * a (π i)) q.1 q.2))
        (Finset.mem_univ (i, j))

lemma twisted_generator_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : ∃ (s : Fin 4 → F) (π : Fin 4 → Fin 4), Function.Surjective π ∧
      (∀ i, w (s i) = 1) ∧ (∀ i, D (s i) = 0) ∧ selectedColumn a ζ q = fun i => s i * a (π i) := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hu : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by intro i; fin_cases i <;> simp [h1]
  have hd : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by intro i; fin_cases i <;> simp [hD]
  have hu1 : ∀ i, w (![(1 : F), 1, 1, 1] i) = 1 := by intro i; fin_cases i <;> simp
  have hConstDeriv : ∀ i, D (![(1 : F), 1, 1, 1] i) = 0 := by intro i; fin_cases i <;> simp
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨_, ![0, 1, 2, 3], by decide, hu1, hConstDeriv, by
      funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨_, ![2, 3, 0, 1], by decide, hu1, hConstDeriv, by
      funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨_, ![0, 2, 1, 3], by decide, hu1, hConstDeriv, by
      funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨_, ![1, 3, 0, 2], by decide, hu1, hConstDeriv, by
      funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨_, ![0, 3, 2, 1], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨_, ![2, 1, 0, 3], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩

lemma twisted_unit_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a ζ q) = normalizedBracketSup D w a := by
  obtain ⟨s, π, hπ, hs, hDs, e⟩ := twisted_generator_bound (D := D) w a ζ hζ hD q
  rw [e]; exact twisted_minor_bound w a s π hπ hs hDs

lemma approx_sub_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hAdd2 := hap.add
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at hAdd2 hmul
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    rw [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by simp, Valuation.map_neg] at this
    simpa using this
  have hDeltaNegLe2 : w (δ (-1)) ≤ w 2 := by
    have := hAdd2 1 (-1)
    rw [show δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) by simp [d0]; ring,
      Valuation.map_neg] at this
    simp only [map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = (δ 1 + δ (-1)) + -(δ 1) := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le this (by rw [Valuation.map_neg]; exact d1))
  have ind : ∀ n : ℕ, w (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ) ≤ w 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := hmul (ζ ^ (n + 1)) ζ
      rw [map_pow, h1, one_pow, one_mul, mul_one] at hm
      rw [pow_succ ζ (n + 1)]
      calc w (δ (ζ ^ (n + 1) * ζ) - (((n + 1 : ℕ) : F) + 1) * ζ ^ (n + 1) * δ ζ)
          = w ((δ (ζ ^ (n + 1) * ζ) - ζ ^ (n + 1) * δ ζ - ζ * δ (ζ ^ (n + 1))) +
              ζ * (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ)) := by
            congr 1; push_cast; ring
        _ ≤ w 2 := by
            refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
            rw [map_mul, h1, one_mul]; exact ih
  have h7 := ind 7
  rw [hζ] at h7
  have hMulLe33 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) + -(δ (-1) - ((7 : ℕ) + 1) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hDeltaNegLe2 (by rw [Valuation.map_neg]; exact h7))
  rw [map_mul, map_mul, map_pow, h1, one_pow, mul_one, valuation_eight_eq] at hMulLe33
  by_cases hTwoNe12 : w 2 = 0
  · have : w 4 = 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul, hTwoNe12, zero_mul]
    rw [map_mul, this, zero_mul]; exact zero_le
  · rw [map_mul, ← div_self hTwoNe12, le_div_iff₀ (zero_lt_iff.mpr hTwoNe12)]
    calc w 4 * w (δ ζ) * w 2 = w 4 * w 2 * w (δ ζ) := by ac_rfl
      _ ≤ w 2 := hMulLe33

lemma approx_small_two_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  rw [h1, one_mul] at hm
  have h4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left zero_le h2.le
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le (approx_sub_bound w δ hap ζ hζ)

lemma shifted_generator_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    scaledDeletedRowMinor D δ (reorderCoordinates ζ 1 a) k = scaledDeletedRowMinor D δ a (![0, 2, 1, 3] k) ∨
      scaledDeletedRowMinor D δ (reorderCoordinates ζ 1 a) k = -scaledDeletedRowMinor D δ a (![0, 2, 1, 3] k) := by
  fin_cases k
  · right; simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove]; ring
  · left; simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove]
  · left; simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove]
  · right; simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove]; ring

lemma shifted_minor_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) k = ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaledDeletedRowMinor D δ a (![0, 3, 2, 1] k) +
      4 * deletedRowDerivativeMinor D (reorderCoordinates ζ 2 a) (fun j => δ (reorderCoordinates ζ 2 a j) -
        ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by
  fin_cases k <;>
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove, Derivation.leibniz, hD] <;> ring

lemma defect_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordValuation w a ≠ 0) :
    normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (reorderCoordinates ζ 2 a)) (normalizedBracketSup D w a) := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hch : reorderCoordinates ζ 2 a = selectedColumn a ζ (2, false) := by simp [selectedColumn, homogeneous_vanish_of_generic]
  have hnc : maxCoordValuation w (reorderCoordinates ζ 2 a) = maxCoordValuation w a := by rw [hch]; exact coordinate_sup_select_coordinate_block w a ζ hζ _
  have hep : normalizedBracketSup D w (reorderCoordinates ζ 2 a) = normalizedBracketSup D w a := by rw [hch]; exact twisted_unit_bound w a ζ hζ hD _
  have hNormNe2 : maxCoordValuation w (reorderCoordinates ζ 2 a) ≠ 0 := by rw [hnc]; exact hn
  have hE : ∀ j, w (4 * (δ (reorderCoordinates ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j)) ≤ maxCoordValuation w a := by
    intro j
    fin_cases j
    · simp [reorderCoordinates]
    · simp only [reorderCoordinates]
      simp only [Fin.isValue, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact le_trans (approx_small_two_bound w δ h2 hap ζ hζ _) (coordinate_le_sup2 w a 3)
    · simp [reorderCoordinates]
    · simp only [reorderCoordinates]
      simp only [Fin.isValue, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_two]
      exact le_trans (approx_small_two_bound w δ h2 hap ζ hζ _) (coordinate_le_sup2 w a 1)
  have hM : ∀ k, w (4 * deletedRowDerivativeMinor D (reorderCoordinates ζ 2 a) (fun j => δ (reorderCoordinates ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by
    intro k
    set E := fun j => δ (reorderCoordinates ζ 2 a j) - ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j
    have hb : ∀ j i l, w ((4 * E j) * derivativeBracket D (reorderCoordinates ζ 2 a) i l) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by
      intro j i l
      rw [map_mul]
      calc _ ≤ maxCoordValuation w a * (normalizedBracketSup D w (reorderCoordinates ζ 2 a) * maxCoordValuation w (reorderCoordinates ζ 2 a) ^ 2) :=
            mul_le_mul' (hE j) (minor_le_normalized_bound_mul_sq2 w _ hNormNe2 i l)
        _ = normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by rw [hep, hnc, pow_succ' _ 2]; ac_rfl
    rw [cofactor_expansion]
    have e : 4 * (E (k.succAbove 0) * derivativeBracket D (reorderCoordinates ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        E (k.succAbove 1) * derivativeBracket D (reorderCoordinates ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        E (k.succAbove 2) * derivativeBracket D (reorderCoordinates ζ 2 a) (k.succAbove 0) (k.succAbove 1)) =
        (4 * E (k.succAbove 0)) * derivativeBracket D (reorderCoordinates ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        (4 * E (k.succAbove 1)) * derivativeBracket D (reorderCoordinates ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        (4 * E (k.succAbove 2)) * derivativeBracket D (reorderCoordinates ζ 2 a) (k.succAbove 0) (k.succAbove 1) := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)
  have hk : ∀ k, normalizedCubicMinor D w δ a (![0, 3, 2, 1] k) ≤ max (normalizedCubicMinor D w δ (reorderCoordinates ζ 2 a) k) (normalizedBracketSup D w a) := by
    intro k
    unfold normalizedCubicMinor
    rw [hnc]
    apply div_le_max_div_of_le_max (pow_ne_zero 3 hn)
    have e := shifted_minor_eq (D := D) δ a ζ hD k
    have hu : w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k) = 1 := by
      fin_cases k <;> simp [h1]
    have e' : ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaledDeletedRowMinor D δ a (![0, 3, 2, 1] k) =
        scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) k - 4 * deletedRowDerivativeMinor D (reorderCoordinates ζ 2 a) (fun j => δ (reorderCoordinates ζ 2 a j) -
          ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by rw [e]; ring
    calc w (scaledDeletedRowMinor D δ a (![0, 3, 2, 1] k))
        = w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaledDeletedRowMinor D δ a (![0, 3, 2, 1] k)) := by
          rw [map_mul, hu, one_mul]
      _ ≤ _ := by rw [e']; exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl (hM k))
  refine Finset.sup_le fun l _ => ?_
  have hl : l = (![0, 3, 2, 1] : Fin 4 → Fin 4) (![0, 3, 2, 1] l) := by fin_cases l <;> rfl
  rw [hl]
  exact le_trans (hk _) (max_le_max (generatorRatio_le w δ _ _) le_rfl)

lemma defect_ratio_lower {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordValuation w a ≠ 0) (q : Fin 3 × Bool) :
    normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (selectedColumn a ζ q)) (normalizedBracketSup D w a) := by
  obtain ⟨i, s⟩ := q
  have hs : normalizedCubicMinorSup D w δ (selectedColumn a ζ (i, s)) = normalizedCubicMinorSup D w δ (reorderCoordinates ζ i a) := by
    cases s
    · simp [selectedColumn, homogeneous_vanish_of_generic]
    · simp only [selectedColumn, homogeneous_vanish_of_generic, if_true]; exact generatorSup_swap_pairs w δ _
  rw [hs]
  fin_cases i
  · exact le_max_of_le_left (le_of_eq (by simp [reorderCoordinates]))
  · change normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (reorderCoordinates ζ 1 a)) (normalizedBracketSup D w a)
    refine le_max_of_le_left (le_of_eq ?_)
    have hnc : maxCoordValuation w (reorderCoordinates ζ 1 a) = maxCoordValuation w a := by
      have : reorderCoordinates ζ 1 a = selectedColumn a ζ (1, false) := by simp [selectedColumn, homogeneous_vanish_of_generic]
      rw [this]; exact coordinate_sup_select_coordinate_block w a ζ hζ _
    have hk : ∀ k, normalizedCubicMinor D w δ (reorderCoordinates ζ 1 a) k = normalizedCubicMinor D w δ a (![0, 2, 1, 3] k) := by
      intro k
      unfold normalizedCubicMinor
      rw [hnc]
      rcases shifted_generator_eq (D := D) δ a ζ k with e | e <;> rw [e]
      rw [Valuation.map_neg]
    unfold normalizedCubicMinorSup
    apply le_antisymm
    · exact Finset.sup_le fun l _ => by
        have hl : l = (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] l) := by
          fin_cases l <;> rfl
        rw [hl, ← hk]; exact generatorRatio_le w δ _ _
    · exact Finset.sup_le fun k _ => by rw [hk]; exact generatorRatio_le w δ _ _
  · exact defect_ratio_bound w δ h2 hap a ζ hζ hD hn

lemma constant_coeff_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c e : Fin 4 → F)
    (h1 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0)
    (h2 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * deletedRowDerivativeMinor D c e 2 + c 2 ^ 7 * deletedRowDerivativeMinor D c e 0 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * derivativeBracket D c 1 3 ∧
      c 1 ^ 7 * deletedRowDerivativeMinor D c e 2 + c 2 ^ 7 * deletedRowDerivativeMinor D c e 1 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * derivativeBracket D c 0 3 ∧
      c 3 ^ 7 * deletedRowDerivativeMinor D c e 2 - c 2 ^ 7 * deletedRowDerivativeMinor D c e 3 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * derivativeBracket D c 0 1 := by
  simp only [deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket]
  simp [Fin.succAbove]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (D (c 1) * e 3 - D (c 3) * e 1) * h1 - (c 1 * e 3 - c 3 * e 1) * h2
  · linear_combination (D (c 0) * e 3 - D (c 3) * e 0) * h1 - (c 0 * e 3 - c 3 * e 0) * h2
  · linear_combination (D (c 0) * e 1 - D (c 1) * e 0) * h1 - (c 0 * e 1 - c 1 * e 0) * h2

lemma coordinate_pow_le {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (i : Fin 4)
    (n : ℕ) : w (c i ^ n) ≤ maxCoordValuation w c ^ n := by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le (coordinate_le_sup2 w c i) n

lemma coordinate_sum_small {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c : Fin 4 → F)
    (hn : maxCoordValuation w c ≠ 0) (i j : Fin 4) (hb : w (c i ^ 8 - c j ^ 8) < maxCoordValuation w c ^ 8) :
    w (c i ^ 4 - c j ^ 4) < maxCoordValuation w c ^ 4 := by
  have hP : w (c i ^ 4 - c j ^ 4) ≤ maxCoordValuation w c ^ 4 :=
    Valuation.map_sub_le _ (coordinate_pow_le w c i 4) (coordinate_pow_le w c j 4)
  refine lt_of_le_of_ne hP fun hE => ?_
  have h4 : 0 < maxCoordValuation w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hs : w (2 * c j ^ 4) < w (c i ^ 4 - c j ^ 4) := by
    rw [hE, map_mul]
    calc w 2 * w (c j ^ 4) ≤ w 2 * maxCoordValuation w c ^ 4 := mul_le_mul_right (coordinate_pow_le w c j 4) _
      _ < 1 * maxCoordValuation w c ^ 4 := mul_lt_mul_of_pos_right h2 h4
      _ = maxCoordValuation w c ^ 4 := one_mul _
  have e : c i ^ 8 - c j ^ 8 = (c i ^ 4 - c j ^ 4) * ((c i ^ 4 - c j ^ 4) + 2 * c j ^ 4) := by
    ring
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hs, hE, ← pow_add] at hb
  exact lt_irrefl _ hb

lemma algClosed_root_twist {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hTransl : DyadicOcticApproximationBounds) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hc : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hn : maxCoordValuation w c ≠ 0) :
    w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
        ≤ maxCoordValuation w c ^ 8 ∧
      (w (c 0 ^ 8 - c 1 ^ 8) < maxCoordValuation w c ^ 8 →
        w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
          < maxCoordValuation w c ^ 8) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (hTransl K F w δ h2 hap).1 c hc
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set tSum := c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4
  have key : tSum ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) + tSum * c 3 ^ 4 := by
    simp only [tSum]; linear_combination (-1 / 2 : F) * hc
  have hS : tSum = (c 0 ^ 4 - c 1 ^ 4) - (c 2 ^ 4 - c 3 ^ 4) := by simp only [tSum]; ring
  have hMulLe33 : 0 < maxCoordValuation w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hR' : w (T + tSum ^ 2 / 2) < maxCoordValuation w c ^ 8 :=
    lt_of_le_of_lt hR (lt_of_lt_of_eq (mul_lt_mul_of_pos_right h2 hMulLe33) (one_mul _))
  have hT : w T ≤ max (w (T + tSum ^ 2 / 2)) (w (tSum ^ 2 / 2)) := by
    calc w T = w ((T + tSum ^ 2 / 2) - tSum ^ 2 / 2) := by rw [add_sub_cancel_right]
      _ ≤ _ := Valuation.map_sub _ _ _
  have hFourSubUnit : ∀ i, w (c i ^ 4) ≤ maxCoordValuation w c ^ 4 := fun i => coordinate_pow_le w c i 4
  have hEightSplit : maxCoordValuation w c ^ 8 = maxCoordValuation w c ^ 4 * maxCoordValuation w c ^ 4 := by rw [← pow_add]
  have hPR : ∀ x y : F, w x ≤ maxCoordValuation w c ^ 4 → w y ≤ maxCoordValuation w c ^ 4 →
      w (x * y + tSum * c 3 ^ 4) ≤ max (w x) (w tSum) * maxCoordValuation w c ^ 4 := by
    intro x y hx hy
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) hy
    · exact mul_le_mul' (le_max_right _ _) (hFourSubUnit 3)
  have hP1 : w (c 0 ^ 4 - c 1 ^ 4) ≤ maxCoordValuation w c ^ 4 := Valuation.map_sub_le _ (hFourSubUnit 0) (hFourSubUnit 1)
  have hP2 : w (c 0 ^ 4 - c 2 ^ 4) ≤ maxCoordValuation w c ^ 4 := Valuation.map_sub_le _ (hFourSubUnit 0) (hFourSubUnit 2)
  have hQ : w (c 2 ^ 4 - c 3 ^ 4) ≤ maxCoordValuation w c ^ 4 := Valuation.map_sub_le _ (hFourSubUnit 2) (hFourSubUnit 3)
  have hValTLe : w tSum ≤ max (w (c 0 ^ 4 - c 1 ^ 4)) (w (c 2 ^ 4 - c 3 ^ 4)) := by
    rw [hS]; exact Valuation.map_sub _ _ _
  constructor
  · refine le_trans hT (max_le hR'.le ?_)
    rw [key, hEightSplit]
    exact le_trans (hPR _ _ hP1 hP2)
      (mul_le_mul_left (max_le hP1 (le_trans hValTLe (max_le hP1 hQ))) _)
  · intro hb
    have hb' : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordValuation w c ^ 8 := by
      have : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hc
      rwa [this]
    have l1 := coordinate_sum_small w h2 c hn 0 1 hb
    have hPair23 := coordinate_sum_small w h2 c hn 2 3 hb'
    refine lt_of_le_of_lt hT (max_lt hR' ?_)
    rw [key, hEightSplit]
    have h4 : 0 < maxCoordValuation w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
    exact lt_of_le_of_lt (hPR _ _ hP1 hP2)
      (mul_lt_mul_of_pos_right (max_lt l1 (lt_of_le_of_lt hValTLe (max_lt l1 hPair23))) h4)

lemma val_le_max_of_add_or_sub_eq {F : Type} [Field F] (w : Valuation F Γ) (A B C : F)
    (h : A + B = C ∨ A - B = C) : w B ≤ max (w C) (w A) := by
  rcases h with h | h
  · have e : B = C - A := by rw [← h]; ring
    rw [e]; exact Valuation.map_sub _ _ _
  · have e : B = A - C := by rw [← h]; ring
    rw [e, max_comm]; exact Valuation.map_sub _ _ _

lemma algClosed_eighth_root {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (hTransl : DyadicOcticApproximationBounds) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hcTwo : w (c 2) = maxCoordValuation w c)
    (hlt : normalizedBracketSup D w c < normalizedCubicMinorSup D w δ c ∨ (normalizedOcticDifference w c < 1 ∧ normalizedBracketSup D w c ≤ normalizedCubicMinorSup D w δ c)) :
    normalizedCubicMinorSup D w δ c ≤ normalizedCubicMinor D w δ c 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hs.ne
  have hFermatEq : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0 := by
    linear_combination hs.eq
  have hDerivSum : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    linear_combination e
  have hI := constant_coeff_derivation_bound (D := D) c (δ ∘ c) hFermatEq hDerivSum
  simp only [Function.comp_apply] at hI
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with hTDef
  have hF := algClosed_root_twist (K := K) hTransl w δ h2 hap c hs.eq hn
  have i0 : c 0 ^ 7 * scaledDeletedRowMinor D δ c 2 + c 2 ^ 7 * scaledDeletedRowMinor D δ c 0 = T * derivativeBracket D c 1 3 := by
    simp only [scaledDeletedRowMinor, hTDef]; linear_combination 4 * hI.1
  have hComb03 : c 1 ^ 7 * scaledDeletedRowMinor D δ c 2 + c 2 ^ 7 * scaledDeletedRowMinor D δ c 1 = T * derivativeBracket D c 0 3 := by
    simp only [scaledDeletedRowMinor, hTDef]; linear_combination 4 * hI.2.1
  have hComb01 : c 3 ^ 7 * scaledDeletedRowMinor D δ c 2 - c 2 ^ 7 * scaledDeletedRowMinor D δ c 3 = T * derivativeBracket D c 0 1 := by
    simp only [scaledDeletedRowMinor, hTDef]; linear_combination 4 * hI.2.2
  obtain ⟨maxIdx, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (normalizedCubicMinor D w δ c)
  have hjm : normalizedCubicMinorSup D w δ c = normalizedCubicMinor D w δ c maxIdx := hk
  by_contra hStrict
  rw [not_le] at hStrict
  have h3 : 0 < maxCoordValuation w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h7 : 0 < maxCoordValuation w c ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hValEq61 : 0 < maxCoordValuation w c ^ 10 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hmi : ∀ k, w (scaledDeletedRowMinor D δ c k) = normalizedCubicMinor D w δ c k * maxCoordValuation w c ^ 3 := fun k => by
    unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hSevenThree : ∀ x : Γ, maxCoordValuation w c ^ 7 * (x * maxCoordValuation w c ^ 3) = x * maxCoordValuation w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have hEightTwo : ∀ x : Γ, maxCoordValuation w c ^ 8 * (x * maxCoordValuation w c ^ 2) = x * maxCoordValuation w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have t1 : ∀ i j, w (T * derivativeBracket D c i j) < normalizedCubicMinorSup D w δ c * maxCoordValuation w c ^ 10 := by
    intro i j
    rw [map_mul]
    have hp := minor_le_normalized_bound_mul_sq2 (D := D) w c hn i j
    rcases hlt with hA | ⟨hb, hB⟩
    · calc w T * w (derivativeBracket D c i j) ≤ maxCoordValuation w c ^ 8 * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) := mul_le_mul' hF.1 hp
        _ = normalizedBracketSup D w c * maxCoordValuation w c ^ 10 := hEightTwo _
        _ < normalizedCubicMinorSup D w δ c * maxCoordValuation w c ^ 10 := mul_lt_mul_of_pos_right hA hValEq61
    · have hb' : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordValuation w c ^ 8 := by
        unfold normalizedOcticDifference octicDifference at hb
        rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at hb
      have hep : 0 < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (normalizedMinorSup_ne_zero w c hs) (pow_ne_zero _ hn))
      calc w T * w (derivativeBracket D c i j) ≤ w T * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) := mul_le_mul_right hp _
        _ < maxCoordValuation w c ^ 8 * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) := mul_lt_mul_of_pos_right (hF.2 hb') hep
        _ = normalizedBracketSup D w c * maxCoordValuation w c ^ 10 := hEightTwo _
        _ ≤ normalizedCubicMinorSup D w δ c * maxCoordValuation w c ^ 10 := mul_le_mul_left hB _
  have t2 : ∀ k, w (c k ^ 7 * scaledDeletedRowMinor D δ c 2) < normalizedCubicMinorSup D w δ c * maxCoordValuation w c ^ 10 := by
    intro k
    rw [map_mul, map_pow, hmi]
    calc w (c k) ^ 7 * (normalizedCubicMinor D w δ c 2 * maxCoordValuation w c ^ 3)
        ≤ maxCoordValuation w c ^ 7 * (normalizedCubicMinor D w δ c 2 * maxCoordValuation w c ^ 3) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le (coordinate_le_sup2 w c k) 7) _
      _ = normalizedCubicMinor D w δ c 2 * maxCoordValuation w c ^ 10 := hSevenThree _
      _ < normalizedCubicMinorSup D w δ c * maxCoordValuation w c ^ 10 := mul_lt_mul_of_pos_right hStrict hValEq61
  have hValEq : w (c 2 ^ 7 * scaledDeletedRowMinor D δ c maxIdx) = normalizedCubicMinorSup D w δ c * maxCoordValuation w c ^ 10 := by
    rw [map_mul, map_pow, hcTwo, hmi, ← hjm, hSevenThree]
  have fin : ∀ k i j, (c k ^ 7 * scaledDeletedRowMinor D δ c 2 + c 2 ^ 7 * scaledDeletedRowMinor D δ c maxIdx = T * derivativeBracket D c i j ∨
      c k ^ 7 * scaledDeletedRowMinor D δ c 2 - c 2 ^ 7 * scaledDeletedRowMinor D δ c maxIdx = T * derivativeBracket D c i j) → False := by
    intro k i j h
    have := val_le_max_of_add_or_sub_eq w _ _ _ h
    rw [hValEq] at this
    exact absurd this (not_le.mpr (max_lt (t1 i j) (t2 k)))
  fin_cases maxIdx
  · exact fin 0 1 3 (Or.inl i0)
  · exact fin 1 0 3 (Or.inl hComb03)
  · exact absurd hjm (ne_of_gt hStrict)
  · exact fin 3 0 1 (Or.inr hComb01)

lemma eq_of_le_of_realPart_eq {x y : Γ} (hx : Z x) (hy : Z y) (h : x ≤ y) (hL : L x = L y) : x = y := by
  rcases h.lt_or_eq with h | h
  · exact absurd hL (ne_of_lt (realPart_lt_of_isReal_lt hx hy h))
  · exact h

lemma defect_dominance_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) : normalizedBracketPairMax D w c ≤ normalizedBracketSup D w c := by
  unfold normalizedBracketPairMax normalizedBracketSup
  exact div_le_div_right_of_le (max_le
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (2, 3))))

lemma coordinate_normalized_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hn : maxCoordValuation w c ≠ 0) : normalizedOcticDifference w c ≤ 1 := by
  unfold normalizedOcticDifference octicDifference
  rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ maxCoordValuation w c ^ 8 := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (coordinate_le_sup2 w c 0) 8)
        (pow_le_pow_left₀ zero_le (coordinate_le_sup2 w c 1) 8)

def IsolatedCaseReduction : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
  (q : Fin 3 × Bool), z ^ 8 = -1 → NondegenerateSolution D a → DyadicOcticApproximationBounds → Choice →
  (¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) →
  IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) →
  firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) = 1 → firstPairMaxRatio S.projectedUnitValuation (swapPairs3 (selectedColumn a (algebraMap K F z) q)) = 1 →
  firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 →
  normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 →
  normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) →
  normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) 2 = normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) →
  normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) = normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) →
  realPart (normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 4) ≤
    realPart (S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q)) ^ 2)

theorem isolated_case_of_reduction (hMain42 : IsolatedCaseReduction) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hTransl : DyadicOcticApproximationBounds) (hChoiceAx : Choice)
    (hNoBadBase : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hBadAtD : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsApproximateDerivation2 2 w δ → NondegenerateSolution D c →
      IsAdmissibleBlock D w δ c → firstPairMaxRatio w c < 1 → normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8 →
      w (weightedSymbol D δ c) ^ 2 ≤
        max (max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c)) ((firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 4))
    (hNoSmall : ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (hRatioLt6 : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) =
      size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hTwoLt12 : S.w d 2 < 1 := lt_of_realPart_lt (by
    rw [H, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.projectedUnitValuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : ∀ q, NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := fun q =>
    (hChoiceAx K F D S.projectedUnitValuation S.δ0 a _ h2 S.generatorPencil2 hζ ha q).1
  have hna : maxCoordValuation S.projectedUnitValuation a ≠ 0 := coordinate_sup_ne_zero _ a ha.ne
  have hTorsionBound2 : ∀ q', firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q') < 1 →
      firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q') < 1 := fun q' h =>
    lt_of_realPart_lt (by rw [realPart_unitA_congr _ _ H, map_one]; simpa using realPart_lt_of_isReal_lt (isReal_unitA _ hDataZ _) isReal_one h)
  have hExistsSmall2 : ¬ ∃ q', firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', h'⟩
    have e := rootTwist_octic_relation (S.w d) a _ hζ ha.eq (coordinate_sup_ne_zero _ a ha.ne) q' q (hTorsionBound2 q' h') hRatioLt6
    subst e; exact hNoSmall h'
  have hxd : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) =
      primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) :=
    (((hChoiceAx K F D (S.w d) (S.δ d) a _ hTwoLt12 (S.ap d) hζ ha) q).2 hBadAtD).1
  have hx0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    unfold selectedPrimaryBoundSquared; rw [dif_neg hNoBadBase, dif_neg hExistsSmall2]
  have hReducedBlockUnit : firstPairMaxRatio S.projectedUnitValuation (swapPairs3 (selectedColumn a (algebraMap K F z) q)) = 1 := by
    by_contra hx
    have hx' : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (q.1, !q.2)) < 1 := by
      rw [selectCoordinateBlock_flip]; exact lt_of_le_of_ne (unitA_le_one _ _) hx
    have e := rootTwist_octic_relation (S.w d) a _ hζ ha.eq (coordinate_sup_ne_zero _ a ha.ne) _ q (hTorsionBound2 _ hx') hRatioLt6
    have e2 := congrArg Prod.snd e
    simp at e2
  set c := selectedColumn a (algebraMap K F z) q with hcDef15
  have hReducedUnit : firstPairMaxRatio S.projectedUnitValuation (swapPairs3 c) = 1 := hReducedBlockUnit
  have hMatched14 : NondegenerateSolution D c := hs q
  have hnc : maxCoordValuation S.projectedUnitValuation c ≠ 0 := coordinate_sup_ne_zero _ c hMatched14.ne
  have hNormNe : maxCoordValuation (S.w d) c ≠ 0 := coordinate_sup_ne_zero _ c hMatched14.ne
  have hRatioOne4 : firstPairMaxRatio S.projectedUnitValuation c = 1 := le_antisymm (unitA_le_one _ _) (not_lt.mp hNoSmall)
  have hNotAll : ¬ (normalizedOcticDifference S.projectedUnitValuation c < 1 ∧ normalizedBracketPairMax D S.projectedUnitValuation c < normalizedBracketSup D S.projectedUnitValuation c ∧ normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c < normalizedBracketSup D S.projectedUnitValuation c) := by
    rintro ⟨r1, r2, hQuotLe4⟩
    apply hNoBadBase
    refine ⟨q, ?_⟩
    unfold IsAdmissibleBlock; rw [if_neg hNoSmall]; exact ⟨hReducedUnit, r1, r2, hQuotLe4⟩
  have hNumEq : normalizedCubicMinor D (S.w d) (S.δ d) c 2 < firstPairMaxRatio (S.w d) c * normalizedBracketSup D (S.w d) c := by
    have := hBadAtD; unfold IsAdmissibleBlock at this; rw [if_pos hRatioLt6] at this; exact this.2
  have hcTwo : S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c := by
    have hd : S.w d (c 2) = maxCoordValuation (S.w d) c := by
      have hlt := hRatioLt6
      unfold firstPairMaxRatio at hlt
      rw [div_lt_one₀ (zero_lt_iff.mpr hNormNe), max_lt_iff] at hlt
      by_contra hNonzero
      exact not_three_coordinates_lt_sup (S.w d) c hMatched14.eq hNormNe 0 1 2 (by decide) (by decide) (by decide) hlt.1 hlt.2
        (lt_of_le_of_ne (coordinate_le_sup2 _ c 2) hNonzero)
    apply eq_of_le_of_realPart_eq (hDataZ _) (isReal_coordinateSup _ hDataZ c) (coordinate_le_sup2 _ c 2)
    rw [← H, hd]; exact realPart_coordinateSup_congr _ _ H c
  have hMinorEq2 : ∀ w : Valuation F Γ, normalizedBracketSup D w c = normalizedBracketSup D w a := fun w =>
    twisted_unit_bound w a _ hζ hD q
  have hMulLe33 := valuation_eight_lt_one S.projectedUnitValuation h2
  have hBaseDefectEq : 0 < normalizedBracketSup D S.projectedUnitValuation c := zero_lt_iff.mpr (normalizedMinorSup_ne_zero _ c hMatched14)
  have hStrictLt4 : S.projectedUnitValuation 8 * max (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) (normalizedFirstMinor D S.projectedUnitValuation c) < normalizedBracketSup D S.projectedUnitValuation c := by
    refine lt_of_le_of_lt (mul_le_mul_right (max_le
      (mul_le_of_le_one_left zero_le (unitA_le_one _ _))
      (le_trans (dominanceBound_le_withinPair _ c) (defect_dominance_bound _ c))) _) (mul_lt_of_lt_one_left hBaseDefectEq hMulLe33)
  have hmn : ∀ x, x ≤ normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 → normalizedBracketSup D S.projectedUnitValuation c ≤ x → x ≤ normalizedCubicMinor D S.projectedUnitValuation (S.δ d) c 2 := by
    intro x hx hex
    have e := normalized_cubic_minor_perturb_le S.projectedUnitValuation (S.δ d) S.δ0 (-φ) hc' c hnc
    rcases le_max_iff.mp (le_trans hx e) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt (le_trans hex h) hStrictLt4) (lt_irrefl _)
  have hGeneratorLogLe : L (normalizedCubicMinor D S.projectedUnitValuation (S.δ d) c 2) ≤ L (normalizedBracketSup D S.projectedUnitValuation c) := by
    rw [← realPart_generatorRatio_congr S.projectedUnitValuation (S.w d) H, ← realPart_normalizedMinorSup_congr S.projectedUnitValuation (S.w d) H]
    exact monotone_L (le_trans hNumEq.le (mul_le_of_le_one_left zero_le (unitA_le_one _ _)))
  have hCvarLe : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c ≤ normalizedBracketSup D S.projectedUnitValuation c := by
    by_contra hlt
    push_neg at hlt
    have hm := algClosed_eighth_root hTransl S.projectedUnitValuation S.δ0 h2 S.generatorPencil2 c hMatched14 hcTwo (Or.inl hlt)
    have h1 := hmn _ hm hlt.le
    have h3 : L (normalizedBracketSup D S.projectedUnitValuation c) < L (normalizedCubicMinor D S.projectedUnitValuation (S.δ d) c 2) :=
      realPart_lt_of_isReal_lt (isReal_normalizedMinorSup _ hDataZ c) (isReal_generatorRatio _ hDataZ _ c 2) (lt_of_lt_of_le hlt h1)
    exact absurd hGeneratorLogLe (not_le.mpr h3)
  have hCvarLeA2 : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    have := defect_ratio_lower S.projectedUnitValuation S.δ0 h2 S.generatorPencil2 a _ hζ hD hna q
    refine le_trans this (max_le ?_ le_rfl)
    rw [← hMinorEq2 S.projectedUnitValuation]; exact hCvarLe
  have hOLeOne : normalizedOcticDifference S.projectedUnitValuation c ≤ 1 := coordinate_normalized_bound _ c hnc
  have hNotOrderLt : normalizedOcticDifference S.projectedUnitValuation c ≠ 0 := by
    unfold normalizedOcticDifference octicDifference
    exact div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hMatched14.off.1))
      (pow_ne_zero _ hnc)
  have h4 : S.projectedUnitValuation 4 ≤ 1 := by
    have hApprox73 : (4 : F) = 2 * 2 := by norm_num
    rw [hApprox73, map_mul]; exact mul_le_one' h2.le h2.le
  have hFourthTerm : octicPairingBoundTerm D S.projectedUnitValuation c ≤ normalizedBracketSup D S.projectedUnitValuation c ^ 4 := by
    unfold octicPairingBoundTerm
    rw [hRatioOne4, one_pow, one_pow, one_mul, mul_one,
      div_le_iff₀ (lt_of_lt_of_le (zero_lt_iff.mpr hNotOrderLt) (le_max_left _ _))]
    calc normalizedBracketSup D S.projectedUnitValuation c ^ 4 * normalizedOcticDifference S.projectedUnitValuation c ^ 2 ≤ normalizedBracketSup D S.projectedUnitValuation c ^ 4 * normalizedOcticDifference S.projectedUnitValuation c :=
          mul_le_mul_right (by rw [sq]; exact mul_le_of_le_one_left zero_le hOLeOne) _
      _ ≤ normalizedBracketSup D S.projectedUnitValuation c ^ 4 * max (normalizedOcticDifference S.projectedUnitValuation c) (S.projectedUnitValuation 4) := mul_le_mul_right (le_max_left _ _) _
  have hT : L (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) = L (normalizedBracketSup D S.projectedUnitValuation c ^ 4) := by
    rw [hx0, max_eq_left hCvarLeA2, hMinorEq2]
  apply dim_eq_of_realPart_eq
  rw [hxd, hT]
  have hLogLe82 : L ((normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2) ≤ L (primaryBoundSquared D (S.w d) (S.δ d) c) :=
    monotone_L (le_trans (le_max_left _ _) (le_max_left _ _))
  have hz2 : L (octicPairingBoundTerm D (S.w d) c) ≤ L (primaryBoundSquared D (S.w d) (S.δ d) c) :=
    monotone_L (le_trans (le_max_right _ _) (le_max_left _ _))
  have hLogEq : L (normalizedBracketSup D S.projectedUnitValuation c ^ 4) = L (normalizedBracketSup D (S.w d) c ^ 4) := by
    rw [map_pow, map_pow, realPart_normalizedMinorSup_congr S.projectedUnitValuation (S.w d) H]
  apply le_antisymm
  · have e1 : L ((normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2) ≤ L (normalizedBracketSup D S.projectedUnitValuation c ^ 4) := by
      rw [hLogEq]; apply monotone_L
      calc (normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2 ≤ (normalizedBracketSup D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2 :=
            pow_le_pow_left₀ zero_le (mul_le_mul_left (defect_dominance_bound _ c) _) 2
        _ = normalizedBracketSup D (S.w d) c ^ 4 := by rw [← sq, ← pow_mul]
    have e2 : L (octicPairingBoundTerm D (S.w d) c) ≤ L (normalizedBracketSup D S.projectedUnitValuation c ^ 4) := by
      rw [realPart_ratioBound_congr S.projectedUnitValuation (S.w d) H]; exact monotone_L hFourthTerm
    have hValFactor : L ((firstPairMaxRatio (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 4) ≤ L (normalizedBracketSup D S.projectedUnitValuation c ^ 4) := by
      rw [hLogEq]; apply monotone_L
      exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le (unitA_le_one _ _)) 4
    unfold primaryBoundSquared
    rw [realPart_max, realPart_max]
    refine max_le (max_le e1 e2) ?_
    split_ifs with hOrderLt3
    · have hb := hB (S.w d) (S.δ d) c hTwoLt12 (S.ap d) hMatched14 hBadAtD hRatioLt6 hOrderLt3
      refine le_trans (monotone_L hb) ?_
      rw [realPart_max, realPart_max]; exact max_le (max_le e1 e2) hValFactor
    · rw [map_zero]; exact zero_le
  · by_cases hnb : normalizedOcticDifference S.projectedUnitValuation c < 1
    · by_cases hnn : normalizedBracketPairMax D S.projectedUnitValuation c < normalizedBracketSup D S.projectedUnitValuation c
      · have hj : normalizedBracketSup D S.projectedUnitValuation c ≤ normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c := by
          by_contra h; exact hNotAll ⟨hnb, hnn, not_le.mp h⟩
        have hCvarEq : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c = normalizedBracketSup D S.projectedUnitValuation c := le_antisymm hCvarLe hj
        have hm := algClosed_eighth_root hTransl S.projectedUnitValuation S.δ0 h2 S.generatorPencil2 c hMatched14 hcTwo (Or.inr ⟨hnb, hj⟩)
        have hEntry2Eq : normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 = normalizedBracketSup D S.projectedUnitValuation c :=
          le_antisymm (le_trans (generatorRatio_le _ _ c 2) hCvarLe) (le_trans hj hm)
        have hMain := hMain42 K F D S a z d q hz ha hTransl hChoiceAx hNoBadBase hBadAtD hRatioOne4 hReducedUnit hRatioLt6 hnb hnn hEntry2Eq hCvarEq
        have hOrderLt3 : normalizedOcticDifference (S.w d) c < firstPairMaxRatio (S.w d) c ^ 8 := lt_of_realPart_lt (by
          rw [realPart_unitB_congr S.projectedUnitValuation (S.w d) H, map_pow, realPart_unitA_congr S.projectedUnitValuation (S.w d) H, hRatioOne4, map_one, one_pow]
          simpa using realPart_lt_of_isReal_lt (isReal_unitB _ hDataZ c) isReal_one hnb)
        refine le_trans hMain (monotone_L ?_)
        unfold primaryBoundSquared; rw [if_pos hOrderLt3]; exact le_max_right _ _
      · have hOEqF : normalizedBracketPairMax D S.projectedUnitValuation c = normalizedBracketSup D S.projectedUnitValuation c :=
          le_antisymm (defect_dominance_bound _ c) (not_lt.mp hnn)
        refine le_trans (le_of_eq ?_) hLogLe82
        rw [map_pow, map_pow, map_mul, realPart_withinPairMinorSup_congr S.projectedUnitValuation (S.w d) H, realPart_normalizedMinorSup_congr S.projectedUnitValuation (S.w d) H, hOEqF, ← sq,
          ← pow_mul]
    · have hNormalizedBOne : normalizedOcticDifference S.projectedUnitValuation c = 1 := le_antisymm hOLeOne (not_lt.mp hnb)
      have hp : octicPairingBoundTerm D S.projectedUnitValuation c = normalizedBracketSup D S.projectedUnitValuation c ^ 4 := by
        unfold octicPairingBoundTerm; rw [hRatioOne4, hNormalizedBOne]; simp [max_eq_left h4]
      refine le_trans (le_of_eq ?_) hz2
      rw [realPart_ratioBound_congr S.projectedUnitValuation (S.w d) H, hp]

namespace Reductions2

theorem max_valuation_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have hValY : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm hx'.ne
      · rw [h] at hm; exact hm
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hValY]; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hValY] at hb
    exact lt_irrefl _ hb
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hlt : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hx'] at hb
      exact lt_irrefl _ hb
    · exact hy'

theorem coordinateSup_scaled {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
  unfold maxCoordValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [swapPairs3] <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 c i)) (Finset.mem_univ 1)

theorem octic_valuation_balance {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hn : maxCoordValuation w c ≠ 0)
    (hem : firstPairMaxRatio w c = 1) (hReducedUnit : firstPairMaxRatio w (swapPairs3 c) = 1) (hnb : normalizedOcticDifference w c < 1) :
    ∀ i, w (c i) = maxCoordValuation w c := by
  have hp := max_valuation_sum_bound w (c 0) (c 1) (maxCoordValuation w c) ((div_eq_one_iff_eq hn).1 hem)
    ((div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb)
  have hMaxLt7 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
    have h := (div_eq_one_iff_eq (by rwa [coordinateSup_scaled])).1 hReducedUnit
    rw [coordinateSup_scaled] at h
    simpa [swapPairs3] using h
  have hb2 : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordValuation w c ^ 8 := by
    have hMulLe33 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [hMulLe33]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb
  have hq := max_valuation_sum_bound w (c 2) (c 3) (maxCoordValuation w c) hMaxLt7 hb2
  intro i
  fin_cases i
  exacts [hp.1, hp.2, hq.1, hq.2]

theorem derivation_defect_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j k : Fin 4) :
    c k * derivativeBracket D c i j = c j * derivativeBracket D c i k + c i * derivativeBracket D c k j := by
  unfold derivativeBracket; ring

theorem derivation_cross_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hEntriesLt : ∀ i, w (c i) = maxCoordValuation w c)
    (hn : maxCoordValuation w c ≠ 0) (M : Γ) (i j k : Fin 4) (h1 : w (derivativeBracket D c i k) < M)
    (h2 : w (derivativeBracket D c k j) < M) : w (derivativeBracket D c i j) < M := by
  have h0 : (0 : Γ) < maxCoordValuation w c := zero_lt_iff.mpr hn
  have h := congrArg w (derivation_defect_estimate D c i j k)
  rw [map_mul, hEntriesLt] at h
  have hle := Valuation.map_add w (c j * derivativeBracket D c i k) (c i * derivativeBracket D c k j)
  rw [← h, map_mul, map_mul, hEntriesLt, hEntriesLt, ← mul_max] at hle
  have hlt : maxCoordValuation w c * max (w (derivativeBracket D c i k)) (w (derivativeBracket D c k j)) < maxCoordValuation w c * M :=
    (mul_lt_mul_iff_right₀ h0).mpr (max_lt h1 h2)
  exact (mul_lt_mul_iff_right₀ h0).mp (lt_of_le_of_lt hle hlt)

theorem derivation_square_estimate2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) (hEntriesLt : ∀ i, w (c i) = maxCoordValuation w c)
    (hnn : normalizedBracketPairMax D w c < normalizedBracketSup D w c) :
    w (lam D c) = normalizedBracketSup D w c := by
  have hn : maxCoordValuation w c ≠ 0 := by
    intro h
    have h0 := hEntriesLt 0
    rw [h, Valuation.zero_iff] at h0
    exact hNonzero 0 h0
  set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) with hM
  have hle : ∀ i j, w (derivativeBracket D c i j) ≤ M := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hep : normalizedBracketSup D w c = M / maxCoordValuation w c ^ 2 := rfl
  have hnn' : normalizedBracketPairMax D w c = max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) / maxCoordValuation w c ^ 2 := rfl
  have hmax : max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) < M := by
    by_contra h
    rw [not_lt] at h
    have h' : normalizedBracketSup D w c ≤ normalizedBracketPairMax D w c := by
      rw [hep, hnn', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left h _
    exact absurd hnn (not_lt.mpr h')
  have hEqZeroOne2 : w (derivativeBracket D c 0 1) < M := lt_of_le_of_lt (le_max_left _ _) hmax
  have h23 : w (derivativeBracket D c 2 3) < M := lt_of_le_of_lt (le_max_right _ _) hmax
  have h31 : w (derivativeBracket D c 3 1) = M := by
    refine le_antisymm (hle 3 1) ?_
    by_contra h
    rw [not_le] at h
    have hProdNe19 : (0 : Γ) < M := lt_of_le_of_lt zero_le hEqZeroOne2
    have hsym : ∀ i j, w (derivativeBracket D c i j) < M → w (derivativeBracket D c j i) < M := by
      intro i j hij
      have e : derivativeBracket D c j i = - derivativeBracket D c i j := by unfold derivativeBracket; ring
      rwa [e, Valuation.map_neg]
    have hdiag : ∀ i, w (derivativeBracket D c i i) < M := by
      intro i
      have e : derivativeBracket D c i i = 0 := by unfold derivativeBracket; ring
      rw [e, map_zero]
      exact hProdNe19
    have hBoundM := derivation_cross_estimate D w c hEntriesLt hn M
    have h13 := hsym _ _ h
    have hBlockZeroThree := hBoundM 0 3 1 hEqZeroOne2 h13
    have h21 := hBoundM 2 1 3 h23 h
    have hBlockZeroTwo := hBoundM 0 2 3 hBlockZeroThree (hsym _ _ h23)
    have hValEq61 := hsym _ _ hEqZeroOne2
    have h32 := hsym _ _ h23
    have hSym := hsym _ _ hBlockZeroThree
    have h12 := hsym _ _ h21
    have hTwoNe12 := hsym _ _ hBlockZeroTwo
    have hStrictLt4 : ∀ q : Fin 4 × Fin 4, w (derivativeBracket D c q.1 q.2) < M := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> first | exact hdiag _ | assumption
    have hlt : M < M := (Finset.sup_lt_iff (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (lt_of_le_of_lt bot_le hProdNe19)).mpr (fun q _ => hStrictLt4 q)
    exact lt_irrefl _ hlt
  unfold lam
  rw [map_div₀, map_mul, hEntriesLt, hEntriesLt, h31, hep, sq]

theorem derivation_unit_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    scaledDeletedRowMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -4 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * derivativeBracket D c 3 1 +
        4 * ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) * c 3 *
          derivativeBracket D c 1 0 := by
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  unfold scaledDeletedRowMinor deletedRowDerivativeMinor symbol derivativeBracket
  rw [Matrix.det_fin_three, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Function.comp_apply, smul_eq_mul, s0, s1, s2, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  field_simp
  ring

theorem derivation_norm_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    w (scaledDeletedRowMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 8 * normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
  have hN : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hNonzero
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa only [Nat.cast_ofNat] using this
  have hELe19 : w (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ w 2 * w (c 0) := by
    have := hm (c 0 / c 1) (c 1)
    rwa [← map_mul, div_mul_cancel₀ _ (hNonzero 1)] at this
  have hCorrLe : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) ≤ w 2 := by
    have := hm (c 1 / c 3) (c 3)
    rw [← map_mul, div_mul_cancel₀ _ (hNonzero 3)] at this
    rw [div_eq_mul_inv, map_mul]
    calc _ ≤ w 2 * w (c 1) * w (c 1)⁻¹ := mul_le_mul' this le_rfl
      _ = w 2 := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (hNonzero 1), map_one, mul_one]
  have hMulLe33 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  have hn3 : maxCoordValuation w c ^ 3 = maxCoordValuation w c ^ 2 * maxCoordValuation w c := pow_succ _ _
  have hc : ∀ i, w (c i) ≤ maxCoordValuation w c := coordinate_le_sup2 w c
  have hp : ∀ i j, w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := minor_le_normalized_bound_mul_sq2 w c hN
  rw [derivation_unit_estimate D δ c hNonzero]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, Valuation.map_neg]
    calc _ ≤ w 4 * (w 2 * maxCoordValuation w c) * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) :=
          mul_le_mul' (mul_le_mul' le_rfl (le_trans hELe19 (mul_le_mul' le_rfl (hc 0)))) (hp 3 1)
      _ = w 8 * normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by rw [hMulLe33, hn3]; ac_rfl
  · rw [map_mul, map_mul, map_mul]
    calc _ ≤ w 4 * w 2 * maxCoordValuation w c * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hCorrLe) (hc 3)) (hp 1 0)
      _ = w 8 * normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by rw [hMulLe33, hn3]; ac_rfl

theorem derivation_twist_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) :
    lam D c = D (c 1 / c 3) / (c 1 / c 3) ∧
    octicDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) ∧
    weightedSymbol D δ c = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      (lam D c * δ (octicDifference c / c 3 ^ 8) - δ (c 1 / c 3) / (c 1 / c 3) * D (octicDifference c / c 3 ^ 8)) := by
  have hNonzero := hs.ne
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  have hb : octicDifference c ≠ 0 := by unfold octicDifference; exact sub_ne_zero.mpr hs.off.1
  have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam derivativeBracket
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨hl, ?_, ?_⟩
  · unfold octicDifference
    field_simp
  · have hG : octicDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hb (pow_ne_zero 8 h3)
    have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    unfold weightedSymbol symbol
    rw [hl]
    generalize hX : δ (octicDifference c / c 3 ^ 8) = X
    generalize hY : δ (c 1 / c 3) = Y
    generalize hP : D (c 1 / c 3) = P
    generalize hQ : D (octicDifference c / c 3 ^ 8) = Q
    have hbe : octicDifference c = c 3 ^ 8 * (octicDifference c / c 3 ^ 8) := by field_simp
    generalize hg : octicDifference c / c 3 ^ 8 = G at hG hbe
    rw [hbe]
    generalize hh' : c 1 / c 3 = h at hh
    have hc1 : c 1 = h * c 3 := by rw [← hh']; field_simp
    rw [hc1]
    rcases eq_or_ne (2 : F) 0 with h2 | h2
    · simp [h2]
    · field_simp

theorem approx_eighth_power_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    have h2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [h2] at hm
    have key : δ (h ^ (n + 1 + 1)) - ((↑(n + 1) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [show h * h ^ (n + 1) = h ^ (n + 1 + 1) by ring]
      push_cast
      ring
    rw [key]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ' (w h) (n + 1)]
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := mul_le_mul_right ih _
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1), mul_left_comm]

theorem derivation_shift_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h G : F) :
    w (D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G)) ≤ w 2 * (w (D h / h) * (w h ^ 8 * w G)) := by
  by_cases hh : h = 0
  · subst hh
    simp
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hm := hap.mul (h ^ 8) G
  rw [h2, map_pow] at hm
  have hp := approx_eighth_power_bound w δ hap h 7
  norm_num at hp
  have key : D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G) =
      D h / h * ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have hb : w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
      G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w 2 * (w h ^ 8 * w G) := by
    refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
    rw [map_mul]
    calc w G * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w G * (w 2 * w h ^ 8) :=
          mul_le_mul_right hp _
      _ = w 2 * (w h ^ 8 * w G) := by rw [mul_left_comm, mul_comm (w G)]
  rw [key, map_mul]
  calc w (D h / h) * w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h))
      ≤ w (D h / h) * (w 2 * (w h ^ 8 * w G)) := mul_le_mul_right hb _
    _ = w 2 * (w (D h / h) * (w h ^ 8 * w G)) := mul_left_comm _ _ _

theorem algClosed_twist_selection {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (hTransl : DyadicOcticApproximationBounds) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) (hA1 : w (A - 1) < 1) :
    w (D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h) ≤
      w 2 * w (D h / h) *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) := by
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hDA : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  set r := δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) with hrDef
  have key : D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h =
      D h / h * 2 * ((A ^ 4 - 1) + r) := by
    rw [hDA, hrDef]
    unfold symbol
    field_simp
    ring
  have hr := (hTransl K F w δ h2 hap).2 A hA1
  rw [key, map_mul, map_mul]
  calc w (D h / h) * w 2 * w ((A ^ 4 - 1) + r)
      ≤ w (D h / h) * w 2 * max (w (A ^ 4 - 1)) (w r) :=
        mul_le_mul_right (Valuation.map_add _ _ _) _
    _ ≤ w (D h / h) * w 2 *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) :=
        mul_le_mul_right (max_le_max le_rfl hr) _
    _ = _ := by rw [mul_comm (w (D h / h)) (w 2)]

theorem small_square_root_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w (A ^ 8 - 1) < 1) :
    w (A - 1) < 1 ∧
      max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) < 1 := by
  have hmul : ∀ a b : Γ, a < 1 → b < 1 → a * b < 1 := fun a b ha hb =>
    lt_of_le_of_lt (mul_le_of_le_one_right' hb.le) ha
  have hAdd2 : ∀ x : F, w 2 < w x → w (x + 2) = w x := fun x hx =>
    Valuation.map_add_eq_of_lt_left w hx
  have e2 : ∀ B : F, B ^ 2 - 1 = (B - 1) * ((B - 1) + 2) := fun B => by ring
  have h1 : w (A - 1) < 1 := by
    by_contra hCombLe
    rw [not_lt] at hCombLe
    have step : ∀ B : F, 1 ≤ w (B - 1) → w (B ^ 2 - 1) = w (B - 1) ^ 2 := fun B hB => by
      rw [e2, map_mul, hAdd2 _ (lt_of_lt_of_le h2 hB), sq]
    have up : ∀ B : F, 1 ≤ w (B - 1) → 1 ≤ w (B ^ 2 - 1) := fun B hB => by
      rw [step B hB]; exact one_le_pow_of_one_le' hB 2
    have h2' := up A hCombLe
    have h4 := up (A ^ 2) h2'
    have hMulLe33 := up (A ^ 4) (by rw [← pow_mul] at h4; exact h4)
    rw [← pow_mul] at hMulLe33
    exact absurd hA (not_lt.mpr hMulLe33)
  have hq : w (A ^ 2 - 1) < 1 := by
    rw [e2, map_mul]; exact hmul _ _ h1 (Valuation.map_add_lt w h1 h2)
  have hr : w (A ^ 2 + 1) < 1 := by
    have e : A ^ 2 + 1 = (A ^ 2 - 1) + 2 := by ring
    rw [e]; exact Valuation.map_add_lt w hq h2
  have hs : w (A ^ 4 - 1) < 1 := by
    have e : A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) := by ring
    rw [e, map_mul]; exact hmul _ _ hq hr
  have ht : w (2 * (A ^ 2 - 1)) < 1 := by rw [map_mul]; exact hmul _ _ h2 hq
  have hf : w (4 : F) < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact hmul _ _ h2 h2
  exact ⟨h1, max_lt hs (max_lt ht (max_lt hf hA))⟩

theorem derivation_minor_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    weightedSymbol D δ' c - weightedSymbol D δ c = octicDifference c * lam D c *
      ((δ' (octicDifference c / c 3 ^ 8) - δ (octicDifference c / c 3 ^ 8) - φ * D (octicDifference c / c 3 ^ 8)) * D (c 1 / c 3) -
        (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) * D (octicDifference c / c 3 ^ 8)) /
      (octicDifference c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) := by
  unfold weightedSymbol symbol
  ring

theorem derivation_minor_symm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) = derivativeBracket D c 3 1 / c 3 ^ 2 := by
  have h3 := hNonzero 3
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, derivativeBracket]
  field_simp

theorem derivation_block_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    D (octicDifference c / c 3 ^ 8) = 8 * (c 0 ^ 7 * derivativeBracket D c 3 0 - c 1 ^ 7 * derivativeBracket D c 3 1) / c 3 ^ 9 := by
  have h3 := hNonzero 3
  rw [Derivation.leibniz_div]
  simp only [octicDifference, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, derivativeBracket]
  field_simp
  ring

theorem derivation_block_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hEntriesLt : ∀ i, w (c i) = maxCoordValuation w c) (hnb : normalizedOcticDifference w c < 1) :
    w (weightedSymbol D δ' c - weightedSymbol D δ c) < normalizedBracketSup D w c ^ 2 := by
  have hNonzero := hs.ne
  have hN : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hNonzero
  have hN2 : 0 < maxCoordValuation w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hT : normalizedBracketSup D w c ≠ 0 := normalizedMinorSup_ne_zero w c hs
  have hMinorPos2 : 0 < normalizedBracketSup D w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hT)
  have hMulLe33 := valuation_eight_lt_one w h2
  rw [derivation_minor_identity D δ δ' φ c]
  by_cases two : (2 : F) = 0
  · rw [two]
    simp only [mul_zero, zero_mul, div_zero, map_zero]
    exact hMinorPos2
  have hTwoValNe7 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have hbe : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hValRatio : w (c 1 / c 3) = 1 := by rw [map_div₀, hEntriesLt, hEntriesLt, div_self hN]
  have hWUnitB : w (octicDifference c) = normalizedOcticDifference w c * maxCoordValuation w c ^ 8 := by
    unfold normalizedOcticDifference; rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hValUnitB : w (octicDifference c / c 3 ^ 8) = normalizedOcticDifference w c := by
    rw [map_div₀, map_pow, hEntriesLt]; rfl
  have hLamLeDefect : w (lam D c) ≤ normalizedBracketSup D w c := by
    unfold lam
    rw [map_div₀, map_mul, hEntriesLt, hEntriesLt, ← sq, div_le_iff₀ hN2]
    exact minor_le_normalized_bound_mul_sq2 w c hN 3 1
  have hRatioDerivativeLe : w (D (c 1 / c 3)) ≤ normalizedBracketSup D w c := by
    rw [derivation_minor_symm D c hNonzero, map_div₀, map_pow, hEntriesLt, div_le_iff₀ hN2]
    exact minor_le_normalized_bound_mul_sq2 w c hN 3 1
  have hUnitBDerivativeLe : w (D (octicDifference c / c 3 ^ 8)) ≤ w 8 * normalizedBracketSup D w c := by
    rw [derivation_block_identity D c hNonzero, map_div₀, map_mul, map_pow, hEntriesLt,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 9 hN))]
    have hsub : w (c 0 ^ 7 * derivativeBracket D c 3 0 - c 1 ^ 7 * derivativeBracket D c 3 1) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 9 := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul, map_pow, hEntriesLt]
      · calc maxCoordValuation w c ^ 7 * w (derivativeBracket D c 3 0) ≤ maxCoordValuation w c ^ 7 * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) :=
              mul_le_mul_right (minor_le_normalized_bound_mul_sq2 w c hN 3 0) _
          _ = normalizedBracketSup D w c * maxCoordValuation w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
      · calc maxCoordValuation w c ^ 7 * w (derivativeBracket D c 3 1) ≤ maxCoordValuation w c ^ 7 * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) :=
              mul_le_mul_right (minor_le_normalized_bound_mul_sq2 w c hN 3 1) _
          _ = normalizedBracketSup D w c * maxCoordValuation w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
    calc w 8 * w (c 0 ^ 7 * derivativeBracket D c 3 0 - c 1 ^ 7 * derivativeBracket D c 3 1)
        ≤ w 8 * (normalizedBracketSup D w c * maxCoordValuation w c ^ 9) := mul_le_mul_right hsub _
      _ = w 8 * normalizedBracketSup D w c * maxCoordValuation w c ^ 9 := by ac_rfl
  have hUnitBError : w (δ' (octicDifference c / c 3 ^ 8) - δ (octicDifference c / c 3 ^ 8) - φ * D (octicDifference c / c 3 ^ 8)) ≤
      w 2 * normalizedOcticDifference w c := by
    rw [← hValUnitB]; exact hc _
  have hRatioError : w (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) ≤ w 2 := by
    simpa [hValRatio] using hc (c 1 / c 3)
  have hValDiff : w ((δ' (octicDifference c / c 3 ^ 8) - δ (octicDifference c / c 3 ^ 8) - φ * D (octicDifference c / c 3 ^ 8)) *
        D (c 1 / c 3) - (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) *
        D (octicDifference c / c 3 ^ 8)) ≤ w 2 * (max (normalizedOcticDifference w c) (w 8) * normalizedBracketSup D w c) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ w 2 * normalizedOcticDifference w c * normalizedBracketSup D w c := mul_le_mul' hUnitBError hRatioDerivativeLe
        _ ≤ w 2 * (max (normalizedOcticDifference w c) (w 8) * normalizedBracketSup D w c) := by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
    · calc _ ≤ w 2 * (w 8 * normalizedBracketSup D w c) := mul_le_mul' hRatioError hUnitBDerivativeLe
        _ ≤ w 2 * (max (normalizedOcticDifference w c) (w 8) * normalizedBracketSup D w c) :=
          mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  have hden : w (octicDifference c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) =
      w 2 * (normalizedOcticDifference w c * maxCoordValuation w c ^ 8) := by
    simp only [map_mul, map_pow, hValUnitB, hValRatio, hEntriesLt, mul_one]
    rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add]; ac_rfl
  have hProdNe19 : normalizedOcticDifference w c * maxCoordValuation w c ^ 8 ≠ 0 := by
    rw [← hWUnitB]; exact (Valuation.ne_zero_iff _).mpr hbe
  have hpos : 0 < w 2 * (normalizedOcticDifference w c * maxCoordValuation w c ^ 8) := zero_lt_iff.mpr (mul_ne_zero hTwoValNe7 hProdNe19)
  rw [map_div₀, hden, map_mul, map_mul, hWUnitB, div_lt_iff₀ hpos]
  have hm : max (normalizedOcticDifference w c) (w 8) * normalizedBracketSup D w c ^ 2 < normalizedBracketSup D w c ^ 2 :=
    mul_lt_of_lt_one_left hMinorPos2 (max_lt hnb hMulLe33)
  calc normalizedOcticDifference w c * maxCoordValuation w c ^ 8 * w (lam D c) * w _
      ≤ normalizedOcticDifference w c * maxCoordValuation w c ^ 8 * normalizedBracketSup D w c * (w 2 * (max (normalizedOcticDifference w c) (w 8) * normalizedBracketSup D w c)) :=
        mul_le_mul' (mul_le_mul_right hLamLeDefect _) hValDiff
    _ = max (normalizedOcticDifference w c) (w 8) * normalizedBracketSup D w c ^ 2 * (w 2 * (normalizedOcticDifference w c * maxCoordValuation w c ^ 8)) := by
        rw [sq]; ac_rfl
    _ < normalizedBracketSup D w c ^ 2 * (w 2 * (normalizedOcticDifference w c * maxCoordValuation w c ^ 8)) := mul_lt_mul_of_pos_right hm hpos

theorem rigid_case_selection {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (hTransl : DyadicOcticApproximationBounds) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hEntriesLt : ∀ i, w (c i) = maxCoordValuation w c) (hnb : normalizedOcticDifference w c < 1) (hnn : normalizedBracketPairMax D w c < normalizedBracketSup D w c)
    (hmn : normalizedCubicMinor D w δ c 2 = normalizedBracketSup D w c) :
    normalizedBracketSup D w c ^ 2 ≤ w (weightedSymbol D δ c) := by
  have hNonzero := hs.ne
  have hN : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hNonzero
  have hMinorPos2 : 0 < normalizedBracketSup D w c := zero_lt_iff.mpr (normalizedMinorSup_ne_zero w c hs)
  have hMaxPos8 : 0 < maxCoordValuation w c := zero_lt_iff.mpr hN
  have two : (2 : F) ≠ 0 := by
    have h0 := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h0
  have hTwoValNe7 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have wr : ∀ i j, w (c i / c j) = 1 := fun i j => by
    rw [map_div₀, hEntriesLt, hEntriesLt, div_self hN]
  obtain ⟨hl, hg, he⟩ := derivation_twist_estimate D δ c hs
  have hLamLe8 := derivation_square_estimate2 D w c hNonzero hEntriesLt hnn
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 1)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hmi : w (scaledDeletedRowMinor D δ c 2) = normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
    unfold normalizedCubicMinor at hmn; exact (div_eq_iff (pow_ne_zero 3 hN)).mp hmn
  have hC := derivation_norm_estimate D w δ hap c hNonzero
  have hMulLe33 := valuation_eight_lt_one w h2
  have hlt : w (scaledDeletedRowMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) <
      w (scaledDeletedRowMinor D δ c 2) := by
    refine lt_of_le_of_lt hC ?_
    rw [hmi, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos hMinorPos2 (pow_pos hMaxPos8 3)) hMulLe33
  have hX : w (4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) =
      normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (scaledDeletedRowMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) -
          scaledDeletedRowMinor D δ c 2 := by ring
    rw [e, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt, hmi]
  have hY : w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = normalizedBracketSup D w c := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, hEntriesLt, hEntriesLt, hEntriesLt] at hX
    have hValFactor : maxCoordValuation w c * maxCoordValuation w c * maxCoordValuation w c = maxCoordValuation w c ^ 3 := by rw [pow_three, mul_assoc]
    rw [hValFactor, mul_comm (normalizedBracketSup D w c)] at hX
    exact mul_left_cancel₀ (pow_ne_zero 3 hN) hX
  have hValExpr : w ((c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) = normalizedBracketSup D w c ^ 2 := by
    have e : (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
        symbol D δ (c 0 / c 1) (c 1 / c 3)) = (c 1 / c 3) ^ 4 * (c 0 / c 1) ^ 8 * lam D c *
        (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, hY, hLamLe8, wr, wr, one_pow, one_pow,
      one_mul, one_mul, sq]
  have hEightSubLt : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = octicDifference c / c 1 ^ 8 := by
      unfold octicDifference; field_simp [hNonzero 1]
    rw [e, map_div₀, map_pow, hEntriesLt]; unfold normalizedOcticDifference at hnb; exact hnb
  obtain ⟨hA1, hm⟩ := small_square_root_bound w h2 _ hEightSubLt
  have hE := derivation_shift_estimate D w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have hF := algClosed_twist_selection D hTransl w δ h2 hap (c 0 / c 1) (c 1 / c 3) hA hh hA1
  rw [← hl, hLamLe8, wr, one_pow, one_mul] at hE
  rw [← hl, hLamLe8] at hF
  have hP : c 3 ^ 4 / (2 * c 1 ^ 4) * (c 1 / c 3) ^ 8 * 8 = 4 * (c 1 / c 3) ^ 4 := by
    field_simp [hNonzero 1, hNonzero 3]; ring
  have key : weightedSymbol D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      ((lam D c * δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          δ (c 1 / c 3) / (c 1 / c 3) * D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1))) +
        (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1) -
          8 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by
    rw [he, hg]
    linear_combination (lam D c * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)) * hP
  have hwP : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2 = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hEntriesLt, hEntriesLt, div_mul_eq_mul_div,
      mul_comm (maxCoordValuation w c ^ 4) (w 2), div_self (mul_ne_zero hTwoValNe7 (pow_ne_zero 4 hN))]
  have hPow8Le : w ((c 0 / c 1) ^ 8 - 1) ≤
      max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
        (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdiff : w (weightedSymbol D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) < normalizedBracketSup D w c ^ 2 := by
    rw [key, map_mul, map_mul, hLamLe8]
    refine lt_of_le_of_lt (mul_le_mul_right (Valuation.map_add_le w
      (le_trans hE (mul_le_mul_right (mul_le_mul_right hPow8Le _) _)) ?_) _) ?_
    · rw [Valuation.map_mul, map_pow, wr, one_pow, one_mul, ← mul_assoc]; exact hF
    have e : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * normalizedBracketSup D w c * (w 2 * (normalizedBracketSup D w c *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))))) =
        (w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2) * (normalizedBracketSup D w c ^ 2 *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))))) := by
      rw [sq (normalizedBracketSup D w c)]; ac_rfl
    rw [e, hwP, one_mul]
    exact mul_lt_of_lt_one_right (pow_pos hMinorPos2 2) hm
  have e : weightedSymbol D δ c = (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) + (weightedSymbol D δ c - (c 1 / c 3) ^ 4 * lam D c *
      (4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hValExpr]; exact hdiff), hValExpr]

theorem isolated_reduction_holds : IsolatedCaseReduction := by
  intro K F _ _ _ _ _ D S a z d q hz ha hTransl hChoiceAx _ _ hem hReducedUnit _ hnb hnn hmn _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hMatched14 : NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := (hChoiceAx K F D S.projectedUnitValuation S.δ0 a _ h2 S.generatorPencil2 hζ ha q).1
  have hnc : maxCoordValuation S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ≠ 0 := coordinate_sup_ne_zero _ _ hMatched14.ne
  have hEntriesLt := octic_valuation_balance S.projectedUnitValuation _ hMatched14.eq hnc hem hReducedUnit hnb
  have hRigid6 := rigid_case_selection D hTransl S.projectedUnitValuation S.δ0 h2 S.generatorPencil2 _ hMatched14 hEntriesLt hnb hnn hmn
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hch := derivation_block_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ h2 hc _ hMatched14 hEntriesLt hnb
  have heq : S.projectedUnitValuation (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q)) =
      S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) q)) := by
    have e : weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q) = weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) q) +
        (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q) - weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) q)) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hch hRigid6)]
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  rw [map_pow realPart (S.w d _), H, ← map_pow, heq]
  apply monotone_L
  rw [show normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 4 =
    (normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 2) ^ 2 by rw [← pow_mul]]
  exact pow_le_pow_left₀ zero_le hRigid6 2

end Reductions2

theorem isolated_case_main (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hTransl : DyadicOcticApproximationBounds) (hChoiceAx : Choice)
    (hNoBadBase : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hBadAtD : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsApproximateDerivation2 2 w δ → NondegenerateSolution D c →
      IsAdmissibleBlock D w δ c → firstPairMaxRatio w c < 1 → normalizedOcticDifference w c < firstPairMaxRatio w c ^ 8 →
      w (weightedSymbol D δ c) ^ 2 ≤ max (max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c)) ((firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 4))
    (hNoSmall : ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hRatioLt6 : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
  exact isolated_case_of_reduction Reductions2.isolated_reduction_holds K F D S a z d q hz ha hTransl hChoiceAx hNoBadBase hBadAtD hB hNoSmall hRatioLt6


lemma valuation_combination_bound {F : Type} [Field F] (w : Valuation F Γ) (N : Γ)
    (A C S T sTerm auxTerm3 cTerm tTerm firstFactor2 secondFactor2 e1 e2 hValFactor : F)
    (hA : w A = N) (hC : w C = N) (hS : w S < N) (hT : w T < N)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w hValFactor = 1)
    (E : e1 * C ^ 7 * cTerm + e2 * S ^ 7 * sTerm + hValFactor * T ^ 7 * tTerm = 0)
    (L1 : C * tTerm = A * auxTerm3 + T * cTerm) (L2 : A * firstFactor2 = C * sTerm - S * cTerm)
    (hRel45 : A * secondFactor2 = S * tTerm - T * sTerm) :
    w cTerm ≤ max (w sTerm) (w auxTerm3) ∧ w tTerm ≤ max (w sTerm) (w auxTerm3) ∧
      w firstFactor2 ≤ max (w sTerm) (w auxTerm3) ∧ w secondFactor2 ≤ max (w sTerm) (w auxTerm3) := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hS
  have htLe6 : w tTerm ≤ max (w auxTerm3) (w cTerm) := by
    apply le_of_mul_le_mul_left _ hN
    calc N * w tTerm = w (C * tTerm) := by rw [map_mul, hC]
      _ = w (A * auxTerm3 + T * cTerm) := by rw [L1]
      _ ≤ max (w (A * auxTerm3)) (w (T * cTerm)) := Valuation.map_add _ _ _
      _ ≤ N * max (w auxTerm3) (w cTerm) := max_le
          (by rw [map_mul, hA]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_right _ _))
  have hcLe14 : w cTerm ≤ max (w sTerm) (w auxTerm3) := by
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < w cTerm := lt_of_le_of_lt zero_le hlt
    have hValLe : w tTerm ≤ w cTerm := htLe6.trans (max_le (le_trans (le_max_right _ _) hlt.le) le_rfl)
    have e : e1 * C ^ 7 * cTerm = -(e2 * S ^ 7 * sTerm + hValFactor * T ^ 7 * tTerm) := by
      linear_combination E
    have lhs : w (e1 * C ^ 7 * cTerm) = N ^ 7 * w cTerm := by
      rw [map_mul, map_mul, h1, one_mul, map_pow, hC]
    have r1 : w (e2 * S ^ 7 * sTerm) < N ^ 7 * w cTerm := by
      rw [map_mul, map_mul, h2, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right (le_trans (le_max_left _ _) hlt.le) _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hS zero_le (by norm_num)) hpos)
    have r2 : w (hValFactor * T ^ 7 * tTerm) < N ^ 7 * w cTerm := by
      rw [map_mul, map_mul, h3, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right hValLe _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hT zero_le (by norm_num)) hpos)
    have r := Valuation.map_add_lt w r1 r2
    have e' : w (e1 * C ^ 7 * cTerm) = w (e2 * S ^ 7 * sTerm + hValFactor * T ^ 7 * tTerm) := by
      rw [e, Valuation.map_neg]
    rw [← e', lhs] at r
    exact lt_irrefl _ r
  have htBound10 : w tTerm ≤ max (w sTerm) (w auxTerm3) := htLe6.trans (max_le (le_max_right _ _) hcLe14)
  refine ⟨hcLe14, htBound10, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hN
    calc N * w firstFactor2 = w (A * firstFactor2) := by rw [map_mul, hA]
      _ = w (C * sTerm - S * cTerm) := by rw [L2]
      _ ≤ max (w (C * sTerm)) (w (S * cTerm)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w sTerm) (w auxTerm3) := max_le
          (by rw [map_mul, hC]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hS.le hcLe14)
  · apply le_of_mul_le_mul_left _ hN
    calc N * w secondFactor2 = w (A * secondFactor2) := by rw [map_mul, hA]
      _ = w (S * tTerm - T * sTerm) := by rw [hRel45]
      _ ≤ max (w (S * tTerm)) (w (T * sTerm)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w sTerm) (w auxTerm3) := max_le
          (by rw [map_mul]; exact mul_le_mul'   hS.le htBound10)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_left _ _))

lemma defect_upper_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (midIdx s hMonoParams t : Fin 4) (e1 e2 hValFactor : F)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w hValFactor = 1)
    (E : e1 * b hMonoParams ^ 7 * derivativeBracket D b midIdx hMonoParams + e2 * b s ^ 7 * derivativeBracket D b midIdx s +
      hValFactor * b t ^ 7 * derivativeBracket D b midIdx t = 0)
    (hA : w (b midIdx) = maxCoordValuation w b) (hC : w (b hMonoParams) = maxCoordValuation w b) (hS : w (b s) < maxCoordValuation w b)
    (hT : w (b t) < maxCoordValuation w b) :
    w (derivativeBracket D b midIdx hMonoParams) ≤ max (w (derivativeBracket D b midIdx s)) (w (derivativeBracket D b hMonoParams t)) ∧
      w (derivativeBracket D b midIdx t) ≤ max (w (derivativeBracket D b midIdx s)) (w (derivativeBracket D b hMonoParams t)) ∧
      w (derivativeBracket D b hMonoParams s) ≤ max (w (derivativeBracket D b midIdx s)) (w (derivativeBracket D b hMonoParams t)) ∧
      w (derivativeBracket D b s t) ≤ max (w (derivativeBracket D b midIdx s)) (w (derivativeBracket D b hMonoParams t)) :=
  valuation_combination_bound w _ _ _ _ _ _ _ _ _ _ _ e1 e2 hValFactor hA hC hS hT h1 h2 h3 E
    (by simp only [derivativeBracket]; ring) (by simp only [derivativeBracket]; ring) (by simp only [derivativeBracket]; ring)

lemma defect_lower_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (k l : Fin 4) : w (derivativeBracket D b l k) = w (derivativeBracket D b k l) := by
  rw [show derivativeBracket D b l k = -derivativeBracket D b k l by simp only [derivativeBracket]; ring, Valuation.map_neg]

lemma defect_le_generator {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (Y : Γ) (hEqZeroOne2 : w (derivativeBracket D b 0 1) ≤ Y)
    (hBlockZeroTwo : w (derivativeBracket D b 0 2) ≤ Y) (hBlockZeroThree : w (derivativeBracket D b 0 3) ≤ Y) (h12 : w (derivativeBracket D b 1 2) ≤ Y)
    (h13 : w (derivativeBracket D b 1 3) ≤ Y) (h23 : w (derivativeBracket D b 2 3) ≤ Y) : normalizedBracketSup D w b ≤ Y / maxCoordValuation w b ^ 2 := by
  unfold normalizedBracketSup
  refine div_le_div_right_of_le (Finset.sup_le fun q _ => ?_)
  have h0 : ∀ k, w (derivativeBracket D b k k) ≤ Y := fun k => by simp [derivativeBracket]
  obtain ⟨k, l⟩ := q
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact h0 _
    | assumption
    | rwa [defect_lower_bound]

lemma defect_ne_zero_of_matched {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : NondegenerateSolution D b) (hMulLe33 : (8 : F) ≠ 0)
    (hEqZeroOne2 : max (w (b 0)) (w (b 1)) = maxCoordValuation w b) (h23 : max (w (b 2)) (w (b 3)) = maxCoordValuation w b)
    (i j : Fin 4) (hij : i ≠ j) (hi : w (b i) < maxCoordValuation w b) (hj : w (b j) < maxCoordValuation w b) :
    normalizedBracketSup D w b ≤ normalizedBracketPairMax D w b := by
  have heq : b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8 = 0 := by linear_combination hs.eq
  have hDerivSumB : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
      b 2 ^ 7 * D (b 2) = 0 := by
    have hd : D (b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8) = 0 := by rw [heq, map_zero]
    simp only [map_add, map_sub, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub] at hd
    have h : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hMulLe33
    · exact h
  have hMaxEq : ∀ x y : Γ, max x y = maxCoordValuation w b → x < maxCoordValuation w b → y = maxCoordValuation w b := by
    intro x y h hx
    rcases le_total x y with hxy | hxy
    · rwa [max_eq_right hxy] at h
    · rw [max_eq_left hxy] at h; exact absurd h (ne_of_lt hx)
  have hValEq61 : max (w (b 1)) (w (b 0)) = maxCoordValuation w b := by rw [max_comm]; exact hEqZeroOne2
  have h32 : max (w (b 3)) (w (b 2)) = maxCoordValuation w b := by rw [max_comm]; exact h23
  have e1 : w (1 : F) = 1 := map_one w
  have hNegOne : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  have key : ∀ s t : Fin 4, (s = 0 ∨ s = 1) → (t = 2 ∨ t = 3) → w (b s) < maxCoordValuation w b →
      w (b t) < maxCoordValuation w b → normalizedBracketSup D w b ≤ normalizedBracketPairMax D w b := by
    rintro s t (rfl | rfl) (rfl | rfl) hs' ht' <;> unfold normalizedBracketPairMax
    · obtain ⟨htLe6, hcLe14, htBound10, hAuxLe8⟩ := defect_upper_bound (D := D) w b 1 0 3 2 1 1 (-1) e1 e1 hNegOne
        (by simp only [derivativeBracket]; linear_combination b 1 * hDerivSumB - D (b 1) * heq)
        (hMaxEq _ _ hEqZeroOne2 hs') (hMaxEq _ _ h23 ht') hs' ht'
      rw [defect_lower_bound w b 0 1, defect_lower_bound w b 2 3] at htLe6 hcLe14 htBound10 hAuxLe8
      exact defect_le_generator w b _ (le_max_left _ _) hAuxLe8
        (by rw [← defect_lower_bound]; exact htBound10) hcLe14 htLe6 (le_max_right _ _)
    · obtain ⟨htLe6, hcLe14, htBound10, hAuxLe8⟩ := defect_upper_bound (D := D) w b 1 0 2 3 (-1) 1 1 hNegOne e1 e1
        (by simp only [derivativeBracket]; linear_combination b 1 * hDerivSumB - D (b 1) * heq)
        (hMaxEq _ _ hEqZeroOne2 hs') (hMaxEq _ _ h32 ht') hs' ht'
      rw [defect_lower_bound w b 0 1] at htLe6 hcLe14 htBound10 hAuxLe8
      exact defect_le_generator w b _ (le_max_left _ _)
        (by rw [← defect_lower_bound]; exact htBound10) hAuxLe8 htLe6 hcLe14 (le_max_right _ _)
    · obtain ⟨htLe6, hcLe14, htBound10, hAuxLe8⟩ := defect_upper_bound (D := D) w b 0 1 3 2 1 (-1) (-1) e1 hNegOne hNegOne
        (by simp only [derivativeBracket]; linear_combination b 0 * hDerivSumB - D (b 0) * heq)
        (hMaxEq _ _ hValEq61 hs') (hMaxEq _ _ h23 ht') hs' ht'
      rw [defect_lower_bound w b 2 3] at htLe6 hcLe14 htBound10 hAuxLe8
      exact defect_le_generator w b _ (le_max_left _ _) hcLe14 htLe6 hAuxLe8
        (by rw [← defect_lower_bound]; exact htBound10) (le_max_right _ _)
    · obtain ⟨htLe6, hcLe14, htBound10, hAuxLe8⟩ := defect_upper_bound (D := D) w b 0 1 2 3 (-1) (-1) 1 hNegOne hNegOne e1
        (by simp only [derivativeBracket]; linear_combination b 0 * hDerivSumB - D (b 0) * heq)
        (hMaxEq _ _ hValEq61 hs') (hMaxEq _ _ h32 ht') hs' ht'
      exact defect_le_generator w b _ (le_max_left _ _) htLe6 hcLe14
        (by rw [← defect_lower_bound]; exact htBound10) hAuxLe8 (le_max_right _ _)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact key _ _ (by decide) (by decide) hi hj
    | exact key _ _ (by decide) (by decide) hj hi
    | exact absurd hEqZeroOne2 (ne_of_lt (max_lt hi hj))
    | exact absurd hEqZeroOne2 (ne_of_lt (max_lt hj hi))
    | exact absurd h23 (ne_of_lt (max_lt hi hj))
    | exact absurd h23 (ne_of_lt (max_lt hj hi))

lemma defect_realPart_congr {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hMulLe33 : (8 : F) ≠ 0)
    (hn : maxCoordValuation w a ≠ 0) (q q' : Fin 3 × Bool) (hs : NondegenerateSolution D (selectedColumn a ζ q))
    (hEqZeroOne2 : firstPairMaxRatio w (selectedColumn a ζ q) = 1) (h23 : firstPairMaxRatio w (swapPairs3 (selectedColumn a ζ q)) = 1)
    (h' : firstPairMaxRatio w (selectedColumn a ζ q') < 1) : normalizedBracketSup D w (selectedColumn a ζ q) ≤ normalizedBracketPairMax D w (selectedColumn a ζ q) := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hnc : maxCoordValuation w (selectedColumn a ζ q) = maxCoordValuation w a := coordinate_sup_select_coordinate_block w a ζ hζ q
  have hnz : maxCoordValuation w (selectedColumn a ζ q) ≠ 0 := by rw [hnc]; exact hn
  rw [rootTwist_coordinateSup_eq w a ζ hζ hn] at h'
  obtain ⟨hi, hj⟩ := h'
  have hP : (P q').1 ≠ (P q').2 := by
    obtain ⟨i, s⟩ := q'; fin_cases i <;> cases s <;> decide
  have key : ∃ π' : Fin 4 → Fin 4, Function.Injective π' ∧
      ∀ m, w (selectedColumn a ζ q (π' m)) = w (a m) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨id, Function.injective_id, fun m => by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨![2, 3, 0, 1], by decide,
        fun m => by fin_cases m <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
    · exact ⟨![0, 2, 1, 3], by decide, fun m => by fin_cases m <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨![2, 0, 3, 1], by decide,
        fun m => by fin_cases m <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
    · exact ⟨![0, 3, 2, 1], by decide,
        fun m => by fin_cases m <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, map_mul, h1]⟩
    · exact ⟨![2, 1, 0, 3], by decide,
        fun m => by fin_cases m <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, h1]⟩
  obtain ⟨π', hinj, hπ⟩ := key
  have hMaxZeroOne2 : max (w (selectedColumn a ζ q 0)) (w (selectedColumn a ζ q 1)) = maxCoordValuation w (selectedColumn a ζ q) :=
    (div_eq_one_iff_eq hnz).mp hEqZeroOne2
  have hMaxTwoThree2 : max (w (selectedColumn a ζ q 2)) (w (selectedColumn a ζ q 3)) = maxCoordValuation w (selectedColumn a ζ q) := by
    unfold firstPairMaxRatio at h23
    rw [coordinate_sup_swap_pairs] at h23
    exact (div_eq_one_iff_eq hnz).mp h23
  exact defect_ne_zero_of_matched w _ hs hMulLe33 hMaxZeroOne2 hMaxTwoThree2 (π' (P q').1) (π' (P q').2)
    (fun e => hP (hinj e)) (by rw [hπ, hnc]; exact hi) (by rw [hπ, hnc]; exact hj)

lemma defect_swap_invariant {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b u : Fin 4 → F) (π π' : Fin 4 → Fin 4) (hπ : ∀ i, π (π' i) = i)
    (hb : ∀ i, b i = u i * a (π i)) (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) :
    normalizedBracketSup D w b = normalizedBracketSup D w a := by
  have hMinorEq : ∀ i j, w (derivativeBracket D b i j) = w (derivativeBracket D a (π i) (π j)) := by
    intro i j
    have e : derivativeBracket D b i j = u i * u j * derivativeBracket D a (π i) (π j) := by
      simp only [derivativeBracket, hb, Derivation.leibniz, hD, smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : maxCoordValuation w b = maxCoordValuation w a := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hb, map_mul, hu, one_mul]; exact coordinate_le_sup2 w a (π i)
    · exact Finset.sup_le fun i _ => by
        have := coordinate_le_sup2 w b (π' i)
        rw [hb, map_mul, hu, one_mul, hπ] at this; exact this
  unfold normalizedBracketSup
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hMinorEq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (π' q.1, π' q.2))
      rw [hMinorEq (π' q.1) (π' q.2), hπ, hπ] at this
      exact this

lemma defect_twist_invariant {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a ζ q) = normalizedBracketSup D w a := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact defect_swap_invariant w a _ 1 id id (fun _ => rfl)
      (fun i => by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]) (fun _ => by simp) (fun _ => by simp)
  · exact defect_swap_invariant w a _ 1 σ σ swapIndex_swapIndex
      (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, σ]) (fun _ => by simp)
      (fun _ => by simp)
  · exact defect_swap_invariant w a _ 1 ![0, 2, 1, 3] ![0, 2, 1, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]) (fun _ => by simp) (fun _ => by simp)
  · exact defect_swap_invariant w a _ 1 ![1, 3, 0, 2] ![2, 0, 3, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]) (fun _ => by simp)
      (fun _ => by simp)
  · exact defect_swap_invariant w a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ![0, 3, 2, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])
  · exact defect_swap_invariant w a _ ![1, ζ, 1, ζ] ![2, 1, 0, 3] ![2, 1, 0, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])

lemma approx_cube_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma approx_fourth_power_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := approx_cube_bound w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma approx_inverse_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := approx_fourth_power_bound w δ hap h2 x (δ x) (by simp)
  have s2 := approx_fourth_power_bound w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have hApproxSq := approx_fourth_power_bound w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have hValFactor : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, hValFactor] at hApproxSq
  exact hApproxSq

lemma small_sq_valuation_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (hMulLe33 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have hSqAddUnit : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have hFourSubUnit : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, hSqAddUnit, one_mul]
  have hFourAddUnit : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ hFourSubUnit
  have hEightSubUnit : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, hFourSubUnit, hFourAddUnit, one_mul]
  rw [hEightSubUnit] at hMulLe33
  exact lt_irrefl _ hMulLe33

lemma derivation_ratio_identity2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hTwoNe12 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (hEightSubLt : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := small_sq_valuation_le w h2 A hA hEightSubLt
  have hTwoLe31 : w 2 ≤ 1 := h2.le
  have hFourLe17 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hTwoLe31 hTwoLe31
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have hhPos3 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have hRA2 := hR A hA1
  have hInverseApprox := approx_inverse_bound w δ hap h2 h
  set G := A ^ 8 - 1 with hGEq2
  have hGLe25 : w G ≤ 1 := hEightSubLt.le
  have hOnePlus := approx_cube_bound w δ hap (h ^ 8) G
  have hApproxHA := approx_cube_bound w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [hGEq2, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hLeibniz8 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, hLeibniz8]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = hValFactor at hApproxHA
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at hRA2
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at hInverseApprox
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at hOnePlus
  have r1 : w (4 * A ^ 7 * hValFactor / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hhPos3, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w hValFactor ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' hFourLe17 hApproxHA
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' hTwoLe31 le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans hRA2 (max_le ?_ (max_le hFourLe17 hGLe25))
      rw [map_mul]
      exact mul_le_one' hTwoLe31 (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have hQuotLe4 : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero hTwoNe12 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' hGLe25 hInverseApprox
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := hOnePlus
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hGLe25)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have hSumLe61 : w (-(4 * A ^ 7 * hValFactor / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) hQuotLe4
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) hSumLe61
      _ = w h ^ 2 * T ^ 2 := mul_one _


namespace Estimates23

theorem flat_case_selection (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (hTransl : DyadicOcticApproximationBounds) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have hTwoNe12 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hValTwoPos : 0 < w 2 := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hTwoNe12
  have hTwoLe31 : w 2 ≤ 1 := h2.le
  have hFourLe17 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hTwoLe31 hTwoLe31
  have hζ1 : w ζ = 1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hZeta8 : ζ ^ 8 - 1 = -2 := by rw [hζ]; ring
  have hZetaSubLt : w (ζ - 1) < 1 :=
    small_sq_valuation_le w h2 ζ hζ1 (by rw [hZeta8, Valuation.map_neg]; exact h2)
  have hR := (hTransl K F w δ h2 hap).2 ζ hZetaSubLt
  rw [hZeta8] at hR
  have hZetaPow : ∀ n : ℕ, w (ζ ^ n) = 1 := fun n => by rw [map_pow, hζ1, one_pow]
  have hZetaPowSub : ∀ n : ℕ, w (ζ ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (by rw [hZetaPow, map_one, max_self])
  have hMaxLe : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ 1 := by
    refine max_le ?_ (max_le hFourLe17 ?_)
    · rw [map_mul]; exact mul_le_one' hTwoLe31 (hZetaPowSub 2)
    · rw [Valuation.map_neg]; exact hTwoLe31
  have hAt00 := approx_cube_bound w δ hap 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at hAt00
  have hDeltaZero6 : δ 0 = 0 := (Valuation.zero_iff w).mp (le_antisymm hAt00 zero_le)
  have hAt11 := approx_cube_bound w δ hap 1 1
  simp only [mul_one, map_one, one_mul, sub_sub_cancel_left, Valuation.map_neg] at hAt11
  have a1 := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, hDeltaZero6, map_one, Valuation.map_neg, max_self,
    mul_one] at a1
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [Valuation.map_neg]; exact a1) hAt11)
  have pr := hap.prime
  simp only [Nat.cast_ofNat] at pr
  have hDelta2Le : w (δ 2) ≤ w 2 := by
    have e : δ 2 = (δ 2 - 2) + 2 := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans pr ?_) le_rfl)
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl hTwoLe31
      _ = w 2 := mul_one _
  have mm := approx_cube_bound w δ hap (-1) 2
  rw [show ((-1 : F) * 2) = -2 by ring, Valuation.map_neg, map_one, one_mul] at mm
  have hDeltaNegTwo : w (δ (-2)) ≤ w 2 := by
    have e : δ (-2) = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) + (-1 * δ 2 + 2 * δ (-1)) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans mm ?_) ?_)
    · calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl hTwoLe31
        _ = w 2 := mul_one _
    · refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, Valuation.map_neg, map_one, one_mul]; exact hDelta2Le
      · rw [map_mul]
        calc w 2 * w (δ (-1)) ≤ 1 * w 2 := mul_le_mul' hTwoLe31 hm1
          _ = w 2 := one_mul _
  have hq : w (δ (-2) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hValTwoPos]; exact hDeltaNegTwo
  have e : 4 * ζ ^ 7 * δ ζ = δ (-2) / 2 - (ζ ^ 4 - 1) -
      (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have hfin : w (4 * ζ ^ 7 * δ ζ) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hR hMaxLe))
    exact le_trans (Valuation.map_sub _ _ _) (max_le hq (hZetaPowSub 4))
  rwa [mul_right_comm, map_mul, hZetaPow, mul_one] at hfin

theorem derivation_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    normalizedCubicMinorSup D w δ (reorderCoordinates ζ 1 a) = normalizedCubicMinorSup D w δ a := by
  have hmi : ∀ k, w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 1 a) k) = w (scaledDeletedRowMinor D δ a (![0, 2, 1, 3] k)) := by
    intro k
    fin_cases k
    · have : scaledDeletedRowMinor D δ (reorderCoordinates ζ 1 a) 0 = -scaledDeletedRowMinor D δ a 0 := by
        simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove]; ring
      show w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 1 a) 0) = w (scaledDeletedRowMinor D δ a 0)
      rw [this, Valuation.map_neg]
    · have : scaledDeletedRowMinor D δ (reorderCoordinates ζ 1 a) 1 = scaledDeletedRowMinor D δ a 2 := by
        simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove]
      simp only [this]; rfl
    · have : scaledDeletedRowMinor D δ (reorderCoordinates ζ 1 a) 2 = scaledDeletedRowMinor D δ a 1 := by
        simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove]
      simp only [this]; rfl
    · have : scaledDeletedRowMinor D δ (reorderCoordinates ζ 1 a) 3 = -scaledDeletedRowMinor D δ a 3 := by
        simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove]; ring
      show w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 1 a) 3) = w (scaledDeletedRowMinor D δ a 3)
      rw [this, Valuation.map_neg]
  have hn : maxCoordValuation w (reorderCoordinates ζ 1 a) = maxCoordValuation w a := by
    rw [coordinateSup_eq_max, coordinateSup_eq_max]
    simp only [reorderCoordinates, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [max_assoc, max_left_comm (w (a 2)) (w (a 1)), ← max_assoc]
  have e : ∀ k, normalizedCubicMinor D w δ (reorderCoordinates ζ 1 a) k = normalizedCubicMinor D w δ a (![0, 2, 1, 3] k) := by
    intro k; unfold normalizedCubicMinor; rw [hmi, hn]
  unfold normalizedCubicMinorSup
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact generatorRatio_le w δ a _
  · refine Finset.sup_le fun k _ => ?_
    have : normalizedCubicMinor D w δ a k = normalizedCubicMinor D w δ (reorderCoordinates ζ 1 a) (![0, 2, 1, 3] k) := by
      rw [e]; fin_cases k <;> rfl
    rw [this]; exact generatorRatio_le w δ (reorderCoordinates ζ 1 a) _

theorem approx_twisted_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  have hFourLe17 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  apply Valuation.map_add_le
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * (1 * w x)) :=
          mul_le_mul' hFourLe17 (le_trans hm (mul_le_mul' h2.le (by rw [h1])))
      _ = w x := by rw [one_mul, one_mul, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' h4

theorem derivation_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) k + ζ ^ ((![2, 1, 2, 1] : Fin 4 → ℕ) k) *
        scaledDeletedRowMinor D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) =
      4 * deletedRowDerivativeMinor D (reorderCoordinates ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k := by
  fin_cases k <;>
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, Fin.succAbove, Derivation.leibniz, hD] <;> ring

theorem derivation_triple_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hn : maxCoordValuation w a ≠ 0) (i j : Fin 4) :
    w (derivativeBracket D (reorderCoordinates ζ 2 a) i j) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hb : ∀ i, reorderCoordinates ζ 2 a i =
      (![1, ζ, 1, ζ] : Fin 4 → F) i * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) := by
    intro i; fin_cases i <;> simp [reorderCoordinates]
  have hc : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hw : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i; fin_cases i <;> simp [h1]
  have e : derivativeBracket D (reorderCoordinates ζ 2 a) i j = (![1, ζ, 1, ζ] : Fin 4 → F) i * (![1, ζ, 1, ζ] : Fin 4 → F) j *
      derivativeBracket D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j) := by
    simp only [derivativeBracket, hb, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  exact minor_le_normalized_bound_mul_sq2 w a hn _ _

theorem derivation_sum_estimate2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h4 : w (4 * δ ζ) ≤ 1) (hn : maxCoordValuation w a ≠ 0) (k : Fin 4) :
    w (4 * deletedRowDerivativeMinor D (reorderCoordinates ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k) ≤
      normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by
  set e : Fin 4 → F := ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] with he
  have hFourLe3 : ∀ i, w (4 * e i) ≤ maxCoordValuation w a := by
    intro i
    fin_cases i
    · simp [he]
    · exact le_trans (approx_twisted_bound w δ ζ (a 3) h2 hap hζ h4) (coordinate_le_sup2 w a 3)
    · simp [he]
    · exact le_trans (approx_twisted_bound w δ ζ (a 1) h2 hap hζ h4) (coordinate_le_sup2 w a 1)
  have hb : ∀ i j l, w (4 * (e i * derivativeBracket D (reorderCoordinates ζ 2 a) j l)) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by
    intro i j l
    rw [← mul_assoc, map_mul]
    calc _ ≤ maxCoordValuation w a * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) :=
          mul_le_mul' (hFourLe3 i) (derivation_triple_estimate D w a ζ hζ hD hn j l)
      _ = normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  rw [cofactor_expansion]
  rw [show ∀ x y z : F, 4 * (x - y + z) = 4 * x - 4 * y + 4 * z from fun x y z => by ring]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)

theorem derivation_diff_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : maxCoordValuation w a ≠ 0) :
    normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (reorderCoordinates ζ 2 a)) (normalizedBracketSup D w a) := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hnb : maxCoordValuation w (reorderCoordinates ζ 2 a) = maxCoordValuation w a := by
    simpa [selectedColumn, homogeneous_vanish_of_generic] using coordinate_sup_select_coordinate_block w a ζ hζ (2, false)
  have hk : ∀ k, normalizedCubicMinor D w δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) ≤
      max (normalizedCubicMinorSup D w δ (reorderCoordinates ζ 2 a)) (normalizedBracketSup D w a) := by
    intro k
    unfold normalizedCubicMinor
    refine le_trans (div_le_max_div_of_le_max (y := w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) k)) (pow_ne_zero _ hn) ?_)
      (max_le_max ?_ le_rfl)
    · have id := derivation_pair_estimate D δ a ζ hD k
      have hw : w (scaledDeletedRowMinor D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k)) =
          w (4 * deletedRowDerivativeMinor D (reorderCoordinates ζ 2 a)
            ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k -
            scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) k) := by
        rw [← id, add_sub_cancel_left, map_mul, map_pow, h1, one_pow, one_mul]
      rw [hw]
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [max_comm]
      exact max_le_max le_rfl (derivation_sum_estimate2 D w δ a ζ h2 hap hζ hD h4 hn k)
    · rw [← hnb]; exact generatorRatio_le w δ (reorderCoordinates ζ 2 a) k
  show Finset.univ.sup (normalizedCubicMinor D w δ a) ≤ _
  refine Finset.sup_le fun k _ => ?_
  have hInvol : k = (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    fin_cases k <;> rfl
  rw [hInvol]
  exact hk _

lemma max_valuation_diff_bound {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (N : Γ)
    (hm : max (w u) (w v) = N) (hb : w (u ^ 8 - v ^ 8) < N ^ 8) : w u = N ∧ w v = N := by
  have hu : w u ≤ N := hm ▸ le_max_left _ _
  have hWitness : w v ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hu with hu' | hu'
  · have hv' : w v = N := by
      rcases le_total (w u) (w v) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm (ne_of_lt hu')
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']; exact pow_lt_pow_left₀ hu' zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hv'] at hb
    exact absurd hb (lt_irrefl _)
  · refine ⟨hu', ?_⟩
    rcases lt_or_eq_of_le hWitness with hv' | hv'
    · have hlt : w (v ^ 8) < w (u ^ 8) := by
        rw [map_pow, map_pow, hu']; exact pow_lt_pow_left₀ hv' zero_le' (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hu'] at hb
      exact absurd hb (lt_irrefl _)
    · exact hv'

theorem derivation_final_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hr : IsAdmissibleBlock D w δ c)
    (hem : ¬ firstPairMaxRatio w c < 1) : ∀ i, w (c i) = maxCoordValuation w c := by
  have hn : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hs.ne
  have hBad := hr
  unfold IsAdmissibleBlock at hBad
  rw [if_neg hem] at hBad
  obtain ⟨hFirstProp, hnb, _, _⟩ := hBad
  have hRatioOne4 : firstPairMaxRatio w c = 1 := le_antisymm (unitA_le_one w c) (not_lt.mp hem)
  have hMaxZeroOne2 : max (w (c 0)) (w (c 1)) = maxCoordValuation w c := (div_eq_one_iff_eq hn).mp hRatioOne4
  have hMaxTwoThree2 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
    unfold firstPairMaxRatio at hFirstProp
    rw [coordinate_sup_swap_pairs] at hFirstProp
    exact (div_eq_one_iff_eq hn).mp hFirstProp
  have hb : w (octicDifference c) < maxCoordValuation w c ^ 8 := by
    unfold normalizedOcticDifference at hnb
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))).mp hnb
  have hb01 : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordValuation w c ^ 8 := hb
  have hDiff32Lt : w (c 3 ^ 8 - c 2 ^ 8) < maxCoordValuation w c ^ 8 := by
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination hs.eq,
      Valuation.map_neg]
    exact hb01
  obtain ⟨h0, h1⟩ := max_valuation_diff_bound w _ _ _ hMaxZeroOne2 hb01
  obtain ⟨h3, h2⟩ := max_valuation_diff_bound w _ _ _ (by rw [max_comm]; exact hMaxTwoThree2) hDiff32Lt
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem threshold_case_main (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hTransl : DyadicOcticApproximationBounds) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hs : NondegenerateSolution D c)
    (hAllMax2 : ∀ i, w (c i) = maxCoordValuation w c) (hnb : normalizedOcticDifference w c < 1) (hmn : normalizedCubicMinor D w δ c 2 < normalizedBracketSup D w c) :
    w (weightedSymbol D δ c) ≤ normalizedBracketSup D w c ^ 2 := by
  have hn : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hs.ne
  have hnp : 0 < maxCoordValuation w c := zero_lt_iff.mpr hn
  have hTwoNe12 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h3 : w (c 3) = maxCoordValuation w c := hAllMax2 3
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, hcOneEq⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have hhNe5 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [hcOneEq, mul_zero])
  obtain ⟨A, hcZeroEq2⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have hcOneVal : w (c 1) = w (c 3) * w h := by rw [hcOneEq, map_mul]
  have hhUnit : w h = 1 := by
    have e : w (c 3) * w h = w (c 3) * 1 := by rw [← hcOneVal, mul_one, hAllMax2 1, h3]
    exact mul_left_cancel₀ hN e
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 : w (c 0) = w (c 1) := by rw [hAllMax2 0, hAllMax2 1]
      rw [hcZeroEq2, hcOneEq, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr hhNe5)) e
  have hPowSubEq : A ^ 8 - 1 = octicDifference c / (c 3 * h) ^ 8 := by
    unfold octicDifference; rw [hcZeroEq2, hcOneEq]; field_simp
  have hEightSubNe : A ^ 8 - 1 ≠ 0 := by
    rw [hPowSubEq]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 hhNe5))
    unfold octicDifference; exact sub_ne_zero.mpr hs.off.1
  have hEightSubLt : w (A ^ 8 - 1) < 1 := by
    have hNb := hnb
    unfold normalizedOcticDifference at hNb
    rw [hPowSubEq, map_div₀, map_pow, ← hcOneEq, hAllMax2 1]
    exact hNb
  have hSymbolEq2 : weightedSymbol D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : octicDifference c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold octicDifference; rw [hcZeroEq2, hcOneEq]; field_simp
    have hq : c 1 / c 3 = h := by rw [hcOneEq]; field_simp
    unfold weightedSymbol symbol lam derivativeBracket
    rw [hg, hq]
    unfold octicDifference
    rw [hcZeroEq2, hcOneEq, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hT : w (D h) ≤ normalizedBracketSup D w c := by
    have e : derivativeBracket D c 3 1 = c 3 ^ 2 * D h := by
      unfold derivativeBracket; rw [hcOneEq, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := minor_le_normalized_bound_mul_sq2 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (normalizedBracketSup D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hDerivLe2 : w (D (h * A)) ≤ normalizedBracketSup D w c := by
    have e : derivativeBracket D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold derivativeBracket; rw [hcZeroEq2, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := minor_le_normalized_bound_mul_sq2 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (normalizedBracketSup D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * normalizedBracketSup D w c := by
    have hIdent : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(scaledDeletedRowMinor D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold scaledDeletedRowMinor
      rw [cofactor_expansion_two]
      simp only [Function.comp_apply]
      unfold derivativeBracket
      rw [hcZeroEq2, hcOneEq, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (scaledDeletedRowMinor D δ c 2) ≤ w (c 3) ^ 3 * (w h * normalizedBracketSup D w c) := by
      have e : w (scaledDeletedRowMinor D δ c 2) = normalizedCubicMinor D w δ c 2 * maxCoordValuation w c ^ 3 := by
        unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, hhUnit, one_mul]; exact mul_le_mul' le_rfl hmn.le
    have hApprox73 := approx_cube_bound w δ hap (c 3) (h * A)
    have hApproxCH := approx_cube_bound w δ hap (c 3) h
    have hTwoLe31 : w 2 ≤ 1 := h2.le
    have hFourLe17 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hTwoLe31 hTwoLe31
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at hApprox73
    have hTermLe18 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤
        w (c 3) ^ 3 * (w h * normalizedBracketSup D w c) := by
      rw [map_mul, map_mul, map_pow]
      have hDiffLe8 : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * normalizedBracketSup D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' hApprox73 hT
        · rw [map_mul]; exact mul_le_mul' hApproxCH hDerivLe2
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * normalizedBracketSup D w c) :=
            mul_le_mul' (mul_le_mul' hFourLe17 le_rfl) (le_trans hDiffLe8
              (mul_le_mul' (mul_le_mul' hTwoLe31 le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * normalizedBracketSup D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have hEntriesLt : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * normalizedBracketSup D w c) := by
      rw [hIdent]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) hTermLe18
    rw [map_mul, map_pow] at hEntriesLt
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hEntriesLt
  have hbound := derivation_ratio_identity2 D w δ hap h2 hTwoNe12 ((hTransl K F w δ h2 hap).2) h A hhNe5 hA hEightSubLt
    (normalizedBracketSup D w c) hT hY
  rw [← hSymbolEq2, hhUnit, one_mul] at hbound
  exact hbound

lemma threshold_case_aux (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (ζ : F) (hTransl : DyadicOcticApproximationBounds) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : maxCoordValuation w a ≠ 0) (q : Fin 3 × Bool) :
    normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (selectedColumn a ζ q)) (normalizedBracketSup D w a) := by
  obtain ⟨i, s⟩ := q
  have hCvarEq2 : normalizedCubicMinorSup D w δ (selectedColumn a ζ (i, s)) = normalizedCubicMinorSup D w δ (reorderCoordinates ζ i a) := by
    cases s
    · simp only [selectedColumn, homogeneous_vanish_of_generic, Bool.false_eq_true, ite_false]
    · simp only [selectedColumn, homogeneous_vanish_of_generic, ite_true]
      exact generatorSup_swap_pairs w δ _
  rw [hCvarEq2]
  fin_cases i
  · exact le_max_left _ _
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, derivation_coordinate_estimate D w δ a ζ]
    exact le_max_left _ _
  · exact derivation_diff_estimate D w δ a ζ h2 hap hζ hD (flat_case_selection K F w δ ζ hTransl h2 hap hζ) hn

lemma threshold_case_split (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hTransl : DyadicOcticApproximationBounds) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hs : NondegenerateSolution D c) (hr : IsAdmissibleBlock D w δ c)
    (hem : ¬ firstPairMaxRatio w c < 1) :
    w (weightedSymbol D δ c) ^ 2 ≤ max (max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c)) (normalizedBracketSup D w c ^ 4) := by
  have hAllMax2 := derivation_final_estimate D w δ c hs hr hem
  have hBad := hr
  unfold IsAdmissibleBlock at hBad
  rw [if_neg hem] at hBad
  obtain ⟨_, hnb, _, hjm⟩ := hBad
  have hmn : normalizedCubicMinor D w δ c 2 < normalizedBracketSup D w c := lt_of_le_of_lt (generatorRatio_le w δ c 2) hjm
  have hE := threshold_case_main K F D w δ c hTransl h2 hap hs hAllMax2 hnb hmn
  calc w (weightedSymbol D δ c) ^ 2 ≤ (normalizedBracketSup D w c ^ 2) ^ 2 := pow_le_pow_left' hE 2
    _ = normalizedBracketSup D w c ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

end Estimates23


theorem threshold_case_selection (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hTransl : DyadicOcticApproximationBounds) (hChoiceAx : Choice)
    (hNoBadBase : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hBadAtD : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hRatioLt6 : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) (hn : ¬ normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) :
    size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hTwoLt12 : S.w d 2 < 1 := lt_of_realPart_lt (by
    rw [H, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.projectedUnitValuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hMulLe33 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e, Ne, map_eq_zero_iff _ (algebraMap K F).injective]; norm_num
  set c := selectedColumn a (algebraMap K F z) q with hcDef15
  have hs : NondegenerateSolution D c := (hChoiceAx K F D S.projectedUnitValuation S.δ0 a _ h2 S.generatorPencil2 hζ ha q).1
  have hnA : maxCoordValuation S.projectedUnitValuation a ≠ 0 := coordinate_sup_ne_zero _ a ha.ne
  have hnc : maxCoordValuation S.projectedUnitValuation c ≠ 0 := coordinate_sup_ne_zero _ _ hs.ne
  have hxd : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = primaryBoundSquared D (S.w d) (S.δ d) c :=
    ((hChoiceAx K F D (S.w d) (S.δ d) a _ hTwoLt12 (S.ap d) hζ ha q).2 hBadAtD).1
  have hRatioLt : firstPairMaxRatio (S.w d) c = 1 := le_antisymm (unitA_le_one _ _) (not_lt.mp hRatioLt6)
  have hNumEq := hBadAtD
  unfold IsAdmissibleBlock at hNumEq
  rw [if_neg hRatioLt6] at hNumEq
  obtain ⟨hInitialCond, hOrderLt3, hThirdProp, hLastCond⟩ := hNumEq
  have hNoSmall : ¬ ∃ q', firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    have hRatioLt2 : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q') < 1 := lt_of_realPart_lt (by
      rw [realPart_unitA_congr _ _ H, map_one]; simpa using realPart_lt_of_isReal_lt (isReal_unitA _ hDataZ _) isReal_one hq')
    exact absurd (defect_realPart_congr (S.w d) a _ hζ hMulLe33 (coordinate_sup_ne_zero _ a ha.ne) q q' hs hRatioLt hInitialCond hRatioLt2)
      (not_le.mpr hThirdProp)
  have hRatioNe14 : firstPairMaxRatio S.projectedUnitValuation c = 1 := by
    refine le_antisymm (unitA_le_one _ _) (not_lt.mp fun h => ?_)
    have := realPart_lt_of_isReal_lt (isReal_unitA _ hDataZ _) isReal_one h
    rw [← realPart_unitA_congr _ _ H, hRatioLt] at this; exact lt_irrefl _ this
  have hNotOrderLt : normalizedOcticDifference S.projectedUnitValuation c = 1 := by
    refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp hn)
    have h1 := realPart_lt_of_isReal_lt isReal_one (isReal_unitB _ hDataZ _) h
    have h3 := monotone_L hOrderLt3.le
    rw [realPart_unitB_congr _ _ H] at h3
    exact absurd h3 (not_le.mpr h1)
  have h4 : S.projectedUnitValuation 4 ≤ 1 := by
    have hApprox73 : (4 : F) = 2 * 2 := by norm_num
    rw [hApprox73, map_mul]; exact mul_le_one' h2.le h2.le
  have hFourthTerm : octicPairingBoundTerm D S.projectedUnitValuation c = normalizedBracketSup D S.projectedUnitValuation c ^ 4 := by
    unfold octicPairingBoundTerm
    rw [hNotOrderLt, hRatioNe14]
    simp only [one_pow, mul_one, max_eq_left h4, div_one]
  have hep := defect_twist_invariant (D := D) S.projectedUnitValuation a _ hζ hD q
  have hCVarLogLe : L (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ≤ L (normalizedBracketSup D S.projectedUnitValuation a) := by
    have e1 := Estimates23.threshold_case_aux K F D S.projectedUnitValuation S.δ0 a _ hTransl h2 S.generatorPencil2 hζ hD hnA q
    have e2 := generatorSup_perturb_le S.projectedUnitValuation (S.δ d) S.δ0 (-φ) hc' c hnc
    have hValFactor : L (normalizedCubicMinorSup D S.projectedUnitValuation (S.δ d) c) ≤ L (normalizedBracketSup D S.projectedUnitValuation c) := by
      rw [← realPart_generatorSup_congr _ _ H, ← realPart_normalizedMinorSup_congr _ _ H]; exact monotone_L hLastCond.le
    rw [hep] at e2 hValFactor
    have hEightLe2 : S.projectedUnitValuation 8 ≤ 1 := (valuation_eight_lt_one _ h2).le
    refine le_trans (monotone_L e1) ?_
    rw [realPart_max]; refine max_le ?_ le_rfl
    refine le_trans (monotone_L e2) ?_
    rw [realPart_max]; exact max_le hValFactor (monotone_L (mul_le_of_le_one_left zero_le hEightLe2))
  have hResult := Estimates23.threshold_case_split K F D (S.w d) (S.δ d) c hTransl hTwoLt12 (S.ap d) hs hBadAtD hRatioLt6
  have hLogPow : L (normalizedBracketSup D (S.w d) c ^ 4) = L (normalizedBracketSup D S.projectedUnitValuation a) ^ 4 := by
    rw [map_pow, realPart_normalizedMinorSup_congr _ _ H, hep]
  have hB : L (octicPairingBoundTerm D (S.w d) c) = L (normalizedBracketSup D S.projectedUnitValuation a) ^ 4 := by
    rw [realPart_ratioBound_congr _ _ H, hFourthTerm, map_pow, hep]
  have hA : L ((normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2) ≤ L (normalizedBracketSup D S.projectedUnitValuation a) ^ 4 := by
    have e := monotone_L hThirdProp.le
    rw [realPart_withinPairMinorSup_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, hep] at e
    rw [map_pow, map_mul, realPart_withinPairMinorSup_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, hep]
    calc (L (normalizedBracketPairMax D S.projectedUnitValuation c) * L (normalizedBracketSup D S.projectedUnitValuation a)) ^ 2 ≤ (L (normalizedBracketSup D S.projectedUnitValuation a) * L (normalizedBracketSup D S.projectedUnitValuation a)) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left e _) 2
      _ = L (normalizedBracketSup D S.projectedUnitValuation a) ^ 4 := by rw [← sq, ← pow_mul]
  have hC : L (S.w d (weightedSymbol D (S.δ d) c) ^ 2) ≤ L (normalizedBracketSup D S.projectedUnitValuation a) ^ 4 := by
    refine le_trans (monotone_L hResult) ?_
    rw [realPart_max, realPart_max, hB, hLogPow]
    exact max_le (max_le hA le_rfl) le_rfl
  rw [hxd]
  unfold selectedPrimaryBoundSquared
  rw [dif_neg hNoBadBase, dif_neg hNoSmall]
  apply dim_eq_of_realPart_eq
  rw [map_pow, realPart_max, max_eq_left hCVarLogLe]
  unfold primaryBoundSquared
  rw [if_pos (by rw [hRatioLt, one_pow]; exact hOrderLt3), realPart_max, realPart_max, hB]
  exact le_antisymm (max_le (max_le hA le_rfl) hC) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma approx_square_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) :
    δ 0 = 0 := by
  have := hap.mul 0 0
  simpa using this

lemma approx_product_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hap.mul 1 1
  simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this

lemma approx_quotient_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, approx_square_bound w δ hap, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (approx_product_bound w δ hap))
  rw [Valuation.map_neg]; exact h

lemma approx_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (g h : F) : w (δ (g - h) - δ g + δ h) ≤ w 2 * max (w g) (w h) := by
  have h1 := hap.add g (-h)
  have h2 := hap.mul (-1) h
  rw [Valuation.map_neg, Nat.cast_ofNat] at h1
  rw [Valuation.map_neg, map_one, one_mul, Nat.cast_ofNat, show (-1 : F) * h = -h by ring] at h2
  have e : δ (g - h) - δ g + δ h = (δ (g + -h) - δ g - δ (-h)) +
      ((δ (-h) - -1 * δ h - h * δ (-1)) + h * δ (-1)) := by rw [← sub_eq_add_neg]; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le h1 ?_)
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans h2 ?_) ?_)
  · exact mul_le_mul_right (le_max_right _ _) _
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (approx_quotient_bound w δ hap) (le_max_right _ _)

lemma approx_scalar_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (x : F) (n : ℕ) : w (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) ≤ w 2 * w x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul x (x ^ (n + 1))
    simp only [Nat.cast_ofNat, map_pow] at hm
    have e : δ (x ^ (n + 1 + 1)) - ((((n + 1 : ℕ) : F)) + 1) * x ^ (n + 1) * δ x =
        (δ (x * x ^ (n + 1)) - x * δ (x ^ (n + 1)) - x ^ (n + 1) * δ x) +
        x * (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) := by
      rw [← pow_succ']; push_cast; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_); rw [pow_succ' (w x) (n + 1)]
    · rw [map_mul]
      calc w x * _ ≤ w x * (w 2 * w x ^ (n + 1)) := mul_le_mul_right ih _
        _ = _ := by rw [pow_succ' (w x) (n + 1)]; exact mul_left_comm _ _ _

lemma approx_power_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hTwoNe12 : w 2 ≠ 0) : w 4 * w (δ ζ) ≤ 1 := by
  have hp := approx_scalar_bound w δ hap ζ 7
  rw [show (7 + 1 : ℕ) = 8 from rfl, hζ, valuation_eighth_root_neg_one2 w ζ hζ, one_pow, mul_one] at hp
  have hMulLe33 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) - (δ (-1) - ((7 : ℕ) + 1 : F) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (approx_quotient_bound w δ hap) hp)
  rw [map_mul, map_mul, map_pow, valuation_eighth_root_neg_one2 w ζ hζ, one_pow, mul_one, valuation_eight_eq] at hMulLe33
  have : w 2 * (w 4 * w (δ ζ)) ≤ w 2 * 1 := by
    rw [mul_one]
    calc w 2 * (w 4 * w (δ ζ)) = w 4 * w 2 * w (δ ζ) := by rw [mul_comm (w 4) (w 2), mul_assoc]
      _ ≤ _ := hMulLe33
  exact le_of_mul_le_mul_left this (zero_lt_iff.mpr hTwoNe12)

lemma approx_eighth_root_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (u v : F) (hWitness : v ≠ 0) :
    w (δ (u / v) - (v * δ u - u * δ v) / v ^ 2) ≤ w 2 * w (u / v) := by
  have hm := hap.mul (u / v) v
  rw [Nat.cast_ofNat, div_mul_cancel₀ u hWitness] at hm
  generalize δ (u / v) = t at hm ⊢
  have e : t - (v * δ u - u * δ v) / v ^ 2 = -(δ u - u / v * δ v - v * t) / v := by
    field_simp; ring
  rw [e, map_div₀, Valuation.map_neg,
    div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hWitness))]
  refine le_trans hm (le_of_eq ?_)
  rw [mul_assoc]

lemma defect_twist_lower {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hN : maxCoordValuation w c ≠ 0) (hu : ∀ i, w (c i) = maxCoordValuation w c)
    (i j k : Fin 4) : w (derivativeBracket D c i j / c k ^ 2) ≤ normalizedBracketSup D w c := by
  rw [map_div₀, map_pow, hu, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
  exact minor_le_normalized_bound_mul_sq2 w c hN i j

lemma defect_twist_upper {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 ≤ 1) (hTwoNe12 : w 2 ≠ 0)
    (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hu : ∀ i, w (c i) = maxCoordValuation w c) :
    w (weightedSymbol D δ c) ≤ normalizedBracketSup D w c * max (normalizedCubicMinor D w δ c 2) (normalizedBracketSup D w c) := by
  have hNonzero := hs.ne
  have hN : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hNonzero
  have hbe : octicDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  have two : (2 : F) ≠ 0 := fun h => hTwoNe12 (by rw [h, map_zero])
  have hG : octicDifference c / c 3 ^ 8 = (c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8 := by
    rw [octicDifference]; field_simp
  have hDeriv13 : D (c 1 / c 3) = derivativeBracket D c 3 1 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [derivativeBracket, smul_eq_mul]; field_simp
  have hDeriv03 : D (c 0 / c 3) = derivativeBracket D c 3 0 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [derivativeBracket, smul_eq_mul]; field_simp
  have hDerivPow5 : D (octicDifference c / c 3 ^ 8) =
      8 * (c 0 / c 3) ^ 7 * D (c 0 / c 3) - 8 * (c 1 / c 3) ^ 7 * D (c 1 / c 3) := by
    rw [hG, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have hE : weightedSymbol D δ c = lam D c * c 3 ^ 5 / (2 * c 1 ^ 5) *
      (δ (octicDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (octicDifference c / c 3 ^ 8)) := by
    unfold weightedSymbol symbol
    generalize δ (octicDifference c / c 3 ^ 8) = hApprox12
    generalize D (octicDifference c / c 3 ^ 8) = HeightTransfer4
    generalize δ (c 1 / c 3) = hyBound2
    generalize D (c 1 / c 3) = hYBound8
    field_simp
    try ring
  have hVal03 : w (c 0 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have hVal13 : w (c 1 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have hELe19 : w (δ (octicDifference c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
      8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) ≤ w 2 := by
    rw [hG]
    have p1 := approx_scalar_bound w δ hap (c 0 / c 3) 7
    have p2 := approx_scalar_bound w δ hap (c 1 / c 3) 7
    have s := approx_sum_bound w δ hap ((c 0 / c 3) ^ 8) ((c 1 / c 3) ^ 8)
    rw [show (7 + 1 : ℕ) = 8 from rfl, hVal03, one_pow, mul_one] at p1
    rw [show (7 + 1 : ℕ) = 8 from rfl, hVal13, one_pow, mul_one] at p2
    rw [map_pow, map_pow, hVal03, hVal13, one_pow, max_self, mul_one] at s
    have e : δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) =
        (δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - δ ((c 0 / c 3) ^ 8) + δ ((c 1 / c 3) ^ 8)) +
        (δ ((c 0 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 0 / c 3) ^ 7 * δ (c 0 / c 3)) -
        (δ ((c 1 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le s p1)) p2)
  have hCorrLe := approx_eighth_root_bound w δ hap (c 0) (c 3) h3
  have hPairBound := approx_eighth_root_bound w δ hap (c 1) (c 3) h3
  rw [hVal03, mul_one] at hCorrLe
  rw [hVal13, mul_one] at hPairBound
  have hQ : δ (octicDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (octicDifference c / c 3 ^ 8) =
      (δ (octicDifference c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) * (derivativeBracket D c 3 1 / c 3 ^ 2) +
      8 * (c 0 / c 3) ^ 7 *
        ((δ (c 0 / c 3) - (c 3 * δ (c 0) - c 0 * δ (c 3)) / c 3 ^ 2) * (derivativeBracket D c 3 1 / c 3 ^ 2) -
         (δ (c 1 / c 3) - (c 3 * δ (c 1) - c 1 * δ (c 3)) / c 3 ^ 2) * (derivativeBracket D c 3 0 / c 3 ^ 2)) -
      2 * (c 0 / c 3) ^ 7 * scaledDeletedRowMinor D δ c 2 / c 3 ^ 3 := by
    rw [hDerivPow5, hDeriv03, hDeriv13]
    unfold scaledDeletedRowMinor
    rw [cofactor_expansion_two]
    simp only [Function.comp, derivativeBracket]
    generalize δ (octicDifference c / c 3 ^ 8) = hApprox12
    generalize δ (c 0 / c 3) = hxBound3
    generalize δ (c 1 / c 3) = hyBound2
    field_simp
    ring
  have hTwistLowerOne := defect_twist_lower (D := D) w c hN hu 3 1 3
  have hTwistLowerZero := defect_twist_lower (D := D) w c hN hu 3 0 3
  have hMulLe33 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  set M := max (normalizedCubicMinor D w δ c 2) (normalizedBracketSup D w c) with hM
  have hELe8 : normalizedBracketSup D w c ≤ M := le_max_right _ _
  have hQb : w (δ (octicDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (octicDifference c / c 3 ^ 8)) ≤
      w 2 * M := by
    rw [hQ]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le ?_ ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hELe19 (le_trans hTwistLowerOne hELe8)
    · rw [map_mul, map_mul, map_pow, hVal03, one_pow, mul_one]
      refine le_trans (mul_le_of_le_one_left zero_le hMulLe33) ?_
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul' hCorrLe (le_trans hTwistLowerOne hELe8)
      · rw [map_mul]; exact mul_le_mul' hPairBound (le_trans hTwistLowerZero hELe8)
    · rw [map_div₀, map_mul, map_mul, map_pow, hVal03, one_pow, mul_one, map_pow, hu, mul_div_assoc]
      exact mul_le_mul_right (le_max_left _ _) _
  rw [hE, map_mul, map_div₀, map_mul, map_mul, map_pow, map_pow, hu, hu,
    mul_comm (w 2), div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hN),
    div_mul_eq_mul_div, mul_div_assoc]
  have hLamLe8 : w (lam D c) ≤ normalizedBracketSup D w c := by
    unfold lam
    rw [map_div₀, map_mul, hu, hu, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
    exact minor_le_normalized_bound_mul_sq2 w c hN 3 1
  have hq : w (δ (octicDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (octicDifference c / c 3 ^ 8)) / w 2
      ≤ M := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hTwoNe12), mul_comm M]; exact hQb
  exact mul_le_mul' hLamLe8 hq

lemma valuation_eq_of_unit_mul {F : Type} [Field F] (w : Valuation F Γ) (X Y u : F) (hu : w u = 1)
    (h : X = u * Y) : w X = w Y := by
  rw [h, map_mul, hu, one_mul]

lemma shifted_block_formula {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (htConst : ∀ i, D (t i) = 0)
    (hb : ∀ i, b i = t i * a (π i)) (i j : Fin 4) :
    derivativeBracket D b i j = t i * t j * derivativeBracket D a (π i) (π j) := by
  simp only [derivativeBracket, hb, Derivation.leibniz, htConst, smul_eq_mul, mul_zero, add_zero]
  ring

lemma defect_block_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ i, π (π i) = i)
    (htConst : ∀ i, D (t i) = 0) (hwt : ∀ i, w (t i) = 1) (hb : ∀ i, b i = t i * a (π i))
    (hn : maxCoordValuation w b = maxCoordValuation w a) : normalizedBracketSup D w b = normalizedBracketSup D w a := by
  have hw : ∀ i j, w (derivativeBracket D b i j) = w (derivativeBracket D a (π i) (π j)) := by
    intro i j
    rw [shifted_block_formula a b t π htConst hb, map_mul, map_mul, hwt, hwt, one_mul, one_mul]
  unfold normalizedBracketSup
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hw]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have : w (derivativeBracket D a q.1 q.2) = w (derivativeBracket D b (π q.1) (π q.2)) := by rw [hw, hπ, hπ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))

lemma derivation_block_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (t : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ j, π (π j) = j) ∧ (∀ j, D (t j) = 0) ∧
      (∀ j, w (t j) = 1) ∧ ∀ j, reorderCoordinates ζ i a j = t j * a (π j) := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  fin_cases i
  · refine ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [reorderCoordinates]
  · refine ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [reorderCoordinates]
  · refine ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [reorderCoordinates, hD, h1]

lemma defect_block_compare {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a ζ q) = normalizedBracketSup D w a := by
  have hf : normalizedBracketSup D w (reorderCoordinates ζ q.1 a) = normalizedBracketSup D w a := by
    obtain ⟨t, π, hπ, htConst, hwt, hb⟩ := derivation_block_valuation D w ζ hζ hD a q.1
    refine defect_block_bound w a _ t π hπ htConst hwt hb ?_
    have := coordinate_sup_select_coordinate_block w a ζ hζ (q.1, false)
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  obtain ⟨i, s⟩ := q
  cases s
  · simpa [selectedColumn, homogeneous_vanish_of_generic] using hf
  · simp only [selectedColumn, homogeneous_vanish_of_generic, ite_true]; rw [normalized_minor_sup_swap_pairs]; exact hf

lemma shifted_block_identity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a e f : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D a (fun j => e j + f j) k = deletedRowDerivativeMinor D a e k + deletedRowDerivativeMinor D a f k := by
  rw [cofactor_expansion, cofactor_expansion, cofactor_expansion]; ring

lemma approx_block_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (hMulLe33 : w 8 ≤ 1) (t x : F) (hwt : w t = 1) (ht : w 4 * w (δ t) ≤ 1) :
    w (4 * (δ (t * x) - t * δ x)) ≤ w x := by
  have hm := hap.mul t x
  rw [Nat.cast_ofNat, hwt, one_mul] at hm
  have e : 4 * (δ (t * x) - t * δ x) = 4 * (δ (t * x) - t * δ x - x * δ t) + 4 * δ t * x := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ w 4 * (w 2 * w x) := mul_le_mul_right hm _
      _ = w 8 * w x := by rw [valuation_eight_eq, mul_assoc]
      _ ≤ w x := mul_le_of_le_one_left zero_le hMulLe33
  · rw [map_mul, map_mul]; exact mul_le_of_le_one_left zero_le ht

lemma defect_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a b e' : Fin 4 → F) (k k' : Fin 4) (hN : maxCoordValuation w b ≠ 0)
    (hnA : maxCoordValuation w b = maxCoordValuation w a) (hep : normalizedBracketSup D w b = normalizedBracketSup D w a)
    (hDetEq38 : w (deletedRowDerivativeMinor D b e' k) = w (deletedRowDerivativeMinor D a (δ ∘ a) k'))
    (hDeltaBound28 : ∀ j, w (4 * (δ (b j) - e' j)) ≤ maxCoordValuation w b) :
    normalizedCubicMinor D w δ a k' ≤ max (normalizedCubicMinor D w δ b k) (normalizedBracketSup D w a) := by
  have e1 : scaledDeletedRowMinor D δ b k = 4 * deletedRowDerivativeMinor D b e' k + 4 * deletedRowDerivativeMinor D b (fun j => δ (b j) - e' j) k := by
    unfold scaledDeletedRowMinor
    rw [← mul_add, ← shifted_block_identity]
    congr 2
    funext j
    simp
  have hb : w (4 * deletedRowDerivativeMinor D b (fun j => δ (b j) - e' j) k) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 3 := by
    rw [cofactor_expansion]
    have t : ∀ i j l, w (4 * (δ (b i) - e' i) * derivativeBracket D b j l) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc _ ≤ maxCoordValuation w b * (normalizedBracketSup D w b * maxCoordValuation w b ^ 2) := mul_le_mul' (hDeltaBound28 i) (minor_le_normalized_bound_mul_sq2 w b hN j l)
        _ = normalizedBracketSup D w b * maxCoordValuation w b ^ 3 := by rw [pow_succ' _ 2]; exact mul_left_comm _ _ _
    have e : ∀ (u v s : F) (P Q R : F), 4 * (u * P - v * Q + s * R) =
        4 * u * P - 4 * v * Q + 4 * s * R := by intros; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (t _ _ _) (t _ _ _)) (t _ _ _)
  have ha : w (scaledDeletedRowMinor D δ a k') ≤ max (w (scaledDeletedRowMinor D δ b k)) (normalizedBracketSup D w b * maxCoordValuation w b ^ 3) := by
    have e2 : scaledDeletedRowMinor D δ a k' = 4 * (deletedRowDerivativeMinor D a (δ ∘ a) k') := rfl
    have hValFactor : w (scaledDeletedRowMinor D δ a k') = w (scaledDeletedRowMinor D δ b k - 4 * deletedRowDerivativeMinor D b (fun j => δ (b j) - e' j) k) := by
      rw [e1, add_sub_cancel_right, e2, map_mul, map_mul, hDetEq38]
    rw [hValFactor]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hb)
  unfold normalizedCubicMinor
  rw [← hnA, ← hep]
  exact div_le_max_div_of_le_max (pow_ne_zero _ hN) ha

lemma defect_pair_lower {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (hMulLe33 : w 8 ≤ 1) (a b t : Fin 4 → F)
    (π : Fin 4 → Fin 4) (hb : ∀ j, b j = t j * a (π j)) (hwt : ∀ j, w (t j) = 1)
    (hDeltaT : ∀ j, w 4 * w (δ (t j)) ≤ 1) (hN : maxCoordValuation w b ≠ 0) (hnA : maxCoordValuation w b = maxCoordValuation w a)
    (hep : normalizedBracketSup D w b = normalizedBracketSup D w a)
    (hDetEq38 : ∀ k, w (deletedRowDerivativeMinor D b (fun j => t j * δ (a (π j))) (π k)) = w (deletedRowDerivativeMinor D a (δ ∘ a) k)) :
    normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ b) (normalizedBracketSup D w a) := by
  refine Finset.sup_le fun k _ => le_trans (defect_pair_bound w δ a b _ (π k) k hN hnA hep
    (hDetEq38 k) ?_) (max_le_max (generatorRatio_le w δ b _) le_rfl)
  intro j
  rw [hb j]
  refine le_trans (approx_block_bound w δ hap hMulLe33 (t j) (a (π j)) (hwt j) (hDeltaT j)) ?_
  rw [hnA]; exact coordinate_le_sup2 w a _

lemma normalized_cubic_minor_sup_le_max_selected_column {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 ≤ 1) (hTwoNe12 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hN : maxCoordValuation w a ≠ 0)
    (q : Fin 3 × Bool) : normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (selectedColumn a ζ q)) (normalizedBracketSup D w a) := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hMulLe33 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  have hδ1 : w 4 * w (δ 1) ≤ 1 :=
    le_trans (mul_le_mul_right (approx_product_bound w δ hap) _) (by rw [← valuation_eight_eq]; exact hMulLe33)
  have hRootAux10 := approx_power_bound w δ hap ζ hζ hTwoNe12
  obtain ⟨i, s⟩ := q
  have hnA : maxCoordValuation w (reorderCoordinates ζ i a) = maxCoordValuation w a := by
    have := coordinate_sup_select_coordinate_block w a ζ hζ (i, false)
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  have hep : normalizedBracketSup D w (reorderCoordinates ζ i a) = normalizedBracketSup D w a := by
    have := defect_block_compare (D := D) w a ζ hζ hD (i, false)
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  have hN' : maxCoordValuation w (reorderCoordinates ζ i a) ≠ 0 := by rw [hnA]; exact hN
  have hf : normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (reorderCoordinates ζ i a)) (normalizedBracketSup D w a) := by
    fin_cases i
    · exact le_max_left _ _
    · refine defect_pair_lower w δ hap hMulLe33 a _ ![1, 1, 1, 1] ![0, 2, 1, 3] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [reorderCoordinates]
      · intro j; fin_cases j <;> simp
      · intro j; fin_cases j <;> simpa using hδ1
      · intro k
        fin_cases k
        all_goals
        first
        | (apply valuation_eq_of_unit_mul w _ _ (1) (by simp [h1])
           simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-1) (by simp [h1])
           simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
    · refine defect_pair_lower w δ hap hMulLe33 a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [reorderCoordinates]
      · intro j; fin_cases j <;> simp [h1]
      · intro j; fin_cases j <;> simpa using (by assumption : _)
      · intro k
        fin_cases k
        all_goals
        first
        | (apply valuation_eq_of_unit_mul w _ _ (1) (by simp [h1])
           simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-1) (by simp [h1])
           simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (ζ) (by simp [h1])
           simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-ζ) (by simp [h1])
           simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (ζ ^ 2) (by simp [h1])
           simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-ζ ^ 2) (by simp [h1])
           simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, reorderCoordinates, hD, Derivation.leibniz] <;> ring1)
  cases s
  · simpa [selectedColumn, homogeneous_vanish_of_generic] using hf
  · simp only [selectedColumn, homogeneous_vanish_of_generic, ite_true]; rw [generatorSup_swap_pairs]; exact hf

lemma eq_of_realPart_eq {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (realPart_lt_of_isReal_lt hx hy h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (realPart_lt_of_isReal_lt hy hx h1))

lemma coordinateSup_dominant_index {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hN : maxCoordValuation w b ≠ 0) (he : firstPairMaxRatio w b = 1) (hn : normalizedOcticDifference w b < 1) :
    w (b 0) = maxCoordValuation w b ∧ w (b 1) = maxCoordValuation w b := by
  unfold firstPairMaxRatio at he
  unfold normalizedOcticDifference octicDifference at hn
  rw [div_eq_one_iff_eq hN] at he
  rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))] at hn
  rcases lt_trichotomy (w (b 0)) (w (b 1)) with h | h | h
  · exfalso
    rw [max_eq_right h.le] at he
    have hMulLe33 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hMulLe33, map_pow, he] at hn
    exact lt_irrefl _ hn
  · rw [← h, max_self] at he; exact ⟨he, h ▸ he⟩
  · exfalso
    rw [max_eq_left h.le] at he
    have hMulLe33 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow, he] at hn
    exact lt_irrefl _ hn

theorem valuation_case_main (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hTransl : DyadicOcticApproximationBounds) (hChoiceAx : Choice)
    (hNoBadBase : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hBadAtD : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hRatioLt6 : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) (hn : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (ht : ¬ normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) :
    size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hTwoLt12 : S.w d 2 < 1 := lt_of_realPart_lt (by
    rw [H, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoNe : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.projectedUnitValuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hs : NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := (hChoiceAx K F D S.projectedUnitValuation S.δ0 a _ h2 S.generatorPencil2 hζ ha q).1
  have hxd : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) =
      primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) :=
    ((hChoiceAx K F D (S.w d) (S.δ d) a _ hTwoLt12 (S.ap d) hζ ha q).2 hBadAtD).1
  set c := selectedColumn a (algebraMap K F z) q with hcDef15
  have hNDef16 := coordinate_sup_ne_zero (S.w d) c hs.ne
  have hNumEq := hBadAtD
  unfold IsAdmissibleBlock at hNumEq
  rw [if_neg hRatioLt6] at hNumEq
  obtain ⟨hEqOne2, r1, r2, hQuotLe4⟩ := hNumEq
  have e1 : firstPairMaxRatio (S.w d) c = 1 := le_antisymm (unitA_le_one _ _) (not_lt.mp hRatioLt6)
  have u1 := coordinateSup_dominant_index (S.w d) c hNDef16 e1 r1
  have hBound := coordinateSup_dominant_index (S.w d) (swapPairs3 c) (by rw [coordinate_sup_swap_pairs]; exact hNDef16) hEqOne2
    (by rw [normalized_octic_diff_swap_pairs _ _ hs.eq]; exact r1)
  rw [coordinate_sup_swap_pairs] at hBound
  have hud : ∀ i, S.w d (c i) = maxCoordValuation (S.w d) c := by
    intro i
    fin_cases i
    · exact u1.1
    · exact u1.2
    · exact hBound.1
    · exact hBound.2
  have hu0 : ∀ i, S.projectedUnitValuation (c i) = maxCoordValuation S.projectedUnitValuation c := fun i =>
    eq_of_realPart_eq (hDataZ _) (isReal_coordinateSup _ hDataZ c) (by rw [← H, hud, realPart_coordinateSup_congr _ _ H])
  have hua : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨t, π, hπ, htConst, hwt, hb⟩ := derivation_block_valuation D S.projectedUnitValuation _ hζ hD a q.1
    have hf : ∀ j, S.projectedUnitValuation (reorderCoordinates (algebraMap K F z) q.1 a j) = maxCoordValuation S.projectedUnitValuation a := by
      rw [← coordinate_sup_select_coordinate_block S.projectedUnitValuation a _ hζ q]
      obtain ⟨i', s⟩ := q
      cases s
      · intro j; exact hu0 j
      · intro j
        have := hu0 (σ j)
        simp only [hcDef15, selectedColumn, homogeneous_vanish_of_generic, ite_true, swap_pairs_apply, swapIndex_swapIndex] at this
        exact this
    intro i
    have := hf (π i)
    rwa [hb, hπ, map_mul, hwt, one_mul] at this
  have hCoordSupNe := coordinate_sup_ne_zero S.projectedUnitValuation a ha.ne
  have hNoSmall : ¬ ∃ q', firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    rw [rootTwist_coordinateSup_eq S.projectedUnitValuation a _ hζ hCoordSupNe] at hq'
    exact lt_irrefl _ (hua _ ▸ hq'.1)
  have hx0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    unfold selectedPrimaryBoundSquared
    rw [dif_neg hNoBadBase, dif_neg hNoSmall]
  have hBaseDefectEq : normalizedBracketSup D S.projectedUnitValuation c = normalizedBracketSup D S.projectedUnitValuation a := defect_block_compare S.projectedUnitValuation a _ hζ hD q
  have hPlaceDefectEq : normalizedBracketSup D (S.w d) c = normalizedBracketSup D (S.w d) a := defect_block_compare (S.w d) a _ hζ hD q
  have hLogDefectEq : L (normalizedBracketSup D (S.w d) c) = L (normalizedBracketSup D S.projectedUnitValuation a) := by rw [realPart_normalizedMinorSup_congr _ _ H, hBaseDefectEq]
  have hLogComponentEq : L (normalizedBracketPairMax D (S.w d) c) = L (normalizedBracketSup D S.projectedUnitValuation a) := by
    apply le_antisymm
    · rw [← hLogDefectEq]; exact monotone_L r2.le
    · rw [realPart_withinPairMinorSup_congr _ _ H, ← hBaseDefectEq]; exact monotone_L (not_lt.mp ht)
  have hCvarLeD : normalizedCubicMinorSup D (S.w d) (S.δ d) a ≤ normalizedBracketSup D (S.w d) a := by
    refine le_trans (normalized_cubic_minor_sup_le_max_selected_column (S.w d) (S.δ d) (S.ap d) hTwoLt12.le hTwoNe a _ hζ hD
      (coordinate_sup_ne_zero _ a ha.ne) q) (max_le ?_ le_rfl)
    rw [← hPlaceDefectEq]; exact hQuotLe4.le
  have hLogCVarBound : L (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ≤ L (normalizedBracketSup D S.projectedUnitValuation a) := by
    have e := generatorSup_perturb_le S.projectedUnitValuation (S.δ d) S.δ0 (-φ) hc' a hCoordSupNe
    have hMulLe33 : S.projectedUnitValuation 8 ≤ 1 := (valuation_eight_lt_one S.projectedUnitValuation h2).le
    refine le_trans (monotone_L e) ?_
    rw [realPart_max]
    refine max_le ?_ (monotone_L (mul_le_of_le_one_left zero_le hMulLe33))
    rw [← realPart_generatorSup_congr _ _ H, ← realPart_normalizedMinorSup_congr _ _ H]
    exact monotone_L hCvarLeD
  have hValLe2 : S.w d (weightedSymbol D (S.δ d) c) ≤ normalizedBracketSup D (S.w d) c * normalizedBracketSup D (S.w d) c := by
    refine le_trans (defect_twist_upper (S.w d) (S.δ d) (S.ap d) hTwoLt12.le hTwoNe c hs hud) ?_
    exact mul_le_mul_right (max_le (le_trans (generatorRatio_le _ _ _ 2) hQuotLe4.le) le_rfl) _
  have hzu : primaryBoundSquared D (S.w d) (S.δ d) c ≤ normalizedBracketSup D (S.w d) c ^ 4 := by
    have hApprox73 : normalizedBracketSup D (S.w d) c ^ 4 = (normalizedBracketSup D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2 := by
      rw [← sq, ← pow_mul]
    unfold primaryBoundSquared
    refine max_le (max_le ?_ ?_) ?_
    · rw [hApprox73]
      exact pow_le_pow_left₀ zero_le (mul_le_mul_left r2.le _) 2
    · unfold octicPairingBoundTerm
      rw [e1, one_pow, one_pow, one_mul, mul_one]
      by_cases hm0 : max (normalizedOcticDifference (S.w d) c) (S.w d 4) = 0
      · rw [hm0, div_zero]; exact zero_le
      · rw [div_le_iff₀ (zero_lt_iff.mpr hm0)]
        refine mul_le_mul_right ?_ _
        calc normalizedOcticDifference (S.w d) c ^ 2 = normalizedOcticDifference (S.w d) c * normalizedOcticDifference (S.w d) c := sq _
          _ ≤ normalizedOcticDifference (S.w d) c * 1 := mul_le_mul_right r1.le _
          _ = normalizedOcticDifference (S.w d) c := mul_one _
          _ ≤ _ := le_max_left _ _
    · split_ifs
      · rw [hApprox73]; exact pow_le_pow_left₀ zero_le hValLe2 2
      · exact zero_le
  have hSqLeD : (normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) c := by
    unfold primaryBoundSquared; exact le_trans (le_max_left _ _) (le_max_left _ _)
  apply dim_eq_of_realPart_eq
  rw [hxd, hx0]
  apply le_antisymm
  · refine le_trans (monotone_L hzu) ?_
    rw [map_pow, map_pow, hLogDefectEq, realPart_max, max_eq_left hLogCVarBound]
  · refine le_trans ?_ (monotone_L hSqLeD)
    rw [map_pow, map_pow, realPart_max, max_eq_left hLogCVarBound, map_mul, hLogComponentEq, hLogDefectEq, ← sq, ← pow_mul]

theorem derivation_cancel_lead {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hap : IsApproximateDerivation2 2 w δ)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) : IsApproximateDerivation2 2 w δ' := by
  have a1 := hap.add
  have a2 := hap.mul
  have a3 := hap.prime
  simp only [Nat.cast_ofNat] at a1 a2 a3
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩ <;> simp only [Nat.cast_ofNat]
  · have e : δ' (g + h) - δ' g - δ' h = (δ (g + h) - δ g - δ h) +
        ((δ' (g + h) - δ (g + h) - φ * D (g + h)) - (δ' g - δ g - φ * D g) -
          (δ' h - δ h - φ * D h)) := by rw [D.map_add]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a1 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (mul_le_mul_right (Valuation.map_add _ _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_left _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_right _ _) _)
  · have e : δ' (g * h) - g * δ' h - h * δ' g = (δ (g * h) - g * δ h - h * δ g) +
        ((δ' (g * h) - δ (g * h) - φ * D (g * h)) - g * (δ' h - δ h - φ * D h) -
          h * (δ' g - δ g - φ * D g)) := by rw [D.leibniz]; simp only [smul_eq_mul]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a2 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc w g * w (δ' h - δ h - φ * D h) ≤ w g * (w 2 * w h) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
    · rw [map_mul]
      calc w h * w (δ' g - δ g - φ * D g) ≤ w h * (w 2 * w g) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
  · have hD : D 2 = 0 := by
      have := D.map_natCast 2
      simpa using this
    have e : δ' 2 - 2 = (δ 2 - 2) + (δ' 2 - δ 2 - φ * D 2) := by rw [hD]; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le a3 (hc _))

theorem derivation_cancel_second {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (i j : Fin 4) :
    derivativeBracket D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
  unfold derivativeBracket; field_simp [hc i, hc j]

theorem derivation_cancel_third {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hEntriesLt : ∀ i, w (c i) = maxCoordValuation w c)
    (ht : normalizedBracketPairMax D w c < normalizedBracketSup D w c) : w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
  set N := maxCoordValuation w c with hNSpec
  have hN : N ≠ 0 := coordinate_sup_ne_zero w c hs.ne
  have hN2 : 0 < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := normalizedBracketSup D w c with hE
  have hNoSmall : 0 < E := zero_lt_iff.mpr (normalizedMinorSup_ne_zero w c hs)
  set x : Fin 4 → F := fun i => D (c i) / c i with hx
  have hMinorEq : ∀ i j, w (derivativeBracket D c i j) = N ^ 2 * w (x j - x i) := by
    intro i j
    rw [derivation_cancel_second D c hs.ne i j, map_mul, map_mul, hEntriesLt i, hEntriesLt j, sq]
  have small : ∀ i j, w (derivativeBracket D c i j) < E * N ^ 2 → w (x j - x i) < E := by
    intro i j h
    by_contra h'
    rw [not_lt] at h'
    have := mul_le_mul_right h' (N ^ 2)
    rw [← hMinorEq, mul_comm] at this
    exact absurd h (not_lt.mpr this)
  have hEntryLt : ∀ i j, w (x j - x i) < E → w (derivativeBracket D c i j) < E * N ^ 2 := by
    intro i j h
    rw [hMinorEq, mul_comm E]
    exact mul_lt_mul_of_pos_left h hN2
  have hnn : max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) < E * N ^ 2 := by
    have := ht
    unfold normalizedBracketPairMax at this
    rwa [div_lt_iff₀ hN2] at this
  have hEqZeroOne2 := small 0 1 (lt_of_le_of_lt (le_max_left _ _) hnn)
  have h23 := small 2 3 (lt_of_le_of_lt (le_max_right _ _) hnn)
  refine le_antisymm (minor_le_normalized_bound_mul_sq2 w c hN 1 3) ?_
  by_contra hEstimate13_2
  rw [not_le] at hEstimate13_2
  have h13 := small 1 3 hEstimate13_2
  have hy : ∀ i, w (x i - x 3) < E := by
    intro i
    fin_cases i
    · have e : x 0 - x 3 = -(x 1 - x 0) - (x 3 - x 1) := by ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hEqZeroOne2) h13)
    · have e : x 1 - x 3 = -(x 3 - x 1) := by ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h13
    · have e : x 2 - x 3 = -(x 3 - x 2) := by ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h23
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact hNoSmall
  have hMinorStrictBound : ∀ i j, w (derivativeBracket D c i j) < E * N ^ 2 := by
    intro i j
    apply hEntryLt
    have e : x j - x i = (x j - x 3) - (x i - x 3) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hy j) (hy i))
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
  have hENSq : E * N ^ 2 = w (derivativeBracket D c p.1 p.2) := by
    rw [hE]; unfold normalizedBracketSup; rw [hp, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact lt_irrefl _ (hENSq ▸ hMinorStrictBound p.1 p.2)

theorem derivation_cancel_combined {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : NondegenerateSolution D c) : octicDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
  have h3 := hs.ne 3
  unfold octicDifference
  field_simp
  linear_combination hs.eq

theorem small_valuation_root_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (z : F)
    (hz : w z ≤ 1) (h : w (z ^ 2 + 2 * z) < 1) : w z < 1 := by
  by_contra h'
  have e : w z = 1 := le_antisymm hz (not_lt.mp h')
  have h1 : w (2 * z) < w (z ^ 2) := by
    rw [map_mul, map_pow, e]; simpa using h2
  rw [Valuation.map_add_eq_of_lt_left _ h1, map_pow, e, one_pow] at h
  exact lt_irrefl _ h

theorem small_valuation_unit_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w B = 1) (hMulLe33 : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 ∧ w (B ^ 4 - 1) < 1 := by
  have hBPowSub : ∀ n : ℕ, w (B ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_pow, hB, one_pow]) (by rw [map_one]))
  have hB4Lt : w (B ^ 4 - 1) < 1 := small_valuation_root_bound w h2 _ (hBPowSub 4) (by
    have e : (B ^ 4 - 1) ^ 2 + 2 * (B ^ 4 - 1) = B ^ 8 - 1 := by ring
    rw [e]; exact hMulLe33)
  have s2 : w (B ^ 2 - 1) < 1 := small_valuation_root_bound w h2 _ (hBPowSub 2) (by
    have e : (B ^ 2 - 1) ^ 2 + 2 * (B ^ 2 - 1) = B ^ 4 - 1 := by ring
    rw [e]; exact hB4Lt)
  have s1 : w (B - 1) < 1 := small_valuation_root_bound w h2 _ (by simpa using hBPowSub 1) (by
    have e : (B - 1) ^ 2 + 2 * (B - 1) = B ^ 2 - 1 := by ring
    rw [e]; exact s2)
  exact ⟨s1, hB4Lt⟩

theorem derivation_case_lead_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hTwoNe2 : (2 : F) ≠ 0) :
    weightedSymbol D δ c = D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
            (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4 +
      (D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
          ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4 := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hg : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
    rw [← derivation_cancel_combined D c hs]
    refine div_ne_zero ?_ (pow_ne_zero _ h3)
    unfold octicDifference; exact sub_ne_zero.mpr hs.off.1
  set B := c 2 / c 3 with hFlat15
  set h := c 1 / c 3 with hhDef2
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have hhNe6 : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [hhDef2]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have hDerivEq38 : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, D.leibniz_pow, D.map_one_eq_zero]; simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hLamLe8 : lam D c = D h / h := by
    unfold lam derivativeBracket
    rw [hD1, hc1]
    field_simp
    ring
  have hbe : octicDifference c = (B ^ 8 - 1) * c 3 ^ 8 := by
    rw [← derivation_cancel_combined D c hs]; field_simp
  unfold weightedSymbol
  rw [derivation_cancel_combined D c hs, ← hFlat15, ← hhDef2, hLamLe8, hbe, hc1]
  unfold symbol
  rw [hDerivEq38]
  clear_value B h
  generalize δ (B ^ 8 - 1) = G
  generalize δ h = dehomogenize11
  generalize δ B = hMAux
  generalize D h = denomPoly
  generalize D B = DerivationBasis
  field_simp
  ring

theorem derivation_case_lead_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    scaledDeletedRowMinor D δ c 0 = 4 * (δ (c 1) * derivativeBracket D c 2 3 - δ (c 2) * derivativeBracket D c 1 3 + δ (c 3) * derivativeBracket D c 1 2) ∧
    scaledDeletedRowMinor D δ c 1 = 4 * (δ (c 0) * derivativeBracket D c 2 3 - δ (c 2) * derivativeBracket D c 0 3 + δ (c 3) * derivativeBracket D c 0 2) ∧
    scaledDeletedRowMinor D δ c 2 = 4 * (δ (c 0) * derivativeBracket D c 1 3 - δ (c 1) * derivativeBracket D c 0 3 + δ (c 3) * derivativeBracket D c 0 1) ∧
    scaledDeletedRowMinor D δ c 3 = 4 * (δ (c 0) * derivativeBracket D c 1 2 - δ (c 1) * derivativeBracket D c 0 2 + δ (c 2) * derivativeBracket D c 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold scaledDeletedRowMinor; rw [cofactor_expansion]; rfl)

theorem derivation_case_cross_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) = scaledDeletedRowMinor D δ c 0 / (c 1 * c 2 * c 3) +
      4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  set B := c 2 / c 3 with hFlat15
  set h := c 1 / c 3 with hhDef2
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have hhNe6 : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [hhDef2]; field_simp
  have hcTwo : c 2 = B * c 3 := by rw [hFlat15]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have hLeibniz8 : D (c 2) = B * D (c 3) + c 3 * D B := by
    rw [hcTwo, D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold symbol
  rw [(derivation_case_lead_bound D δ c).1]
  unfold derivativeBracket
  generalize δ (c 1) = e1 at *
  generalize δ (c 2) = e2 at *
  generalize δ (c 3) = hValFactor at *
  generalize δ h = dehomogenize11
  generalize δ B = hMAux
  rw [hD1, hLeibniz8]
  clear_value B h
  rw [hc1, hcTwo]
  generalize D h = denomPoly
  generalize D B = DerivationBasis
  generalize D (c 3) = ThetaBoundsFromHalfPeriods
  field_simp
  ring

theorem derivation_case_cross_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaledDeletedRowMinor D δ c 1 - c 1 ^ 7 * scaledDeletedRowMinor D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        derivativeBracket D c 2 3 := by
  rw [(derivation_case_lead_bound D δ c).1, (derivation_case_lead_bound D δ c).2.1]
  unfold derivativeBracket
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * hX -
    (4 * (c 2 * δ (c 3) - c 3 * δ (c 2))) * hY

theorem derivation_case_twist_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaledDeletedRowMinor D δ c 2 + c 2 ^ 7 * scaledDeletedRowMinor D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        derivativeBracket D c 1 3 := by
  rw [(derivation_case_lead_bound D δ c).1, (derivation_case_lead_bound D δ c).2.2.1]
  unfold derivativeBracket
  linear_combination (4 * (D (c 1) * δ (c 3) - D (c 3) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 3) - c 3 * δ (c 1))) * hY

theorem derivation_case_twist_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaledDeletedRowMinor D δ c 3 + c 3 ^ 7 * scaledDeletedRowMinor D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        derivativeBracket D c 1 2 := by
  rw [(derivation_case_lead_bound D δ c).1, (derivation_case_lead_bound D δ c).2.2.2]
  unfold derivativeBracket
  linear_combination (4 * (D (c 1) * δ (c 2) - D (c 2) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 2) - c 2 * δ (c 1))) * hY

theorem derivation_case_sum_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : NondegenerateSolution D c) (i : Fin 4) :
    D (c i / c 3) / (c i / c 3) = derivativeBracket D c 3 i / (c i * c 3) := by
  have hi := hs.ne i
  have h3 := hs.ne 3
  have e : c i = c i / c 3 * c 3 := by field_simp
  have hD : D (c i) = c i / c 3 * D (c 3) + c 3 * D (c i / c 3) := by
    conv_lhs => rw [e]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold derivativeBracket
  rw [hD]
  generalize D (c i / c 3) = X
  field_simp
  ring

theorem derivation_case_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (hEntriesLt : ∀ i, w (c i) = maxCoordValuation w c)
    (hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
      < maxCoordValuation w c ^ 8)
    (hj1 : normalizedCubicMinorSup D w δ c ≤ normalizedBracketSup D w c) (hj2 : normalizedBracketSup D w c ≤ normalizedCubicMinorSup D w δ c)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    w (scaledDeletedRowMinor D δ c 0) = normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
  set N := maxCoordValuation w c with hNDef16
  have hN : N ≠ 0 := coordinate_sup_ne_zero w c hs.ne
  have hCubePos : 0 < N ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hN7Pos : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := normalizedBracketSup D w c with hRatioLt6
  have hE : 0 < E := zero_lt_iff.mpr (normalizedMinorSup_ne_zero w c hs)
  have hEN2Pos : 0 < E * N ^ 2 := mul_pos hE (zero_lt_iff.mpr (pow_ne_zero _ hN))
  set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with hSigmaEq
  have hM0Le : w (scaledDeletedRowMinor D δ c 0) ≤ E * N ^ 3 := by
    have := le_trans (generatorRatio_le w δ c 0) hj1
    unfold normalizedCubicMinor at this
    rwa [div_le_iff₀ hCubePos] at this
  refine le_antisymm hM0Le ?_
  by_contra hlt
  rw [not_le] at hlt
  have step : ∀ (m : Fin 4) (s : F) (i j : Fin 4), w s = N ^ 7 →
      c 0 ^ 7 * scaledDeletedRowMinor D δ c m + s * scaledDeletedRowMinor D δ c 0 = σ * derivativeBracket D c i j → normalizedCubicMinor D w δ c m < E := by
    intro m s i j hValS e
    have h0 : w (c 0 ^ 7 * scaledDeletedRowMinor D δ c m) < N ^ 7 * (E * N ^ 3) := by
      have e' : c 0 ^ 7 * scaledDeletedRowMinor D δ c m = σ * derivativeBracket D c i j - s * scaledDeletedRowMinor D δ c 0 := by rw [← e]; ring
      rw [e']
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w σ * w (derivativeBracket D c i j) ≤ w σ * (E * N ^ 2) := mul_le_mul_right (minor_le_normalized_bound_mul_sq2 w c hN i j) _
          _ < N ^ 8 * (E * N ^ 2) := mul_lt_mul_of_pos_right hσ hEN2Pos
          _ = N ^ 7 * (E * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [map_mul, hValS]; exact mul_lt_mul_of_pos_left hlt hN7Pos
    rw [map_mul, map_pow, hEntriesLt 0] at h0
    unfold normalizedCubicMinor
    rw [div_lt_iff₀ hCubePos]
    by_contra h'
    rw [not_lt] at h'
    exact absurd h0 (not_lt.mpr (mul_le_mul_right h' _))
  have m1 := step 1 (-(c 1 ^ 7)) 2 3 (by rw [Valuation.map_neg, map_pow, hEntriesLt 1])
    (by rw [← derivation_case_cross_bound D δ c hX hY]; ring)
  have hStep2 := step 2 (c 2 ^ 7) 1 3 (by rw [map_pow, hEntriesLt 2]) (derivation_case_twist_estimate D δ c hX hY)
  have hStep3 := step 3 (c 3 ^ 7) 1 2 (by rw [map_pow, hEntriesLt 3]) (derivation_case_twist_bound D δ c hX hY)
  have m0 : normalizedCubicMinor D w δ c 0 < E := by
    unfold normalizedCubicMinor; rw [div_lt_iff₀ hCubePos]; exact hlt
  have : normalizedCubicMinorSup D w δ c < E := by
    unfold normalizedCubicMinorSup
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    fin_cases k
    · exact m0
    · exact m1
    · exact hStep2
    · exact hStep3
  exact absurd hj2 (not_le.mpr this)

theorem valuation_case_selection (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hTransl : DyadicOcticApproximationBounds) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hs : NondegenerateSolution D c)
    (hEntriesLt : ∀ i, w (c i) = maxCoordValuation w c) (hnb : normalizedOcticDifference w c < 1) (ht : normalizedBracketPairMax D w c < normalizedBracketSup D w c)
    (hj1 : normalizedCubicMinorSup D w δ c ≤ normalizedBracketSup D w c) (hj2 : normalizedBracketSup D w c ≤ normalizedCubicMinorSup D w δ c) :
    w (weightedSymbol D δ c) = normalizedBracketSup D w c ^ 2 := by
  obtain ⟨hPartOne, hPartTwo⟩ := hTransl K F w δ h2 hap
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hEightNeZero : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  set N := maxCoordValuation w c with hNDef16
  have hN : N ≠ 0 := coordinate_sup_ne_zero w c hs.ne
  have hMaxPowPos2 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := normalizedBracketSup D w c with hRatioLt6
  have hE : 0 < E := zero_lt_iff.mpr (normalizedMinorSup_ne_zero w c hs)
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have hVal23 : w (c 2 / c 3) = 1 := by rw [map_div₀, hEntriesLt, hEntriesLt, div_self hN]
  have hValRatio2 : w (c 1 / c 3) = 1 := by rw [map_div₀, hEntriesLt, hEntriesLt, div_self hN]
  have hRatio8Lt : w ((c 2 / c 3) ^ 8 - 1) < 1 := by
    rw [← derivation_cancel_combined D c hs, map_div₀, map_pow, hEntriesLt 3]
    exact hnb
  obtain ⟨hB1, hBTwo⟩ := small_valuation_unit_bound w h2 _ hVal23 hRatio8Lt
  have h4 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hρ : w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
      ((c 2 / c 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt (hPartTwo _ hB1) (max_lt ?_ (max_lt h4 hRatio8Lt))
    rw [map_mul]
    have : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 := le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [map_pow, hVal23, one_pow]) (by rw [map_one]))
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le this) h2
  have hValPow4 : ∀ i, w (c i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hEntriesLt]
  have hP : w (c 0 ^ 4 - c 1 ^ 4) < N ^ 4 := by
    by_contra hP'
    have hDiff01 : w (c 0 ^ 4 - c 1 ^ 4) = N ^ 4 := le_antisymm
      (le_trans (Valuation.map_sub _ _ _) (max_le (hValPow4 0).le (hValPow4 1).le)) (not_lt.mp hP')
    have hb : octicDifference c = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) := by
      unfold octicDifference; ring
    have hTwoLt : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [hDiff01, map_mul, hValPow4]; exact mul_lt_of_lt_one_left (hMaxPowPos2 4) h2
    have : normalizedOcticDifference w c = 1 := by
      unfold normalizedOcticDifference
      rw [hb, map_mul, Valuation.map_add_eq_of_lt_left _ hTwoLt, hDiff01, ← pow_add]
      exact div_self (pow_ne_zero _ hN)
    exact absurd hnb (by rw [this]; exact lt_irrefl 1)
  have hee : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 =
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hR : w (c 0 ^ 4 - c 2 ^ 4) ≤ N ^ 4 :=
    le_trans (Valuation.map_sub _ _ _) (max_le (hValPow4 0).le (hValPow4 2).le)
  have hTLe2 : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ N ^ 4 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le (hValPow4 0).le (hValPow4 3).le)) (hValPow4 1).le))
      (hValPow4 2).le)
  have hPR : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) < N ^ 8 := by
    rw [map_mul, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact lt_of_le_of_lt (mul_le_mul_right hR _) (mul_lt_mul_of_pos_right hP (hMaxPowPos2 4))
  have he : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) < N ^ 4 := by
    by_contra hCorrBound
    have hApprox73 := le_antisymm hTLe2 (not_lt.mp hCorrBound)
    have lhs : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2) = N ^ 8 := by
      rw [map_pow, hApprox73, ← pow_mul]
    have rhs : w (2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) < N ^ 8 := by
      rw [map_mul]
      refine lt_of_le_of_lt (mul_le_mul_right (le_trans (Valuation.map_add _ _ _)
        (max_le hPR.le ?_)) _) (mul_lt_of_lt_one_left (hMaxPowPos2 8) h2)
      rw [map_mul, hApprox73, hValPow4, ← pow_add]
    rw [hee] at lhs
    exact absurd lhs (ne_of_lt rhs)
  have hsq : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) < N ^ 8 := by
    rw [hee, mul_div_cancel_left₀ _ hTwoNe2]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hPR ?_)
    rw [map_mul, hValPow4, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right he (hMaxPowPos2 4)
  have hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) < N ^ 8 := by
    have r1 := hPartOne c hs.eq
    rw [← hNDef16] at r1
    set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    set q := (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2
    have e : σ = (σ + q) - q := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt r1 (mul_lt_of_lt_one_left (hMaxPowPos2 8) h2)) hsq)
  have hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0 := by linear_combination hs.eq
  have hDerivPow8 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := by
    intro x
    rw [D.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    rw [map_add, map_add, hDerivPow8, hDerivPow8, hDerivPow8, hDerivPow8] at e
    have : 8 * (c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
        c 3 ^ 7 * D (c 3)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left hEightNeZero
  have hm0 := derivation_case_sum_bound D w δ c hs hEntriesLt hσ hj1 hj2 hX hY
  have hla : w (D (c 1 / c 3) / (c 1 / c 3)) = E := by
    rw [derivation_case_sum_estimate D c hs 1, map_div₀, map_mul, hEntriesLt, hEntriesLt,
      show derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 by unfold derivativeBracket; ring, Valuation.map_neg,
      derivation_cancel_third D w c hs hEntriesLt ht, ← sq, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have hLogDerivativeLe : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ E := by
    rw [derivation_case_sum_estimate D c hs 2, map_div₀, map_mul, hEntriesLt, hEntriesLt, ← sq,
      div_le_iff₀ (hMaxPowPos2 2)]
    exact minor_le_normalized_bound_mul_sq2 w c hN 3 2
  have hIndexJ : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) = E := by
    rw [derivation_case_cross_estimate D δ c hs]
    have hValM0 : w (scaledDeletedRowMinor D δ c 0 / (c 1 * c 2 * c 3)) = E := by
      rw [map_div₀, map_mul, map_mul, hEntriesLt, hEntriesLt, hEntriesLt, hm0, ← sq, ← pow_succ,
        mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
    have he1 : w (δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) ≤ w 2 * N := by
      have := am (c 2 / c 3) (c 3)
      rwa [show c 2 / c 3 * c 3 = c 2 by field_simp, hVal23, hEntriesLt, one_mul] at this
    have hDeltaLe : w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ w 2 * N := by
      have := am (c 1 / c 3) (c 3)
      rwa [show c 1 / c 3 * c 3 = c 1 by field_simp, hValRatio2, hEntriesLt, one_mul] at this
    have hDeltaBound28 : w (4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3)))) < E := by
      have hbOne : w (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3))) ≤ w 2 * E := by
        rw [map_mul, Valuation.map_neg, map_div₀, hEntriesLt, hla]
        refine mul_le_mul_left ?_ _
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he1
      have hbTwo2 : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) ≤ w 2 * E := by
        rw [map_mul, map_div₀, hEntriesLt]
        refine mul_le_mul' ?_ hLogDerivativeLe
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact hDeltaLe
      rw [map_mul]
      calc w 4 * _ ≤ w 4 * (w 2 * E) :=
            mul_le_mul_right (le_trans (Valuation.map_add _ _ _) (max_le hbOne hbTwo2)) _
        _ = w 8 * E := by rw [valuation_eight_eq]; ac_rfl
        _ < E := mul_lt_of_lt_one_left hE (valuation_eight_lt_one w h2)
    rw [Valuation.map_add_eq_of_lt_left _ (hValM0 ▸ hDeltaBound28), hValM0]
  rw [derivation_case_lead_estimate D δ c hs hTwoNe2]
  have hX' : w (D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
      (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4) = E ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hla, hVal23, hIndexJ, hValRatio2, one_pow, one_pow,
      mul_one, div_one, sq]
  have hY' : w ((D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
        ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4) < E ^ 2 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hla, hValRatio2, one_pow, div_one]
    calc E ^ 2 * _ < E ^ 2 * 1 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hBTwo hρ)) (pow_pos hE 2)
      _ = E ^ 2 := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ (hX' ▸ hY'), hX']

theorem derivation_weighted_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hc : ∀ i, c i = u i * a (π i)) (i j : Fin 4) :
    derivativeBracket D c i j = u i * u j * derivativeBracket D a (π i) (π j) := by
  unfold derivativeBracket
  rw [hc, hc, D.leibniz, D.leibniz, hu, hu]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem derivation_weighted_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hw : ∀ i, w (u i) = 1) (hπ : ∀ i, π (π i) = i) (hc : ∀ i, c i = u i * a (π i))
    (hn : maxCoordValuation w c = maxCoordValuation w a) : normalizedBracketSup D w c = normalizedBracketSup D w a := by
  have e : ∀ i j, w (derivativeBracket D c i j) = w (derivativeBracket D a (π i) (π j)) := fun i j => by
    rw [derivation_weighted_estimate D a c u π hu hc, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold normalizedBracketSup
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))
  · refine Finset.sup_le fun p _ => ?_
    have : w (derivativeBracket D a p.1 p.2) = w (derivativeBracket D c (π p.1) (π p.2)) := by rw [e, hπ, hπ]
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))

theorem weightedColumnBlocks_one_apply {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    reorderCoordinates ζ 1 a i = (fun _ => (1 : F)) i * a (![0, 2, 1, 3] i) := by
  fin_cases i <;> simp [reorderCoordinates]

theorem weightedColumnBlocks_two_apply {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    reorderCoordinates ζ 2 a i = ![1, ζ, 1, ζ] i * a (![0, 3, 2, 1] i) := by
  fin_cases i <;> simp [reorderCoordinates]

theorem derivation_column_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a ζ q) = normalizedBracketSup D w a := by
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hn : ∀ i, maxCoordValuation w (reorderCoordinates ζ i a) = maxCoordValuation w a := fun i => by
    have := coordinate_sup_select_coordinate_block w a ζ hζ (i, false)
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  have hf : ∀ i, normalizedBracketSup D w (reorderCoordinates ζ i a) = normalizedBracketSup D w a := by
    intro i
    fin_cases i
    · rfl
    · exact derivation_weighted_bound D w a _ _ _ (fun _ => D.map_one_eq_zero) (fun _ => map_one w)
        (by decide) (weightedColumnBlocks_one_apply ζ a) (hn 1)
    · refine derivation_weighted_bound D w a _ _ _ ?_ ?_ (by decide) (weightedColumnBlocks_two_apply ζ a) (hn 2)
      · intro i; fin_cases i <;> simp [hD]
      · intro i; fin_cases i <;> simp [h1]
  obtain ⟨i, s⟩ := q
  cases s
  · exact hf i
  · simp only [selectedColumn, homogeneous_vanish_of_generic, ite_true]
    rw [normalized_minor_sup_swap_pairs]; exact hf i

theorem valuation_unit_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (x y s : F) (hs : w s = 1)
    (e : y = s * x) : w x = w y := by
  rw [e, map_mul, hs, one_mul]

theorem derivation_column_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) :
    normalizedCubicMinorSup D w δ a ≤ normalizedCubicMinorSup D w δ (reorderCoordinates ζ 1 a) := by
  have hn : maxCoordValuation w (reorderCoordinates ζ 1 a) = maxCoordValuation w a := by
    have := coordinate_sup_select_coordinate_block w a ζ hζ (1, false)
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = reorderCoordinates ζ 1 a := ⟨_, rfl⟩
  rw [← hcd] at hn ⊢
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = a 2 := by rw [hcd]; rfl
  have c2 : c 2 = a 1 := by rw [hcd]; rfl
  have hcThree : c 3 = a 3 := by rw [hcd]; rfl
  have m := derivation_case_lead_bound D δ a
  have m' := derivation_case_lead_bound D δ c
  have e : ∀ k k' (s : F), w s = 1 → scaledDeletedRowMinor D δ c k' = s * scaledDeletedRowMinor D δ a k →
      normalizedCubicMinor D w δ a k ≤ normalizedCubicMinorSup D w δ c := by
    intro k k' s hs h
    have : normalizedCubicMinor D w δ a k = normalizedCubicMinor D w δ c k' := by
      unfold normalizedCubicMinor; rw [valuation_unit_sum_bound w _ _ s hs h, hn]
    rw [this]; exact generatorRatio_le _ _ _ _
  have e0 := e 0 0 (-1) (by simp) (by rw [m.1, m'.1]; unfold derivativeBracket; simp only [c0, c1, c2, hcThree]; ring)
  have e1 := e 1 2 1 (by simp)
    (by rw [m.2.1, m'.2.2.1]; unfold derivativeBracket; simp only [c0, c1, c2, hcThree]; ring)
  have e2 := e 2 1 1 (by simp)
    (by rw [m.2.2.1, m'.2.1]; unfold derivativeBracket; simp only [c0, c1, c2, hcThree]; ring)
  have hValFactor := e 3 3 (-1) (by simp)
    (by rw [m.2.2.2, m'.2.2.2]; unfold derivativeBracket; simp only [c0, c1, c2, hcThree]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact hValFactor

theorem two_term_cancellation_bound {F : Type} [Field F] (w : Valuation F Γ) (r1 hQuotLe4 X Y : F) (N E : Γ)
    (h1 : w (4 * r1) ≤ N) (h3 : w (4 * hQuotLe4) ≤ N) (hX : w X ≤ E * N ^ 2) (hY : w Y ≤ E * N ^ 2) :
    w (4 * (r1 * X + hQuotLe4 * Y)) ≤ E * N ^ 3 := by
  have e : 4 * (r1 * X + hQuotLe4 * Y) = (4 * r1) * X + (4 * hQuotLe4) * Y := by ring
  rw [e]
  have b : ∀ r Z : F, w r ≤ N → w Z ≤ E * N ^ 2 → w (r * Z) ≤ E * N ^ 3 := by
    intro r Z hr hDataZ
    rw [map_mul]
    calc w r * w Z ≤ N * (E * N ^ 2) := mul_le_mul' hr hDataZ
      _ = E * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact le_trans (Valuation.map_add _ _ _) (max_le (b _ _ h1 hX) (b _ _ h3 hY))

theorem derivation_column_compare {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hZetaDeriv : w (4 * δ ζ) ≤ 1) :
    normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (reorderCoordinates ζ 2 a)) (normalizedBracketSup D w a) := by
  have hw1 := valuation_eighth_root_neg_one2 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  have hn : maxCoordValuation w (reorderCoordinates ζ 2 a) = maxCoordValuation w a := by
    have := coordinate_sup_select_coordinate_block w a ζ hζ (2, false)
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  have hep : normalizedBracketSup D w (reorderCoordinates ζ 2 a) = normalizedBracketSup D w a := by
    have := derivation_column_estimate D w a ζ hζ hD (2, false)
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = reorderCoordinates ζ 2 a := ⟨_, rfl⟩
  rw [← hcd] at hn hep ⊢
  set N := maxCoordValuation w a with hNDef16
  by_cases hN : N = 0
  · refine Finset.sup_le fun k _ => ?_
    unfold normalizedCubicMinor; rw [← hNDef16, hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = ζ * a 3 := by rw [hcd]; rfl
  have c2 : c 2 = a 2 := by rw [hcd]; rfl
  have hcThree : c 3 = ζ * a 1 := by rw [hcd]; rfl
  have hDz : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  have hr : ∀ x, w x ≤ N → w (4 * (δ (ζ * x) - ζ * δ x)) ≤ N := by
    intro x hx
    have e : 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]
      refine le_trans (mul_le_of_le_one_left zero_le ?_) ?_
      · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
        exact mul_le_one' h2.le h2.le
      · refine le_trans (am ζ x) ?_
        rw [hw1, one_mul]
        exact le_trans (mul_le_of_le_one_left zero_le h2.le) hx
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_right zero_le hZetaDeriv) hx
  have r1 := hr (a 3) (coordinate_le_sup2 w a 3)
  have hQuotLe4 := hr (a 1) (coordinate_le_sup2 w a 1)
  have hMinorEq : ∀ i j, w (derivativeBracket D c i j) ≤ normalizedBracketSup D w a * N ^ 2 := fun i j => by
    have := minor_le_normalized_bound_mul_sq2 (D := D) w c (by rw [hn]; exact hN) i j
    rwa [hn, hep] at this
  have hNegMinorBound : ∀ i j, w (-derivativeBracket D c i j) ≤ normalizedBracketSup D w a * N ^ 2 := fun i j => by
    rw [Valuation.map_neg]; exact hMinorEq i j
  have h0 : w (0 : F) ≤ normalizedBracketSup D w a * N ^ 2 := by rw [map_zero]; exact zero_le
  have m := derivation_case_lead_bound D δ a
  have m' := derivation_case_lead_bound D δ c
  have e : ∀ k k' (s X Y : F), w s = 1 → w X ≤ normalizedBracketSup D w a * N ^ 2 → w Y ≤ normalizedBracketSup D w a * N ^ 2 →
      scaledDeletedRowMinor D δ c k' - 4 * ((δ (ζ * a 3) - ζ * δ (a 3)) * X + (δ (ζ * a 1) - ζ * δ (a 1)) * Y) =
        s * scaledDeletedRowMinor D δ a k → normalizedCubicMinor D w δ a k ≤ max (normalizedCubicMinorSup D w δ c) (normalizedBracketSup D w a) := by
    intro k k' s X Y hs hX hY h
    have hb : w (scaledDeletedRowMinor D δ a k) ≤ max (w (scaledDeletedRowMinor D δ c k')) (normalizedBracketSup D w a * N ^ 3) := by
      rw [valuation_unit_sum_bound w _ _ s hs h]
      exact le_trans (Valuation.map_sub _ _ _)
        (max_le_max le_rfl (two_term_cancellation_bound w _ _ X Y N _ r1 hQuotLe4 hX hY))
    have := div_le_max_div_of_le_max (pow_ne_zero 3 hN) hb
    unfold normalizedCubicMinor
    refine le_trans this (max_le_max ?_ le_rfl)
    have : w (scaledDeletedRowMinor D δ c k') / N ^ 3 = normalizedCubicMinor D w δ c k' := by unfold normalizedCubicMinor; rw [hn]
    rw [this]; exact generatorRatio_le _ _ _ _
  have e0 := e 0 0 (-ζ ^ 2) (derivativeBracket D c 2 3) (derivativeBracket D c 1 2) (by simp [hw1]) (hMinorEq 2 3) (hMinorEq 1 2)
    (by rw [m.1, m'.1]; unfold derivativeBracket; simp only [c0, c1, c2, hcThree, hDz]; ring)
  have hValFactor := e 3 1 (-ζ) 0 (derivativeBracket D c 0 2) (by simp [hw1]) h0 (hMinorEq 0 2)
    (by rw [m.2.2.2, m'.2.1]; unfold derivativeBracket; simp only [c0, c1, c2, hcThree, hDz]; ring)
  have e2 := e 2 2 (-ζ ^ 2) (-derivativeBracket D c 0 3) (derivativeBracket D c 0 1) (by simp [hw1]) (hNegMinorBound 0 3) (hMinorEq 0 1)
    (by rw [m.2.2.1, m'.2.2.1]; unfold derivativeBracket; simp only [c0, c1, c2, hcThree, hDz]; ring)
  have e1 := e 1 3 (-ζ) (-derivativeBracket D c 0 2) 0 (by simp [hw1]) (hNegMinorBound 0 2) h0
    (by rw [m.2.1, m'.2.2.2]; unfold derivativeBracket; simp only [c0, c1, c2, hcThree, hDz]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact hValFactor

theorem valuation_case_split (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (hTransl : DyadicOcticApproximationBounds) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hw1 := valuation_eighth_root_neg_one2 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → F, b = ![1, 0, 0, ζ] := ⟨_, rfl⟩
  have hB0_2 : b 0 = 1 := by rw [hb]; rfl
  have hbOne : b 1 = 0 := by rw [hb]; rfl
  have hbTwo2 : b 2 = 0 := by rw [hb]; rfl
  have hB3 : b 3 = ζ := by rw [hb]; rfl
  have r := (hTransl K F w δ h2 hap).1 b (by rw [hB0_2, hbOne, hbTwo2, hB3, hζ]; ring)
  have hnb : maxCoordValuation w b = 1 := by
    rw [coordinateSup_eq_max, hB0_2, hbOne, hbTwo2, hB3, map_one, map_zero, hw1]; simp
  rw [hnb, one_pow, mul_one, hB0_2, hbOne, hbTwo2, hB3] at r
  have hq : (1 ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4 : F) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
  rw [hq, mul_div_cancel_left₀ _ hTwoNe2] at r
  have hConstDeriv : w (δ 1) ≤ 1 := by
    have := am 1 1
    rw [mul_one, one_mul, map_one, mul_one, show δ 1 - δ 1 - δ 1 = -δ 1 by ring,
      Valuation.map_neg] at this
    exact le_trans this (by simpa using h2.le)
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : ζ ^ 7 * (4 * δ ζ) = (4 * (1 ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ζ ^ 4) - (4 * δ 1 + ζ ^ 4) := by ring
  have : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans r h2.le) ?_)
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_one' h4 hConstDeriv
    · rw [map_pow, hw1, one_pow]
  rwa [map_mul, map_pow, hw1, one_pow, one_mul] at this

theorem derivation_twist_column {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hZetaDeriv : w (4 * δ ζ) ≤ 1) (q : Fin 3 × Bool) :
    normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (selectedColumn a ζ q)) (normalizedBracketSup D w a) := by
  obtain ⟨i, s⟩ := q
  have hf : normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinorSup D w δ (reorderCoordinates ζ i a)) (normalizedBracketSup D w a) := by
    fin_cases i
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_left (derivation_column_bound D w δ a ζ hζ)
    · exact derivation_column_compare D w δ a ζ hζ hD h2 hap hZetaDeriv
  cases s
  · simpa [selectedColumn, homogeneous_vanish_of_generic] using hf
  · simp only [selectedColumn, homogeneous_vanish_of_generic, ite_true]
    rw [generatorSup_swap_pairs]; exact hf

theorem twisted_coordinate_valuation {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (h : ∀ i, w (selectedColumn a ζ q i) = maxCoordValuation w a) :
    ∀ j, w (a j) = maxCoordValuation w a := by
  have hw1 := valuation_eighth_root_neg_one2 w ζ hζ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  obtain ⟨i, s⟩ := q
  intro j
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hw1] at h0 h1 h2 h3 ⊢ <;> assumption

theorem max_valuation_add_bound {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le (le_max_left (w x) (w y)) with hx | hx <;>
    rcases lt_or_eq_of_le (le_max_right (w x) (w y)) with hy | hy
  · rw [hm] at hx hy
    exact absurd hm (ne_of_lt (max_lt hx hy))
  · rw [hm] at hx hy
    have e : x ^ 8 - y ^ 8 = -(y ^ 8) + x ^ 8 := by ring
    have : w (x ^ 8) < w (-(y ^ 8)) := by
      rw [Valuation.map_neg, map_pow, map_pow, hy]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    rw [e, Valuation.map_add_eq_of_lt_left _ this, Valuation.map_neg, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy
    have : w (-(y ^ 8)) < w (x ^ 8) := by
      rw [Valuation.map_neg, map_pow, map_pow, hx]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ this, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy; exact ⟨hx, hy⟩

theorem derivation_final_column {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (he : firstPairMaxRatio w c = 1) (hnb : normalizedOcticDifference w c ≤ 1) :
    max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c) ≤ normalizedBracketSup D w c ^ 4 := by
  have hN : maxCoordValuation w c ≠ 0 := coordinate_sup_ne_zero w c hs.ne
  have hnn : normalizedBracketPairMax D w c ≤ normalizedBracketSup D w c := by
    unfold normalizedBracketPairMax
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact max_le (minor_le_normalized_bound_mul_sq2 w c hN 0 1) (minor_le_normalized_bound_mul_sq2 w c hN 2 3)
  refine max_le ?_ ?_
  · calc (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 ≤ (normalizedBracketSup D w c * normalizedBracketSup D w c) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left hnn _) 2
      _ = normalizedBracketSup D w c ^ 4 := by rw [← sq, ← pow_mul]
  · unfold octicPairingBoundTerm
    rw [he, one_pow, one_pow, one_mul, mul_one, mul_div_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    by_cases hm : max (normalizedOcticDifference w c) (w 4) = 0
    · rw [hm, div_zero]; exact zero_le
    · rw [div_le_one₀ (zero_lt_iff.mpr hm), sq]
      exact le_trans (mul_le_of_le_one_right zero_le hnb) (le_max_left _ _)

theorem valuation_case_final (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hTransl : DyadicOcticApproximationBounds) (hChoiceAx : Choice)
    (hNoBadBase : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hBadAtD : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hRatioLt6 : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) (hn : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (ht : normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) :
    size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
  set ζ := algebraMap K F z with hZetaDef5
  have hζ : ζ ^ 8 = -1 := by rw [hZetaDef5, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := D.map_algebraMap z
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hTwoLt12 : S.w d 2 < 1 := lt_of_realPart_lt (by
    rw [H, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.projectedUnitValuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : NondegenerateSolution D (selectedColumn a ζ q) := (hChoiceAx K F D S.projectedUnitValuation S.δ0 a ζ h2 S.generatorPencil2 hζ ha q).1
  have hxd : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ = primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a ζ q) :=
    ((hChoiceAx K F D (S.w d) (S.δ d) a ζ hTwoLt12 (S.ap d) hζ ha q).2 hBadAtD).1
  set c := selectedColumn a ζ q with hcd
  have hReflectLe : ∀ {x y : Γ}, Z x → Z y → L x ≤ L y → x ≤ y := fun hx hy h =>
    not_lt.mp fun h' => absurd (realPart_lt_of_isReal_lt hy hx h') (not_lt.mpr h)
  have hE1 : firstPairMaxRatio (S.w d) c = 1 := le_antisymm (unitA_le_one _ _) (not_lt.mp hRatioLt6)
  have hBad2 := hBadAtD
  unfold IsAdmissibleBlock at hBad2
  rw [if_neg hRatioLt6] at hBad2
  obtain ⟨hFirstSpec, hSecondCond3, -, hFinalCond3⟩ := hBad2
  have exists_related : firstPairMaxRatio S.projectedUnitValuation c = 1 := le_antisymm (unitA_le_one _ _)
    (hReflectLe isReal_one (isReal_unitA _ hDataZ _) (by rw [map_one, ← realPart_unitA_congr S.projectedUnitValuation (S.w d) H c, hE1, map_one]))
  have hReducedUnitOne : firstPairMaxRatio S.projectedUnitValuation (swapPairs3 c) = 1 := le_antisymm (unitA_le_one _ _)
    (hReflectLe isReal_one (isReal_unitA _ hDataZ _) (by rw [map_one, ← realPart_unitA_congr S.projectedUnitValuation (S.w d) H (swapPairs3 c), hFirstSpec, map_one]))
  have hj0 : normalizedBracketSup D S.projectedUnitValuation c ≤ normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c := by
    by_contra h
    apply hNoBadBase
    refine ⟨q, ?_⟩
    unfold IsAdmissibleBlock
    rw [if_neg (by rw [exists_related]; exact lt_irrefl 1)]
    exact ⟨hReducedUnitOne, hn, ht, not_le.mp h⟩
  have hMaxPos8 : maxCoordValuation S.projectedUnitValuation c ≠ 0 := coordinate_sup_ne_zero _ c hs.ne
  have hMinorNe2 : 0 < normalizedBracketSup D S.projectedUnitValuation c := zero_lt_iff.mpr (normalizedMinorSup_ne_zero _ c hs)
  have hCvarLeS : normalizedCubicMinorSup D S.projectedUnitValuation (S.δ d) c ≤ normalizedBracketSup D S.projectedUnitValuation c :=
    hReflectLe (isReal_generatorSup _ hDataZ _ _) (isReal_normalizedMinorSup _ hDataZ _)
      (by rw [← realPart_generatorSup_congr S.projectedUnitValuation (S.w d) H, ← realPart_normalizedMinorSup_congr S.projectedUnitValuation (S.w d) H]; exact monotone_L hFinalCond3.le)
  have hDefectLeCVar : normalizedBracketSup D S.projectedUnitValuation c ≤ normalizedCubicMinorSup D S.projectedUnitValuation (S.δ d) c := by
    by_contra h
    rw [not_le] at h
    have := generatorSup_perturb_le S.projectedUnitValuation (S.δ d) S.δ0 (-φ) hc' c hMaxPos8
    exact absurd hj0 (not_le.mpr (lt_of_le_of_lt this
      (max_lt h (mul_lt_of_lt_one_left hMinorNe2 (valuation_eight_lt_one _ h2)))))
  have hEntriesLt : ∀ i, S.projectedUnitValuation (c i) = maxCoordValuation S.projectedUnitValuation c := by
    have hMax01 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = maxCoordValuation S.projectedUnitValuation c := by
      have := exists_related; unfold firstPairMaxRatio at this; exact (div_eq_one_iff_eq hMaxPos8).mp this
    have hMax23Eq : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = maxCoordValuation S.projectedUnitValuation c := by
      have := hReducedUnitOne; unfold firstPairMaxRatio at this
      rw [coordinate_sup_swap_pairs] at this
      exact (div_eq_one_iff_eq hMaxPos8).mp this
    have hDiff01Lt : S.projectedUnitValuation (c 0 ^ 8 - c 1 ^ 8) < maxCoordValuation S.projectedUnitValuation c ^ 8 := by
      have := hn; unfold normalizedOcticDifference octicDifference at this
      rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hMaxPos8))] at this
    have hDiff23Lt : S.projectedUnitValuation (c 2 ^ 8 - c 3 ^ 8) < maxCoordValuation S.projectedUnitValuation c ^ 8 := by
      rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -hs.eq]; exact hDiff01Lt
    obtain ⟨p0, p1⟩ := max_valuation_add_bound S.projectedUnitValuation _ _ _ hMax01 hDiff01Lt
    obtain ⟨p2, hSqAddUnit⟩ := max_valuation_add_bound S.projectedUnitValuation _ _ _ hMax23Eq hDiff23Lt
    intro i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact hSqAddUnit
  have hDeltaD : IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) := derivation_cancel_lead D S.projectedUnitValuation S.δ0 (S.δ d) φ S.generatorPencil2 hc
  have core := valuation_case_selection K F D S.projectedUnitValuation (S.δ d) c hTransl h2 hDeltaD hs hEntriesLt hn ht hCvarLeS hDefectLeCVar
  have hnc : maxCoordValuation S.projectedUnitValuation c = maxCoordValuation S.projectedUnitValuation a := coordinate_sup_select_coordinate_block S.projectedUnitValuation a ζ hζ q
  have hTwistedVal := twisted_coordinate_valuation S.projectedUnitValuation a ζ hζ q (fun i => by rw [← hnc]; exact hEntriesLt i)
  have hNormANe : maxCoordValuation S.projectedUnitValuation a ≠ 0 := coordinate_sup_ne_zero _ a ha.ne
  have hNoSmall : ¬ ∃ q', firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ q') < 1 := by
    rintro ⟨q', h⟩
    rw [rootTwist_coordinateSup_eq S.projectedUnitValuation a ζ hζ hNormANe] at h
    exact absurd h.1 (by rw [hTwistedVal]; exact lt_irrefl _)
  have hx0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ = max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    unfold selectedPrimaryBoundSquared; rw [dif_neg hNoBadBase, dif_neg hNoSmall]
  have hMinorEq2 : normalizedBracketSup D S.projectedUnitValuation c = normalizedBracketSup D S.projectedUnitValuation a := derivation_column_estimate D S.projectedUnitValuation a ζ hζ hD q
  have hjc : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c ≤ normalizedBracketSup D S.projectedUnitValuation c :=
    le_trans (generatorSup_perturb_le S.projectedUnitValuation (S.δ d) S.δ0 (-φ) hc' c hMaxPos8)
      (max_le hCvarLeS (mul_le_of_le_one_left zero_le (valuation_eight_lt_one _ h2).le))
  have hZetaDeriv := valuation_case_split K F S.projectedUnitValuation S.δ0 ζ hTransl h2 S.generatorPencil2 hζ
  have hCvarLeA : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    refine le_trans (derivation_twist_column D S.projectedUnitValuation S.δ0 a ζ hζ hD h2 S.generatorPencil2 hZetaDeriv q) (max_le ?_ le_rfl)
    rw [← hMinorEq2]; exact hjc
  apply dim_eq_of_realPart_eq
  rw [hxd, hx0, max_eq_left hCvarLeA]
  unfold primaryBoundSquared
  rw [if_pos (by rw [hE1, one_pow]; exact hSecondCond3)]
  have hle := derivation_final_column D (S.w d) c hs hE1 hSecondCond3.le
  have hLogSq : L (S.w d (weightedSymbol D (S.δ d) c) ^ 2) = L (normalizedBracketSup D (S.w d) c ^ 4) := by
    rw [map_pow, H, core, map_pow, map_pow, realPart_normalizedMinorSup_congr S.projectedUnitValuation (S.w d) H, ← pow_mul]
  rw [realPart_max, hLogSq, max_eq_right (monotone_L hle), map_pow, map_pow, realPart_normalizedMinorSup_congr S.projectedUnitValuation (S.w d) H, hMinorEq2]


lemma le_of_realPart_le_short {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y :=
  le_of_not_gt fun h' => not_le.mpr (realPart_lt_of_isReal_lt hy hx h') h

lemma exists_pair_projections {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π ρ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, π (ρ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, selectedColumn a ζ q i = u i * a (π i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · refine ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]

lemma shifted_pair_formula {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b u : Fin 4 → F) (π : Fin 4 → Fin 4) (hb : ∀ i, b i = u i * a (π i))
    (hu : ∀ i, D (u i) = 0) (i j : Fin 4) : derivativeBracket D b i j = u i * u j * derivativeBracket D a (π i) (π j) := by
  simp only [derivativeBracket, hb, Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  ring

lemma defect_shift_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q0 : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a ζ q0) = normalizedBracketSup D w a := by
  obtain ⟨π, ρ, u, hπ, hu, hc⟩ := exists_pair_projections a ζ q0
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h, map_one]
    · rw [h, valuation_eighth_root_neg_one2 w ζ hζ]
  have huConst : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, hD]
  have hp : ∀ i j, w (derivativeBracket D (selectedColumn a ζ q0) i j) = w (derivativeBracket D a (π i) (π j)) := fun i j => by
    rw [shifted_pair_formula a _ u π hc huConst, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold normalizedBracketSup
  rw [coordinate_sup_select_coordinate_block w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hp]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have e : w (derivativeBracket D a q.1 q.2) = w (derivativeBracket D (selectedColumn a ζ q0) (ρ q.1) (ρ q.2)) := by
        rw [hp, hπ, hπ]
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (selectedColumn a ζ q0) q.1 q.2))
        (Finset.mem_univ (ρ q.1, ρ q.2))

lemma approx_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hTwoNe12 : w 2 ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w (4 * δ ζ) ≤ 1 := by
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have hAdd2 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hap.add g h; rwa [Nat.cast_ofNat] at this
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hTwoLe : w 2 ≤ 1 := h2.le
  have hDeltaZero6 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul, one_mul]; ring
    rwa [e, Valuation.map_neg, map_one, mul_one, mul_one] at this
  have hDeltaNegLe : w (δ (-1)) ≤ w 2 := by
    have := hAdd2 1 (-1)
    simp only [add_neg_cancel, hDeltaZero6, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rw [Valuation.map_neg]; exact this
  have e1 := hm ζ ζ
  have e2 := hm (ζ * ζ) (ζ * ζ)
  have hValFactor := hm (ζ * ζ * (ζ * ζ)) (ζ * ζ * (ζ * ζ))
  have hPowEight5 : ζ * ζ * (ζ * ζ) * (ζ * ζ * (ζ * ζ)) = -1 := by rw [← hζ]; ring
  rw [hPowEight5] at hValFactor
  simp only [map_mul, h1, mul_one] at e1 e2 hValFactor
  have key : 2 * ζ ^ 7 * (4 * δ ζ) = δ (-1)
      - (δ (-1) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)))
      - 2 * (ζ * ζ * (ζ * ζ)) * (δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ))
      - 4 * (ζ * ζ * (ζ * ζ)) * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
  have hTwoLe31 : w (2 * ζ ^ 7 * (4 * δ ζ)) ≤ w 2 := by
    rw [key]
    have hFourLe : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hTwoLe hTwoLe
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ hDeltaNegLe ?_) ?_) ?_
    · exact hValFactor
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_mul_right e2 _) (mul_le_of_le_one_right zero_le hTwoLe)
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_of_le_one_left zero_le hFourLe) e1
  rw [show (2 : F) * ζ ^ 7 * (4 * δ ζ) = 2 * (ζ ^ 7 * (4 * δ ζ)) by ring, map_mul, map_mul,
    map_pow, h1, one_pow, one_mul] at hTwoLe31
  calc w (4 * δ ζ) = (w 2)⁻¹ * (w 2 * w (4 * δ ζ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hTwoNe12, one_mul]
    _ ≤ (w 2)⁻¹ * w 2 := mul_le_mul_right hTwoLe31 _
    _ = 1 := inv_mul_cancel₀ hTwoNe12

lemma defect_pair_compare {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hTwoNe12 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordValuation w a ≠ 0)
    (q0 : Fin 3 × Bool) :
    w (scaledDeletedRowMinor D δ (selectedColumn a ζ q0) 2) ≤ max (normalizedCubicMinorSup D w δ a) (normalizedBracketSup D w a) * maxCoordValuation w a ^ 3 := by
  set M := max (normalizedCubicMinorSup D w δ a) (normalizedBracketSup D w a) * maxCoordValuation w a ^ 3 with hM
  have h1 := valuation_eighth_root_neg_one2 w ζ hζ
  have hk : ∀ k, w (scaledDeletedRowMinor D δ a k) ≤ M := fun k => by
    have := generatorRatio_le (D := D) w δ a k
    unfold normalizedCubicMinor at this
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
    exact le_trans this (mul_le_mul_left (le_max_left _ _) _)
  have hMLe : normalizedBracketSup D w a * maxCoordValuation w a ^ 3 ≤ M := mul_le_mul_left (le_max_right _ _) _
  have hp : ∀ x j l, w x ≤ maxCoordValuation w a → w (x * derivativeBracket D a j l) ≤ M := fun x j l hx => by
    rw [map_mul]
    refine le_trans ?_ hMLe
    calc w x * w (derivativeBracket D a j l) ≤ maxCoordValuation w a * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) :=
          mul_le_mul' hx (minor_le_normalized_bound_mul_sq2 w a hn j l)
      _ = normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  have h4 := approx_pair_bound w δ hap h2 hTwoNe12 ζ hζ
  have hB : ∀ i j l, w (4 * δ ζ * (ζ * (a i * derivativeBracket D a j l))) ≤ M := fun i j l => by
    rw [map_mul, Valuation.map_mul w ζ, h1, one_mul]
    exact le_trans (mul_le_of_le_one_left zero_le h4) (hp _ j l (coordinate_le_sup2 w a i))
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have hMulLe33 : w 8 ≤ 1 := (valuation_eight_lt_one w h2).le
  have hE : ∀ i j l, w (4 * (ζ * ((δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * derivativeBracket D a j l))) ≤ M :=
    fun i j l => by
      have e := hm ζ (a i)
      rw [h1, one_mul] at e
      rw [map_mul, map_mul, h1, one_mul, map_mul]
      refine le_trans ?_ hMLe
      calc w 4 * (w (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * w (derivativeBracket D a j l))
          ≤ w 4 * ((w 2 * maxCoordValuation w a) * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2)) :=
            mul_le_mul_right (mul_le_mul' (le_trans e (mul_le_mul_right (coordinate_le_sup2 w a i) _))
              (minor_le_normalized_bound_mul_sq2 w a hn j l)) _
        _ = w 8 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) := by rw [valuation_eight_eq, pow_succ' _ 2]; ac_rfl
        _ ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := mul_le_of_le_one_left zero_le hMulLe33
  have hneg : ∀ k, w (-(ζ ^ 2 * scaledDeletedRowMinor D δ a k)) ≤ M := fun k => by
    rw [Valuation.map_neg, map_mul, map_pow, h1, one_pow, one_mul]; exact hk k
  obtain ⟨k, s⟩ := q0
  fin_cases k <;> cases s
  · convert hk 2 using 3
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  · convert hk 0 using 2
    exact generator_swap_pairs_two δ a
  · convert hk 1 using 2
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, Fin.succAbove]
  · convert hk 0 using 1
    rw [← Valuation.map_neg]
    congr 1
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Fin.succAbove]
    ring
  · calc w (scaledDeletedRowMinor D δ (selectedColumn a ζ _) 2) = w (-(ζ ^ 2 * scaledDeletedRowMinor D δ a 2) + 4 * δ ζ * (ζ * (a 0 * derivativeBracket D a 1 3)) +
          (4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * derivativeBracket D a 0 3)) -
            4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * derivativeBracket D a 0 1)))) := by
          congr 1
          simp only [scaledDeletedRowMinor, cofactor_expansion_two]
          simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket, Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 2) (hB 0 1 3))
          (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))
  · calc w (scaledDeletedRowMinor D δ (selectedColumn a ζ _) 2) = w (-(ζ ^ 2 * scaledDeletedRowMinor D δ a 0) + 4 * δ ζ * (ζ * (a 2 * derivativeBracket D a 3 1)) +
          (4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * derivativeBracket D a 2 1)) -
            4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * derivativeBracket D a 2 3)))) := by
          congr 1
          simp only [scaledDeletedRowMinor, cofactor_expansion_two]
          simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove,
            Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 0) (hB 2 3 1))
          (Valuation.map_sub_le _ (hE 3 2 1) (hE 1 2 3))

theorem valuation_case_aux (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hTransl : DyadicOcticApproximationBounds) (hChoiceAx : Choice)
    (hNoBadBase : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hBadAtD : ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hNoSmall : ¬ ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (hRatioLt6 : ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hIndexJ : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a) :
    size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hTwoNe12 : S.projectedUnitValuation 2 ≠ 0 := by
    have hTwoNe2 : (2 : F) ≠ 0 := by
      have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
      rwa [map_ofNat, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr hTwoNe2
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hn : maxCoordValuation S.projectedUnitValuation a ≠ 0 := coordinate_sup_ne_zero _ a ha.ne
  have hChoice10 := hRatioLt6.choose_spec
  have he1 : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) hRatioLt6.choose) = 1 :=
    le_antisymm (unitA_le_one _ _) (not_lt.mp fun h => hNoSmall ⟨_, h⟩)
  have hep := defect_shift_bound S.projectedUnitValuation a _ hζ hD hRatioLt6.choose
  have hNotBad : ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) hRatioLt6.choose) := fun h => hBadAtD ⟨_, h⟩
  unfold IsAdmissibleBlock at hNotBad
  rw [if_pos hChoice10, not_and_or, not_lt, not_lt] at hNotBad
  unfold selectedPrimaryBoundSquared
  rw [dif_neg hBadAtD, dif_pos hRatioLt6, dif_neg hNoBadBase, dif_neg hNoSmall]
  apply dim_eq_of_realPart_eq
  rw [defect_valuation_congr S.projectedUnitValuation (S.w d) H]
  congr 1
  rw [max_eq_left hIndexJ]
  set c := selectedColumn a (algebraMap K F z) hRatioLt6.choose with hcDef15
  set e := normalizedBracketSup D S.projectedUnitValuation a with heDef
  have hnc : maxCoordValuation S.projectedUnitValuation c ≠ 0 := by rw [hcDef15, coordinate_sup_select_coordinate_block S.projectedUnitValuation a _ hζ]; exact hn
  have hmn0 : normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 ≤ e := by
    unfold normalizedCubicMinor
    rw [hcDef15, coordinate_sup_select_coordinate_block S.projectedUnitValuation a _ hζ, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
    refine le_trans (defect_pair_compare S.projectedUnitValuation S.δ0 S.generatorPencil2 h2 hTwoNe12 a _ hζ hD hn _) ?_
    rw [max_eq_right hIndexJ]
  have hCombLe2 : normalizedCubicMinor D S.projectedUnitValuation (S.δ d) c 2 ≤ e := by
    refine le_trans (generatorRatio_perturb_le S.projectedUnitValuation S.δ0 (S.δ d) φ hc c hnc 2) (max_le hmn0 ?_)
    rw [hcDef15, hep]
    exact mul_le_of_le_one_left zero_le (valuation_eight_lt_one S.projectedUnitValuation h2).le
  have hMaxSqLe2 : max (normalizedFirstMinor D S.projectedUnitValuation c * e) (normalizedCubicMinor D S.projectedUnitValuation (S.δ d) c 2 ^ 2) ≤ e ^ 2 := by
    refine max_le ?_ (pow_le_pow_left₀ zero_le hCombLe2 2)
    rw [sq]
    exact mul_le_mul_left (normalized_first_minor_selected_column_le S.projectedUnitValuation a _ hζ hD hn _) _
  have hRigid6 : e ^ 2 ≤ max (normalizedFirstMinor D S.projectedUnitValuation c * e) (normalizedCubicMinor D S.projectedUnitValuation (S.δ d) c 2 ^ 2) := by
    rcases hNotBad with h | h
    · have hL := monotone_L h
      rw [map_mul, realPart_unitA_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, realPart_dominanceBound_congr _ _ H, he1, map_one, one_mul] at hL
      have h' := le_of_realPart_le_short (isReal_normalizedMinorSup _ hDataZ _) (isReal_dominanceBound _ hDataZ _) hL
      rw [hep] at h'
      rw [sq]
      exact le_trans (mul_le_mul_left h' _) (le_max_left _ _)
    · have hL := monotone_L h
      rw [map_mul, realPart_unitA_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, realPart_generatorRatio_congr _ _ H, he1, map_one, one_mul] at hL
      have h' := le_of_realPart_le_short (isReal_normalizedMinorSup _ hDataZ _) (isReal_generatorRatio _ hDataZ _ _ _) hL
      rw [hep] at h'
      exact le_trans (pow_le_pow_left₀ zero_le h' 2) (le_max_right _ _)
  rw [le_antisymm hMaxSqLe2 hRigid6, ← pow_mul]

lemma eq_of_realPart_eq_alt {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne_of_lt (realPart_lt_of_isReal_lt hx hy h'))
  · exact h'
  · exact absurd h (ne_of_gt (realPart_lt_of_isReal_lt hy hx h'))

lemma le_of_mul_le_mul_right_cancel {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := div_le_div_right_of_le (n := c) h
  rwa [mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc] at this

lemma pairIndex_ne (q : Fin 3 × Bool) : (P q).1 ≠ (P q).2 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

lemma shifted_defect_formula {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (h2 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0)
    (i j : Fin 4) (hij : i ≠ j) : ∃ k l : Fin 4, ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      scaledDeletedRowMinor D δ a i * a j ^ 7 = ε * (scaledDeletedRowMinor D δ a j * a i ^ 7) +
        4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
          derivativeBracket D a k l := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨3, 2, 1, Or.inl rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (-4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨2, 3, 1, Or.inl rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 1, 1, Or.inl rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 0, 1, Or.inl rfl, ?_⟩
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket]
    linear_combination (4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (-4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · exact absurd rfl hij

lemma algClosed_twist_ne_zero {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hTransl : DyadicOcticApproximationBounds) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : IsApproximateDerivation2 2 w δ) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2))) ≤
      maxCoordValuation w a ^ 8 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (hTransl K F w δ h2 hA).1 a h1
  have h4 : ∀ i, w (a i ^ 4) ≤ maxCoordValuation w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (coordinate_le_sup2 w a i) 4
  have hP : w (a 0 ^ 4 - a 1 ^ 4) ≤ maxCoordValuation w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 1)
  have hQ : w (a 0 ^ 4 - a 2 ^ 4) ≤ maxCoordValuation w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 2)
  have hE : w (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ≤ maxCoordValuation w a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (h4 0) (h4 3)) (h4 1))
      (h4 2)
  have e : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
      (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
    linear_combination (-1 / 2 : F) * h1
  have hPowEight5 : maxCoordValuation w a ^ 4 * maxCoordValuation w a ^ 4 = maxCoordValuation w a ^ 8 := by rw [← pow_add]
  have hX : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ maxCoordValuation w a ^ 8 := by
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, ← hPowEight5]; exact mul_le_mul' hP hQ
    · rw [map_mul, ← hPowEight5]; exact mul_le_mul' hE (h4 3)
  have hw : w 2 * maxCoordValuation w a ^ 8 ≤ maxCoordValuation w a ^ 8 := mul_le_of_le_one_left zero_le h2.le
  refine le_trans (le_of_eq (congrArg w (add_sub_cancel_right _
    ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2))).symm) ?_
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hR hw) hX)

lemma algClosed_twist_derivation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hTransl : DyadicOcticApproximationBounds) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : IsApproximateDerivation2 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set v : Fin 4 → F := ![1, 0, 0, ζ] with hWitness
  have v0 : v 0 = 1 := rfl
  have v1 : v 1 = 0 := rfl
  have v2 : v 2 = 0 := rfl
  have v3 : v 3 = ζ := rfl
  have hV8Eq : v 0 ^ 8 + v 3 ^ 8 = v 1 ^ 8 + v 2 ^ 8 := by rw [v0, v1, v2, v3, hζ]; ring
  have hR := (hTransl K F w δ h2 hA).1 v hV8Eq
  have hNormV : maxCoordValuation w v = 1 := by
    rw [coordinateSup_eq_max, v0, v1, v2, v3, map_one, map_zero, valuation_eighth_root_neg_one2 w ζ hζ]; simp
  rw [v0, v1, v2, v3, hNormV] at hR
  have e2 : ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = ζ ^ 4 := by
    rw [div_eq_iff two_ne_zero]; linear_combination hζ
  have e : 4 * ((1 : F) ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = 4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4 := by
    rw [e2]; ring
  rw [e, one_pow, mul_one] at hR
  have hConstDeriv : w (δ 1) ≤ 1 := by
    have hm := hA.mul 1 1
    rw [one_mul, one_mul, map_one, mul_one, Nat.cast_ofNat,
      show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at hm
    exact le_trans hm (by rw [mul_one]; exact h2.le)
  have hFourLe17 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hLogLe82 := valuation_eighth_root_neg_one2 w ζ hζ
  have hb : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [show ζ ^ 7 * (4 * δ ζ) = (4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4) - 4 * δ 1 - ζ ^ 4 by ring]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_trans hR h2.le) ?_) ?_
    · rw [map_mul]; exact mul_le_one' hFourLe17 hConstDeriv
    · rw [map_pow, hLogLe82, one_pow]
  rwa [map_mul, map_pow, hLogLe82, one_pow, one_mul] at hb

lemma approx_small_two {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : IsApproximateDerivation2 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have hm := hA.mul ζ x
  rw [Nat.cast_ofNat, valuation_eighth_root_neg_one2 w ζ hζ, one_mul] at hm
  have hFourLe17 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' hFourLe17 (le_trans hm (mul_le_mul' h2.le le_rfl))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le h4

lemma defect_final_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hn : maxCoordValuation w a ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1)
    (x y : F) (i j k l : Fin 4) (hx : w x ≤ maxCoordValuation w a) (hy : w y ≤ maxCoordValuation w a) :
    w (ζ * (x * derivativeBracket D a i j - y * derivativeBracket D a k l)) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by
  have e : maxCoordValuation w a * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) = normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by
    rw [pow_succ' _ 2]; ac_rfl
  rw [map_mul, valuation_eighth_root_neg_one2 w ζ hζ, one_mul]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, ← e]; exact mul_le_mul' hx (minor_le_normalized_bound_mul_sq2 w a hn i j)
  · rw [map_mul, ← e]; exact mul_le_mul' hy (minor_le_normalized_bound_mul_sq2 w a hn k l)

lemma defect_final_lower {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : maxCoordValuation w a ≠ 0)
    (q : Fin 3 × Bool) : ∃ k : Fin 4, (P q).1 ≠ k ∧ (P q).2 ≠ k ∧ ∃ u E : F, w u = 1 ∧
      w E ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 3 ∧ scaledDeletedRowMinor D δ (selectedColumn a ζ q) 2 = u * scaledDeletedRowMinor D δ a k + E := by
  have hLogLe82 := valuation_eighth_root_neg_one2 w ζ hζ
  have ht : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i))) ≤ maxCoordValuation w a := fun i =>
    le_trans (approx_small_two w δ h2 hA ζ hζ h4 (a i)) (coordinate_le_sup2 w a i)
  have hu : w (-ζ ^ 2) = 1 := by rw [Valuation.map_neg, map_pow, hLogLe82, one_pow]
  have h0 : w (0 : F) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by rw [map_zero]; exact zero_le
  have hm1 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨2, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  · refine ⟨0, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, generator_swap_pairs_two]
  · refine ⟨1, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨0, by decide, by decide, -1, 0, hm1, h0, ?_⟩
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨2, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1)) * derivativeBracket D a 0 3 -
        4 * (δ (ζ * a 3) - ζ * δ (a 3)) * derivativeBracket D a 0 1), hu,
      defect_final_bound w a hn ζ hζ _ _ 0 3 0 1 (ht 1) (ht 3), ?_⟩
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket,
      Derivation.leibniz, hD] <;> ring
  · refine ⟨0, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3)) * derivativeBracket D a 2 1 -
        4 * (δ (ζ * a 1) - ζ * δ (a 1)) * derivativeBracket D a 2 3), hu,
      defect_final_bound w a hn ζ hζ _ _ 2 1 2 3 (ht 3) (ht 1), ?_⟩
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, derivativeBracket,
      Derivation.leibniz, hD] <;> ring

lemma algClosed_twist_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (hTransl : DyadicOcticApproximationBounds) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (a : Fin 4 → F) (ha : NondegenerateSolution D a) (k : Fin 4)
    (hk : w (a k) = maxCoordValuation w a) (hIndexJ : normalizedBracketSup D w a < normalizedCubicMinorSup D w δ a) : normalizedCubicMinor D w δ a k = normalizedCubicMinorSup D w δ a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : maxCoordValuation w a ≠ 0 := coordinate_sup_ne_zero w a ha.ne
  have hLeibniz8 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have e := congrArg D ha.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    linear_combination (1 / 8 : F) * e
  have hh := algClosed_twist_ne_zero (K := K) hTransl w δ h2 hA a ha.eq
  have hValPow7 : w (a k ^ 7) = maxCoordValuation w a ^ 7 := by rw [map_pow, hk]
  have hMulEq : maxCoordValuation w a ^ 8 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) = normalizedBracketSup D w a * maxCoordValuation w a ^ 3 * maxCoordValuation w a ^ 7 := by
    rw [mul_left_comm, ← pow_add, mul_assoc, ← pow_add]
  have key : ∀ j, normalizedCubicMinor D w δ a j ≤ max (normalizedCubicMinor D w δ a k) (normalizedBracketSup D w a) := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]; exact le_max_left _ _
    obtain ⟨k', l', ε, hε, e⟩ := shifted_defect_formula δ a ha.eq hLeibniz8 j k hjk
    have hValEps : w ε = 1 := by
      rcases hε with rfl | rfl
      · exact map_one w
      · rw [Valuation.map_neg, map_one]
    have hm : w (scaledDeletedRowMinor D δ a j) * maxCoordValuation w a ^ 7 ≤
        max (w (scaledDeletedRowMinor D δ a k)) (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) * maxCoordValuation w a ^ 7 := by
      rw [← hValPow7, ← map_mul, e]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hValEps, one_mul, map_mul, hValPow7, map_pow]
        exact mul_le_mul' (le_max_left _ _) (pow_le_pow_left₀ zero_le (coordinate_le_sup2 w a j) 7)
      · rw [map_mul, hValPow7]
        refine le_trans (mul_le_mul' hh (minor_le_normalized_bound_mul_sq2 w a hn k' l')) ?_
        rw [hMulEq]; exact mul_le_mul' (le_max_right _ _) le_rfl
    exact div_le_max_div_of_le_max (pow_ne_zero 3 hn) (le_of_mul_le_mul_right_cancel (pow_ne_zero 7 hn) hm)
  refine le_antisymm (generatorRatio_le w δ a k) ?_
  have hj : normalizedCubicMinorSup D w δ a ≤ max (normalizedCubicMinor D w δ a k) (normalizedBracketSup D w a) := Finset.sup_le fun j _ => key j
  rcases le_max_iff.mp hj with h | h
  · exact h
  · exact absurd h (not_le.mpr hIndexJ)

theorem valuation_case_assembly (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (hTransl : DyadicOcticApproximationBounds) (hChoiceAx : Choice)
    (hNoBadBase : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hBadAtD : ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hNoSmall : ¬ ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (hRatioLt6 : ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hIndexJ : normalizedBracketSup D S.projectedUnitValuation a < normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) :
    size2 (selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z)) = size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hTwoLt12 : S.w d 2 < 1 := lt_of_realPart_lt (by
    rw [H, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.projectedUnitValuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hn : maxCoordValuation S.projectedUnitValuation a ≠ 0 := coordinate_sup_ne_zero _ a ha.ne
  have hnd : maxCoordValuation (S.w d) a ≠ 0 := coordinate_sup_ne_zero _ a ha.ne
  unfold selectedPrimaryBoundSquared
  rw [dif_neg hBadAtD, dif_pos hRatioLt6, dif_neg hNoBadBase, dif_neg hNoSmall]
  set q := hRatioLt6.choose with hqDef2
  have hChoice10 : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 := hRatioLt6.choose_spec
  have hApply := algClosed_twist_derivation (K := K) hTransl (S.w d) (S.δ d) hTwoLt12 (S.ap d) (algebraMap K F z) hζ
  obtain ⟨k, hKProp, hKEq, u, E, hu, hE, hmi⟩ :=
    defect_final_lower (S.w d) (S.δ d) hTwoLt12 (S.ap d) a (algebraMap K F z) hζ hD hApply hnd q
  have hq := (rootTwist_coordinateSup_eq (S.w d) a (algebraMap K F z) hζ hnd q).mp hChoice10
  have hValAk : S.w d (a k) = maxCoordValuation (S.w d) a := le_antisymm (coordinate_le_sup2 _ a k) (not_lt.mp fun h =>
    not_three_coordinates_lt_sup (S.w d) a ha.eq hnd _ _ _ (pairIndex_ne q) hKProp hKEq hq.1 hq.2 h)
  have hValAkS : S.projectedUnitValuation (a k) = maxCoordValuation S.projectedUnitValuation a :=
    eq_of_realPart_eq_alt (hDataZ _) (isReal_coordinateSup _ hDataZ a) (by rw [← H, hValAk, realPart_coordinateSup_congr S.projectedUnitValuation (S.w d) H])
  have hDominanceBound := algClosed_twist_bound hTransl S.projectedUnitValuation S.δ0 h2 S.generatorPencil2 a ha k hValAkS hIndexJ
  have hScaledLtC : S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation a < normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valuation_eight_lt_one S.projectedUnitValuation h2).le) hIndexJ
  have e1 := generatorRatio_perturb_le S.projectedUnitValuation S.δ0 (S.δ d) φ hc a hn k
  have e2 := generatorRatio_perturb_le S.projectedUnitValuation (S.δ d) S.δ0 (-φ) hc' a hn k
  rw [hDominanceBound] at e1 e2
  have hCombBound : normalizedCubicMinor D S.projectedUnitValuation (S.δ d) a k = normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a := by
    refine le_antisymm (le_trans e1 (max_le le_rfl hScaledLtC.le)) ?_
    rcases le_max_iff.mp e2 with h | h
    · exact h
    · exact absurd h (not_le.mpr hScaledLtC)
  have hnc : maxCoordValuation (S.w d) (selectedColumn a (algebraMap K F z) q) = maxCoordValuation (S.w d) a :=
    coordinate_sup_select_coordinate_block _ a (algebraMap K F z) hζ q
  have hbOne : normalizedCubicMinor D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) 2 ≤
      max (normalizedCubicMinor D (S.w d) (S.δ d) a k) (normalizedBracketSup D (S.w d) a) := by
    unfold normalizedCubicMinor
    rw [hnc]
    apply div_le_max_div_of_le_max (pow_ne_zero 3 hnd)
    rw [hmi]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ hE)
    rw [map_mul, hu, one_mul]
  have hbTwo2 : normalizedCubicMinor D (S.w d) (S.δ d) a k ≤
      max (normalizedCubicMinor D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) 2) (normalizedBracketSup D (S.w d) a) := by
    unfold normalizedCubicMinor
    rw [hnc]
    apply div_le_max_div_of_le_max (pow_ne_zero 3 hnd)
    have e : scaledDeletedRowMinor D (S.δ d) a k = u⁻¹ * (scaledDeletedRowMinor D (S.δ d) (selectedColumn a (algebraMap K F z) q) 2 - E) := by
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      rw [hmi]; field_simp; ring
    rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hE)
  have LT : L (normalizedBracketSup D (S.w d) a) < L (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) := by
    rw [realPart_normalizedMinorSup_congr S.projectedUnitValuation (S.w d) H]; exact realPart_lt_of_isReal_lt (isReal_normalizedMinorSup _ hDataZ a) (isReal_generatorSup _ hDataZ _ a) hIndexJ
  have hGenLevelEq : L (normalizedCubicMinor D (S.w d) (S.δ d) a k) = L (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) := by
    rw [realPart_generatorRatio_congr S.projectedUnitValuation (S.w d) H, hCombBound]
  have hBlockLevelEq : L (normalizedCubicMinor D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) 2) = L (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) := by
    apply le_antisymm
    · have := monotone_L hbOne
      rw [realPart_max, hGenLevelEq] at this
      exact le_trans this (max_le le_rfl LT.le)
    · have := monotone_L hbTwo2
      rw [realPart_max, hGenLevelEq] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · exact absurd h (not_le.mpr LT)
  have hBlockLeF : L (normalizedFirstMinor D (S.w d) (selectedColumn a (algebraMap K F z) q)) ≤ L (normalizedBracketSup D (S.w d) a) :=
    monotone_L (normalized_first_minor_selected_column_le _ a (algebraMap K F z) hζ hD hnd q)
  apply dim_eq_of_realPart_eq
  rw [max_eq_right hIndexJ.le]
  simp only [map_pow, realPart_max, map_mul, hBlockLevelEq]
  have hle : L (normalizedFirstMinor D (S.w d) (selectedColumn a (algebraMap K F z) q)) * L (normalizedBracketSup D (S.w d) a) ≤
      L (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 2 := by
    rw [sq]; exact mul_le_mul' (le_trans hBlockLeF LT.le) LT.le
  rw [max_eq_right hle, ← pow_mul]


theorem admissible_block_primary_bound_dim_eq : AdmissibleBlockPrimaryBoundDimEq := by
  intro K F _ _ _ _ _ D S a z d q hz ha hTransl hChoiceAx hEqOne2 hRigid5 hOrderLt3
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDataZ : ∀ g, Z (S.projectedUnitValuation g) := fun g => isReal_of_order_eq_zero (S.real2 g)
  have H : ∀ g, L (S.w d g) = L (S.projectedUnitValuation g) := fun g =>
    realPart_eq_of_dim_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hTwoLt12 : S.w d 2 < 1 := lt_of_realPart_lt (by
    rw [H, map_one]; simpa using realPart_lt_of_isReal_lt (hDataZ 2) isReal_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hs : NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := (hChoiceAx K F D S.projectedUnitValuation S.δ0 a _ h2 S.generatorPencil2 hζ ha q).1
  have hMaxBound2 : L (max ((normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) q)) ^ 2) (octicPairingBoundTerm D (S.w d) (selectedColumn a (algebraMap K F z) q))) =
      L (max ((normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) (octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q))) := by
    simp only [realPart_max, map_pow, map_mul, realPart_withinPairMinorSup_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H, realPart_ratioBound_congr _ _ H]
  unfold primaryBoundSquared
  rw [if_pos hOrderLt3]
  by_cases hNotOrderLt : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 8
  · rw [if_pos hNotOrderLt]
    have hA := derivation_generator_estimate D S.projectedUnitValuation S.δ0 (S.δ d) φ _ h2 hc hs hEqOne2 hNotOrderLt
    apply dim_eq_of_realPart_eq
    have e : L (S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q)) ^ 2) = L (S.projectedUnitValuation (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q)) ^ 2) := by
      rw [map_pow, map_pow, H]
    rw [realPart_max, hMaxBound2, e, ← realPart_max]
    congr 1
    apply max_sq_eq_of_mutual_le_max _ _ hA
    · calc S.projectedUnitValuation (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q))
          = S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) q) + (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q) - weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) q))) := by
            rw [add_sub_cancel]
        _ ≤ _ := S.projectedUnitValuation.map_add _ _
    · calc S.projectedUnitValuation (weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) q))
          = S.projectedUnitValuation (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q) - (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q) - weightedSymbol D S.δ0 (selectedColumn a (algebraMap K F z) q))) := by
            rw [sub_sub_cancel]
        _ ≤ _ := S.projectedUnitValuation.map_sub _ _
  · rw [if_neg hNotOrderLt, max_eq_left (zero_le' : (0 : Γ) ≤ _)]
    have hRatioNe14 : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 := by
      by_contra h
      have he : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) = 1 := le_antisymm (unitA_le_one _ _) (not_lt.mp h)
      have hUnfolded := hEqOne2
      unfold IsAdmissibleBlock at hUnfolded
      rw [if_neg h] at hUnfolded
      exact hNotOrderLt (by rw [he, one_pow]; exact hUnfolded.2.1)
    have hRatioLt : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 := lt_of_realPart_lt (by
      rw [realPart_unitA_congr _ _ H, map_one]; simpa using realPart_lt_of_isReal_lt (isReal_unitA _ hDataZ _) isReal_one hRatioNe14)
    have hFlat15 := flat_case_main_estimate K F D (S.w d) (S.δ d) _ hTransl hTwoLt12 (S.ap d) hs hRigid5 hRatioLt hOrderLt3
    have hBlockPowEight : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) = firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 8 := by
      refine le_antisymm ?_ (not_lt.mp hNotOrderLt)
      by_contra hlt
      have h1 := realPart_lt_of_isReal_lt (isReal_pow (isReal_unitA _ hDataZ _) 8) (isReal_unitB _ hDataZ _) (not_le.mp hlt)
      have h3 : L (normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) q)) ≤ L (firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) ^ 8) := monotone_L hOrderLt3.le
      rw [realPart_unitB_congr _ _ H, map_pow, realPart_unitA_congr _ _ H, ← map_pow] at h3
      exact absurd h3 (not_le.mpr h1)
    have hm : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ≠ 0 := by
      intro h0; rw [h0] at hBlockPowEight
      exact (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1) (by
        have := congrArg (· * maxCoordValuation S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 8) hBlockPowEight
        simp only [normalizedOcticDifference, zero_pow (by norm_num : 8 ≠ 0), zero_mul] at this
        rwa [div_mul_cancel₀ _ (pow_ne_zero _ (coordinate_sup_ne_zero _ _ hs.ne))] at this)
    have h4 : S.projectedUnitValuation 4 ≤ 1 := by
      have hApprox73 : (4 : F) = 2 * 2 := by norm_num
      rw [hApprox73, map_mul]; exact mul_le_one' h2.le h2.le
    have hpos : octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) = (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 4 := by
      unfold octicPairingBoundTerm
      rw [hBlockPowEight, max_eq_left (mul_le_of_le_one_left zero_le' h4),
        div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
      simp only [mul_pow, ← pow_mul, ← pow_add]
      rw [mul_comm (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 4), mul_assoc, ← pow_add]
    apply dim_eq_of_realPart_eq
    have hle : L (S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) q)) ^ 2) ≤
        L (max ((normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) (octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q))) := by
      have := monotone_L hFlat15
      have e2 : L ((firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) q)) ^ 4) = L (octicPairingBoundTerm D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) := by
        rw [hpos]; simp only [map_pow, map_mul, realPart_unitA_congr _ _ H, realPart_normalizedMinorSup_congr _ _ H]
      rw [realPart_max, hMaxBound2, e2] at this
      exact le_trans this (max_le le_rfl (monotone_L (le_max_right _ _)))
    rw [realPart_max, hMaxBound2, max_eq_left hle]

theorem contracted_flat_case : ContractedFlatCase := by
  intro K F _ _ _ _ _ D S a z d hz ha hTransl hChoiceAx hNoBadBase hBadAtD
  obtain ⟨q, hq⟩ := hBadAtD
  have hB := fun w δ c h2 hap hs hr hem hnb => flat_case_main_estimate K F D w δ c hTransl h2 hap hs hr hem hnb
  by_cases hNoSmall : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1
  · by_cases hp : normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)
    · exact rigid_case_main K F D S a z d q hz ha hTransl hChoiceAx hNoBadBase hq hB hNoSmall hp
    · exact contracted_flat_main K F D S a z d q hz ha hTransl hChoiceAx hNoBadBase hq hB hNoSmall hp
  · by_cases hRatioLt6 : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1
    · exact isolated_case_main K F D S a z d q hz ha hTransl hChoiceAx hNoBadBase hq hB hNoSmall hRatioLt6
    · by_cases hn : normalizedOcticDifference S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1
      · by_cases ht : normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)
        · exact valuation_case_final K F D S a z d q hz ha hTransl hChoiceAx hNoBadBase hq hRatioLt6 hn ht
        · exact valuation_case_main K F D S a z d q hz ha hTransl hChoiceAx hNoBadBase hq hRatioLt6 hn ht
      · exact threshold_case_selection K F D S a z d q hz ha hTransl hChoiceAx hNoBadBase hq hRatioLt6 hn

theorem valuation_case_holds : DirectionalValuationBounds := by
  intro K F _ _ _ _ _ D S a z d hz ha hTransl hChoiceAx hNoBadBase hBadAtD hNoSmall hRatioLt6
  by_cases hIndexJ : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a
  · exact valuation_case_aux K F D S a z d hz ha hTransl hChoiceAx hNoBadBase hBadAtD hNoSmall hRatioLt6 hIndexJ
  · exact valuation_case_assembly K F D S a z d hz ha hTransl hChoiceAx hNoBadBase hBadAtD hNoSmall hRatioLt6 (not_le.mp hIndexJ)

end translation_selection

theorem translation_selection : TranslationGivesSelection := by
  exact translation_selection.translation_selection_of_cases translation_selection.admissible_block_primary_bound_dim_eq translation_selection.contracted_flat_case translation_selection.valuation_case_holds

end ArithmeticCore.OcticBounds
