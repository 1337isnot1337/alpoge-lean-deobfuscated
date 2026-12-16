/- Reading edition
Combines valuation comparisons, weighted symbol estimates and a quadratic approximation by
constants to derive the contracted direction alternatives for flat octic solutions.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace ScaledEstimates

def ratioWeightedLambdaSquare {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  2 * (a 1 / a 3) ^ 4 * lam D a ^ 2

def normalizedRatioSymbol {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  2 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a

def weightedFirstLogDerivDiff {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (derivativeBracket D a 0 1 / (a 0 * a 1)) * (a 0 / a 1) ^ 8 * (a 1 / a 3) ^ 4

def Q {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  ratioWeightedLambdaSquare D a * (normalizedRatioSymbol D δ a ^ 2 + normalizedRatioSymbol D δ a) + weightedFirstLogDerivDiff D a / 2

theorem dim_coe9 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [size2]

theorem valuation_order_coe6 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [secondaryOrder]

theorem eq_of_dim_order_eq4 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y) (ho : secondaryOrder x = secondaryOrder y) :
    x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [dim_coe9, dim_coe9] at hl
  rw [valuation_order_coe6, valuation_order_coe6, neg_inj] at ho
  have h : ofLex (Multiplicative.toAdd a) = ofLex (Multiplicative.toAdd b) := Prod.ext hl ho
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem dim_order_mul8 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [← WithZero.coe_mul, dim_coe9, dim_coe9, dim_coe9, valuation_order_coe6, valuation_order_coe6,
    valuation_order_coe6, toAdd_mul]
  exact ⟨rfl, neg_add _ _⟩

theorem lt_iff_dim_order2 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [WithZero.coe_lt_coe, dim_coe9, dim_coe9, valuation_order_coe6, valuation_order_coe6, neg_lt_neg_iff,
    ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff

theorem square_step_valuation_properties (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) :
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y) ∧
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x))) ∧
    (∀ d g (Y : Γ), secondaryOrder Y = 0 → (S.projectedUnitValuation g < Y → S.w d g < Y) ∧ (Y < S.projectedUnitValuation g → Y < S.w d g)) ∧
    (∀ g, g ≠ 0 → (∀ d, S.w d g ≤ S.projectedUnitValuation g) →
      ∃ c : K, S.projectedUnitValuation (algebraMap K F c) = S.projectedUnitValuation g ∧ S.projectedUnitValuation (g - algebraMap K F c) < S.projectedUnitValuation g) ∧
    ∀ d g h, g ≠ 0 → h ≠ 0 → S.projectedUnitValuation (symbol D (S.δ d) g h - symbol D S.δ0 g h) ≤
      S.projectedUnitValuation 2 * max (S.projectedUnitValuation (D g / g)) (S.projectedUnitValuation (D h / h)) := by
  refine ⟨dim_order_mul8, lt_iff_dim_order2, ?_, ?_, ?_⟩
  · intro d g Y hY
    by_cases hg : g = 0
    · subst hg
      simp only [map_zero]
      exact ⟨id, fun h => absurd h (not_lt_zero)⟩
    have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hl := S.size d g
    have ho := S.real2 g
    by_cases hProdNeZero11 : Y = 0
    · subst hProdNeZero11
      exact ⟨fun h => absurd h (not_lt_zero), fun _ => zero_lt_iff.2 hd⟩
    constructor
    · intro h
      rw [lt_iff_dim_order2 _ _ h0 hProdNeZero11, ho, hY] at h
      rw [lt_iff_dim_order2 _ _ hd hProdNeZero11, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
    · intro h
      rw [lt_iff_dim_order2 _ _ hProdNeZero11 h0, ho, hY] at h
      rw [lt_iff_dim_order2 _ _ hProdNeZero11 hd, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
  · intro g hg hle
    obtain ⟨c0, hc0⟩ := S.scale g
    have h0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hCZeroNe : algebraMap K F c0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hc0
      exact h0 hc0
    have hWEq : ∀ d, S.w d (algebraMap K F c0) = S.projectedUnitValuation g := by
      intro d
      refine eq_of_dim_order_eq4 _ _ ((Valuation.ne_zero_iff _).2 hCZeroNe) h0 ?_ ?_
      · rw [S.size, hc0]
      · rw [S.const, S.real2]
    have hreg : ∀ d, S.w d (g / algebraMap K F c0) ≤ 1 := by
      intro d
      rw [map_div₀, hWEq]
      calc S.w d g / S.projectedUnitValuation g ≤ S.projectedUnitValuation g / S.projectedUnitValuation g := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_left (hle d) _
        _ = 1 := div_self h0
    obtain ⟨c1, hc1⟩ := S.regular _ hreg
    have hq : S.projectedUnitValuation (g / algebraMap K F c0) = 1 := by
      rw [map_div₀, ← hc0, div_self h0]
    have hBaseConstOne : S.projectedUnitValuation (algebraMap K F c1) = 1 := by
      rw [← hq]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap, hq]
      exact hc1
    refine ⟨c0 * c1, ?_, ?_⟩
    · rw [map_mul, map_mul, hBaseConstOne, mul_one, hc0]
    · have he : g - algebraMap K F (c0 * c1) =
          algebraMap K F c0 * (g / algebraMap K F c0 - algebraMap K F c1) := by
        rw [map_mul]
        field_simp
      rw [he, map_mul, ← hc0]
      calc S.projectedUnitValuation g * S.projectedUnitValuation (g / algebraMap K F c0 - algebraMap K F c1) < S.projectedUnitValuation g * 1 :=
            mul_lt_mul_of_pos_left hc1 (zero_lt_iff.2 h0)
        _ = S.projectedUnitValuation g := mul_one _
  · intro d g h hg hh
    obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : S.projectedUnitValuation ((2 : ℕ) : F) = S.projectedUnitValuation 2 := by norm_num
    have key : symbol D (S.δ d) g h - symbol D S.δ0 g h =
        (S.δ d g - S.δ0 g - φ * D g) / g * (D h / h) -
          (S.δ d h - S.δ0 h - φ * D h) / h * (D g / g) := by
      unfold symbol
      field_simp
      ring
    have hBaseLe : ∀ x : F, x ≠ 0 → S.projectedUnitValuation ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.projectedUnitValuation 2 := by
      intro x hx
      have hx0 : S.projectedUnitValuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      rw [map_div₀, div_eq_mul_inv]
      calc S.projectedUnitValuation (S.δ d x - S.δ0 x - φ * D x) * (S.projectedUnitValuation x)⁻¹ ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation x * (S.projectedUnitValuation x)⁻¹ := by
            refine mul_le_mul_left ?_ _
            rw [← h2]
            exact hφ x
        _ = S.projectedUnitValuation 2 := mul_inv_cancel_right₀ hx0 _
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul_left (hBaseLe g hg) _).trans (mul_le_mul_right (le_max_right _ _) _)
    · rw [map_mul]
      exact (mul_le_mul_left (hBaseLe h hh) _).trans (mul_le_mul_right (le_max_left _ _) _)

theorem dim_order_div_of_mul
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y)
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x / y) = size2 x - size2 y ∧ secondaryOrder (x / y) = secondaryOrder x - secondaryOrder y := by
  obtain ⟨h1, h2⟩ := hmul (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h1 h2
  constructor <;> linarith

theorem dim_order_one_of_mul
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y) :
    size2 1 = 0 ∧ secondaryOrder 1 = 0 := by
  obtain ⟨h1, h2⟩ := hmul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1 h2
  constructor <;> linarith

theorem dim_order_pow_of_mul
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y)
    {x : Γ} (hx : x ≠ 0) (n : ℕ) : size2 (x ^ n) = n * size2 x ∧ secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero => simpa using dim_order_one_of_mul hmul
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hmul (x ^ n) x (pow_ne_zero n hx) hx
    rw [pow_succ, h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem lt_of_dim_lt_of_lex
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : size2 x < size2 y) : x < y :=
  (hlt x y hx hy).2 (Or.inl h)

theorem dim_le_of_le_of_lex
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  by_contra h'
  exact absurd h (not_le.2 (lt_of_dim_lt_of_lex hlt hy hx (not_le.mp h')))

theorem dim_lt_of_lt_of_order_eq3
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hOrderEq24 : secondaryOrder x = secondaryOrder y) (h : x < y) : size2 x < size2 y := by
  rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
  · exact h'
  · omega

theorem eq_of_dim_order_eq_of_lex
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y) (ho : secondaryOrder x = secondaryOrder y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega

theorem dim_max_of_lex
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (max x y) = max (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (dim_le_of_le_of_lex hlt hx hy h)]
  · rw [max_eq_left h, max_eq_left (dim_le_of_le_of_lex hlt hy hx h)]

theorem valuation_order_max_eq_zero2 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem sup_fin_four_eq_max2 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp [Finset.sup_insert, max_assoc]

theorem pair_ratios_of_first_ratio_lt_one {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) (h : firstPairMaxRatio v a < 1) : pairMaxRatio v a = firstPairMaxRatio v a ∧ firstPairMaxRatio v (swapPairs3 a) = 1 := by
  have hValNeZero15 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hnA : maxCoordValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    sup_fin_four_eq_max2 fun i => v (a i)
  have h23 : max (v (a 2)) (v (a 3)) ≠ 0 := hm _ _ (hValNeZero15 2) (hValNeZero15 3)
  have hMaxLt3 : max (v (a 0)) (v (a 1)) < max (v (a 2)) (v (a 3)) := by
    by_contra hc
    have he : maxCoordValuation v a = max (v (a 0)) (v (a 1)) := by
      rw [hnA]; exact max_eq_left (not_lt.mp hc)
    have hMaxNeZero2 : max (v (a 0)) (v (a 1)) ≠ 0 := hm _ _ (hValNeZero15 0) (hValNeZero15 1)
    have h1 : firstPairMaxRatio v a = 1 := by unfold firstPairMaxRatio; rw [he]; exact div_self hMaxNeZero2
    rw [h1] at h; exact lt_irrefl _ h
  constructor
  · unfold pairMaxRatio firstPairMaxRatio; rw [min_eq_left (le_of_lt hMaxLt3)]
  · have hMaxEq2 : maxCoordValuation v (swapPairs3 a) = max (max (v (a 2)) (v (a 3))) (max (v (a 0)) (v (a 1))) :=
      sup_fin_four_eq_max2 fun i => v (swapPairs3 a i)
    unfold firstPairMaxRatio
    rw [hMaxEq2, max_eq_left (le_of_lt hMaxLt3)]
    exact div_self h23

theorem normalized_valuation_dimensions
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x)))
    {F : Type} [Field F] (v projectedUnitValuation : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : octicDifference a ≠ 0) (M N : ℝ) (hM : M = max (size2 (projectedUnitValuation (a 0))) (size2 (projectedUnitValuation (a 1))))
    (hN : N = max M (max (size2 (projectedUnitValuation (a 2))) (size2 (projectedUnitValuation (a 3)))))
    (hWitness : ∀ g, size2 (v g) = size2 (projectedUnitValuation g)) :
    maxCoordValuation v a ≠ 0 ∧ size2 (maxCoordValuation v a) = N ∧ firstPairMaxRatio v a ≠ 0 ∧ size2 (firstPairMaxRatio v a) = M - N ∧ normalizedOcticDifference v a ≠ 0 ∧
      size2 (normalizedOcticDifference v a) = size2 (projectedUnitValuation (octicDifference a)) - 8 * N := by
  have hValNeZero15 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hMaxNeZero2 := hm _ _ (hValNeZero15 0) (hValNeZero15 1)
  have h23 := hm _ _ (hValNeZero15 2) (hValNeZero15 3)
  have hnA : maxCoordValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    sup_fin_four_eq_max2 fun i => v (a i)
  have hNormNeZero4 : maxCoordValuation v a ≠ 0 := by rw [hnA]; exact hm _ _ hMaxNeZero2 h23
  have hDimMaxEq : size2 (max (v (a 0)) (v (a 1))) = M := by
    rw [dim_max_of_lex hlt (hValNeZero15 0) (hValNeZero15 1), hWitness, hWitness, hM]
  have hDimEq : size2 (maxCoordValuation v a) = N := by
    rw [hnA, dim_max_of_lex hlt hMaxNeZero2 h23, hDimMaxEq, dim_max_of_lex hlt (hValNeZero15 2) (hValNeZero15 3), hWitness, hWitness, hN]
  have hUnitBNeZero : v (octicDifference a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hp0 : maxCoordValuation v a ^ 8 ≠ 0 := pow_ne_zero 8 hNormNeZero4
  refine ⟨hNormNeZero4, hDimEq, div_ne_zero hMaxNeZero2 hNormNeZero4, ?_, div_ne_zero hUnitBNeZero hp0, ?_⟩
  · unfold firstPairMaxRatio; rw [(dim_order_div_of_mul hmul hMaxNeZero2 hNormNeZero4).1, hDimMaxEq, hDimEq]
  · unfold normalizedOcticDifference; rw [(dim_order_div_of_mul hmul hUnitBNeZero hp0).1, hWitness, (dim_order_pow_of_mul hmul hNormNeZero4 8).1, hDimEq]; norm_num

theorem normalized_orders_eq_zero
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y)
    {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : octicDifference a ≠ 0) (h0 : ∀ g, secondaryOrder (v g) = 0) : secondaryOrder (firstPairMaxRatio v a) = 0 ∧ secondaryOrder (normalizedOcticDifference v a) = 0 := by
  have hValNeZero15 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hMaxNeZero2 := hm _ _ (hValNeZero15 0) (hValNeZero15 1)
  have hnA : maxCoordValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    sup_fin_four_eq_max2 fun i => v (a i)
  have hNormNeZero4 : maxCoordValuation v a ≠ 0 := by rw [hnA]; exact hm _ _ hMaxNeZero2 (hm _ _ (hValNeZero15 2) (hValNeZero15 3))
  have hUnitBNeZero : v (octicDifference a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hOrderMaxZero : secondaryOrder (max (v (a 0)) (v (a 1))) = 0 := valuation_order_max_eq_zero2 (h0 _) (h0 _)
  have hOrderZero : secondaryOrder (maxCoordValuation v a) = 0 := by
    rw [hnA]; exact valuation_order_max_eq_zero2 hOrderMaxZero (valuation_order_max_eq_zero2 (h0 _) (h0 _))
  constructor
  · unfold firstPairMaxRatio; rw [(dim_order_div_of_mul hmul hMaxNeZero2 hNormNeZero4).2, hOrderMaxZero, hOrderZero]; rfl
  · unfold normalizedOcticDifference
    rw [(dim_order_div_of_mul hmul hUnitBNeZero (pow_ne_zero 8 hNormNeZero4)).2, h0, (dim_order_pow_of_mul hmul hNormNeZero4 8).2, hOrderZero]; rfl

theorem full_bounds_of_first_ratio_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (h : firstPairMaxRatio v a < 1) (hf : ValuationAdmissibility D v δ a X) (hnb : normalizedOcticDifference v a ≠ pairMaxRatio v a ^ 8) :
    IsAdmissibleBlock D v δ a ∧ primaryBoundSquared D v δ a = X ^ 2 ∧ secondaryBound D v δ a ≤ v 2 * X ∧ v (weightedSymbol D δ a) = X := by
  obtain ⟨⟨s, hr, hz, hSpec⟩, hRest⟩ := hf
  cases s with
  | true =>
    exfalso
    have hs : homogeneous_vanish_of_generic true a = swapPairs3 a := by simp [homogeneous_vanish_of_generic]
    have hnot : ¬ firstPairMaxRatio v (swapPairs3 a) < 1 := by rw [(pair_ratios_of_first_ratio_lt_one v a ha h).2]; exact lt_irrefl 1
    rw [hs] at hr
    simp only [IsAdmissibleBlock, hnot, ↓reduceIte] at hr
    have hInvolutive : swapPairs3 (swapPairs3 a) = a := by funext i; fin_cases i <;> rfl
    rw [hInvolutive] at hr
    exact absurd hr.1 (ne_of_lt h)
  | false =>
    have hs : homogeneous_vanish_of_generic false a = a := by simp [homogeneous_vanish_of_generic]
    rw [hs] at hr hz hSpec
    exact ⟨hr, hz, hSpec, hRest.resolve_left hnb⟩


theorem flat_direction_and_base_bounds (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hMatched7 : NondegenerateSolution D a) (hFlat3 : Flat S a X) (hst : normalizedField S a L) (hem : firstPairMaxRatio S.projectedUnitValuation a < 1)
    (hNormNeZero4 : ¬ LocalConfiguration S.projectedUnitValuation a) (hn : LocalConfiguration (S.w d0) a) :
    (∀ d, S.w d 2 < 1 ∧ firstPairMaxRatio (S.w d) a < 1 ∧ IsAdmissibleBlock D (S.w d) (S.δ d) a ∧
      primaryBoundSquared D (S.w d) (S.δ d) a = X ^ 2 ∧ secondaryBound D (S.w d) (S.δ d) a ≤ S.w d 2 * X ∧
      S.w d (weightedSymbol D (S.δ d) a) = X) ∧
    S.projectedUnitValuation (a 0) = S.projectedUnitValuation (a 1) ∧ normalizedOcticDifference S.projectedUnitValuation a = S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation a ^ 8 ∧ IsAdmissibleBlock D S.projectedUnitValuation S.δ0 a ∧
      primaryBoundSquared D S.projectedUnitValuation S.δ0 a = X ^ 2 ∧ secondaryBound D S.projectedUnitValuation S.δ0 a ≤ S.projectedUnitValuation 2 * X ∧ S.projectedUnitValuation (weightedSymbol D S.δ0 a) = X := by
  obtain ⟨hmul, hlt, -⟩ := square_step_valuation_properties K F D S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha := hMatched7.ne
  have hbe : octicDifference a ≠ 0 := sub_ne_zero.mpr hMatched7.off.1
  obtain ⟨M, hM⟩ : ∃ M, M = max (size2 (S.projectedUnitValuation (a 0))) (size2 (S.projectedUnitValuation (a 1))) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max M (max (size2 (S.projectedUnitValuation (a 2))) (size2 (S.projectedUnitValuation (a 3)))) := ⟨_, rfl⟩
  have hDimAux := fun (v : Valuation F Γ) (hWitness : ∀ g, size2 (v g) = size2 (S.projectedUnitValuation g)) =>
    normalized_valuation_dimensions hmul hlt v S.projectedUnitValuation a ha hbe M N hM hN hWitness
  obtain ⟨-, -, he0, hFirstLeNorm, hUnitBNeZero, hLast⟩ := hDimAux S.projectedUnitValuation fun _ => rfl
  obtain ⟨hMul, hMulAux⟩ := normalized_orders_eq_zero hmul S.projectedUnitValuation a ha hbe S.real2
  have hSmallTwo := dim_order_one_of_mul hmul
  have hTwoSmall2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hTwoValNeZero : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL2 : size2 (S.projectedUnitValuation 2) < 0 := by
    have h := dim_lt_of_lt_of_order_eq3 hlt hTwoValNeZero one_ne_zero (by rw [S.real2, hSmallTwo.2]) hTwoSmall2
    rwa [hSmallTwo.1] at h
  have hDimFourNeg : size2 (S.projectedUnitValuation 4) < 0 := by
    have hFourEqTwoMul : (4 : F) = 2 * 2 := by norm_num
    rw [hFourEqTwoMul, map_mul, (hmul _ _ hTwoValNeZero hTwoValNeZero).1]; linarith
  have hMN : M - N < 0 := by
    have h := dim_lt_of_lt_of_order_eq3 hlt he0 one_ne_zero (by rw [hMul, hSmallTwo.2]) hem
    rwa [hFirstLeNorm, hSmallTwo.1] at h
  have hExcessLtOne : ∀ d, firstPairMaxRatio (S.w d) a < 1 := fun d => by
    obtain ⟨-, -, he, hle, -, -⟩ := hDimAux (S.w d) (S.size d)
    exact lt_of_dim_lt_of_lex hlt he one_ne_zero (by rw [hle, hSmallTwo.1]; exact hMN)
  have hOddLt : ∀ v : Valuation F Γ, (∀ g, size2 (v g) = size2 (S.projectedUnitValuation g)) → firstPairMaxRatio v a < 1 →
      v 4 * pairMaxRatio v a ^ 8 ≠ 0 ∧ size2 (v 4 * pairMaxRatio v a ^ 8) = size2 (S.projectedUnitValuation 4) + 8 * (M - N) := by
    intro v hWitness h
    obtain ⟨-, -, he, hle, -, -⟩ := hDimAux v hWitness
    have hFourVal : v 4 ≠ 0 := (Valuation.ne_zero_iff _).2 h4
    rw [(pair_ratios_of_first_ratio_lt_one v a ha h).1]
    refine ⟨mul_ne_zero hFourVal (pow_ne_zero 8 he), ?_⟩
    rw [(hmul _ _ hFourVal (pow_ne_zero 8 he)).1, (dim_order_pow_of_mul hmul he 8).1, hle, hWitness]; norm_num
  have hDimShift : size2 (S.projectedUnitValuation (octicDifference a)) - 8 * N = size2 (S.projectedUnitValuation 4) + 8 * (M - N) := by
    obtain ⟨hBaseLeft3, hBaseRight2⟩ := hOddLt S.projectedUnitValuation (fun _ => rfl) hem
    obtain ⟨qBound, hQBound⟩ := hOddLt (S.w d0) (S.size d0) (hExcessLtOne d0)
    obtain ⟨-, -, -, -, hLogHeightBound, hSizeSpec8⟩ := hDimAux (S.w d0) (S.size d0)
    have hNotLtEighth : ¬ normalizedOcticDifference S.projectedUnitValuation a < S.projectedUnitValuation 4 * pairMaxRatio S.projectedUnitValuation a ^ 8 := hNormNeZero4
    have hn' : normalizedOcticDifference (S.w d0) a < S.w d0 4 * pairMaxRatio (S.w d0) a ^ 8 := hn
    have hDimLe := dim_le_of_le_of_lex hlt hBaseLeft3 hUnitBNeZero (not_lt.mp hNotLtEighth)
    have hDimLeN := dim_le_of_le_of_lex hlt hLogHeightBound qBound (le_of_lt hn')
    rw [hBaseRight2, hLast] at hDimLe
    rw [hQBound, hSizeSpec8] at hDimLeN
    linarith
  have hnb : ∀ v : Valuation F Γ, (∀ g, size2 (v g) = size2 (S.projectedUnitValuation g)) → firstPairMaxRatio v a < 1 →
      normalizedOcticDifference v a ≠ pairMaxRatio v a ^ 8 := by
    intro v hWitness h heq
    obtain ⟨-, -, he, hle, -, hlb⟩ := hDimAux v hWitness
    rw [(pair_ratios_of_first_ratio_lt_one v a ha h).1] at heq
    have hl := congrArg size2 heq
    rw [hlb, (dim_order_pow_of_mul hmul he 8).1, hle] at hl
    push_cast at hl
    linarith
  have hc := full_bounds_of_first_ratio_lt_one D S.projectedUnitValuation S.δ0 a X ha hem hFlat3.2.2.1 (hnb S.projectedUnitValuation (fun _ => rfl) hem)
  have hBaseFactor : normalizedOcticDifference S.projectedUnitValuation a = S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation a ^ 8 := by
    obtain ⟨hBaseLeft3, hBaseRight2⟩ := hOddLt S.projectedUnitValuation (fun _ => rfl) hem
    rw [(pair_ratios_of_first_ratio_lt_one S.projectedUnitValuation a ha hem).1] at hBaseLeft3 hBaseRight2
    refine eq_of_dim_order_eq_of_lex hlt hUnitBNeZero hBaseLeft3 (by rw [hLast, hBaseRight2]; linarith) ?_
    rw [hMulAux, (hmul _ _ ((Valuation.ne_zero_iff _).2 h4) (pow_ne_zero 8 he0)).2, S.real2,
      (dim_order_pow_of_mul hmul he0 8).2, hMul]
    simp
  have hMaxNeZero2 : S.projectedUnitValuation (a 0) = S.projectedUnitValuation (a 1) := by
    have hx0 : S.projectedUnitValuation (a 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 0)
    have hx1 : S.projectedUnitValuation (a 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
    have p0 := (dim_order_pow_of_mul hmul hx0 8).1
    have p1 := (dim_order_pow_of_mul hmul hx1 8).1
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with hl | hl
    · have hlg := dim_lt_of_lt_of_order_eq3 hlt hx0 hx1 (by rw [S.real2, S.real2]) hl
      have hMulLe33 : S.projectedUnitValuation (a 0 ^ 8) < S.projectedUnitValuation (a 1 ^ 8) := by
        rw [map_pow, map_pow]
        exact lt_of_dim_lt_of_lex hlt (pow_ne_zero 8 hx0) (pow_ne_zero 8 hx1)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.projectedUnitValuation (octicDifference a) = S.projectedUnitValuation (a 1 ^ 8) := S.projectedUnitValuation.map_sub_eq_of_lt_right hMulLe33
      rw [hb, map_pow, p1, hM, max_eq_right (le_of_lt hlg)] at hDimShift
      push_cast at hDimShift
      linarith
    · have hlg := dim_lt_of_lt_of_order_eq3 hlt hx1 hx0 (by rw [S.real2, S.real2]) hl
      have hMulLe33 : S.projectedUnitValuation (a 1 ^ 8) < S.projectedUnitValuation (a 0 ^ 8) := by
        rw [map_pow, map_pow]
        exact lt_of_dim_lt_of_lex hlt (pow_ne_zero 8 hx1) (pow_ne_zero 8 hx0)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.projectedUnitValuation (octicDifference a) = S.projectedUnitValuation (a 0 ^ 8) := S.projectedUnitValuation.map_sub_eq_of_lt_left hMulLe33
      rw [hb, map_pow, p0, hM, max_eq_left (le_of_lt hlg)] at hDimShift
      push_cast at hDimShift
      linarith
  refine ⟨fun d => ?_, hMaxNeZero2, hBaseFactor, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have hTwoLtOne : S.w d 2 < 1 := lt_of_dim_lt_of_lex hlt ((Valuation.ne_zero_iff _).2 h2) one_ne_zero
    (by rw [S.size, hSmallTwo.1]; exact hL2)
  obtain ⟨r1, r2, hRatioLt2, hRatioBound⟩ := full_bounds_of_first_ratio_lt_one D (S.w d) (S.δ d) a X ha (hExcessLtOne d) (hFlat3.2.2.2 d)
    (hnb _ (S.size d) (hExcessLtOne d))
  exact ⟨hTwoLtOne, hExcessLtOne d, r1, r2, hRatioLt2, hRatioBound⟩

theorem dim_le_of_le9 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := by
    rintro rfl; exact hx (le_antisymm h zero_le)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
    exact_mod_cast h
  exact (Prod.Lex.le_iff'.mp h').1

theorem dim_order_mul_nonzero2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem eq_of_same_dim_and_order {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y) (ho : secondaryOrder x = secondaryOrder y) :
    x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem dim_order_div {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x / y) = size2 x - size2 y ∧ secondaryOrder (x / y) = secondaryOrder x - secondaryOrder y := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := dim_order_mul_nonzero2 hq hy
  rw [div_mul_cancel₀ x hy] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem dim_order_pow2 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    size2 (x ^ n) = n * size2 x ∧ secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero =>
    have h := dim_order_mul_nonzero2 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | succ n ih =>
    rw [pow_succ, (dim_order_mul_nonzero2 (pow_ne_zero n hx) hx).1,
      (dim_order_mul_nonzero2 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem valuation_order_mul_eq_zero3 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x * y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simpa [h1] using hy
  rw [(dim_order_mul_nonzero2 h0 h1).2, hx, hy, add_zero]

theorem valuation_order_div_eq_zero2 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x / y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simp [h1, secondaryOrder]
  rw [(dim_order_div h0 h1).2, hx, hy, sub_zero]

theorem valuation_order_pow_eq_zero2 {x : Γ} (hx : secondaryOrder x = 0) (n : ℕ) : secondaryOrder (x ^ n) = 0 := by
  induction n with
  | zero =>
    by_cases h0 : (1 : Γ) = 0
    · exact absurd h0 one_ne_zero
    have h := (dim_order_mul_nonzero2 h0 h0).2
    rw [one_mul] at h
    simp only [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact valuation_order_mul_eq_zero3 ih hx

theorem sup_zero_dim_congr {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (hz : ∀ i, f i = 0 ↔ g i = 0) (hl : ∀ i, size2 (f i) = size2 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ size2 (s.sup f) = size2 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, hSupEq⟩ := Finset.exists_mem_eq_sup s hs g
  have hb : f j ≤ f i := hfi ▸ Finset.le_sup hj
  have ha : g i ≤ g j := hSupEq ▸ Finset.le_sup hi
  rw [hfi, hSupEq]
  by_cases h0 : f i = 0
  · have hFZero13 : f j = 0 := le_antisymm (h0 ▸ hb) zero_le
    have hGNeZero : g j = 0 := (hz j).mp hFZero13
    simp [h0, hGNeZero]
  · have hgi : g i ≠ 0 := fun h => h0 ((hz i).mpr h)
    have hGNeZero : g j ≠ 0 := fun h => hgi (le_antisymm (h ▸ ha) zero_le)
    have hFZero13 : f j ≠ 0 := fun h => hGNeZero ((hz j).mp h)
    refine ⟨⟨fun h => absurd h h0, fun h => absurd h hGNeZero⟩, ?_⟩
    have h1 := dim_le_of_le9 hFZero13 hb
    have h2 := dim_le_of_le9 hgi ha
    rw [hl i] at h1 ⊢; rw [hl j] at h1
    linarith

theorem max_zero_dim_congr {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x')
    (hy : (y = 0 ↔ y' = 0) ∧ size2 y = size2 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ size2 (max x y) = size2 (max x' y') := by
  have h := sup_zero_dim_congr Finset.univ Finset.univ_nonempty (fun b : Bool => if b then x else y)
    (fun b => if b then x' else y') (by intro b; cases b <;> simp [hx.1, hy.1])
    (by intro b; cases b <;> simp [hx.2, hy.2])
  simpa [Fintype.univ_bool, max_comm] using h

theorem mul_zero_dim_congr {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x')
    (hy : (y = 0 ↔ y' = 0) ∧ size2 y = size2 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ size2 (x * y) = size2 (x' * y') := by
  refine ⟨by simp [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have hXNeZero8 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have hYNeZero5 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(dim_order_mul_nonzero2 h0 h1).1, (dim_order_mul_nonzero2 hXNeZero8 hYNeZero5).1, hx.2, hy.2]

theorem pow_zero_dim_congr {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ size2 (x ^ n) = size2 (x' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using mul_zero_dim_congr ih hx

theorem div_zero_dim_congr {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x')
    (hy : (y = 0 ↔ y' = 0) ∧ size2 y = size2 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ size2 (x / y) = size2 (x' / y') := by
  refine ⟨by simp [div_eq_zero_iff, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have hXNeZero8 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have hYNeZero5 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(dim_order_div h0 h1).1, (dim_order_div hXNeZero8 hYNeZero5).1, hx.2, hy.2]

theorem flat_scale_eq_of_primary_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hMatched7 : NondegenerateSolution D a) (hFlat3 : Flat S a X) (hst : normalizedField S a L) (hem : firstPairMaxRatio S.projectedUnitValuation a < 1)
    (hNormNeZero4 : ¬ LocalConfiguration S.projectedUnitValuation a) (hn : LocalConfiguration (S.w d0) a)
    (hb : primaryBoundSquared D (S.w d0) (S.δ d0) a ≤ (S.w d0 2 * (firstPairMaxRatio (S.w d0) a * normalizedBracketSup D (S.w d0) a) ^ 2) ^ 2) :
    X = S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 4 * L ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnb, -, hFlatBound, -, -⟩ := flat_direction_and_base_bounds K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn
  obtain ⟨-, -, -, hDirBound2, -, -⟩ := hdir d0
  obtain ⟨hX, hXMem, -⟩ := hFlat3
  have hw : ∀ g, (S.w d0 g = 0 ↔ S.projectedUnitValuation g = 0) ∧ size2 (S.w d0 g) = size2 (S.projectedUnitValuation g) :=
    fun g => ⟨by simp, S.size d0 g⟩
  have hSupValue2 := sup_zero_dim_congr Finset.univ Finset.univ_nonempty (fun i => S.w d0 (a i))
    (fun i => S.projectedUnitValuation (a i)) (fun i => (hw _).1) (fun i => (hw _).2)
  have hValEquiv : (firstPairMaxRatio (S.w d0) a = 0 ↔ firstPairMaxRatio S.projectedUnitValuation a = 0) ∧ size2 (firstPairMaxRatio (S.w d0) a) = size2 (firstPairMaxRatio S.projectedUnitValuation a) :=
    div_zero_dim_congr (max_zero_dim_congr (hw _) (hw _)) hSupValue2
  have hFValEquiv : (normalizedBracketSup D (S.w d0) a = 0 ↔ normalizedBracketSup D S.projectedUnitValuation a = 0) ∧ size2 (normalizedBracketSup D (S.w d0) a) = size2 (normalizedBracketSup D S.projectedUnitValuation a) :=
    div_zero_dim_congr (sup_zero_dim_congr Finset.univ Finset.univ_nonempty _ _ (fun q => (hw _).1)
      (fun q => (hw _).2)) (pow_zero_dim_congr hSupValue2 2)
  have hDimCongr := mul_zero_dim_congr (hw 2) (pow_zero_dim_congr (mul_zero_dim_congr hValEquiv hFValEquiv) 2)
  have ha0 : S.projectedUnitValuation (a 0) ≠ 0 := by simpa using hMatched7.ne 0
  have hnA : maxCoordValuation S.projectedUnitValuation a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0)
    (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)))
  have hM : max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0) (le_max_left _ _))
  have hExcessNeZero : firstPairMaxRatio S.projectedUnitValuation a ≠ 0 := div_ne_zero hM hnA
  have hComboNeZero : S.projectedUnitValuation (derivativeBracket D a 0 1) ≠ 0 := by simpa using hMatched7.exists_nondegenerate_index 0 1 (by decide)
  have hScaleNeZero3 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hComboNeZero) ?_)) (pow_ne_zero _ hnA)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
  have hbe : S.projectedUnitValuation (octicDifference a) ≠ 0 := by
    simpa [octicDifference, sub_eq_zero] using hMatched7.off.1
  have hOddNeZero : normalizedOcticDifference S.projectedUnitValuation a ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hnA)
  have h2 : S.projectedUnitValuation 2 ≠ 0 := by simp
  have hDegEq34 : pairMaxRatio S.projectedUnitValuation a = firstPairMaxRatio S.projectedUnitValuation a := by
    have hlt : max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 1)) < maxCoordValuation S.projectedUnitValuation a :=
      (div_lt_one₀ (zero_lt_iff.mpr hnA)).mp hem
    unfold pairMaxRatio firstPairMaxRatio
    rw [min_eq_left]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hi' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a i) := hi
    fin_cases i
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_left _ _))
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_right _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_left _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_right _ _))
  have hL : L = normalizedBracketSup D S.projectedUnitValuation a / firstPairMaxRatio S.projectedUnitValuation a := by
    rw [← hst.1]; unfold pairNormalizedMinorBound; rw [hDegEq34]
  have hLNeZero5 : L ≠ 0 := hL ▸ div_ne_zero hScaleNeZero3 hExcessNeZero
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hDimL : size2 L = size2 (normalizedBracketSup D S.projectedUnitValuation a) - size2 (firstPairMaxRatio S.projectedUnitValuation a) := hL ▸ (dim_order_div hScaleNeZero3 hExcessNeZero).1
  have hBaseDim : size2 (normalizedOcticDifference S.projectedUnitValuation a) = 2 * size2 (S.projectedUnitValuation 2) + 8 * size2 (firstPairMaxRatio S.projectedUnitValuation a) := by
    rw [hnb, h4, (dim_order_mul_nonzero2 (mul_ne_zero h2 h2) (pow_ne_zero _ hExcessNeZero)).1,
      (dim_order_mul_nonzero2 h2 h2).1, (dim_order_pow2 hExcessNeZero 8).1]
    push_cast; ring
  have hpos : octicPairingBoundTerm D S.projectedUnitValuation a ≤ X ^ 2 := by
    rw [← hFlatBound]; unfold primaryBoundSquared; exact le_max_of_le_left (le_max_right _ _)
  have hDimP : size2 (octicPairingBoundTerm D S.projectedUnitValuation a) = 4 * size2 (normalizedBracketSup D S.projectedUnitValuation a) + size2 (normalizedOcticDifference S.projectedUnitValuation a) -
      4 * size2 (firstPairMaxRatio S.projectedUnitValuation a) := by
    unfold octicPairingBoundTerm
    rw [← hnb, max_self,
      (dim_order_div (mul_ne_zero (pow_ne_zero _ hScaleNeZero3) (pow_ne_zero _ hOddNeZero))
        (mul_ne_zero (pow_ne_zero _ hExcessNeZero) hOddNeZero)).1,
      (dim_order_mul_nonzero2 (pow_ne_zero _ hScaleNeZero3) (pow_ne_zero _ hOddNeZero)).1,
      (dim_order_mul_nonzero2 (pow_ne_zero _ hExcessNeZero) hOddNeZero).1, (dim_order_pow2 hScaleNeZero3 4).1,
      (dim_order_pow2 hOddNeZero 2).1, (dim_order_pow2 hExcessNeZero 4).1]
    push_cast; ring
  have hPNe : octicPairingBoundTerm D S.projectedUnitValuation a ≠ 0 := by
    unfold octicPairingBoundTerm
    rw [← hnb, max_self]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hScaleNeZero3) (pow_ne_zero _ hOddNeZero))
      (mul_ne_zero (pow_ne_zero _ hExcessNeZero) hOddNeZero)
  have hlo := dim_le_of_le9 hPNe hpos
  rw [(dim_order_pow2 hX 2).1, hDimP, hBaseDim] at hlo
  have hSqrtNear := hb
  rw [hDirBound2] at hSqrtNear
  have hProdNe : S.w d0 2 * (firstPairMaxRatio (S.w d0) a * normalizedBracketSup D (S.w d0) a) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hSqrtNear
    exact pow_ne_zero 2 hX (le_antisymm hSqrtNear zero_le)
  have hhi := dim_le_of_le9 (pow_ne_zero _ hX) hSqrtNear
  rw [(dim_order_pow2 hX 2).1, (dim_order_pow2 hProdNe 2).1, hDimCongr.2,
    (dim_order_mul_nonzero2 h2 (pow_ne_zero _ (mul_ne_zero hExcessNeZero hScaleNeZero3))).1,
    (dim_order_pow2 (mul_ne_zero hExcessNeZero hScaleNeZero3) 2).1, (dim_order_mul_nonzero2 hExcessNeZero hScaleNeZero3).1] at hhi
  have hSupOrderZero : ∀ {ι : Type} (f : ι → F) (s : Finset ι), secondaryOrder (s.sup fun i => S.projectedUnitValuation (f i)) = 0 := by
    intro ι f s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs, secondaryOrder]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup s hs (fun i => S.projectedUnitValuation (f i))
    rw [hi]; exact S.real2 _
  have hEmOrderZero : secondaryOrder (firstPairMaxRatio S.projectedUnitValuation a) = 0 := by
    unfold firstPairMaxRatio
    refine valuation_order_div_eq_zero2 ?_ (hSupOrderZero a Finset.univ)
    rcases max_choice (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 1)) with h | h <;> rw [h] <;> exact S.real2 _
  have hEpOrderZero : secondaryOrder (normalizedBracketSup D S.projectedUnitValuation a) = 0 := by
    unfold normalizedBracketSup
    exact valuation_order_div_eq_zero2 (hSupOrderZero (fun q : Fin 4 × Fin 4 => derivativeBracket D a q.1 q.2) Finset.univ)
      (valuation_order_pow_eq_zero2 (hSupOrderZero a Finset.univ) 2)
  have hValL : secondaryOrder L = 0 := hL ▸ valuation_order_div_eq_zero2 hEpOrderZero hEmOrderZero
  have hProdNeZero11 : S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 4 * L ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hExcessNeZero)) (pow_ne_zero _ hLNeZero5)
  have hDimProd : size2 (S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 4 * L ^ 2) =
      size2 (S.projectedUnitValuation 2) + 4 * size2 (firstPairMaxRatio S.projectedUnitValuation a) + 2 * size2 L := by
    rw [(dim_order_mul_nonzero2 (mul_ne_zero h2 (pow_ne_zero _ hExcessNeZero)) (pow_ne_zero _ hLNeZero5)).1,
      (dim_order_mul_nonzero2 h2 (pow_ne_zero _ hExcessNeZero)).1, (dim_order_pow2 hExcessNeZero 4).1,
      (dim_order_pow2 hLNeZero5 2).1]
    push_cast; ring
  have hValProd : secondaryOrder (S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 4 * L ^ 2) = 0 :=
    valuation_order_mul_eq_zero3 (valuation_order_mul_eq_zero3 (S.real2 2) (valuation_order_pow_eq_zero2 hEmOrderZero 4)) (valuation_order_pow_eq_zero2 hValL 2)
  refine eq_of_same_dim_and_order hX hProdNeZero11 ?_ (by rw [hXMem, hValProd])
  rw [hDimProd, hDimL]
  push_cast at hlo hhi
  linarith

theorem pair_values_and_minor_bound (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hMatched7 : NondegenerateSolution D a)
    (hem : firstPairMaxRatio w a < 1) (hBadPrimes2 : IsAdmissibleBlock D w δ a) (hb : normalizedOcticDifference w a < w 2 * firstPairMaxRatio w a ^ 8) :
    w (a 0) = w (a 1) ∧ w (a 2) = maxCoordValuation w a ∧ w (a 3) = maxCoordValuation w a ∧ w (lam D a) * firstPairMaxRatio w a = normalizedBracketSup D w a ∧
      w (derivativeBracket D a 2 3) ≤ max (firstPairMaxRatio w a ^ 6 * w (derivativeBracket D a 0 1)) (normalizedOcticDifference w a * w (lam D a) * maxCoordValuation w a ^ 2) := by
  unfold IsAdmissibleBlock at hBadPrimes2
  simp only [hem, ↓reduceIte] at hBadPrimes2
  have hRadLeft := hBadPrimes2.1
  clear hBadPrimes2
  unfold firstPairMaxRatio normalizedOcticDifference at hb ⊢
  unfold firstPairMaxRatio at hem
  unfold normalizedFirstMinor firstPairMaxRatio normalizedBracketSup at hRadLeft
  unfold normalizedBracketSup
  set N := maxCoordValuation w a with hNSpec
  set T := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) with hTDef
  have hNonzero := hMatched7.ne
  have hle : ∀ i, w (a i) ≤ N := fun i => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (a i) := fun i => (Valuation.pos_iff w).2 (hNonzero i)
  have hNPos : 0 < N := lt_of_lt_of_le (hpos 0) (hle 0)
  have hNNeZero12 : N ≠ 0 := hNPos.ne'
  have hMaxLt : max (w (a 0)) (w (a 1)) < N := (div_lt_one₀ hNPos).1 hem
  have hb' : w (octicDifference a) < w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
    have h1 := (div_lt_iff₀ (pow_pos hNPos 8)).1 hb
    have e : w 2 * (max (w (a 0)) (w (a 1)) / N) ^ 8 * N ^ 8 =
        w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
      field_simp
    rwa [e] at h1
  have hB : w (octicDifference a) < max (w (a 0)) (w (a 1)) ^ 8 :=
    lt_of_lt_of_le hb' (mul_le_of_le_one_left zero_le h2.le)
  have hMaxNeZero2 : w (a 0) = w (a 1) := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have e : w (octicDifference a) = w (a 1) ^ 8 := by
        unfold octicDifference
        rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hB
      exact lt_irrefl _ hB
    · have e : w (octicDifference a) = w (a 0) ^ 8 := by
        unfold octicDifference
        rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hB
      exact lt_irrefl _ hB
  have hM : max (w (a 0)) (w (a 1)) = w (a 0) := by rw [hMaxNeZero2, max_self]
  rw [hM] at hb' hB hMaxLt hRadLeft ⊢
  have heq : octicDifference a = a 2 ^ 8 - a 3 ^ 8 := by
    unfold octicDifference
    linear_combination hMatched7.eq
  have hBN : w (octicDifference a) < N ^ 8 := lt_trans hB (pow_lt_pow_left₀ hMaxLt zero_le (by norm_num))
  have h23 : w (a 2) = N ∧ w (a 3) = N := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (a i))
    have hi' : N = w (a i) := hi
    fin_cases i
    · change N = w (a 0) at hi'
      rw [hi'] at hMaxLt
      exact absurd hMaxLt (lt_irrefl _)
    · change N = w (a 1) at hi'
      rw [hi', ← hMaxNeZero2] at hMaxLt
      exact absurd hMaxLt (lt_irrefl _)
    · change N = w (a 2) at hi'
      refine ⟨hi'.symm, ?_⟩
      by_contra h
      have hlt : w (a 3) < w (a 2) := hi' ▸ lt_of_le_of_ne (hle 3) h
      have e : w (octicDifference a) = w (a 2) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
    · change N = w (a 3) at hi'
      refine ⟨?_, hi'.symm⟩
      by_contra h
      have hlt : w (a 2) < w (a 3) := hi' ▸ lt_of_le_of_ne (hle 2) h
      have e : w (octicDifference a) = w (a 3) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
  have hTwoNeZero3 : (2 : F) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hb'
    exact not_lt_zero hb'
  have hMulLe33 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 hTwoNeZero3
  have hDerivEq := congrArg D hMatched7.eq
  simp only [Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul] at hDerivEq
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ hMulLe33
    linear_combination hDerivEq
  have hI : a 1 * a 2 ^ 7 * derivativeBracket D a 2 3 = a 3 * a 0 ^ 7 * derivativeBracket D a 0 1 - octicDifference a * derivativeBracket D a 3 1 := by
    unfold derivativeBracket octicDifference
    linear_combination (a 1 * a 3) * hd - (a 1 * D (a 3)) * hMatched7.eq
  have hc : 0 < w (a 0) * N ^ 7 := mul_pos (hpos 0) (pow_pos hNPos 7)
  have hw : w (derivativeBracket D a 2 3) * (w (a 0) * N ^ 7) ≤
      max (N * w (a 0) ^ 7 * w (derivativeBracket D a 0 1)) (w (octicDifference a) * w (derivativeBracket D a 3 1)) := by
    have h := Valuation.map_sub w (a 3 * a 0 ^ 7 * derivativeBracket D a 0 1) (octicDifference a * derivativeBracket D a 3 1)
    rw [← hI] at h
    simp only [Valuation.map_mul, Valuation.map_pow, h23.1, h23.2, ← hMaxNeZero2] at h
    rw [mul_comm]
    exact h
  have hLamNeZero4 : w (lam D a) = w (derivativeBracket D a 3 1) / (w (a 0) * N) := by
    unfold lam
    rw [Valuation.map_div, Valuation.map_mul, ← hMaxNeZero2, h23.2]
  have hA0Ne : w (a 0) ≠ 0 := (hpos 0).ne'
  have h5 : w (derivativeBracket D a 2 3) ≤ max ((w (a 0) / N) ^ 6 * w (derivativeBracket D a 0 1))
      (w (octicDifference a) / N ^ 8 * w (lam D a) * N ^ 2) := by
    have hProdEq : (w (a 0) / N) ^ 6 * w (derivativeBracket D a 0 1) * (w (a 0) * N ^ 7) =
        N * w (a 0) ^ 7 * w (derivativeBracket D a 0 1) := by
      field_simp
    have hUnitProdEq : w (octicDifference a) / N ^ 8 * w (lam D a) * N ^ 2 * (w (a 0) * N ^ 7) =
        w (octicDifference a) * w (derivativeBracket D a 3 1) := by
      rw [hLamNeZero4]
      field_simp
    rcases le_max_iff.1 hw with h | h
    · apply le_max_of_le_left
      rw [← mul_le_mul_iff_of_pos_right hc, hProdEq]
      exact h
    · apply le_max_of_le_right
      rw [← mul_le_mul_iff_of_pos_right hc, hUnitProdEq]
      exact h
  have hDigitLeT : w (derivativeBracket D a 3 1) ≤ T :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (3, 1))
  have hMulLt2 : w (derivativeBracket D a 0 1) * N < w (a 0) * T := by
    have h := mul_lt_mul_of_pos_right hRadLeft (pow_pos hNPos 3)
    have e1 : w (derivativeBracket D a 0 1) / N ^ 2 * N ^ 3 = w (derivativeBracket D a 0 1) * N := by
      field_simp
    have e2 : w (a 0) / N * (T / N ^ 2) * N ^ 3 = w (a 0) * T := by
      field_simp
    rwa [e1, e2] at h
  have hT31Eq : w (derivativeBracket D a 3 1) = T := by
    refine le_antisymm hDigitLeT ?_
    by_contra hlt
    rw [not_le] at hlt
    have hTPos : 0 < T := lt_of_le_of_lt zero_le hlt
    have hanti : ∀ i j, w (derivativeBracket D a j i) = w (derivativeBracket D a i j) := by
      intro i j
      rw [show derivativeBracket D a j i = -derivativeBracket D a i j by unfold derivativeBracket; ring, Valuation.map_neg]
    have hdiag : ∀ i, w (derivativeBracket D a i i) = 0 := by
      intro i
      rw [show derivativeBracket D a i i = 0 by unfold derivativeBracket; ring, map_zero]
    have hT01Lt : w (derivativeBracket D a 0 1) < T := by
      have h : w (derivativeBracket D a 0 1) * N < T * N := by
        refine lt_of_lt_of_le hMulLt2 ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hle 0) zero_le
      exact (mul_lt_mul_iff_of_pos_right hNPos).1 h
    have hT13Lt : w (derivativeBracket D a 1 3) < T := by
      rw [hanti]
      exact hlt
    have hUc : w (a 0) ^ 8 * T ≤ T * (w (a 0) * N ^ 7) := by
      have e : w (a 0) ^ 8 = w (a 0) * w (a 0) ^ 7 := by rw [← pow_succ']
      rw [mul_comm, e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hle 0) 7) zero_le) zero_le
    have hT23Lt : w (derivativeBracket D a 2 3) < T := by
      have hScaledLt : N * w (a 0) ^ 7 * w (derivativeBracket D a 0 1) < w (a 0) ^ 8 * T := by
        calc N * w (a 0) ^ 7 * w (derivativeBracket D a 0 1) = w (a 0) ^ 7 * (w (derivativeBracket D a 0 1) * N) := by
              ac_rfl
          _ < w (a 0) ^ 7 * (w (a 0) * T) := mul_lt_mul_of_pos_left hMulLt2 (pow_pos (hpos 0) 7)
          _ = w (a 0) ^ 8 * T := by rw [← mul_assoc, ← pow_succ]
      have h31 : 0 < w (derivativeBracket D a 3 1) := (Valuation.pos_iff w).2 (hMatched7.exists_nondegenerate_index 3 1 (by decide))
      have hUnitMulLt : w (octicDifference a) * w (derivativeBracket D a 3 1) < w (a 0) ^ 8 * T :=
        mul_lt_mul hB hDigitLeT h31 zero_le
      have h : w (derivativeBracket D a 2 3) * (w (a 0) * N ^ 7) < T * (w (a 0) * N ^ 7) :=
        lt_of_le_of_lt hw (max_lt (lt_of_lt_of_le hScaledLt hUc) (lt_of_lt_of_le hUnitMulLt hUc))
      exact (mul_lt_mul_iff_of_pos_right hc).1 h
    have hT12Lt : w (derivativeBracket D a 1 2) < T := by
      have rel : derivativeBracket D a 1 2 * a 3 = -(derivativeBracket D a 2 3 * a 1) - derivativeBracket D a 3 1 * a 2 := by
        unfold derivativeBracket
        ring
      have h : w (derivativeBracket D a 1 2) * N < T * N := by
        have e := congrArg w rel
        rw [Valuation.map_mul, h23.2] at e
        rw [e]
        apply Valuation.map_sub_lt
        · rw [Valuation.map_neg, Valuation.map_mul, ← hMaxNeZero2]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hT23Lt (hle 0) zero_le hNPos
        · rw [Valuation.map_mul, h23.1]
          exact mul_lt_mul_of_pos_right hlt hNPos
      exact (mul_lt_mul_iff_of_pos_right hNPos).1 h
    have hT02Lt : w (derivativeBracket D a 0 2) < T := by
      have rel : derivativeBracket D a 0 2 * a 1 = derivativeBracket D a 0 1 * a 2 + derivativeBracket D a 1 2 * a 0 := by
        unfold derivativeBracket
        ring
      have h : w (derivativeBracket D a 0 2) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← hMaxNeZero2] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.1, mul_comm T]
          exact hMulLt2
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right hT12Lt (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have hBound03 : w (derivativeBracket D a 0 3) < T := by
      have rel : derivativeBracket D a 0 3 * a 1 = derivativeBracket D a 0 1 * a 3 + derivativeBracket D a 1 3 * a 0 := by
        unfold derivativeBracket
        ring
      have h : w (derivativeBracket D a 0 3) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← hMaxNeZero2] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.2, mul_comm T]
          exact hMulLt2
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right hT13Lt (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have hAllLt : ∀ q : Fin 4 × Fin 4, w (derivativeBracket D a q.1 q.2) < T := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact hT01Lt | exact hT02Lt | exact hBound03 | exact hT12Lt | exact hT13Lt | exact hT23Lt | exact hlt
        | (rw [hanti]; first | exact hT01Lt | exact hT02Lt | exact hBound03 | exact hT12Lt | exact hT23Lt)
        | (rw [hdiag]; exact hTPos)
    have h : T < T :=
      (Finset.sup_lt_iff (s := Finset.univ) (lt_of_le_of_lt bot_le hlt)).2 (fun q _ => hAllLt q)
    exact lt_irrefl T h
  refine ⟨hMaxNeZero2, h23.1, h23.2, ?_, h5⟩
  rw [hLamNeZero4, hT31Eq]
  field_simp

theorem strict_product_bounds_of_large_scale (t em bracketSup normalizedFirstMinor normalizedCubicMinor nb X r wl : Γ) (ht : t < 1) (hem : em < 1) (hExcessNeZero : em ≠ 0)
    (hep : bracketSup ≠ 0) (hpn0 : normalizedFirstMinor ≠ 0) (hXPos13 : X ≠ 0) (hnb : nb < t ^ 2 * em ^ 8)
    (hpn : normalizedFirstMinor < em * bracketSup) (hX : t * (em * bracketSup) ^ 2 < X)
    (hTripleCases : bracketSup * normalizedFirstMinor ≤ t * X ∨ bracketSup * normalizedFirstMinor ≤ em ^ 7 * normalizedCubicMinor ^ 2 ∨ bracketSup * normalizedFirstMinor ≤ nb * em * bracketSup ^ 2)
    (hScaledCases : normalizedCubicMinor ^ 2 ≤ t * X ∨ normalizedCubicMinor ^ 2 ≤ em * bracketSup * normalizedFirstMinor)
    (hr : r ≤ em ^ 6 * normalizedFirstMinor ∨ r ≤ nb * wl) (hwl : wl * em = bracketSup) :
    normalizedCubicMinor * em * bracketSup < X ∧ max normalizedFirstMinor r * bracketSup < X := by
  have hXPos14 : 0 < X := zero_lt_iff.2 hXPos13
  have hemp : 0 < em := zero_lt_iff.2 hExcessNeZero
  have hEpPos : 0 < bracketSup := zero_lt_iff.2 hep
  have hSqPos : X * (t * (em * bracketSup) ^ 2) < X ^ 2 := by
    rw [pow_two X]; exact mul_lt_mul_of_pos_left hX hXPos14
  have g1 : normalizedCubicMinor * em * bracketSup < X := by
    refine lt_of_not_ge fun h => ?_
    have hX2 : X ^ 2 ≤ normalizedCubicMinor ^ 2 * (em * bracketSup) ^ 2 := by
      calc X ^ 2 ≤ (normalizedCubicMinor * em * bracketSup) ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ = normalizedCubicMinor ^ 2 * (em * bracketSup) ^ 2 := by simp only [pow_two]; ac_rfl
    rcases hScaledCases with h2 | h2
    · have : X ^ 2 ≤ X * (t * (em * bracketSup) ^ 2) :=
        calc X ^ 2 ≤ normalizedCubicMinor ^ 2 * (em * bracketSup) ^ 2 := hX2
          _ ≤ (t * X) * (em * bracketSup) ^ 2 := mul_le_mul' h2 le_rfl
          _ = X * (t * (em * bracketSup) ^ 2) := by ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this hSqPos)
    rcases hTripleCases with h1 | h1 | h1
    · have : X ^ 2 ≤ X * (t * (em * bracketSup) ^ 2) :=
        calc X ^ 2 ≤ normalizedCubicMinor ^ 2 * (em * bracketSup) ^ 2 := hX2
          _ ≤ (em * bracketSup * normalizedFirstMinor) * (em * bracketSup) ^ 2 := mul_le_mul' h2 le_rfl
          _ = em * ((bracketSup * normalizedFirstMinor) * (em * bracketSup) ^ 2) := by ac_rfl
          _ ≤ 1 * ((t * X) * (em * bracketSup) ^ 2) := mul_le_mul' hem.le (mul_le_mul' h1 le_rfl)
          _ = X * (t * (em * bracketSup) ^ 2) := by rw [one_mul]; ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this hSqPos)
    · have hpos : 0 < bracketSup * normalizedFirstMinor := zero_lt_iff.2 (mul_ne_zero hep hpn0)
      have hMulLe33 : em ^ 8 < 1 := pow_lt_one₀ zero_le hem (by norm_num)
      have : bracketSup * normalizedFirstMinor < bracketSup * normalizedFirstMinor :=
        calc bracketSup * normalizedFirstMinor ≤ em ^ 7 * normalizedCubicMinor ^ 2 := h1
          _ ≤ em ^ 7 * (em * bracketSup * normalizedFirstMinor) := mul_le_mul' le_rfl h2
          _ = em ^ 8 * (bracketSup * normalizedFirstMinor) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < 1 * (bracketSup * normalizedFirstMinor) := mul_lt_mul_of_pos_right hMulLe33 hpos
          _ = bracketSup * normalizedFirstMinor := one_mul _
      exact lt_irrefl _ this
    · have hp : normalizedFirstMinor ≤ nb * em * bracketSup := by
        refine le_of_mul_le_mul_left ?_ hEpPos
        calc bracketSup * normalizedFirstMinor ≤ nb * em * bracketSup ^ 2 := h1
          _ = bracketSup * (nb * em * bracketSup) := by simp only [pow_two]; ac_rfl
      have hY : 0 < (em * bracketSup) ^ 4 := pow_pos (mul_pos hemp hEpPos) 4
      have : X ^ 2 < X ^ 2 :=
        calc X ^ 2 ≤ normalizedCubicMinor ^ 2 * (em * bracketSup) ^ 2 := hX2
          _ ≤ (em * bracketSup * normalizedFirstMinor) * (em * bracketSup) ^ 2 := mul_le_mul' h2 le_rfl
          _ ≤ (em * bracketSup * (nb * em * bracketSup)) * (em * bracketSup) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
          _ = nb * (em * bracketSup) ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < (t ^ 2 * em ^ 8) * (em * bracketSup) ^ 4 := mul_lt_mul_of_pos_right hnb hY
          _ ≤ (t ^ 2 * 1) * (em * bracketSup) ^ 4 :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' hem.le 8)) le_rfl
          _ = (t * (em * bracketSup) ^ 2) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
          _ < X ^ 2 := pow_lt_pow_left₀ hX zero_le two_ne_zero
      exact lt_irrefl _ this
  have g2 : normalizedFirstMinor * bracketSup < X := by
    refine lt_of_not_ge fun h => ?_
    rcases hTripleCases with h1 | h1 | h1
    · have : X < X :=
        calc X ≤ normalizedFirstMinor * bracketSup := h
          _ = bracketSup * normalizedFirstMinor := mul_comm _ _
          _ ≤ t * X := h1
          _ < 1 * X := mul_lt_mul_of_pos_right ht hXPos14
          _ = X := one_mul X
      exact lt_irrefl _ this
    · have hg : (normalizedCubicMinor * em * bracketSup) ^ 2 < X ^ 2 := pow_lt_pow_left₀ g1 zero_le two_ne_zero
      have h7 : 0 < em ^ 7 := pow_pos hemp 7
      have : X * (em * bracketSup) ^ 2 < X * (em * bracketSup) ^ 2 :=
        calc X * (em * bracketSup) ^ 2 ≤ (bracketSup * normalizedFirstMinor) * (em * bracketSup) ^ 2 :=
            mul_le_mul' (by rwa [mul_comm]) le_rfl
          _ ≤ (em ^ 7 * normalizedCubicMinor ^ 2) * (em * bracketSup) ^ 2 := mul_le_mul' h1 le_rfl
          _ = em ^ 7 * (normalizedCubicMinor * em * bracketSup) ^ 2 := by simp only [pow_two]; ac_rfl
          _ < em ^ 7 * X ^ 2 := mul_lt_mul_of_pos_left hg h7
          _ = X * (em ^ 7 * X) := by simp only [pow_two]; ac_rfl
          _ ≤ X * (em ^ 7 * (normalizedFirstMinor * bracketSup)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
          _ ≤ X * (em ^ 7 * (em * bracketSup * bracketSup)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hpn.le le_rfl))
          _ = X * ((em * bracketSup) ^ 2 * em ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ X * ((em * bracketSup) ^ 2 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_one' hem.le 6))
          _ = X * (em * bracketSup) ^ 2 := by rw [mul_one]
      exact lt_irrefl _ this
    · have hq : 0 < em * bracketSup ^ 2 := mul_pos hemp (pow_pos hEpPos 2)
      have : X < X :=
        calc X ≤ normalizedFirstMinor * bracketSup := h
          _ = bracketSup * normalizedFirstMinor := mul_comm _ _
          _ ≤ nb * em * bracketSup ^ 2 := h1
          _ = nb * (em * bracketSup ^ 2) := mul_assoc _ _ _
          _ < (t ^ 2 * em ^ 8) * (em * bracketSup ^ 2) := mul_lt_mul_of_pos_right hnb hq
          _ = t * (em * bracketSup) ^ 2 * (t * em ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ t * (em * bracketSup) ^ 2 * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 7))
          _ = t * (em * bracketSup) ^ 2 := by rw [mul_one, mul_one]
          _ < X := hX
      exact lt_irrefl _ this
  refine ⟨g1, ?_⟩
  rcases le_total normalizedFirstMinor r with hpr | hpr
  · rw [max_eq_right hpr]
    rcases hr with h3 | h3
    · calc r * bracketSup ≤ (em ^ 6 * normalizedFirstMinor) * bracketSup := mul_le_mul' h3 le_rfl
        _ ≤ (1 * normalizedFirstMinor) * bracketSup := mul_le_mul' (mul_le_mul' (pow_le_one' hem.le 6) le_rfl) le_rfl
        _ = normalizedFirstMinor * bracketSup := by rw [one_mul]
        _ < X := g2
    · refine lt_of_mul_lt_mul_left (a := em) ?_ zero_le
      calc em * (r * bracketSup) ≤ em * (nb * wl * bracketSup) := mul_le_mul' le_rfl (mul_le_mul' h3 le_rfl)
        _ = nb * bracketSup * (wl * em) := by ac_rfl
        _ = nb * bracketSup ^ 2 := by rw [hwl, pow_two, mul_assoc]
        _ < (t ^ 2 * em ^ 8) * bracketSup ^ 2 := mul_lt_mul_of_pos_right hnb (pow_pos hEpPos 2)
        _ = em * (t * (em * bracketSup) ^ 2) * (t * em ^ 5) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ em * (t * (em * bracketSup) ^ 2) * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 5))
        _ = em * (t * (em * bracketSup) ^ 2) := by rw [mul_one, mul_one]
        _ < em * X := mul_lt_mul_of_pos_left hX hemp
  · rw [max_eq_left hpr]; exact g2

theorem le_or_le_or_le_of_scaled_max (x yFirst2 y2 yThird u v1 v2 v3 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 (max v2 v3))
    (hu : u = x * c) (h1 : v1 ≤ yFirst2 * c) (h2 : v2 = y2 * c) (h3 : v3 = yThird * c) :
    x ≤ yFirst2 ∨ x ≤ y2 ∨ x ≤ yThird := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  rcases le_max_iff.1 h' with h'' | h''
  · exact Or.inr (Or.inl (le_of_mul_le_mul_right (hu ▸ h2 ▸ h'') hcp))
  · exact Or.inr (Or.inr (le_of_mul_le_mul_right (hu ▸ h3 ▸ h'') hcp))

theorem le_or_le_of_scaled_max (x yFirst2 y2 u v1 v2 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 v2)
    (hu : u = x * c) (h1 : v1 ≤ yFirst2 * c) (h2 : v2 = y2 * c) : x ≤ yFirst2 ∨ x ≤ y2 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  · exact Or.inr (le_of_mul_le_mul_right (hu ▸ h2 ▸ h') hcp)

theorem chart_term_zero_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : scaledDeletedRowMinor D δ (swapPairs3 a) 0 = scaledDeletedRowMinor D δ a 2 := by
  unfold scaledDeletedRowMinor
  congr 1
  simp [deletedRowDerivativeMinor, Matrix.det_fin_three, swapPairs3, Fin.succAbove]
  ring

theorem strict_bounds_of_large_primary (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hMatched7 : NondegenerateSolution D a)
    (hem : firstPairMaxRatio w a < 1) (hBadPrimes2 : IsAdmissibleBlock D w δ a) (hn : LocalConfiguration w a) (hX : X ≠ 0)
    (hz : primaryBoundSquared D w δ a = X ^ 2) (hNotPrimaryLe : ¬ primaryBoundSquared D w δ a ≤ (w 2 * (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2) ^ 2)
    (hChartLe4 : chartBoundSup D w δ a ≤ w 2 * X) :
    normalizedCubicMinor D w δ a 2 * firstPairMaxRatio w a * normalizedBracketSup D w a < X ∧ normalizedBracketPairMax D w a * normalizedBracketSup D w a < X := by
  have hw0 : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hMatched7.ne i)
  have hle : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hNNeZero12 : maxCoordValuation w a ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hw0 0 (le_antisymm h0 zero_le)
  have hHeightPos : 0 < maxCoordValuation w a := zero_lt_iff.2 hNNeZero12
  have hmax : max (w (a 0)) (w (a 1)) < maxCoordValuation w a := by
    have h := hem
    rw [firstPairMaxRatio, div_lt_iff₀ hHeightPos, one_mul] at h
    exact h
  have hDegEq34 : pairMaxRatio w a = firstPairMaxRatio w a := by
    have h23 : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      have key : ∀ i, w (a i) ≤ max (w (a 0)) (w (a 1)) := by
        intro i
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact (le_max_left _ _).trans hc'.le
        · exact (le_max_right _ _).trans hc'.le
      exact absurd (Finset.sup_le fun i _ => key i) (not_le.2 hmax)
    rw [pairMaxRatio, firstPairMaxRatio, min_eq_left h23]
  have hFourSq : w (4 : F) = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, pow_two]
  have hnb : normalizedOcticDifference w a < w 2 ^ 2 * firstPairMaxRatio w a ^ 8 := by
    have h := hn
    rw [LocalConfiguration, hDegEq34, hFourSq] at h
    exact h
  have hb : normalizedOcticDifference w a < w 2 * firstPairMaxRatio w a ^ 8 :=
    hnb.trans_le (mul_le_mul' (by rw [pow_two]; exact mul_le_of_le_one_right' h2.le) le_rfl)
  obtain ⟨hMaxNeZero2, hTwoBound, hLamBound2, hLamNeZero4, h23⟩ := pair_values_and_minor_bound K F D w δ a h2 hMatched7 hem hBadPrimes2 hb
  have hP : w (derivativeBracket D a 0 1) = normalizedFirstMinor D w a * maxCoordValuation w a ^ 2 := by
    rw [normalizedFirstMinor, div_mul_cancel₀ _ (pow_ne_zero 2 hNNeZero12)]
  have hM : w (scaledDeletedRowMinor D δ a 2) = normalizedCubicMinor D w δ a 2 * maxCoordValuation w a ^ 3 := by
    rw [normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero 3 hNNeZero12)]
  have hB : w (octicDifference a) = normalizedOcticDifference w a * maxCoordValuation w a ^ 8 := by
    rw [normalizedOcticDifference, div_mul_cancel₀ _ (pow_ne_zero 8 hNNeZero12)]
  have hA : w (a 0) = firstPairMaxRatio w a * maxCoordValuation w a := by
    rw [firstPairMaxRatio, ← hMaxNeZero2, max_self, div_mul_cancel₀ _ hNNeZero12]
  have hA1 : w (a 1) = firstPairMaxRatio w a * maxCoordValuation w a := hMaxNeZero2 ▸ hA
  have hExcessNeZero : firstPairMaxRatio w a ≠ 0 := by
    intro h
    have h' := hA
    rw [h, zero_mul] at h'
    exact hw0 0 h'
  have hQ : w (derivativeBracket D a 3 1) = normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
    have hNonzero : firstPairMaxRatio w a * maxCoordValuation w a * maxCoordValuation w a ≠ 0 := mul_ne_zero (mul_ne_zero hExcessNeZero hNNeZero12) hNNeZero12
    rw [← hLamNeZero4, lam, map_div₀, map_mul, hA1, hLamBound2]
    calc w (derivativeBracket D a 3 1)
        = w (derivativeBracket D a 3 1) / (firstPairMaxRatio w a * maxCoordValuation w a * maxCoordValuation w a) * (firstPairMaxRatio w a * maxCoordValuation w a * maxCoordValuation w a) :=
          (div_mul_cancel₀ _ hNonzero).symm
      _ = w (derivativeBracket D a 3 1) / (firstPairMaxRatio w a * maxCoordValuation w a * maxCoordValuation w a) * firstPairMaxRatio w a * maxCoordValuation w a ^ 2 := by
          rw [pow_two]; ac_rfl
  have hScaleNeZero3 : normalizedBracketSup D w a ≠ 0 := by
    intro h
    have h' := hQ
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (hMatched7.exists_nondegenerate_index 3 1 (by decide)) h'
  have hpn0 : normalizedFirstMinor D w a ≠ 0 := by
    intro h
    have h' := hP
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (hMatched7.exists_nondegenerate_index 0 1 (by decide)) h'
  have hBadPrimesUnfold := hBadPrimes2
  rw [IsAdmissibleBlock, if_pos hem] at hBadPrimesUnfold
  have hProdLtX2 : w 2 * (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2 < X := by
    rw [hz] at hNotPrimaryLe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_not_ge hNotPrimaryLe)
  have hCoordNeMax : w (a 0) ≠ maxCoordValuation w a := fun h => (ne_of_lt hmax) (by rw [← hMaxNeZero2, max_self, h])
  have hOriginalBound : chartBound5 D w δ a ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k a)) (Finset.mem_univ 0)) hChartLe4
  rw [chartBound5, if_neg hCoordNeMax, if_pos hTwoBound] at hOriginalBound
  have hChartEq : secondChartExpression D δ a * a 2 ^ 14 = a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 ^ 2 +
      derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1 + octicDifference a * a 0 * derivativeBracket D a 1 3) := by
    rw [secondChartExpression, div_mul_cancel₀ _ (pow_ne_zero 14 (hMatched7.ne 2))]
  have hCorrLt : derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1) = secondChartExpression D δ a * a 2 ^ 14 -
      (a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 ^ 2 + derivativeBracket D a 1 3 * (octicDifference a * a 0 * derivativeBracket D a 1 3)) := by
    rw [hChartEq]; ring
  have hAntiSymm : w (derivativeBracket D a 1 3) = w (derivativeBracket D a 3 1) := by
    rw [show derivativeBracket D a 1 3 = -derivativeBracket D a 3 1 by simp only [derivativeBracket]; ring, Valuation.map_neg]
  have hMulLe : w (derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1)) ≤ max (w (secondChartExpression D δ a * a 2 ^ 14))
      (max (w (a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 ^ 2)) (w (derivativeBracket D a 1 3 * (octicDifference a * a 0 * derivativeBracket D a 1 3)))) := by
    rw [hCorrLt]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl (Valuation.map_add _ _ _))
  have hTripleCases := le_or_le_or_le_of_scaled_max (normalizedBracketSup D w a * normalizedFirstMinor D w a) (w 2 * X) (firstPairMaxRatio w a ^ 7 * normalizedCubicMinor D w δ a 2 ^ 2)
    (normalizedOcticDifference w a * firstPairMaxRatio w a * normalizedBracketSup D w a ^ 2) _ _ _ _ (maxCoordValuation w a ^ 13) (pow_ne_zero 13 hNNeZero12) hMulLe
    (by simp only [map_mul, map_pow, hAntiSymm, hQ, hTwoBound, hLamBound2, hP]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (secondChartExpression D δ a * a 2 ^ 14) = maxCoordValuation w a * w (secondChartExpression D δ a) * maxCoordValuation w a ^ 13 := by
            rw [map_mul, map_pow, hTwoBound]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * maxCoordValuation w a ^ 13 := mul_le_mul' hOriginalBound le_rfl)
    (by simp only [map_mul, map_pow, hA, hM]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by simp only [map_mul, hAntiSymm, hQ, hB, hA]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hHeightEq : maxCoordValuation w (swapPairs3 a) = maxCoordValuation w a := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i
      · exact hle 2
      · exact hle 3
      · exact hle 0
      · exact hle 1
    · rw [← hTwoBound]
      exact Finset.le_sup (f := fun i => w (swapPairs3 a i)) (Finset.mem_univ 0)
  have hTransformedBound : chartBound5 D w δ (swapPairs3 a) ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k a)) (Finset.mem_univ 2)) hChartLe4
  rw [chartBound5, hHeightEq, if_pos (show w (swapPairs3 a 0) = maxCoordValuation w a from hTwoBound)] at hTransformedBound
  have hPermBound : firstChartExpression D δ (swapPairs3 a) * a 2 ^ 7 =
      scaledDeletedRowMinor D δ a 2 ^ 2 + a 3 * a 0 * derivativeBracket D a 3 1 * derivativeBracket D a 0 1 := by
    have hMinor13 : derivativeBracket D (swapPairs3 a) 1 3 = derivativeBracket D a 3 1 := rfl
    have hMinor23 : derivativeBracket D (swapPairs3 a) 2 3 = derivativeBracket D a 0 1 := rfl
    have e0 : swapPairs3 a 0 = a 2 := rfl
    have e1 : swapPairs3 a 1 = a 3 := rfl
    have e2 : swapPairs3 a 2 = a 0 := rfl
    rw [firstChartExpression, hMinor13, hMinor23, e0, e1, e2, chart_term_zero_swap_pairs, div_mul_cancel₀ _ (pow_ne_zero 7 (hMatched7.ne 2))]
  have hSqLe2 : w (scaledDeletedRowMinor D δ a 2 ^ 2) ≤
      max (w (firstChartExpression D δ (swapPairs3 a) * a 2 ^ 7)) (w (a 3 * a 0 * derivativeBracket D a 3 1 * derivativeBracket D a 0 1)) := by
    rw [show scaledDeletedRowMinor D δ a 2 ^ 2 = firstChartExpression D δ (swapPairs3 a) * a 2 ^ 7 - a 3 * a 0 * derivativeBracket D a 3 1 * derivativeBracket D a 0 1
      by rw [hPermBound]; ring]
    exact Valuation.map_sub _ _ _
  have hScaledCases := le_or_le_of_scaled_max (normalizedCubicMinor D w δ a 2 ^ 2) (w 2 * X) (firstPairMaxRatio w a * normalizedBracketSup D w a * normalizedFirstMinor D w a) _ _ _
    (maxCoordValuation w a ^ 6) (pow_ne_zero 6 hNNeZero12) hSqLe2
    (by simp only [map_pow, hM]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (firstChartExpression D δ (swapPairs3 a) * a 2 ^ 7) = maxCoordValuation w a * w (firstChartExpression D δ (swapPairs3 a)) * maxCoordValuation w a ^ 6 := by
            rw [map_mul, map_pow, hTwoBound]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * maxCoordValuation w a ^ 6 := mul_le_mul' hTransformedBound le_rfl)
    (by simp only [map_mul, hLamBound2, hA, hQ, hP]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hr := le_or_le_of_scaled_max (w (derivativeBracket D a 2 3) / maxCoordValuation w a ^ 2) (firstPairMaxRatio w a ^ 6 * normalizedFirstMinor D w a)
    (normalizedOcticDifference w a * w (lam D a)) _ _ _ (maxCoordValuation w a ^ 2) (pow_ne_zero 2 hNNeZero12) h23
    (div_mul_cancel₀ _ (pow_ne_zero 2 hNNeZero12)).symm
    (by rw [hP, mul_assoc])
    rfl
  obtain ⟨g1, g2⟩ := strict_product_bounds_of_large_scale (w 2) (firstPairMaxRatio w a) (normalizedBracketSup D w a) (normalizedFirstMinor D w a) (normalizedCubicMinor D w δ a 2) (normalizedOcticDifference w a)
    X (w (derivativeBracket D a 2 3) / maxCoordValuation w a ^ 2) (w (lam D a)) h2 hem hExcessNeZero hScaleNeZero3 hpn0 hX hnb hBadPrimesUnfold.1 hProdLtX2
    hTripleCases hScaledCases hr hLamNeZero4
  refine ⟨g1, lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) g2⟩
  rw [normalizedBracketPairMax]
  rcases le_total (w (derivativeBracket D a 0 1)) (w (derivativeBracket D a 2 3)) with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h, normalizedFirstMinor]; exact le_max_left _ _

theorem approx_square_derivative_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (g : F) : w (δ (g ^ 2) - 2 * g * δ g) ≤ w 2 * w g ^ 2 := by
  have hm := hap.mul g g
  simp only [Nat.cast_ofNat] at hm
  have e : δ (g ^ 2) - 2 * g * δ g = δ (g * g) - g * δ g - g * δ g := by rw [sq]; ring
  rw [e, sq (w g)]
  exact hm

theorem approx_eighth_derivative_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h2 : w 2 < 1) (h : F) : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have t1 := approx_square_derivative_error w δ hap (h ^ 4)
  have t2 := approx_square_derivative_error w δ hap (h ^ 2)
  have hEighthBound := approx_square_derivative_error w δ hap h
  have e1 : (h ^ 4) ^ 2 = h ^ 8 := by ring
  have e2 : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [e1] at t1
  rw [e2] at t2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - 2 * h ^ 4 * δ (h ^ 4)) +
      (2 * h ^ 4) * (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2)) +
      (4 * h ^ 6) * (δ (h ^ 2) - 2 * h * δ h) := by ring
  have hTwoValNeZero : w 2 ≤ 1 := h2.le
  have hFourMul : w (4 : F) = w 2 * w 2 := by
    rw [← map_mul]; norm_num
  rw [e]
  refine le_trans (w.map_add _ _) (max_le (le_trans (w.map_add _ _) (max_le ?_ ?_)) ?_)
  · calc _ ≤ _ := t1
      _ = w 2 * w h ^ 8 := by rw [map_pow, ← pow_mul]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2))
        ≤ w 2 * w h ^ 4 * (w 2 * (w h ^ 2) ^ 2) := by
          rw [map_pow] at t2; exact mul_le_mul_right t2 _
      _ = w 2 * (w 2 * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := mul_le_mul_right (mul_le_mul_left hTwoValNeZero _) _
      _ = w 2 * w h ^ 8 := by rw [one_mul]
  · rw [map_mul, map_mul, map_pow, hFourMul]
    calc w 2 * w 2 * w h ^ 6 * w (δ (h ^ 2) - 2 * h * δ h)
        ≤ w 2 * w 2 * w h ^ 6 * (w 2 * w h ^ 2) := mul_le_mul_right hEighthBound _
      _ = w 2 * ((w 2 * w 2) * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := by
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          calc w 2 * w 2 ≤ 1 * 1 := mul_le_mul' hTwoValNeZero hTwoValNeZero
            _ = 1 := one_mul 1
      _ = w 2 * w h ^ 8 := by rw [one_mul]

theorem weighted_symbol_error_identity {F : Type} [Field F] (A h G dA derivH x y u v z : F) (hh : h ≠ 0)
    (hG : G ≠ 0) (hDerivNeZero10 : derivH ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * G / 2 * (derivH / h) *
        ((u * derivH - y * (8 * h ^ 7 * derivH * G + h ^ 8 * (8 * A ^ 7 * dA))) / (h ^ 8 * G * h)) -
      h ^ 4 * (derivH / h) ^ 2 * (A ^ 8 * (4 * ((x * derivH - y * dA) / (A * h)) / (derivH / h)) + A ^ 4 - 1) =
    h ^ 4 * (derivH / h) ^ 2 * ((z / 2 - 4 * A ^ 7 * x - (A ^ 4 - 1)) +
      ((u - h ^ 8 * z - G * v) + G * (v - 8 * h ^ 7 * y)) / (2 * h ^ 8)) := by
  field_simp
  ring

theorem weighted_symbol_expansion_error_le (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (hMatched7 : NondegenerateSolution D a) (hA : w (a 0 / a 1 - 1) < 1) :
    w (weightedSymbol D δ a - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) ≤
      w ((a 1 / a 3) ^ 4 * lam D a ^ 2) *
        max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) := by
  obtain ⟨-, hNonzero, hoff, hDiag⟩ := hMatched7
  have ha0 := hNonzero 0
  have hAOneNeZero := hNonzero 1
  have hAThreeNeZero := hNonzero 3
  have hTwoNeZero3 : (2 : F) ≠ 0 := two_ne_zero
  have hR' := hR (a 0 / a 1) hA
  set A := a 0 / a 1 with hADef
  set h := a 1 / a 3 with hDef2
  have hh : h ≠ 0 := div_ne_zero hAOneNeZero hAThreeNeZero
  have hG : A ^ 8 - 1 ≠ 0 := by
    rw [hADef, div_pow, sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero _ hAOneNeZero)]
    exact hoff.1
  have e1 : a 1 = h * a 3 := by rw [hDef2]; field_simp
  have hD1 : D (a 1) = h * D (a 3) + a 3 * D h := by
    conv_lhs => rw [e1]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hl : lam D a = D h / h := by
    simp only [lam, derivativeBracket]
    rw [hD1, e1]
    field_simp
    ring
  have hLamNeZero3 : lam D a ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hDiag 3 1 (by decide)) (mul_ne_zero hAOneNeZero hAThreeNeZero)
  have hDerivNeZero10 : D h ≠ 0 := by
    intro h0
    rw [hl, h0, zero_div] at hLamNeZero3
    exact hLamNeZero3 rfl
  have hbe : octicDifference a / a 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
    simp only [octicDifference, hADef, hDef2]
    field_simp
  have hUnitDiv : octicDifference a / (2 * a 1 ^ 4 * a 3 ^ 4) = h ^ 4 * (A ^ 8 - 1) / 2 := by
    simp only [octicDifference, hADef, hDef2]
    field_simp
  have hSymbolVal : weightedSymbol D δ a = octicDifference a / (2 * a 1 ^ 4 * a 3 ^ 4) * lam D a *
      symbol D δ (h ^ 8 * (A ^ 8 - 1)) h := by
    simp only [weightedSymbol]
    rw [hbe]
    ring
  have hDerivProd : D (h ^ 8 * (A ^ 8 - 1)) =
      8 * h ^ 7 * D h * (A ^ 8 - 1) + h ^ 8 * (8 * A ^ 7 * D A) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have key : weightedSymbol D δ a - h ^ 4 * lam D a ^ 2 *
      (A ^ 8 * (4 * symbol D δ A h / lam D a) + A ^ 4 - 1) =
      h ^ 4 * lam D a ^ 2 * ((δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) +
        ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
          (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) / (2 * h ^ 8)) := by
    rw [hSymbolVal, hUnitDiv, hl]
    simp only [symbol]
    rw [hDerivProd]
    exact weighted_symbol_error_identity A h (A ^ 8 - 1) (D A) (D h) (δ A) (δ h) (δ (h ^ 8 * (A ^ 8 - 1)))
      (δ (h ^ 8)) (δ (A ^ 8 - 1)) hh hG hDerivNeZero10 hTwoNeZero3
  rw [key, map_mul (w) (h ^ 4 * lam D a ^ 2)]
  refine mul_le_mul_right ?_ _
  refine le_trans (w.map_add _ _) (max_le hR' ?_)
  have hP := hap.mul (h ^ 8) (A ^ 8 - 1)
  simp only [Nat.cast_ofNat] at hP
  have hQ := approx_eighth_derivative_error w δ hap h2 h
  have hN : w ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
      (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
    refine le_trans (w.map_add _ _) (max_le ?_ ?_)
    · calc _ ≤ _ := hP
        _ = w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
          simp only [mul_comm, mul_left_comm]
    · rw [map_mul, map_pow (w) h 8]
      exact mul_le_mul_right hQ _
  have hpos : (0 : Γ) < w (2 * h ^ 8) :=
    (Valuation.pos_iff w).2 (mul_ne_zero hTwoNeZero3 (pow_ne_zero _ hh))
  rw [map_div₀, div_le_iff₀ hpos]
  calc _ ≤ _ := hN
    _ = w (A ^ 8 - 1) * w (2 * h ^ 8) := by rw [map_mul (w) 2]
    _ ≤ max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1))) * w (2 * h ^ 8) :=
      mul_le_mul_left (le_max_of_le_right (le_max_right _ _)) _

theorem approx_log_derivative_div_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y) / (x / y) - (δ x / x - δ y / y)) ≤ w 2 := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  simp only [Nat.cast_ofNat] at h
  have he : δ (x / y) / (x / y) - (δ x / x - δ y / y) =
      -(δ x - x / y * δ y - y * δ (x / y)) * x⁻¹ := by
    field_simp
    ring
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [he, map_mul, Valuation.map_neg, map_inv₀]
  calc w (δ x - x / y * δ y - y * δ (x / y)) * (w x)⁻¹ ≤ w 2 * (w (x / y) * w y) * (w x)⁻¹ :=
        mul_le_mul_of_nonneg_right h zero_le
    _ = w 2 := by rw [← map_mul, div_mul_cancel₀ x hy, mul_assoc, mul_inv_cancel₀ hwx, mul_one]

theorem chart_symbol_error_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    scaledDeletedRowMinor D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) =
      4 * (a 0 * a 1 * a 3) * (D (a 0 / a 1) / (a 0 / a 1) *
        -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) := by
  have e0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, symbol, lam, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, e0, e1, e2,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
    Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem chart_symbol_error_le (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (hap : IsApproximateDerivation2 2 w δ) (hMatched7 : NondegenerateSolution D a) :
    w (scaledDeletedRowMinor D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) ≤
      w 8 * (w (a 0 * a 1 * a 3) * max (w (D (a 0 / a 1) / (a 0 / a 1))) (w (lam D a))) := by
  have h0 := hMatched7.ne 0
  have h1 := hMatched7.ne 1
  have h3 := hMatched7.ne 3
  rw [chart_symbol_error_identity D δ a h0 h1 h3]
  have hp := approx_log_derivative_div_error w δ hap (a 0) (a 1) h0 h1
  have hq := approx_log_derivative_div_error w δ hap (a 1) (a 3) h1 h3
  have hMulLe33 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  set U := D (a 0 / a 1) / (a 0 / a 1)
  set M := max (w U) (w (lam D a))
  have hS : w (U * -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
      lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) ≤ w 2 * M := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg]
      calc w U * w (δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3))
          ≤ w U * w 2 := mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 * w U := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
    · rw [map_mul]
      calc w (lam D a) * w (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))
          ≤ w (lam D a) * w 2 := mul_le_mul_of_nonneg_left hp zero_le
        _ = w 2 * w (lam D a) := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  rw [map_mul, map_mul]
  calc w 4 * w (a 0 * a 1 * a 3) * w (U * -(δ (a 1 / a 3) / (a 1 / a 3) -
        (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1)))
      ≤ w 4 * w (a 0 * a 1 * a 3) * (w 2 * M) := mul_le_mul_of_nonneg_left hS zero_le
    _ = w 8 * (w (a 0 * a 1 * a 3) * M) := by rw [hMulLe33]; ac_rfl

theorem chart_product_eq_of_large_primary (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (hMatched7 : NondegenerateSolution D a) (hem : firstPairMaxRatio w a < 1) (hBadPrimes2 : IsAdmissibleBlock D w δ a) (hn : LocalConfiguration w a)
    (hz : primaryBoundSquared D w δ a = X ^ 2) (hNotPrimaryLe : ¬ primaryBoundSquared D w δ a ≤ (w 2 * (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2) ^ 2)
    (hProdLtX : normalizedBracketPairMax D w a * normalizedBracketSup D w a < X) :
    normalizedCubicMinor D w δ a 2 * firstPairMaxRatio w a * normalizedBracketSup D w a = X := by
  have hNonzero := hMatched7.ne
  have hWitness : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hn1 := hNonzero 1
  have hn3 := hNonzero 3
  have hNormNeZero4 := hNonzero 0
  have hLamNeZero4 : lam D a ≠ 0 :=
    div_ne_zero (hMatched7.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hle : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hNNeZero12 : 0 < maxCoordValuation w a := lt_of_lt_of_le (hWitness _ (hNonzero 0)) (hle 0)
  have hMN : max (w (a 0)) (w (a 1)) < maxCoordValuation w a := by
    have h := hem
    unfold firstPairMaxRatio at h
    rwa [div_lt_iff₀ hNNeZero12, one_mul] at h
  have hMaxEq : max (w (a 2)) (w (a 3)) = maxCoordValuation w a := by
    apply le_antisymm (max_le (hle 2) (hle 3))
    have h : maxCoordValuation w a ≤ max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
      apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [le_max_iff]
    rcases le_or_gt (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h' | h'
    · exact h.trans (max_le h' le_rfl)
    · exact absurd (h.trans (max_le le_rfl h'.le)) (not_le.2 hMN)
  have hDegEq34 : pairMaxRatio w a = firstPairMaxRatio w a := by
    unfold pairMaxRatio firstPairMaxRatio
    rw [hMaxEq, min_eq_left (le_of_lt hMN)]
  have hLtFourEighth : normalizedOcticDifference w a < w 4 * firstPairMaxRatio w a ^ 8 := by
    have h := hn
    unfold LocalConfiguration at h
    rwa [hDegEq34] at h
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h2.le
  have hFourLtOne2 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have hMulLe33 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_of_le_one_right zero_le hFourLtOne2.le
  have hb : normalizedOcticDifference w a < w 2 * firstPairMaxRatio w a ^ 8 :=
    lt_of_lt_of_le hLtFourEighth (mul_le_mul_of_nonneg_right h42 zero_le)
  obtain ⟨hMaxNeZero2, -, h3, hl, -⟩ := pair_values_and_minor_bound K F D w δ a h2 hMatched7 hem hBadPrimes2 hb
  have hM : max (w (a 0)) (w (a 1)) = w (a 1) := by rw [hMaxNeZero2, max_self]
  have hRatioValEq : firstPairMaxRatio w a = w (a 1 / a 3) := by unfold firstPairMaxRatio; rw [hM, map_div₀, h3]
  have hP : normalizedBracketSup D w a = w (lam D a * (a 1 / a 3)) := by rw [← hl, hRatioValEq, map_mul]
  have hr0 : 0 < w (a 1 / a 3) := hWitness _ (div_ne_zero hn1 hn3)
  have hExcessNeZero : 0 < firstPairMaxRatio w a := by rw [hRatioValEq]; exact hr0
  have hSqLt : (w 2 * (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.1 hNotPrimaryLe
  have hProductLt : w 2 * (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2 < X := lt_of_pow_lt_pow_left₀ 2 zero_le hSqLt
  have hLtEighth : normalizedOcticDifference w a < firstPairMaxRatio w a ^ 8 :=
    lt_of_lt_of_le hLtFourEighth (mul_le_of_le_one_left zero_le hFourLtOne2.le)
  have hPLtSq : octicPairingBoundTerm D w a < X ^ 2 := by
    refine lt_of_le_of_lt ?_ hSqLt
    unfold octicPairingBoundTerm
    rw [max_eq_right hLtFourEighth.le, div_le_iff₀ (mul_pos (pow_pos hExcessNeZero 4)
      (mul_pos (hWitness 4 (by norm_num)) (pow_pos hExcessNeZero 8)))]
    calc normalizedBracketSup D w a ^ 4 * normalizedOcticDifference w a ^ 2 ≤ normalizedBracketSup D w a ^ 4 * (w 4 * firstPairMaxRatio w a ^ 8) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hLtFourEighth.le 2) zero_le
      _ = _ := by
          rw [hRatioValEq, hP]
          simp only [← map_pow, ← map_mul]
          congr 1
          ring
  have hSqProdLt : (normalizedBracketPairMax D w a * normalizedBracketSup D w a) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hProdLtX zero_le two_ne_zero
  have hSymbolVal : w (weightedSymbol D δ a) = X := by
    have hz' := hz
    unfold primaryBoundSquared at hz'
    simp only [hLtEighth, ↓reduceIte] at hz'
    have hsq : w (weightedSymbol D δ a) ^ 2 = X ^ 2 := by
      rcases lt_trichotomy (w (weightedSymbol D δ a) ^ 2) (X ^ 2) with h | h | h
      · exact absurd hz' (ne_of_lt (max_lt (max_lt hSqProdLt hPLtSq) h))
      · exact h
      · exact absurd hz' (ne_of_gt (lt_of_lt_of_le h (le_max_right _ _)))
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.ge)
  have hA1 : w (a 0 / a 1) = 1 := by
    rw [map_div₀, hMaxNeZero2, div_self ((Valuation.ne_zero_iff w).2 hn1)]
  have hG : w ((a 0 / a 1) ^ 8 - 1) < w 4 := by
    have he : (a 0 / a 1) ^ 8 - 1 = (octicDifference a / a 3 ^ 8) / (a 1 / a 3) ^ 8 := by
      unfold octicDifference
      field_simp
    have hnb : normalizedOcticDifference w a = w (octicDifference a / a 3 ^ 8) := by unfold normalizedOcticDifference; rw [map_div₀, map_pow, h3]
    rw [he, map_div₀, map_pow, div_lt_iff₀ (pow_pos hr0 8)]
    rw [hnb, hRatioValEq] at hLtFourEighth
    exact hLtFourEighth
  have hsq : ∀ x : F, w 2 < w (x - 1) → w (x ^ 2 - 1) = w (x - 1) ^ 2 := by
    intro x hx
    rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul,
      Valuation.map_add_eq_of_lt_left _ hx, sq]
  have hSqrtNear : ∀ x : F, w (x ^ 2 - 1) < 1 → w (x - 1) < 1 := by
    intro x hx
    by_contra hc
    rw [not_lt] at hc
    rw [hsq x (lt_of_lt_of_le h2 hc)] at hx
    exact absurd hx (not_lt.2 (one_le_pow₀ hc))
  have hA : w (a 0 / a 1 - 1) < 1 := by
    apply hSqrtNear; apply hSqrtNear; apply hSqrtNear
    rw [show (((a 0 / a 1) ^ 2) ^ 2) ^ 2 = (a 0 / a 1) ^ 8 by ring]
    exact lt_trans hG hFourLtOne2
  have hQuarticLe2 : w ((a 0 / a 1) ^ 4 - 1) ≤ w 2 := by
    by_contra hc
    rw [not_le] at hc
    have h := hsq _ hc
    rw [show ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8 by ring] at h
    rw [h, h4] at hG
    exact absurd hG (not_lt.2 (pow_le_pow_left₀ zero_le hc.le 2))
  have hF := weighted_symbol_expansion_error_le K F D w δ a h2 hap hR hMatched7 hA
  have hWl : w ((a 1 / a 3) ^ 4 * lam D a ^ 2) = (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2 := by
    rw [hRatioValEq, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    ring
  have hA2 : w ((a 0 / a 1) ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq w.map_one))
    rw [map_pow, hA1, one_pow]
  have hE : max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) ≤ w 2 := by
    refine max_le ?_ (max_le h42 (le_trans hG.le h42))
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hA2
  have hScaledLtX : (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2 * w 2 < X := by rw [mul_comm]; exact hProductLt
  have hT : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) = X := by
    rw [← hSymbolVal]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hSymbolVal]
    refine lt_of_le_of_lt hF (lt_of_le_of_lt ?_ hScaledLtX)
    rw [hWl]
    exact mul_le_mul_of_nonneg_left hE zero_le
  have hU : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a))) = X := by
    rw [← hT]
    apply Valuation.map_eq_of_sub_lt
    rw [hT, show (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
        (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) = -((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 4 - 1)) by ring,
      Valuation.map_neg, map_mul, hWl]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hQuarticLe2 zero_le) hScaledLtX
  have hBadPrimesUnfold := hBadPrimes2
  unfold IsAdmissibleBlock at hBadPrimesUnfold
  simp only [hem, ↓reduceIte] at hBadPrimesUnfold
  obtain ⟨hpn, -⟩ := hBadPrimesUnfold
  have hProdHeight : firstPairMaxRatio w a * normalizedBracketSup D w a * maxCoordValuation w a ^ 2 = w (lam D a * (a 0 * a 1)) := by
    rw [map_mul w (lam D a), map_mul w (a 0), hMaxNeZero2, hRatioValEq, hP, ← h3]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have hComboNeZero : w (derivativeBracket D a 0 1) < w (lam D a * (a 0 * a 1)) := by
    unfold normalizedFirstMinor at hpn
    rw [div_lt_iff₀ (pow_pos hNNeZero12 2)] at hpn
    rw [← hProdHeight]
    exact hpn
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -derivativeBracket D a 0 1 / (a 0 * a 1) := by
    rw [Derivation.leibniz_div]
    simp only [derivativeBracket, smul_eq_mul]
    field_simp
    ring
  have hLogDerivLe : w (D (a 0 / a 1) / (a 0 / a 1)) ≤ w (lam D a) := by
    rw [hDA, map_div₀, Valuation.map_neg, div_le_iff₀ (hWitness _ (mul_ne_zero hNormNeZero4 hn1)), ← map_mul]
    exact hComboNeZero.le
  have hG' := chart_symbol_error_le K F D w δ a hap hMatched7
  rw [max_eq_right hLogDerivLe] at hG'
  have hPosVal : 0 < w (lam D a * a 1 ^ 2 / a 3 ^ 5) :=
    hWitness _ (div_ne_zero (mul_ne_zero hLamNeZero4 (pow_ne_zero _ hn1)) (pow_ne_zero _ hn3))
  have hFactorEq : (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) =
      4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) *
        (lam D a * a 1 ^ 2 / a 3 ^ 5) * (a 0 / a 1) ^ 7 := by
    field_simp
  rw [hFactorEq, map_mul, map_pow, hA1, one_pow, mul_one, map_mul] at hU
  have hValProdEq : w (a 0 * a 1 * a 3) * w (lam D a) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) =
      (firstPairMaxRatio w a * normalizedBracketSup D w a) ^ 2 := by
    rw [map_mul w (a 0 * a 1), map_mul w (a 0), hMaxNeZero2, hRatioValEq, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have hTranslationLt : w 8 * (w (a 0 * a 1 * a 3) * w (lam D a)) <
      w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← mul_lt_mul_iff_of_pos_right hPosVal, hU, mul_assoc, hValProdEq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMulLe33 zero_le) hProductLt
  have hmi : w (scaledDeletedRowMinor D δ a 2) = w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← Valuation.map_neg w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3))]
    apply Valuation.map_eq_of_sub_lt
    rw [sub_neg_eq_add, Valuation.map_neg]
    exact lt_of_le_of_lt hG' hTranslationLt
  have hgoal : normalizedCubicMinor D w δ a 2 * firstPairMaxRatio w a * normalizedBracketSup D w a =
      w (scaledDeletedRowMinor D δ a 2) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) := by
    unfold normalizedCubicMinor
    rw [hRatioValEq, hP, ← h3]
    simp only [← map_pow, ← map_mul, ← map_div₀]
    congr 1
    field_simp
  rw [hgoal, hmi, hU]

theorem sub_one_small_of_eighth_sub_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine not_le.1 fun hc => ?_
  have e1 : w (x + 1) = w (x - 1) := by
    rw [show x + 1 = (x - 1) + 2 by ring]
    exact Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le h2 hc)
  have e2 : w ((x - 1) * (x + 1)) = w (x - 1) ^ 2 := by rw [map_mul, e1, sq]
  have hValFactor : w ((x ^ 2 + 1) * ((x - 1) * (x + 1))) = w (x - 1) ^ 4 := by
    have : w (x ^ 2 + 1) = w (x - 1) ^ 2 := by
      rw [show x ^ 2 + 1 = (x - 1) * (x + 1) + 2 by ring, Valuation.map_add_eq_of_lt_left w
        (by rw [e2]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e2]
    rw [map_mul, this, e2, ← pow_add]
  have hQuarticVal : w (x ^ 4 + 1) = w (x - 1) ^ 4 := by
    rw [show x ^ 4 + 1 = (x ^ 2 + 1) * ((x - 1) * (x + 1)) + 2 by ring,
      Valuation.map_add_eq_of_lt_left w (by rw [hValFactor]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), hValFactor]
  have hFactorEighth : x ^ 8 - 1 = (x ^ 4 + 1) * ((x ^ 2 + 1) * ((x - 1) * (x + 1))) := by ring
  rw [hFactorEighth, map_mul, hQuarticVal, hValFactor] at hx
  exact absurd hx (not_lt.2 (one_le_mul (one_le_pow₀ hc) (one_le_pow₀ hc)))

theorem square_sub_one_small_of_sub_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) < 1) : w (x ^ 2 - 1) < 1 := by
  rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_add_lt w hx h2).le) hx

theorem valuation_lt_of_small_factor {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hy : y ≠ 0) (hz : w z < 1) : w x < w y := by
  rw [h, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)) hz

theorem valuation_le_of_bounded_factor {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hz : w z ≤ 1) : w x ≤ w y := by
  rw [h, map_mul]
  exact mul_le_of_le_one_right' hz

theorem factor_le_one_of_mul_le {F : Type} [Field F] (w : Valuation F Γ) {y z : F} (hy : y ≠ 0)
    (h : w (y * z) ≤ w y) : w z ≤ 1 := by
  rw [map_mul] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))

theorem factor_lt_one_of_mul_lt {F : Type} [Field F] (w : Valuation F Γ) {y z : F}
    (h : w (y * z) < w y) : w z < 1 := by
  rw [map_mul] at h
  exact lt_of_mul_lt_mul_left' (by rwa [mul_one])

theorem valuation_mul_left_mono {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * x) ≤ w (c * y) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl h

theorem valuation_scaled_square_mono {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * (x * x)) ≤ w (c * (y * y)) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl (mul_le_mul' h h)

theorem q_le_of_large_primary (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hMatched7 : NondegenerateSolution D a) (hFlat3 : Flat S a X) (hst : normalizedField S a L) (hem : firstPairMaxRatio S.projectedUnitValuation a < 1)
    (hNormNeZero4 : ¬ LocalConfiguration S.projectedUnitValuation a) (hn : LocalConfiguration (S.w d0) a) (hTranslation5 : DyadicOcticApproximationBounds) (h1 : X = S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : ¬ primaryBoundSquared D (S.w d) (S.δ d) a ≤ (S.w d 2 * (firstPairMaxRatio (S.w d) a * normalizedBracketSup D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha0 : a 0 ≠ 0 := hMatched7.ne 0
  have hAOneNeZero : a 1 ≠ 0 := hMatched7.ne 1
  have hA2Ne : a 2 ≠ 0 := hMatched7.ne 2
  have hAThreeNeZero : a 3 ≠ 0 := hMatched7.ne 3
  have hCombo31 : derivativeBracket D a 3 1 ≠ 0 := hMatched7.exists_nondegenerate_index 3 1 (by decide)
  have hLamNeZero4 : lam D a ≠ 0 := div_ne_zero hCombo31 (mul_ne_zero hAOneNeZero hAThreeNeZero)
  have hA : a 0 / a 1 ≠ 0 := div_ne_zero ha0 hAOneNeZero
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero hAOneNeZero hAThreeNeZero
  have hLatticeVal : ratioWeightedLambdaSquare D a ≠ 0 := by
    rw [ratioWeightedLambdaSquare]; exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hh)) (pow_ne_zero _ hLamNeZero4)
  have hWitness : ∀ (v : Valuation F Γ) {x : F}, x ≠ 0 → v x ≠ 0 := fun v x hx =>
    (Valuation.ne_zero_iff v).2 hx
  obtain ⟨hdir, -, hBaseEm, hBaseEp, hBaseNorm, hBaseLambda, hBaseExtra⟩ :=
    flat_direction_and_base_bounds K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn
  obtain ⟨hTwoLt5, hExcessLtOne, hDirEp, hDirBound, hDirLambda, hSymbolBound2⟩ := hdir d
  obtain ⟨-, hcmp, hValProp, -, hsym⟩ := square_step_valuation_properties K F D S
  have hTwoSmall : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hFourVal : S.projectedUnitValuation 4 < S.projectedUnitValuation 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 (hWitness _ two_ne_zero)) hTwoSmall
  have h4 : S.projectedUnitValuation 4 < 1 := hFourVal.trans hTwoSmall
  have hMulLe33 : S.projectedUnitValuation 8 < 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h4.le) hTwoSmall
  have hSixteenSmall : S.projectedUnitValuation 16 < 1 := by
    rw [show (16 : F) = 2 * 8 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hMulLe33.le) hTwoSmall
  have hnA : ∀ v : Valuation F Γ, v (a 0) ≤ maxCoordValuation v a := fun v =>
    Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0)
  have hEmNeZero : ∀ v : Valuation F Γ, firstPairMaxRatio v a ≠ 0 := fun v => div_ne_zero
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness v ha0)) (le_max_left _ _)))
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness v ha0)) (hnA v)))
  have hUnitBNeZero : normalizedOcticDifference S.projectedUnitValuation a < S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 8 := by
    rw [hBaseEm]; exact mul_lt_mul_of_pos_right hFourVal (zero_lt_iff.2 (pow_ne_zero _ (hEmNeZero _)))
  obtain ⟨hBaseFirst, hBaseSecond, hBaseCubeLe, hBaseFourth, -⟩ := pair_values_and_minor_bound K F D S.projectedUnitValuation S.δ0 a hTwoSmall hMatched7 hem hBaseEp hUnitBNeZero
  have hValCriterion : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = maxCoordValuation v a →
      firstPairMaxRatio v a = v (a 1 / a 3) := by
    intro v hMaxNeZero2 h3; rw [firstPairMaxRatio, hMaxNeZero2, max_self, ← h3, map_div₀]
  have hValCriterion3 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = maxCoordValuation v a →
      v (lam D a) * firstPairMaxRatio v a = normalizedBracketSup D v a → normalizedBracketSup D v a = v (lam D a * (a 1 / a 3)) := by
    intro v hMaxNeZero2 h3 hl; rw [← hl, hValCriterion v hMaxNeZero2 h3, map_mul]
  have hValCriterion2 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = maxCoordValuation v a →
      v (lam D a) * firstPairMaxRatio v a = normalizedBracketSup D v a → v 2 * (firstPairMaxRatio v a * normalizedBracketSup D v a) ^ 2 = v (ratioWeightedLambdaSquare D a) := by
    intro v hMaxNeZero2 h3 hl
    rw [hValCriterion3 v hMaxNeZero2 h3 hl, hValCriterion v hMaxNeZero2 h3]
    simp only [← map_pow, ← map_mul]
    congr 1; rw [ratioWeightedLambdaSquare]; ring
  have hExcessNeZero := hValCriterion _ hBaseFirst hBaseCubeLe
  have hScaleNeZero3 := hValCriterion3 _ hBaseFirst hBaseCubeLe hBaseFourth
  have hRatioNe4 : S.projectedUnitValuation (a 1 / a 3) < 1 := by rw [← hExcessNeZero]; exact hem
  have hDegEq : pairMaxRatio S.projectedUnitValuation a = firstPairMaxRatio S.projectedUnitValuation a := by
    rw [pairMaxRatio, firstPairMaxRatio, hBaseFirst, max_self, hBaseSecond, hBaseCubeLe, max_self, min_eq_left (hBaseFirst.symm.le.trans (hnA _))]
  have hL : L = S.projectedUnitValuation (lam D a) := by
    rw [← hst.1, pairNormalizedMinorBound, hDegEq, hScaleNeZero3, hExcessNeZero, ← map_div₀, mul_div_cancel_right₀ _ hh]
  have hX : X = S.projectedUnitValuation (ratioWeightedLambdaSquare D a) := by
    rw [h1, hExcessNeZero, hL, ratioWeightedLambdaSquare]; simp only [map_mul, map_pow]
  have hRatioOne3 : S.projectedUnitValuation (a 0 / a 1) = 1 := by rw [map_div₀, hBaseFirst, div_self (hWitness _ hAOneNeZero)]
  have hu0 : S.projectedUnitValuation ((a 0 / a 1) ^ 8 - 1) = S.projectedUnitValuation 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = octicDifference a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [octicDifference]; field_simp
    have h' := hBaseEm
    rw [normalizedOcticDifference, hExcessNeZero, ← hBaseCubeLe] at h'
    simp only [← map_pow, ← map_div₀, ← map_mul] at h'
    rw [e, map_div₀ S.projectedUnitValuation (octicDifference a / a 3 ^ 8), h', map_mul, mul_div_assoc,
      div_self (hWitness _ (pow_ne_zero _ hh)), mul_one]
  have hRatioSubOne2 : S.projectedUnitValuation (a 0 / a 1 - 1) < 1 := sub_one_small_of_eighth_sub_one S.projectedUnitValuation hTwoSmall _ (by rw [hu0]; exact h4)
  have hRatioSqSubOne : S.projectedUnitValuation ((a 0 / a 1) ^ 2 - 1) < 1 := square_sub_one_small_of_sub_one S.projectedUnitValuation hTwoSmall _ hRatioSubOne2
  have hQuarticLe : S.projectedUnitValuation ((a 0 / a 1) ^ 4 - 1) ≤ S.projectedUnitValuation 2 := by
    refine not_lt.1 fun hc => ?_
    have e := Valuation.map_add_eq_of_lt_left S.projectedUnitValuation hc
    have : S.projectedUnitValuation ((a 0 / a 1) ^ 8 - 1) =
        S.projectedUnitValuation ((a 0 / a 1) ^ 4 - 1) * S.projectedUnitValuation ((a 0 / a 1) ^ 4 - 1) := by
      rw [show (a 0 / a 1) ^ 8 - 1 = ((a 0 / a 1) ^ 4 - 1) * ((a 0 / a 1) ^ 4 - 1 + 2) by ring,
        map_mul, e]
    rw [hu0, show (4 : F) = 2 * 2 by norm_num, map_mul] at this
    exact absurd this (ne_of_lt (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hc (zero_lt_iff.2 (hWitness _ two_ne_zero))) (mul_le_mul' le_rfl hc.le)))
  have hBaseProduct : primaryBoundSquared D S.projectedUnitValuation S.δ0 a ≤ (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a) ^ 2) ^ 2 := by
    rw [hBaseNorm, hValCriterion2 _ hBaseFirst hBaseCubeLe hBaseFourth, ← hX]
  have hEpProductLe : normalizedBracketPairMax D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a ≤ S.projectedUnitValuation 2 * X := by
    have := hBaseLambda; simpa only [secondaryBound, hBaseProduct, ↓reduceIte] using this
  have hMinorLe : S.projectedUnitValuation (derivativeBracket D a 0 1 / a 3 ^ 2) ≤ normalizedBracketPairMax D S.projectedUnitValuation a := by
    rw [normalizedBracketPairMax, ← hBaseCubeLe, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have hProdLe : S.projectedUnitValuation (derivativeBracket D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3))) ≤ S.projectedUnitValuation (2 * ratioWeightedLambdaSquare D a) := by
    rw [map_mul, map_mul S.projectedUnitValuation 2, ← hScaleNeZero3, ← hX]; exact (mul_le_mul' hMinorLe le_rfl).trans hEpProductLe
  have hRatioLe : S.projectedUnitValuation (derivativeBracket D a 0 1 / (a 0 * a 1)) ≤ S.projectedUnitValuation (4 * lam D a * (a 1 / a 3)) := by
    have hTwoLatticeNeZero : 2 * ratioWeightedLambdaSquare D a ≠ 0 := mul_ne_zero two_ne_zero hLatticeVal
    have hz : S.projectedUnitValuation (derivativeBracket D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * ratioWeightedLambdaSquare D a)) ≤ 1 :=
      factor_le_one_of_mul_le S.projectedUnitValuation hTwoLatticeNeZero (by rw [mul_div_cancel₀ _ hTwoLatticeNeZero]; exact hProdLe)
    refine valuation_le_of_bounded_factor S.projectedUnitValuation
      (z := derivativeBracket D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * ratioWeightedLambdaSquare D a) * (a 1 / a 0)) ?_ ?_
    · rw [ratioWeightedLambdaSquare]; field_simp; ring
    · rw [map_mul, map_div₀ S.projectedUnitValuation (a 1), ← hBaseFirst, div_self (hWitness _ ha0), mul_one]; exact hz
  have hDigitRatioLe : S.projectedUnitValuation (derivativeBracket D a 0 1 / (a 0 * a 1)) ≤ S.projectedUnitValuation (lam D a) := by
    refine hRatioLe.trans (valuation_le_of_bounded_factor S.projectedUnitValuation (z := 4 * (a 1 / a 3)) (by ring) ?_)
    rw [map_mul]; exact mul_le_one' h4.le hRatioNe4.le
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(derivativeBracket D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]; simp only [derivativeBracket, smul_eq_mul]; field_simp; ring
  have hLogDerivRatio3 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]; simp only [lam, derivativeBracket, smul_eq_mul]; field_simp
  have hBaseLogDerivLe : S.projectedUnitValuation (D (a 0 / a 1) / (a 0 / a 1)) ≤ S.projectedUnitValuation (lam D a) := by
    rw [hDA, Valuation.map_neg]; exact hDigitRatioLe
  have hHalfLtX : S.projectedUnitValuation (weightedFirstLogDerivDiff D a / 2) < X := by
    rw [hX]
    have hNonzero : 4 * lam D a * (a 1 / a 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hLamNeZero4) hh
    refine valuation_lt_of_small_factor S.projectedUnitValuation (z := derivativeBracket D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3)) *
      (a 1 / a 3) * (a 0 / a 1) ^ 8) ?_ hLatticeVal ?_
    · rw [weightedFirstLogDerivDiff, ratioWeightedLambdaSquare]; field_simp; ring
    · have hq : S.projectedUnitValuation (derivativeBracket D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3))) ≤ 1 :=
        factor_le_one_of_mul_le S.projectedUnitValuation hNonzero (by rw [mul_div_cancel₀ _ hNonzero]; exact hRatioLe)
      rw [map_mul, map_mul, map_pow, hRatioOne3, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hRatioNe4
  have hRelation := (hTranslation5 K F S.projectedUnitValuation S.δ0 hTwoSmall S.generatorPencil2).2
  have hF0 := weighted_symbol_expansion_error_le K F D S.projectedUnitValuation S.δ0 a hTwoSmall S.generatorPencil2 hRelation hMatched7 hRatioSubOne2
  have hSymm := hsym d (a 0 / a 1) (a 1 / a 3) hA hh
  have hT : ∀ g, S.projectedUnitValuation g < X → S.w d g < X := fun g hg => (hValProp d g X hFlat3.2.1).1 hg
  have hValOne : secondaryOrder (1 : Γ) = 0 := by simpa using S.real2 1
  have hSmallTransfer : ∀ g, S.projectedUnitValuation g < 1 → S.w d g < 1 := fun g hg => (hValProp d g 1 hValOne).1 hg
  have hDiffLt : S.w d (a 0 / a 1 - 1) < 1 := hSmallTransfer _ hRatioSubOne2
  have hRatioValOne : S.w d (a 0 / a 1) = 1 := by
    have := Valuation.map_one_add_of_lt (S.w d) hDiffLt; rwa [add_sub_cancel] at this
  have hTwoEq : S.w d 2 = S.projectedUnitValuation 2 := by
    have hl := S.size d 2
    have ho : secondaryOrder (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
    have hTwoReal := S.real2 2
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · rcases (hcmp _ _ (hWitness _ two_ne_zero) (hWitness _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, hTwoReal] at h'; exact lt_irrefl _ h'
    · rcases (hcmp _ _ (hWitness _ two_ne_zero) (hWitness _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, hTwoReal] at h'; exact lt_irrefl _ h'
  have hud : S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d 2 := by
    rw [hTwoEq]; exact (hValProp d _ (S.projectedUnitValuation 2) (S.real2 2)).1 (by rw [hu0]; exact hFourVal)
  have hOddLt : normalizedOcticDifference (S.w d) a < S.w d 2 * firstPairMaxRatio (S.w d) a ^ 8 := by
    have hNonzero : maxCoordValuation (S.w d) a ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness _ ha0)) (hnA _))
    rw [normalizedOcticDifference, firstPairMaxRatio, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.2 (inv_ne_zero (pow_ne_zero _ hNonzero)))
    rw [show octicDifference a = a 1 ^ 8 * ((a 0 / a 1) ^ 8 - 1) by rw [octicDifference]; field_simp, map_mul, map_pow,
      mul_comm (S.w d 2)]
    calc S.w d (a 1) ^ 8 * S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d (a 1) ^ 8 * S.w d 2 :=
          mul_lt_mul_of_pos_left hud (zero_lt_iff.2 (pow_ne_zero _ (hWitness _ hAOneNeZero)))
      _ ≤ max (S.w d (a 0)) (S.w d (a 1)) ^ 8 * S.w d 2 :=
          mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 8) le_rfl
  obtain ⟨hTwoNe3, hTwoLtOne, hRatioBoundD, hFourthBound3, -⟩ := pair_values_and_minor_bound K F D (S.w d) (S.δ d) a hTwoLt5 hMatched7 hExcessLtOne hDirEp hOddLt
  have hCubeConsequence := hValCriterion _ hTwoNe3 hRatioBoundD
  have hLatticeAux4 := hValCriterion3 _ hTwoNe3 hRatioBoundD hFourthBound3
  have hLatticeLtX : S.w d (ratioWeightedLambdaSquare D a) < X := by
    have h := hd
    rw [hDirBound, hValCriterion2 _ hTwoNe3 hRatioBoundD hFourthBound3] at h
    exact lt_of_pow_lt_pow_left' 2 (not_le.1 h)
  have hRelationD := (hTranslation5 K F (S.w d) (S.δ d) hTwoLt5 (S.ap d)).2
  have hExpansionErr := weighted_symbol_expansion_error_le K F D (S.w d) (S.δ d) a hTwoLt5 (S.ap d) hRelationD hMatched7 hDiffLt
  have hG := chart_symbol_error_le K F D (S.w d) (S.δ d) a (S.ap d) hMatched7
  set s0 := symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) with hSymbolDef
  set s := symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) with hsDef
  set P := (a 1 / a 3) ^ 4 * lam D a ^ 2 with hPDef20
  have hLatticeEqTwoP : ratioWeightedLambdaSquare D a = 2 * P := by rw [ratioWeightedLambdaSquare, hPDef20]; ring
  have hX2 : S.projectedUnitValuation P * S.projectedUnitValuation 2 = X := by rw [hX, hLatticeEqTwoP, map_mul S.projectedUnitValuation 2 P]; exact mul_comm _ _
  have hMaxLe : max (S.projectedUnitValuation (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.projectedUnitValuation 4) (S.projectedUnitValuation ((a 0 / a 1) ^ 8 - 1))) ≤ S.projectedUnitValuation 2 := by
    refine max_le ?_ (max_le hFourVal.le (by rw [hu0]; exact hFourVal.le))
    rw [map_mul]; exact mul_le_of_le_one_right' hRatioSqSubOne.le
  have hSymbolLe : S.projectedUnitValuation (weightedSymbol D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2]; exact hF0.trans (mul_le_mul' le_rfl hMaxLe)
  have hPBoundBase : S.projectedUnitValuation (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2, map_mul]; exact mul_le_mul' le_rfl hQuarticLe
  have hs0 : S.projectedUnitValuation (2 * s0) ≤ S.projectedUnitValuation (lam D a) := by
    have hk : S.projectedUnitValuation (P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a))) ≤ X := by
      rw [show P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) = weightedSymbol D S.δ0 a -
        P * ((a 0 / a 1) ^ 4 - 1) - (weightedSymbol D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
        (a 0 / a 1) ^ 4 - 1)) by ring]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hBaseExtra.le hPBoundBase) hSymbolLe
    have hu : S.projectedUnitValuation ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) ≤ 1 := by
      refine factor_le_one_of_mul_le S.projectedUnitValuation hLatticeVal ?_
      rw [show ratioWeightedLambdaSquare D a * ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) =
        P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) by rw [hLatticeEqTwoP]; ring, ← hX]
      exact hk
    refine valuation_le_of_bounded_factor S.projectedUnitValuation (z := (a 0 / a 1) ^ 8 * (2 * s0 / lam D a) / (a 0 / a 1) ^ 8)
      (by field_simp) ?_
    rw [map_div₀, map_pow, hRatioOne3, one_pow, div_one]; exact hu
  have hDiffLe : S.projectedUnitValuation (s - s0) ≤ S.projectedUnitValuation (2 * lam D a) := by
    rw [hLogDerivRatio3, max_eq_right hBaseLogDerivLe, ← map_mul] at hSymm; exact hSymm
  have hs : S.projectedUnitValuation (2 * s) ≤ S.projectedUnitValuation (lam D a) := by
    rw [show 2 * s = 2 * s0 + 2 * (s - s0) by ring]
    refine Valuation.map_add_le _ hs0 ?_
    refine (valuation_le_of_bounded_factor S.projectedUnitValuation (z := 2) (by ring) hTwoSmall.le).trans (hDiffLe.trans ?_)
    exact valuation_le_of_bounded_factor S.projectedUnitValuation (z := 2) (by ring) hTwoSmall.le
  have hTwiceDiffLe : S.projectedUnitValuation (2 * (s0 - s)) ≤ S.projectedUnitValuation (4 * lam D a) := by
    rw [map_mul, Valuation.map_sub_swap, show (4 : F) * lam D a = 2 * (2 * lam D a) by ring,
      map_mul S.projectedUnitValuation 2 (2 * lam D a)]
    exact mul_le_mul' le_rfl hDiffLe
  have hTwiceSumLe2 : S.projectedUnitValuation (2 * (s0 + s)) ≤ S.projectedUnitValuation (lam D a) := by
    rw [mul_add]; exact Valuation.map_add_le _ hs0 hs
  have hFourLambdaLt : S.projectedUnitValuation (4 * lam D a) < S.projectedUnitValuation (lam D a) :=
    valuation_lt_of_small_factor S.projectedUnitValuation (z := 4) (by ring) hLamNeZero4 h4
  have hHeightSwap : maxCoordValuation (S.w d) (swapPairs3 a) = maxCoordValuation (S.w d) a := by
    unfold maxCoordValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 1)
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (swapPairs3 a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (swapPairs3 a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (swapPairs3 a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (swapPairs3 a i)) (Finset.mem_univ 1)
  have hmi : scaledDeletedRowMinor D (S.δ d) (swapPairs3 a) 0 = scaledDeletedRowMinor D (S.δ d) a 2 := by
    unfold scaledDeletedRowMinor; congr 1; simp [deletedRowDerivativeMinor, swapPairs3, Matrix.det_fin_three, Fin.succAbove]; ring
  have hMulLeX : S.w d (a 2) * S.w d (firstChartExpression D (S.δ d) (swapPairs3 a)) ≤ S.w d 2 * X := by
    have hYNeZero5 : chartBound5 D (S.w d) (S.δ d) (swapPairs3 a) ≤ chartBoundSup D (S.w d) (S.δ d) a :=
      Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k a)) (Finset.mem_univ 2)
    have h2' : chartBoundSup D (S.w d) (S.δ d) a ≤ S.w d 2 * X := by
      have := hDirLambda; simpa only [secondaryBound, hd, ↓reduceIte] using this
    have e : S.w d (swapPairs3 a 0) = maxCoordValuation (S.w d) (swapPairs3 a) := by rw [hHeightSwap]; exact hTwoLtOne
    have hTermEq : chartBound5 D (S.w d) (S.δ d) (swapPairs3 a) =
        S.w d (a 2) * S.w d (firstChartExpression D (S.δ d) (swapPairs3 a)) := by
      rw [chartBound5, ite_cond_eq_true _ _ (eq_true e), hHeightSwap, ← hTwoLtOne]
    rw [← hTermEq]; exact hYNeZero5.trans h2'
  have hE : S.w d ((scaledDeletedRowMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * derivativeBracket D a 3 1 * derivativeBracket D a 0 1) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ X := by
    have e : 2 * ((scaledDeletedRowMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * derivativeBracket D a 3 1 * derivativeBracket D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) =
        a 2 * firstChartExpression D (S.δ d) (swapPairs3 a) * (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) := by
      have hPermBound : firstChartExpression D (S.δ d) (swapPairs3 a) =
          (scaledDeletedRowMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * derivativeBracket D a 3 1 * derivativeBracket D a 0 1) / a 2 ^ 7 := by
        rw [firstChartExpression, hmi]; rfl
      rw [hPermBound]; field_simp
    have hu : S.w d (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) = 1 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, hRatioValOne, hTwoLtOne, ← hRatioBoundD, one_pow, mul_one,
        div_self (pow_ne_zero _ (hWitness _ hAThreeNeZero))]
    have h' : S.w d 2 * S.w d ((scaledDeletedRowMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * derivativeBracket D a 3 1 * derivativeBracket D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ S.w d 2 * X := by
      rw [← map_mul, e, map_mul, hu, mul_one, map_mul]; exact hMulLeX
    exact le_of_mul_le_mul_left h' (zero_lt_iff.2 (hWitness _ two_ne_zero))
  have hPBoundDir : S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rcases le_or_gt (S.w d ((a 0 / a 1) ^ 4 - 1)) (S.w d 2) with ht | ht
    · refine le_of_lt (lt_of_le_of_lt ?_ hLatticeLtX)
      rw [hLatticeEqTwoP, map_mul (S.w d) 2 P, map_mul (S.w d) P, mul_comm (S.w d 2)]
      exact mul_le_mul' le_rfl ht
    · have htne : (a 0 / a 1) ^ 4 - 1 ≠ 0 := by
        intro h; rw [h, map_zero] at ht; exact absurd ht (not_lt.2 zero_le)
      have e := Valuation.map_add_eq_of_lt_left (S.w d) ht
      have hnb : normalizedOcticDifference (S.w d) a = S.w d ((a 1 / a 3) ^ 8 * ((a 0 / a 1) ^ 4 - 1) ^ 2) := by
        rw [normalizedOcticDifference, ← hRatioBoundD, show octicDifference a = a 3 ^ 8 * ((a 1 / a 3) ^ 8 * (((a 0 / a 1) ^ 4 - 1) *
          ((a 0 / a 1) ^ 4 - 1 + 2))) by rw [octicDifference]; field_simp; ring, map_mul (S.w d) (a 3 ^ 8),
          map_pow (S.w d) (a 3) 8, mul_div_cancel_left₀ _ (pow_ne_zero _ (hWitness _ hAThreeNeZero))]
        simp only [map_mul, map_pow, e, sq]
      have hle : S.w d 4 * firstPairMaxRatio (S.w d) a ^ 8 ≤ normalizedOcticDifference (S.w d) a := by
        rw [hnb, hCubeConsequence, show (4 : F) = 2 * 2 by norm_num]
        simp only [map_mul, map_pow, sq]
        rw [mul_comm (S.w d 2 * S.w d 2)]
        exact mul_le_mul' le_rfl (mul_le_mul' ht.le ht.le)
      have hpos : octicPairingBoundTerm D (S.w d) a = S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ^ 2 := by
        rw [octicPairingBoundTerm, max_eq_left hle, hnb, hLatticeAux4, hCubeConsequence]
        simp only [← map_pow, ← map_mul, ← map_div₀]
        congr 1; rw [hPDef20]; field_simp
      have hz : octicPairingBoundTerm D (S.w d) a ≤ X ^ 2 := by
        rw [← hDirBound, primaryBoundSquared]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      rw [hpos] at hz
      exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hz
  have hExpansionError : S.w d (weightedSymbol D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) < X := by
    refine lt_of_le_of_lt hExpansionErr ?_
    have hTermOneLt : S.w d P * S.w d (2 * ((a 0 / a 1) ^ 2 - 1)) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact valuation_lt_of_small_factor S.projectedUnitValuation (z := (a 0 / a 1) ^ 2 - 1) (by rw [hLatticeEqTwoP]; ring) hLatticeVal hRatioSqSubOne
    have hTermFourLt : S.w d P * S.w d 4 < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact valuation_lt_of_small_factor S.projectedUnitValuation (z := 2) (by rw [hLatticeEqTwoP]; ring) hLatticeVal hTwoSmall
    have hTermEighthLt : S.w d P * S.w d ((a 0 / a 1) ^ 8 - 1) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      refine valuation_lt_of_small_factor S.projectedUnitValuation (z := ((a 0 / a 1) ^ 8 - 1) / 2) (by rw [hLatticeEqTwoP]; ring) hLatticeVal ?_
      rw [map_div₀, hu0, show (4 : F) = 2 * 2 by norm_num, map_mul,
        mul_div_cancel_right₀ _ (hWitness _ two_ne_zero)]
      exact hTwoSmall
    rcases max_cases (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact hTermOneLt
    · rcases max_cases (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
      · exact hTermFourLt
      · exact hTermEighthLt
  generalize hg : scaledDeletedRowMinor D (S.δ d) a 2 + 4 * (a 0 * a 1 * a 3) * s = g at hG
  have hc : 2 * a 3 ^ 6 * (a 0 / a 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hAThreeNeZero)) (pow_ne_zero _ hA)
  have hq : S.projectedUnitValuation (2 * s / lam D a) ≤ 1 :=
    factor_le_one_of_mul_le S.projectedUnitValuation hLamNeZero4 (by rw [mul_div_cancel₀ _ hLamNeZero4]; exact hs)
  have hQuadraticRatio : S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
    have key : ∀ z : F, S.projectedUnitValuation z ≤ S.projectedUnitValuation (lam D a) →
        S.w d g ≤ S.w d (8 * (a 0 * a 1 * a 3) * z) →
        S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
      intro z hz hZLe
      have hProdNeZero11 : S.projectedUnitValuation (8 * (a 0 * a 1 * a 3) * z) ≤ S.projectedUnitValuation (8 * (a 0 * a 1 * a 3) * lam D a) :=
        valuation_mul_left_mono S.projectedUnitValuation (8 * (a 0 * a 1 * a 3)) hz
      rw [show (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) =
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (g * g) +
          -((2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (8 * (a 0 * a 1 * a 3) * s) * g) by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · refine lt_of_le_of_lt (valuation_scaled_square_mono (S.w d) _ hZLe) (hT _ ?_)
        refine lt_of_le_of_lt (valuation_scaled_square_mono S.projectedUnitValuation _ hProdNeZero11) ?_
        rw [hX]
        exact valuation_lt_of_small_factor S.projectedUnitValuation (z := 16) (by rw [ratioWeightedLambdaSquare]; field_simp; ring) hLatticeVal hSixteenSmall
      · rw [Valuation.map_neg]
        refine lt_of_le_of_lt (valuation_mul_left_mono (S.w d) _ hZLe) (hT _ ?_)
        refine lt_of_le_of_lt (valuation_mul_left_mono S.projectedUnitValuation _ hProdNeZero11) ?_
        rw [hX]
        refine valuation_lt_of_small_factor S.projectedUnitValuation (z := 8 * (2 * s / lam D a)) (by rw [ratioWeightedLambdaSquare]; field_simp; ring) hLatticeVal ?_
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hMulLe33
    rcases le_total (S.w d (D (a 0 / a 1) / (a 0 / a 1))) (S.w d (lam D a)) with hm | hm
    · rw [max_eq_right hm] at hG
      exact key (lam D a) le_rfl (by simpa only [map_mul, mul_assoc] using hG)
    · rw [max_eq_left hm] at hG
      exact key _ hBaseLogDerivLe (by simpa only [map_mul, mul_assoc] using hG)
  have hSqDiffLt : S.projectedUnitValuation (8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2)) < X := by
    rw [hX]
    refine valuation_lt_of_small_factor S.projectedUnitValuation (z := 4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2)
      (by rw [ratioWeightedLambdaSquare]; field_simp; ring) hLatticeVal ?_
    refine factor_lt_one_of_mul_lt S.projectedUnitValuation (y := lam D a ^ 2) ?_
    rw [show lam D a ^ 2 * (4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2) =
      2 * (s0 - s) * (2 * (s0 + s)) by field_simp; ring]
    calc S.projectedUnitValuation (2 * (s0 - s) * (2 * (s0 + s))) ≤ S.projectedUnitValuation (4 * lam D a) * S.projectedUnitValuation (lam D a) := by
          rw [map_mul]; exact mul_le_mul' hTwiceDiffLe hTwiceSumLe2
      _ < S.projectedUnitValuation (lam D a ^ 2) := by
          rw [← map_mul]
          exact valuation_lt_of_small_factor S.projectedUnitValuation (z := 4) (by ring) (pow_ne_zero _ hLamNeZero4) h4
  have hCorrLt : S.projectedUnitValuation (weightedFirstLogDerivDiff D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8)) < X := by
    refine lt_of_le_of_lt (valuation_le_of_bounded_factor S.projectedUnitValuation rfl ?_) hHalfLtX
    refine le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_one]) ?_)
    rw [map_div₀, map_one, map_pow, hRatioOne3, one_pow, div_one]
  have hDiffLtX2 : S.projectedUnitValuation (4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s)) < X := by
    rw [hX]
    refine valuation_lt_of_small_factor S.projectedUnitValuation (z := 2 * (s0 - s) / lam D a) (by rw [ratioWeightedLambdaSquare]; field_simp; ring) hLatticeVal ?_
    refine factor_lt_one_of_mul_lt S.projectedUnitValuation (y := lam D a) ?_
    rw [mul_div_cancel₀ _ hLamNeZero4]
    exact lt_of_le_of_lt hTwiceDiffLe hFourLambdaLt
  have hM : S.w d ((weightedSymbol D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
      (weightedSymbol D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
      (a 0 / a 1) ^ 8) ≤ X := by
    rw [map_div₀, map_pow, hRatioValOne, one_pow, div_one]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hSymbolBound2.le hPBoundDir) hExpansionError.le
  have hComboNeZero : derivativeBracket D a 3 1 = lam D a * (a 1 * a 3) := by rw [lam]; field_simp
  have hQEq : Q D S.δ0 a =
      (scaledDeletedRowMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * derivativeBracket D a 3 1 * derivativeBracket D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2) + weightedFirstLogDerivDiff D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8) -
      (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      (weightedSymbol D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
        (weightedSymbol D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
        (a 0 / a 1) ^ 8 +
      4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s) := by
    rw [Q, normalizedRatioSymbol, ← hSymbolDef, weightedFirstLogDerivDiff, ratioWeightedLambdaSquare, ← hg, hComboNeZero, hPDef20]
    field_simp
    ring
  rw [hQEq]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ hE (hT _ hSqDiffLt).le) (hT _ hCorrLt).le)
    hQuadraticRatio.le) hM) (hT _ hDiffLtX2).le

theorem direction_lt_of_base_lt3 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (x y : F) (h : S.projectedUnitValuation x < S.projectedUnitValuation y) : S.w d x < S.w d y := by
  obtain ⟨-, h2, -, -, -⟩ := square_step_valuation_properties K F D S
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero' h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  have hx0 : S.projectedUnitValuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hy0 : S.projectedUnitValuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hxd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hYVal2 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hl : size2 (S.projectedUnitValuation x) < size2 (S.projectedUnitValuation y) := by
    rcases (h2 _ _ hx0 hy0).1 h with h' | ⟨-, h'⟩
    · exact h'
    · rw [S.real2, S.real2] at h'
      exact absurd h' (lt_irrefl _)
  exact (h2 _ _ hxd hYVal2).2 (Or.inl (by rw [S.size, S.size]; exact hl))

theorem base_le_of_direction_le3 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (x y : F) (h : S.w d x ≤ S.w d y) : S.projectedUnitValuation x ≤ S.projectedUnitValuation y :=
  not_lt.1 fun h' => not_lt.2 h (direction_lt_of_base_lt3 K F D S d y x h')

theorem base_eq_of_direction_eq_order_zero (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) (X : Γ) (hX : X ≠ 0) (hOrderEq24 : secondaryOrder X = 0)
    (h : S.w d g = X) : S.projectedUnitValuation g = X := by
  obtain ⟨-, h2, -, -, -⟩ := square_step_valuation_properties K F D S
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact hX h.symm
  have hg0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hs := S.size d g
  rw [h] at hs
  rcases lt_trichotomy (S.projectedUnitValuation g) X with hlt | heq | hgt
  · exfalso
    rcases (h2 _ _ hg0 hX).1 hlt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.real2, hOrderEq24] at h'
      exact lt_irrefl _ h'
  · exact heq
  · exfalso
    rcases (h2 _ _ hX hg0).1 hgt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.real2, hOrderEq24] at h'
      exact lt_irrefl _ h'

theorem sub_one_lt_of_square_sub_one_lt {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 < t)
    (h : w (y ^ 2 - 1) < t ^ 2) : w (y - 1) < t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_lt_of_le h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 (pow_le_pow_left₀ zero_le' H 2) h

theorem sub_one_le_of_square_sub_one_le {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 ≤ t)
    (h : w (y ^ 2 - 1) ≤ t ^ 2) : w (y - 1) ≤ t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_le_of_lt h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 h (pow_lt_pow_left₀ H zero_le' two_ne_zero)

theorem first_pair_ratio_pos {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) : 0 < firstPairMaxRatio w a := by
  have h0 : 0 < w (a 0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (ha 0))
  have hA : 0 < maxCoordValuation w a :=
    lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  exact div_pos (lt_of_lt_of_le h0 (le_max_left _ _)) hA

theorem normalized_values_of_small_unitB (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (L : Γ) (h2 : w 2 < 1) (hMatched7 : NondegenerateSolution D a)
    (hem : firstPairMaxRatio w a < 1) (hBadPrimes2 : IsAdmissibleBlock D w δ a) (hb : normalizedOcticDifference w a < w 2 * firstPairMaxRatio w a ^ 8)
    (hKernelCoeff : pairNormalizedMinorBound D w a = L) :
    w (a 0) = w (a 1) ∧ maxCoordValuation w a = w (a 3) ∧ firstPairMaxRatio w a = w (a 1 / a 3) ∧ w (lam D a) = L ∧
      normalizedBracketSup D w a = L * w (a 1 / a 3) ∧ normalizedOcticDifference w a = w (octicDifference a / a 3 ^ 8) := by
  obtain ⟨hMaxNeZero2, hTwoNorm, hLamNe2, hl, -⟩ := pair_values_and_minor_bound K F D w δ a h2 hMatched7 hem hBadPrimes2 hb
  have hle : max (w (a 0)) (w (a 1)) ≤ maxCoordValuation w a :=
    max_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1))
  have h23 : max (w (a 2)) (w (a 3)) = maxCoordValuation w a := by rw [hTwoNorm, hLamNe2, max_self]
  have hDegEq34 : pairMaxRatio w a = firstPairMaxRatio w a := by
    rw [pairMaxRatio, firstPairMaxRatio, h23, min_eq_left hle]
  have hRatioValEq : firstPairMaxRatio w a = w (a 1 / a 3) := by
    rw [firstPairMaxRatio, hMaxNeZero2, max_self, ← hLamNe2, map_div₀]
  have hNonzero : firstPairMaxRatio w a ≠ 0 := (first_pair_ratio_pos w a hMatched7.ne).ne'
  have hep : normalizedBracketSup D w a = L * firstPairMaxRatio w a := by
    rw [pairNormalizedMinorBound, hDegEq34] at hKernelCoeff
    rw [← hKernelCoeff, div_mul_cancel₀ _ hNonzero]
  refine ⟨hMaxNeZero2, hLamNe2.symm, hRatioValEq, ?_, by rw [hep, hRatioValEq], ?_⟩
  · rw [hep] at hl
    exact mul_right_cancel₀ hNonzero hl
  · rw [normalizedOcticDifference, ← hLamNe2, map_div₀, map_pow]

theorem quadratic_translation_error_lt {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (ratioWeightedLambdaSquare N u v α A E : F)
    (hLatticeVal : w ratioWeightedLambdaSquare = X) (hN : w N = X) (hX : X ≠ 0) (hA : w A = 1) (hOcticVal : w (A ^ 8 - 1) < 1)
    (h2 : w 2 < 1) (hα : w α ≤ 1) (hE : E = N - ratioWeightedLambdaSquare * (A ^ 8 * v + α)) (hErrLtX : w E < X)
    (huv : w (u - v) < 1) :
    w (ratioWeightedLambdaSquare * (u ^ 2 + u) - ratioWeightedLambdaSquare * (α ^ 2 + α) - N ^ 2 / ratioWeightedLambdaSquare - N) < X := by
  have hLNeZero5 : ratioWeightedLambdaSquare ≠ 0 := by
    intro h
    rw [h, map_zero] at hLatticeVal
    exact hX hLatticeVal.symm
  have hRatioOne3 : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact zero_ne_one hA
  have hXPos14 : 0 < X := zero_lt_iff.2 hX
  have hRatioOne : w (N / ratioWeightedLambdaSquare) = 1 := by rw [map_div₀, hN, hLatticeVal, div_self hX]
  have hy1 : w (N / ratioWeightedLambdaSquare - α) ≤ 1 := Valuation.map_sub_le _ hRatioOne.le hα
  have hRatioLtOne : w (E / ratioWeightedLambdaSquare) < 1 := by rw [map_div₀, hLatticeVal, div_lt_one₀ hXPos14]; exact hErrLtX
  have hvy : w (v - (N / ratioWeightedLambdaSquare - α)) < 1 := by
    have e : v - (N / ratioWeightedLambdaSquare - α) = ((N / ratioWeightedLambdaSquare - α) * (1 - A ^ 8) - E / ratioWeightedLambdaSquare) / A ^ 8 := by
      rw [hE]; field_simp; try ring
    rw [e, map_div₀, map_pow, hA, one_pow, div_one]
    refine Valuation.map_sub_lt _ ?_ hRatioLtOne
    rw [map_mul, Valuation.map_sub_swap _ 1 (A ^ 8)]
    exact (mul_le_mul_left hy1 _).trans_lt (by rw [one_mul]; exact hOcticVal)
  have huy : w (u - (N / ratioWeightedLambdaSquare - α)) < 1 := by
    have e : u - (N / ratioWeightedLambdaSquare - α) = (u - v) + (v - (N / ratioWeightedLambdaSquare - α)) := by ring
    rw [e]
    exact Valuation.map_add_lt _ huv hvy
  have hu1 : w (u + (N / ratioWeightedLambdaSquare - α) + 1) ≤ 1 := by
    have e : u + (N / ratioWeightedLambdaSquare - α) + 1 = (u - (N / ratioWeightedLambdaSquare - α)) + 2 * (N / ratioWeightedLambdaSquare - α) + 1 := by ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ huy.le ?_) (by rw [map_one])
    rw [map_mul]
    exact mul_le_one' h2.le hy1
  have e : ratioWeightedLambdaSquare * (u ^ 2 + u) - ratioWeightedLambdaSquare * (α ^ 2 + α) - N ^ 2 / ratioWeightedLambdaSquare - N =
      ratioWeightedLambdaSquare * (u - (N / ratioWeightedLambdaSquare - α)) * (u + (N / ratioWeightedLambdaSquare - α) + 1) - 2 * α * (N + ratioWeightedLambdaSquare) := by
    field_simp; try ring
  rw [e]
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul, map_mul, hLatticeVal]
    exact (mul_le_mul_right hu1 _).trans_lt
      (by rw [mul_one]; exact mul_lt_of_lt_one_right hXPos14 huy)
  · rw [map_mul, map_mul]
    have hSumLeX : w (N + ratioWeightedLambdaSquare) ≤ X := Valuation.map_add_le _ hN.le hLatticeVal.le
    calc w 2 * w α * w (N + ratioWeightedLambdaSquare) ≤ w 2 * 1 * X := mul_le_mul' (mul_le_mul_right hα _) hSumLeX
      _ < X := by rw [mul_one]; exact mul_lt_of_lt_one_left hXPos14 h2

theorem q_le_of_small_primary (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hMatched7 : NondegenerateSolution D a) (hFlat3 : Flat S a X) (hst : normalizedField S a L) (hem : firstPairMaxRatio S.projectedUnitValuation a < 1)
    (hNormNeZero4 : ¬ LocalConfiguration S.projectedUnitValuation a) (hn : LocalConfiguration (S.w d0) a) (hTranslation5 : DyadicOcticApproximationBounds) (h1 : X = S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : primaryBoundSquared D (S.w d) (S.δ d) a ≤ (S.w d 2 * (firstPairMaxRatio (S.w d) a * normalizedBracketSup D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnbc, hBaseEpSpec, hBaseNormSpec, hBaseLambdaSpec, -⟩ :=
    flat_direction_and_base_bounds K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn
  obtain ⟨hTwoLt5, hExcessLtOne, hDirEp, hDirBound, -, hSymbolBound2⟩ := hdir d
  obtain ⟨hXPos13, hXOrderZero, -⟩ := hFlat3
  obtain ⟨hXNe, hSpecialization, -⟩ := hst
  have hXPos14 : 0 < X := zero_lt_iff.2 hXPos13
  have hTwoSmall : S.projectedUnitValuation 2 < 1 := S.small
  have hNonzero := hMatched7.ne
  have ha0 := hNonzero 0
  have hAOneNeZero := hNonzero 1
  have hAThreeNeZero := hNonzero 3
  have hTwoNe : (2 : F) ≠ 0 := two_ne_zero
  have hLamNeZero4 : lam D a ≠ 0 := div_ne_zero (hMatched7.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero hAOneNeZero hAThreeNeZero)
  have hUnitNe : octicDifference a / a 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.2 hMatched7.off.1) (pow_ne_zero _ hAThreeNeZero)
  have hpos : ∀ (v : Valuation F Γ) (x : F), x ≠ 0 → 0 < v x :=
    fun v x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have hTwoValNeZero : 0 < S.projectedUnitValuation 2 := hpos _ _ hTwoNe
  have h4 : ∀ v : Valuation F Γ, v 4 = v 2 * v 2 := fun v => by
    rw [← map_mul]; norm_num
  have h42 : ∀ v : Valuation F Γ, v 2 < 1 → v 4 < v 2 := fun v hWitness => by
    rw [h4]
    exact mul_lt_of_lt_one_left (hpos _ _ hTwoNe) hWitness
  have hT : ∀ x y : F, S.projectedUnitValuation x < S.projectedUnitValuation y → S.w d x < S.w d y := direction_lt_of_base_lt3 K F D S d
  have hNNeZero12 : S.projectedUnitValuation (weightedSymbol D (S.δ d) a) = X := base_eq_of_direction_eq_order_zero K F D S d _ X hXPos13 hXOrderZero hSymbolBound2
  have hTransfer : ∀ x : F, S.projectedUnitValuation x < X → S.w d x < X := fun x hx => by
    rw [← hSymbolBound2]; exact hT _ _ (by rwa [hNNeZero12])
  have hUnitBNeZero : normalizedOcticDifference S.projectedUnitValuation a < S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 8 := by
    rw [hnbc]
    exact mul_lt_mul_of_pos_right (h42 _ hTwoSmall) (pow_pos (first_pair_ratio_pos _ a hNonzero) 8)
  obtain ⟨hDirection, hNormNeZero5, hExcessNeZero, hLamNeZero3, hScaleNeZero3, hOddNeZero⟩ :=
    normalized_values_of_small_unitB K F D S.projectedUnitValuation S.δ0 a L hTwoSmall hMatched7 hem hBaseEpSpec hUnitBNeZero hXNe
  have hA1 : S.projectedUnitValuation (a 0 / a 1) = 1 := by
    rw [map_div₀, hDirection, div_self ((Valuation.ne_zero_iff _).2 hAOneNeZero)]
  have hLp : 0 < L := by rw [← hLamNeZero3]; exact hpos _ _ hLamNeZero4
  have hbe : S.projectedUnitValuation (octicDifference a / a 3 ^ 8) < S.projectedUnitValuation (2 * (a 1 / a 3) ^ 8) := by
    rw [← hOddNeZero, hnbc, hExcessNeZero, map_mul, map_pow]
    exact mul_lt_mul_of_pos_right (h42 _ hTwoSmall)
      (pow_pos (hpos _ _ (div_ne_zero hAOneNeZero hAThreeNeZero)) 8)
  have hOddLt : normalizedOcticDifference (S.w d) a < S.w d 2 * firstPairMaxRatio (S.w d) a ^ 8 := by
    have hYNeZero5 := hT _ _ hbe
    have h3 : 0 < S.w d (a 3 ^ 8) := hpos _ _ (pow_ne_zero _ hAThreeNeZero)
    have e : 2 * (a 1 / a 3) ^ 8 = 2 * a 1 ^ 8 / a 3 ^ 8 := by ring
    rw [e, map_div₀, map_div₀, div_lt_div_iff_of_pos_right h3] at hYNeZero5
    have hA : 0 < maxCoordValuation (S.w d) a ^ 8 := pow_pos (lt_of_lt_of_le (hpos _ _ ha0)
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0))) 8
    calc normalizedOcticDifference (S.w d) a = S.w d (octicDifference a) / maxCoordValuation (S.w d) a ^ 8 := rfl
      _ < S.w d (2 * a 1 ^ 8) / maxCoordValuation (S.w d) a ^ 8 := div_lt_div_of_pos_right hYNeZero5 hA
      _ = S.w d 2 * (S.w d (a 1) / maxCoordValuation (S.w d) a) ^ 8 := by
        rw [map_mul, map_pow, div_pow, mul_div_assoc]
      _ ≤ S.w d 2 * firstPairMaxRatio (S.w d) a ^ 8 := mul_le_mul_right (pow_le_pow_left₀ zero_le'
          (div_le_div_of_nonneg_right (le_max_right _ _) zero_le') 8) _
  obtain ⟨-, -, hCubeConsequence, hValBound, hLatticeAux4, hOValEq⟩ :=
    normalized_values_of_small_unitB K F D (S.w d) (S.δ d) a L hTwoLt5 hMatched7 hExcessLtOne hDirEp hOddLt (hSpecialization d)
  have hLatticeValuation : ∀ v : Valuation F Γ,
      v (ratioWeightedLambdaSquare D a) = v 2 * v (a 1 / a 3) ^ 4 * v (lam D a) ^ 2 := fun v => by
    rw [ratioWeightedLambdaSquare, map_mul, map_mul, map_pow, map_pow]
  have hG : ∀ c e l : Γ, c * (e * (l * e)) ^ 2 = c * e ^ 4 * l ^ 2 := fun c e l => by
    simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have hNormalizedAux : S.projectedUnitValuation (ratioWeightedLambdaSquare D a) = X := by
    rw [hLatticeValuation, hLamNeZero3, ← hExcessNeZero, h1]
  have hLatticeLtX : X ≤ S.w d (ratioWeightedLambdaSquare D a) := by
    have e : S.w d 2 * (firstPairMaxRatio (S.w d) a * normalizedBracketSup D (S.w d) a) ^ 2 = S.w d (ratioWeightedLambdaSquare D a) := by
      rw [hLatticeValuation, hValBound, hLatticeAux4, hCubeConsequence, hG]
    rw [hDirBound, e] at hd
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hd
  have hLatticeValPos : 0 < S.w d (ratioWeightedLambdaSquare D a) := hXPos14.trans_le hLatticeLtX
  have hBaseProduct : primaryBoundSquared D S.projectedUnitValuation S.δ0 a ≤ (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a) ^ 2) ^ 2 := by
    have e : S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a) ^ 2 = S.projectedUnitValuation (ratioWeightedLambdaSquare D a) := by
      rw [hLatticeValuation, hLamNeZero3, hScaleNeZero3, hExcessNeZero, hG]
    rw [hBaseNormSpec, e, hNormalizedAux]
  have hnn : normalizedBracketPairMax D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a ≤ S.projectedUnitValuation 2 * X := by
    rw [secondaryBound, if_pos hBaseProduct] at hBaseLambdaSpec
    exact hBaseLambdaSpec
  have hp : S.projectedUnitValuation (derivativeBracket D a 0 1 / a 3 ^ 2) ≤ normalizedBracketPairMax D S.projectedUnitValuation a := by
    rw [normalizedBracketPairMax, hNormNeZero5, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le'
  have hHalfTermLt : S.projectedUnitValuation (weightedFirstLogDerivDiff D a / 2) < X := by
    have e : weightedFirstLogDerivDiff D a / 2 = derivativeBracket D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) * (a 1 / a 3) *
        (a 0 / a 1) ^ 7 / 2 := by
      rw [weightedFirstLogDerivDiff]; field_simp; try ring
    have e2 : S.projectedUnitValuation (weightedFirstLogDerivDiff D a / 2) = S.projectedUnitValuation (derivativeBracket D a 0 1 / a 3 ^ 2) *
        (S.projectedUnitValuation (lam D a) * S.projectedUnitValuation (a 1 / a 3)) * S.projectedUnitValuation (a 1 / a 3) * S.projectedUnitValuation (a 0 / a 1) ^ 7 /
        S.projectedUnitValuation 2 := by
      rw [e]; simp only [map_mul, map_pow, map_div₀]
    rw [e2, hA1, one_pow, mul_one, hLamNeZero3, div_lt_iff₀ hTwoValNeZero]
    have h5 : S.projectedUnitValuation (derivativeBracket D a 0 1 / a 3 ^ 2) * (L * S.projectedUnitValuation (a 1 / a 3)) ≤ S.projectedUnitValuation 2 * X := by
      rw [← hScaleNeZero3]; exact (mul_le_mul_left hp _).trans hnn
    have hRatioSmall : S.projectedUnitValuation (a 1 / a 3) < 1 := by rw [← hExcessNeZero]; exact hem
    calc S.projectedUnitValuation (derivativeBracket D a 0 1 / a 3 ^ 2) * (L * S.projectedUnitValuation (a 1 / a 3)) * S.projectedUnitValuation (a 1 / a 3)
        ≤ S.projectedUnitValuation 2 * X * S.projectedUnitValuation (a 1 / a 3) := mul_le_mul_left h5 _
      _ < S.projectedUnitValuation 2 * X := mul_lt_of_lt_one_right (mul_pos hTwoValNeZero hXPos14) hRatioSmall
      _ = X * S.projectedUnitValuation 2 := mul_comm _ _
  have hOcticVal : S.projectedUnitValuation ((a 0 / a 1) ^ 8 - 1) = S.projectedUnitValuation 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = octicDifference a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [octicDifference]; field_simp
    rw [e, map_div₀, map_pow, ← hOddNeZero, hnbc, ← hExcessNeZero,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (first_pair_ratio_pos _ a hNonzero).ne')]
  have hQuarticLe2 : S.projectedUnitValuation ((a 0 / a 1) ^ 4 - 1) ≤ S.projectedUnitValuation 2 := by
    refine sub_one_le_of_square_sub_one_le _ ((a 0 / a 1) ^ 4) (S.projectedUnitValuation 2) le_rfl ?_
    rw [(by ring : ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8), hOcticVal, h4, pow_two]
  have hA2 : S.projectedUnitValuation ((a 0 / a 1) ^ 2 - 1) < 1 := by
    refine sub_one_lt_of_square_sub_one_lt _ _ 1 hTwoSmall ?_
    rw [one_pow, (by ring : ((a 0 / a 1) ^ 2) ^ 2 = (a 0 / a 1) ^ 4)]
    exact lt_of_le_of_lt hQuarticLe2 hTwoSmall
  have hDiffSmall : S.projectedUnitValuation (a 0 / a 1 - 1) < 1 :=
    sub_one_lt_of_square_sub_one_lt _ _ 1 hTwoSmall (by rw [one_pow]; exact hA2)
  have hRatioValOne : S.w d (a 0 / a 1 - 1) < 1 := by
    have := hT _ _ (by rwa [map_one] : S.projectedUnitValuation (a 0 / a 1 - 1) < S.projectedUnitValuation 1)
    rwa [map_one] at this
  have hR := (hTranslation5 K F (S.w d) (S.δ d) hTwoLt5 (S.ap d)).2
  have hExpansionErr := weighted_symbol_expansion_error_le K F D (S.w d) (S.δ d) a hTwoLt5 (S.ap d) hR hMatched7 hRatioValOne
  set E := weightedSymbol D (S.δ d) a - (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
    (4 * symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1) with hEEq
  have hELtX : S.projectedUnitValuation E < X := by
    have hm : ∀ m : F, S.projectedUnitValuation m < S.projectedUnitValuation 2 →
        S.w d E ≤ S.w d ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.w d m → S.projectedUnitValuation E < X := by
      intro m hm hle
      rw [← map_mul] at hle
      have h7 := base_le_of_direction_le3 K F D S d _ _ hle
      rw [map_mul] at h7
      refine h7.trans_lt ?_
      have hq : 0 < S.projectedUnitValuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
        hpos _ _ (mul_ne_zero (pow_ne_zero _ (div_ne_zero hAOneNeZero hAThreeNeZero)) (pow_ne_zero _ hLamNeZero4))
      calc S.projectedUnitValuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.projectedUnitValuation m
          < S.projectedUnitValuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.projectedUnitValuation 2 := mul_lt_mul_of_pos_left hm hq
        _ = X := by rw [← hNormalizedAux, hLatticeValuation, map_mul, map_pow, map_pow]; ac_rfl
    rcases max_choice (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with hc | hc <;> rw [hc] at hExpansionErr
    · exact hm _ (by rw [map_mul]; exact mul_lt_of_lt_one_right hTwoValNeZero hA2) hExpansionErr
    · rcases max_choice (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with hc' | hc' <;>
        rw [hc'] at hExpansionErr
      · exact hm _ (h42 _ hTwoSmall) hExpansionErr
      · exact hm _ (by rw [hOcticVal]; exact h42 _ hTwoSmall) hExpansionErr
  have hLogDerivRatio3 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]
    simp only [lam, derivativeBracket, smul_eq_mul]
    field_simp
    try ring
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(derivativeBracket D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]
    simp only [derivativeBracket, smul_eq_mul]
    field_simp
    try ring
  have hBadPrimesUnfold := hBaseEpSpec
  rw [IsAdmissibleBlock, if_pos hem] at hBadPrimesUnfold
  have hpn : S.projectedUnitValuation (derivativeBracket D a 0 1 / a 3 ^ 2) <
      S.projectedUnitValuation (lam D a) * S.projectedUnitValuation (a 1 / a 3 * (a 1 / a 3)) := by
    have e1 : normalizedFirstMinor D S.projectedUnitValuation a = S.projectedUnitValuation (derivativeBracket D a 0 1 / a 3 ^ 2) := by
      rw [normalizedFirstMinor, hNormNeZero5, map_div₀, map_pow]
    have e2 : firstPairMaxRatio S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a = S.projectedUnitValuation (lam D a) * S.projectedUnitValuation (a 1 / a 3 * (a 1 / a 3)) := by
      rw [hScaleNeZero3, hExcessNeZero, ← hLamNeZero3, map_mul]; ac_rfl
    rw [← e1, ← e2]; exact hBadPrimesUnfold.1
  have hLogDerivLt2 : S.projectedUnitValuation (D (a 0 / a 1) / (a 0 / a 1)) < L := by
    have e : D (a 0 / a 1) / (a 0 / a 1) =
        -(derivativeBracket D a 0 1 / a 3 ^ 2 / (a 1 / a 3 * (a 1 / a 3)) / (a 0 / a 1)) := by
      rw [hDA]; field_simp; try ring
    have hSqPos2 : 0 < S.projectedUnitValuation (a 1 / a 3 * (a 1 / a 3)) :=
      hpos _ _ (mul_ne_zero (div_ne_zero hAOneNeZero hAThreeNeZero) (div_ne_zero hAOneNeZero hAThreeNeZero))
    rw [e, Valuation.map_neg, map_div₀, hA1, div_one, map_div₀, div_lt_iff₀ hSqPos2, ← hLamNeZero3]
    exact hpn
  obtain ⟨-, -, -, -, hSymbol⟩ := square_step_valuation_properties K F D S
  have hsym := hSymbol d (a 0 / a 1) (a 1 / a 3) (div_ne_zero ha0 hAOneNeZero) (div_ne_zero hAOneNeZero hAThreeNeZero)
  rw [hLogDerivRatio3, hLamNeZero3] at hsym
  have hSymbolLt : S.projectedUnitValuation (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
      symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.projectedUnitValuation 2 * L :=
    hsym.trans (mul_le_mul_right (max_le hLogDerivLt2.le le_rfl) _)
  have huv : S.projectedUnitValuation (normalizedRatioSymbol D S.δ0 a - normalizedRatioSymbol D (S.δ d) a) < 1 := by
    have e : normalizedRatioSymbol D S.δ0 a - normalizedRatioSymbol D (S.δ d) a = 2 * (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
        symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) / lam D a * (-1) := by
      simp only [normalizedRatioSymbol]; ring
    rw [e]
    simp only [map_mul, map_div₀, Valuation.map_neg, map_one, mul_one]
    rw [hLamNeZero3, div_lt_one₀ hLp]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
          symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * L) :=
          mul_le_mul_right hSymbolLt _
      _ < L := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left hLp (by rw [← h4]; exact (h42 _ hTwoSmall).trans hTwoSmall)
  have hα : S.projectedUnitValuation (((a 0 / a 1) ^ 4 - 1) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hTwoValNeZero]; exact hQuarticLe2
  have hTranslationLt := quadratic_translation_error_lt S.projectedUnitValuation X (ratioWeightedLambdaSquare D a) (weightedSymbol D (S.δ d) a) (normalizedRatioSymbol D S.δ0 a) (normalizedRatioSymbol D (S.δ d) a)
    (((a 0 / a 1) ^ 4 - 1) / 2) (a 0 / a 1) E hNormalizedAux hNNeZero12 hXPos13 hA1
    (by rw [hOcticVal]; exact (h42 _ hTwoSmall).trans hTwoSmall) hTwoSmall hα
    (by rw [hEEq]; simp only [ratioWeightedLambdaSquare, normalizedRatioSymbol]; ring) hELtX huv
  have hFactorFormula : scaledLambdaSquare D a = lam D a ^ 2 * (octicDifference a / a 3 ^ 8) / (2 * (a 1 / a 3) ^ 4) := by
    simp only [scaledLambdaSquare]; field_simp; try ring
  have hValLeX : S.w d (scaledLambdaSquare D a) ≤ X := by
    have hp2 : octicPairingBoundTerm D (S.w d) a ≤ X ^ 2 := by
      rw [← hDirBound, primaryBoundSquared]; exact le_max_of_le_left (le_max_right _ _)
    rw [octicPairingBoundTerm, hLatticeAux4, hOValEq, hCubeConsequence, ← hValBound] at hp2
    rcases max_choice (S.w d (octicDifference a / a 3 ^ 8)) (S.w d 4 * S.w d (a 1 / a 3) ^ 8) with hc | hc <;>
      rw [hc] at hp2
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (octicDifference a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * S.w d (octicDifference a / a 3 ^ 8)) = S.w d ((lam D a * (a 1 / a 3)) ^ 4 *
          (octicDifference a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (octicDifference a / a 3 ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (octicDifference a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (octicDifference a / a 3 ^ 8)) = scaledLambdaSquare D a * ratioWeightedLambdaSquare D a := by
        rw [hFactorFormula, ratioWeightedLambdaSquare]; field_simp; try ring
      rw [e1, e2, map_mul, pow_two] at hp2
      exact le_of_mul_le_mul_right (hp2.trans (mul_le_mul_right hLatticeLtX X)) hLatticeValPos
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (octicDifference a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * (S.w d 4 * S.w d (a 1 / a 3) ^ 8)) = S.w d ((lam D a *
          (a 1 / a 3)) ^ 4 * (octicDifference a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (octicDifference a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8)) = scaledLambdaSquare D a ^ 2 := by
        rw [hFactorFormula]; field_simp; try ring
      rw [e1, e2, map_pow] at hp2
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hp2
  have hNN : S.w d (weightedSymbol D (S.δ d) a ^ 2 / ratioWeightedLambdaSquare D a) ≤ X := by
    rw [map_div₀, map_pow, hSymbolBound2, div_le_iff₀ hLatticeValPos, pow_two]
    exact mul_le_mul_right hLatticeLtX X
  have hQ : Q D S.δ0 a = (ratioWeightedLambdaSquare D a * (normalizedRatioSymbol D S.δ0 a ^ 2 + normalizedRatioSymbol D S.δ0 a) -
      ratioWeightedLambdaSquare D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) -
      weightedSymbol D (S.δ d) a ^ 2 / ratioWeightedLambdaSquare D a - weightedSymbol D (S.δ d) a) + scaledLambdaSquare D a +
      weightedSymbol D (S.δ d) a ^ 2 / ratioWeightedLambdaSquare D a + weightedSymbol D (S.δ d) a + weightedFirstLogDerivDiff D a / 2 := by
    have e : scaledLambdaSquare D a = ratioWeightedLambdaSquare D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
      simp only [scaledLambdaSquare, ratioWeightedLambdaSquare, octicDifference]; field_simp; try ring
    rw [e, Q]; ring
  rw [hQ]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (hTransfer _ hTranslationLt).le hValLeX) hNN) hSymbolBound2.le) (hTransfer _ hHalfTermLt).le

theorem lt_one_of_sq_add_twice_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (t : F)
    (ht : w t ≤ 1) (hq : w (t ^ 2 + 2 * t) < 1) : w t < 1 := by
  by_contra h
  have h1 : w t = 1 := le_antisymm ht (not_lt.1 h)
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, h1, one_pow, mul_one]; exact h2
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, h1, one_pow] at hq
  exact lt_irrefl _ hq

theorem le_two_of_sq_add_twice_le_four {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (hq : w (t ^ 2 + 2 * t) ≤ w 4) : w t ≤ w 2 := by
  by_contra h
  rw [not_le] at h
  have h0 : 0 < w t := lt_of_le_of_lt zero_le h
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, sq]; exact mul_lt_mul_of_pos_right h h0
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow,
    show (4 : F) = 2 ^ 2 by norm_num, map_pow] at hq
  exact absurd hq (not_le.2 (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem lower_power_bounds_of_eighth_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (hMulLe33 : w (A ^ 8 - 1) ≤ w 4) :
    w (A ^ 4 - 1) ≤ w 2 ∧ w (A ^ 2 - 1) < 1 ∧ w (A - 1) < 1 := by
  have h4 : w (A ^ 4 - 1) ≤ w 2 :=
    le_two_of_sq_add_twice_le_four w _ (by rw [show (A ^ 4 - 1) ^ 2 + 2 * (A ^ 4 - 1) = A ^ 8 - 1 by ring]; exact hMulLe33)
  have hle : ∀ B : F, w B = 1 → w (B - 1) ≤ 1 := fun B hB =>
    (Valuation.map_sub _ _ _).trans (by rw [hB, map_one, max_self])
  have hA2 : w (A ^ 2 - 1) < 1 := lt_one_of_sq_add_twice_lt_one w h2 _ (hle _ (by rw [map_pow, hA, one_pow]))
    (by rw [show (A ^ 2 - 1) ^ 2 + 2 * (A ^ 2 - 1) = A ^ 4 - 1 by ring]
        exact lt_of_le_of_lt h4 h2)
  exact ⟨h4, hA2, lt_one_of_sq_add_twice_lt_one w h2 _ (hle _ hA)
    (by rw [show (A - 1) ^ 2 + 2 * (A - 1) = A ^ 2 - 1 by ring]; exact hA2)⟩

theorem log_derivative_normalized_unitB {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hb : octicDifference a ≠ 0) :
    D (octicDifference a / a 3 ^ 8) / (octicDifference a / a 3 ^ 8) = 8 * lam D a -
      8 * (a 0 / a 1) ^ 8 * (derivativeBracket D a 0 1 / (a 0 * a 1)) / ((a 0 / a 1) ^ 8 - 1) := by
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  have hA : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp
  rw [hA, Derivation.leibniz_div]
  simp only [octicDifference, lam, derivativeBracket, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem lambda_term_eq_scaled_quadratic {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    scaledLambdaSquare D a = ratioWeightedLambdaSquare D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
  unfold scaledLambdaSquare ratioWeightedLambdaSquare octicDifference; field_simp; ring

theorem exists_quadratic_approx_constants (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hMatched7 : NondegenerateSolution D a) (hFlat3 : Flat S a X) (hst : normalizedField S a L) (hem : firstPairMaxRatio S.projectedUnitValuation a < 1)
    (hNormNeZero4 : ¬ LocalConfiguration S.projectedUnitValuation a) (hn : LocalConfiguration (S.w d0) a) (hTranslation5 : DyadicOcticApproximationBounds) (h1 : X = S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 4 * L ^ 2) :
    ∃ c c' : K, S.projectedUnitValuation (algebraMap K F c) = X ∧
      S.projectedUnitValuation (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a - algebraMap K F c' * ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2) < X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, hMaxNeZero2, hnb, hBadPrimes2, hz2, hChartBound3, hN⟩ :=
    flat_direction_and_base_bounds K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn
  obtain ⟨-, -, hCompare, hQuarticLe2, hSymbol⟩ := square_step_valuation_properties K F D S
  have hXPos13 : X ≠ 0 := hFlat3.1
  have hXOrderZero : secondaryOrder X = 0 := hFlat3.2.1
  have hXPos : (0 : Γ) < X := zero_lt_iff.2 hXPos13
  have ha := hMatched7.ne
  have ha0 := ha 0
  have hAOneNeZero := ha 1
  have hAThreeNeZero := ha 3
  have hw0 : ∀ {g : F}, g ≠ 0 → S.projectedUnitValuation g ≠ 0 := fun hg => (Valuation.ne_zero_iff _).2 hg
  have h2 : S.projectedUnitValuation 2 < 1 := S.small
  have hTwoSmall : (0 : Γ) < S.projectedUnitValuation 2 := zero_lt_iff.2 (hw0 two_ne_zero)
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have h42 : S.projectedUnitValuation 4 < S.projectedUnitValuation 2 := by rw [h4]; exact mul_lt_of_lt_one_left hTwoSmall h2
  have hFourLtOne2 : S.projectedUnitValuation 4 < 1 := h42.trans h2
  have hMulLe33 : S.projectedUnitValuation 8 ≤ 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_one' h2.le hFourLtOne2.le
  have hFirstLeNorm : S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a :=
    Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)
  have hA1Le : S.projectedUnitValuation (a 1) ≤ maxCoordValuation S.projectedUnitValuation a :=
    Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 1)
  have hNormNeZero5 : maxCoordValuation S.projectedUnitValuation a ≠ 0 := fun h => hw0 (ha 0) (le_antisymm (h ▸ hFirstLeNorm) zero_le)
  have hExcessNeZero : firstPairMaxRatio S.projectedUnitValuation a ≠ 0 := by
    unfold firstPairMaxRatio
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hw0 (ha 0)))
      (le_max_left _ _))) hNormNeZero5
  have hLtTwoEighth : normalizedOcticDifference S.projectedUnitValuation a < S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 8 := by
    rw [hnb]; exact mul_lt_mul_of_pos_right h42 (pow_pos (zero_lt_iff.2 hExcessNeZero) 8)
  obtain ⟨-, h2n, hLamNe, hLamNeZero4, -⟩ := pair_values_and_minor_bound K F D S.projectedUnitValuation S.δ0 a h2 hMatched7 hem hBadPrimes2 hLtTwoEighth
  have hDegRatio : firstPairMaxRatio S.projectedUnitValuation a = S.projectedUnitValuation (a 1 / a 3) := by
    unfold firstPairMaxRatio; rw [hMaxNeZero2, max_self, ← hLamNe, map_div₀]
  have hDegEq34 : pairMaxRatio S.projectedUnitValuation a = firstPairMaxRatio S.projectedUnitValuation a := by
    unfold pairMaxRatio firstPairMaxRatio; rw [h2n, hLamNe, max_self, min_eq_left (max_le hFirstLeNorm hA1Le)]
  have hLamNe5 : lam D a ≠ 0 :=
    div_ne_zero (hMatched7.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero (ha 1) (ha 3))
  have hLamNeZero3 : S.projectedUnitValuation (lam D a) ≠ 0 := hw0 hLamNe5
  have hL : L = S.projectedUnitValuation (lam D a) := by
    have := hst.1; unfold pairNormalizedMinorBound at this
    rw [hDegEq34, ← hLamNeZero4, mul_div_cancel_right₀ _ hExcessNeZero] at this; exact this.symm
  have hXEqBaseLattice : X = S.projectedUnitValuation (ratioWeightedLambdaSquare D a) := by
    rw [h1, hDegRatio, hL]; unfold ratioWeightedLambdaSquare; simp only [map_mul, map_pow]
  have hRatioNe : S.projectedUnitValuation (a 1 / a 3) ≠ 0 := hw0 (div_ne_zero (ha 1) (ha 3))
  have hM1 : S.projectedUnitValuation (a 1 / a 3) < 1 := hDegRatio ▸ hem
  have hBaseProduct : secondaryBound D S.projectedUnitValuation S.δ0 a = normalizedBracketPairMax D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a := by
    have hc : primaryBoundSquared D S.projectedUnitValuation S.δ0 a ≤ (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a) ^ 2) ^ 2 := by
      rw [hz2, ← hLamNeZero4, hDegRatio, hXEqBaseLattice]
      apply le_of_eq
      congr 1
      rw [show ratioWeightedLambdaSquare D a = 2 * (a 1 / a 3 * (lam D a * (a 1 / a 3))) ^ 2 by unfold ratioWeightedLambdaSquare; ring]
      simp only [map_mul, map_pow]
    simp only [secondaryBound, hc, ↓reduceIte]
  have hnn : normalizedBracketPairMax D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a ≤ S.projectedUnitValuation 2 * X := hBaseProduct ▸ hChartBound3
  have hRatioValuesEq : S.projectedUnitValuation (a 0 / a 3) = S.projectedUnitValuation (a 1 / a 3) := by rw [map_div₀, map_div₀, hMaxNeZero2]
  have hq : S.projectedUnitValuation (derivativeBracket D a 0 1 / (a 0 * a 1)) ≤ S.projectedUnitValuation (4 * (a 1 / a 3) * lam D a) := by
    have hpn : S.projectedUnitValuation (derivativeBracket D a 0 1) / maxCoordValuation S.projectedUnitValuation a ^ 2 ≤ normalizedBracketPairMax D S.projectedUnitValuation a := by
      unfold normalizedBracketPairMax; exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    have h := (mul_le_mul_of_nonneg_right hpn zero_le).trans hnn
    have e1 : S.projectedUnitValuation (derivativeBracket D a 0 1) / maxCoordValuation S.projectedUnitValuation a ^ 2 * normalizedBracketSup D S.projectedUnitValuation a =
        S.projectedUnitValuation (derivativeBracket D a 0 1 / (a 0 * a 1)) * S.projectedUnitValuation (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      have hA1ValNe := hw0 (ha 1)
      have hA3ValNe := hw0 (ha 3)
      rw [← hLamNe, ← hLamNeZero4, hDegRatio]
      simp only [map_mul, map_div₀, map_pow, hMaxNeZero2]
      field_simp
    have e2 : S.projectedUnitValuation 2 * X =
        S.projectedUnitValuation (4 * (a 1 / a 3) * lam D a) * S.projectedUnitValuation (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      rw [hXEqBaseLattice, ← map_mul, ← map_mul]
      exact congrArg S.projectedUnitValuation (by unfold ratioWeightedLambdaSquare; ring)
    rw [e1, e2] at h
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (hw0 (mul_ne_zero
      (div_ne_zero (ha 1) (ha 3)) (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (ha 1) (ha 3)))
      hLamNe5))))).1 h
  have hA1 : S.projectedUnitValuation (a 0 / a 1) = 1 := by rw [map_div₀, hMaxNeZero2, div_self (hw0 (ha 1))]
  have hOcticVal : S.projectedUnitValuation ((a 0 / a 1) ^ 8 - 1) = S.projectedUnitValuation 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = octicDifference a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      unfold octicDifference; field_simp
    have hUnitVal : S.projectedUnitValuation (octicDifference a / a 3 ^ 8) = S.projectedUnitValuation 4 * S.projectedUnitValuation (a 1 / a 3) ^ 8 := by
      rw [← hDegRatio, ← hnb]; unfold normalizedOcticDifference; rw [← hLamNe, map_div₀, map_pow]
    rw [e, map_div₀, hUnitVal, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 8 hRatioNe)]
  obtain ⟨hUFourth, hACube, hABound⟩ := lower_power_bounds_of_eighth_bound S.projectedUnitValuation h2 (a 0 / a 1) hA1 hOcticVal.le
  have hFourPos : (0 : Γ) < S.projectedUnitValuation 4 := zero_lt_iff.2 (hw0 (by norm_num : (4 : F) ≠ 0))
  have hFactorPos : (0 : Γ) < S.projectedUnitValuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
    zero_lt_iff.2 (hw0 (mul_ne_zero (pow_ne_zero 4 (div_ne_zero hAOneNeZero hAThreeNeZero)) (pow_ne_zero 2 hLamNe5)))
  have hLatticeVal2 : S.projectedUnitValuation (ratioWeightedLambdaSquare D a) = X := hXEqBaseLattice.symm
  have hBaseLatticeFactor : S.projectedUnitValuation (ratioWeightedLambdaSquare D a) = S.projectedUnitValuation 2 * S.projectedUnitValuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
    rw [← map_mul]; exact congrArg S.projectedUnitValuation (by unfold ratioWeightedLambdaSquare; ring)
  have hE := weighted_symbol_expansion_error_le K F D S.projectedUnitValuation S.δ0 a h2 S.generatorPencil2 (hTranslation5 K F S.projectedUnitValuation S.δ0 h2 S.generatorPencil2).2 hMatched7 hABound
  obtain ⟨R, hR2⟩ : ∃ R : F, R = (a 1 / a 3) ^ 4 * lam D a ^ 2 *
      ((a 0 / a 1) ^ 8 * (4 * symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hR2] at hE
  have hApprox : S.projectedUnitValuation (weightedSymbol D S.δ0 a - R) < X := by
    refine hE.trans_lt ?_
    rw [hXEqBaseLattice, hBaseLatticeFactor, mul_comm (S.projectedUnitValuation 2)]
    refine mul_lt_mul_of_pos_left (max_lt ?_ (max_lt h42 (hOcticVal ▸ h42))) hFactorPos
    rw [map_mul]; exact mul_lt_of_lt_one_right hTwoSmall hACube
  have hREq : R = ratioWeightedLambdaSquare D a * ((a 0 / a 1) ^ 8 * normalizedRatioSymbol D S.δ0 a + ((a 0 / a 1) ^ 4 - 1) / 2) := by
    rw [hR2]; unfold ratioWeightedLambdaSquare normalizedRatioSymbol; field_simp; ring
  have hbe : octicDifference a ≠ 0 := fun h => hMatched7.off.1 (sub_eq_zero.1 h)
  have hg0 : octicDifference a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero 8 hAThreeNeZero)
  have hRatioNe4 : a 1 / a 3 ≠ 0 := div_ne_zero hAOneNeZero hAThreeNeZero
  have hLogDerivEq : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    unfold lam derivativeBracket; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hq4 : S.projectedUnitValuation (derivativeBracket D a 0 1 / (a 0 * a 1)) ≤ S.projectedUnitValuation 4 * S.projectedUnitValuation (lam D a) := by
    refine hq.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le hM1.le) zero_le
  have hlg : S.projectedUnitValuation (D (octicDifference a / a 3 ^ 8) / (octicDifference a / a 3 ^ 8)) ≤ S.projectedUnitValuation (lam D a) := by
    rw [log_derivative_normalized_unitB D a hAOneNeZero hAThreeNeZero hbe]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left zero_le hMulLe33
    · rw [map_div₀, hOcticVal, div_le_iff₀ hFourPos, map_mul, map_mul, map_pow, hA1, one_pow, mul_one]
      calc S.projectedUnitValuation 8 * S.projectedUnitValuation (derivativeBracket D a 0 1 / (a 0 * a 1)) ≤ 1 * (S.projectedUnitValuation 4 * S.projectedUnitValuation (lam D a)) :=
            mul_le_mul' hMulLe33 hq4
        _ = S.projectedUnitValuation (lam D a) * S.projectedUnitValuation 4 := by rw [one_mul, mul_comm]
  have hSymbolLeBase : ∀ d, S.w d (weightedSymbol D S.δ0 a) ≤ S.projectedUnitValuation (weightedSymbol D S.δ0 a) := by
    intro d
    obtain ⟨-, -, -, -, -, hSymbolLeBase⟩ := hdir d
    have e : weightedSymbol D S.δ0 a - weightedSymbol D (S.δ d) a = octicDifference a * lam D a / (a 1 ^ 4 * a 3 ^ 4) *
        ((symbol D S.δ0 (octicDifference a / a 3 ^ 8) (a 1 / a 3) -
          symbol D (S.δ d) (octicDifference a / a 3 ^ 8) (a 1 / a 3)) / 2) := by
      unfold weightedSymbol; ring
    have hs : S.projectedUnitValuation ((symbol D S.δ0 (octicDifference a / a 3 ^ 8) (a 1 / a 3) -
        symbol D (S.δ d) (octicDifference a / a 3 ^ 8) (a 1 / a 3)) / 2) ≤ S.projectedUnitValuation (lam D a) := by
      rw [map_div₀, div_le_iff₀ hTwoSmall, Valuation.map_sub_swap, mul_comm]
      exact (hSymbol d _ _ hg0 hRatioNe4).trans (mul_le_mul_of_nonneg_left
        (max_le hlg (le_of_eq (congrArg S.projectedUnitValuation hLogDerivEq))) zero_le)
    have hUnitLamEq : octicDifference a * lam D a / (a 1 ^ 4 * a 3 ^ 4) * lam D a =
        ((a 0 / a 1) ^ 8 - 1) * ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
      unfold octicDifference; field_simp
    have hdiff : S.projectedUnitValuation (weightedSymbol D S.δ0 a - weightedSymbol D (S.δ d) a) < X := by
      rw [e, map_mul]
      calc _ ≤ S.projectedUnitValuation (octicDifference a * lam D a / (a 1 ^ 4 * a 3 ^ 4)) * S.projectedUnitValuation (lam D a) :=
            mul_le_mul_of_nonneg_left hs zero_le
        _ = S.projectedUnitValuation 4 * S.projectedUnitValuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
            rw [← map_mul, hUnitLamEq, map_mul, hOcticVal]
        _ < S.projectedUnitValuation 2 * S.projectedUnitValuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) := mul_lt_mul_of_pos_right h42 hFactorPos
        _ = X := by rw [hXEqBaseLattice, hBaseLatticeFactor]
    have h' := (hCompare d _ X hXOrderZero).1 hdiff
    rw [hN, ← sub_add_cancel (weightedSymbol D S.δ0 a) (weightedSymbol D (S.δ d) a)]
    exact Valuation.map_add_le _ h'.le hSymbolLeBase.le
  have hNNeZero12 : weightedSymbol D S.δ0 a ≠ 0 := fun h => hXPos13 (by rw [← hN, h, map_zero])
  obtain ⟨k, hk, hkBound⟩ := hQuarticLe2 _ hNNeZero12 hSymbolLeBase
  rw [hN] at hk hkBound
  have hQLe : ∀ d, S.w d (Q D S.δ0 a) ≤ X := fun d => by
    by_cases hd : primaryBoundSquared D (S.w d) (S.δ d) a ≤
        (S.w d 2 * (firstPairMaxRatio (S.w d) a * normalizedBracketSup D (S.w d) a) ^ 2) ^ 2
    · exact q_le_of_small_primary K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn hTranslation5 h1 d hd
    · exact q_le_of_large_primary K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn hTranslation5 h1 d hd
  obtain ⟨approxConst, hApproxLt⟩ : ∃ approxConst : K, S.projectedUnitValuation (Q D S.δ0 a - algebraMap K F approxConst) < X := by
    rcases lt_trichotomy (S.projectedUnitValuation (Q D S.δ0 a)) X with hlt | heq | hgt
    · exact ⟨0, by rwa [map_zero, sub_zero]⟩
    · have hQNe : Q D S.δ0 a ≠ 0 := fun h => hXPos13 (by rw [← heq, h, map_zero])
      obtain ⟨c, -, hc⟩ := hQuarticLe2 _ hQNe (fun d => (hQLe d).trans heq.ge)
      exact ⟨c, hc.trans_eq heq⟩
    · exact absurd (hQLe d0) (not_le.2 ((hCompare d0 _ X hXOrderZero).2 hgt))
  refine ⟨k, k - approxConst, hk, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : F, u = ((a 0 / a 1) ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : F, b = normalizedRatioSymbol D S.δ0 a := ⟨_, rfl⟩
  have hu1 : S.projectedUnitValuation u ≤ 1 := by rw [hu, map_div₀, div_le_one₀ hTwoSmall]; exact hUFourth
  have hR : S.projectedUnitValuation R ≤ X := by
    rw [show R = weightedSymbol D S.δ0 a - (weightedSymbol D S.δ0 a - R) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hN.le hApprox.le)
  have hProdLe2 : S.projectedUnitValuation (ratioWeightedLambdaSquare D a * b) ≤ X := by
    have e : ratioWeightedLambdaSquare D a * b * (a 0 / a 1) ^ 8 = R - ratioWeightedLambdaSquare D a * u := by rw [hREq, hu, hb]; ring
    have h := congrArg S.projectedUnitValuation e
    rw [map_mul (S.projectedUnitValuation) (ratioWeightedLambdaSquare D a * b), map_pow, hA1, one_pow, mul_one] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans (max_le hR ?_)
    rw [map_mul, hLatticeVal2]; exact mul_le_of_le_one_right zero_le hu1
  have hDiffLtX : S.projectedUnitValuation (R - ratioWeightedLambdaSquare D a * (b + u)) < X := by
    rw [show R - ratioWeightedLambdaSquare D a * (b + u) = ratioWeightedLambdaSquare D a * b * ((a 0 / a 1) ^ 8 - 1) by rw [hREq, hu, hb]; ring,
      map_mul, hOcticVal]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hProdLe2 zero_le) (mul_lt_of_lt_one_right hXPos hFourLtOne2)
  have hConstLt : S.projectedUnitValuation (ratioWeightedLambdaSquare D a * (b + u) - algebraMap K F k) < X := by
    rw [show ratioWeightedLambdaSquare D a * (b + u) - algebraMap K F k = (weightedSymbol D S.δ0 a - algebraMap K F k) -
      (weightedSymbol D S.δ0 a - R) - (R - ratioWeightedLambdaSquare D a * (b + u)) by ring]
    exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ hkBound hApprox) hDiffLtX
  have hAffineLeX : S.projectedUnitValuation (ratioWeightedLambdaSquare D a * (b + u) + algebraMap K F k) ≤ X := by
    rw [show ratioWeightedLambdaSquare D a * (b + u) + algebraMap K F k =
      (ratioWeightedLambdaSquare D a * (b + u) - algebraMap K F k) + 2 * algebraMap K F k by ring]
    refine Valuation.map_add_le _ hConstLt.le ?_
    rw [map_mul, hk]; exact mul_le_of_le_one_left zero_le h2.le
  have hHalfTermLt : S.projectedUnitValuation (weightedFirstLogDerivDiff D a / 2) < X := by
    have hValFactor : S.projectedUnitValuation (weightedFirstLogDerivDiff D a) ≤ S.projectedUnitValuation (2 * ratioWeightedLambdaSquare D a) * S.projectedUnitValuation (a 1 / a 3) := by
      have e : S.projectedUnitValuation (weightedFirstLogDerivDiff D a) = S.projectedUnitValuation (lam D a) * S.projectedUnitValuation (derivativeBracket D a 0 1 / (a 0 * a 1)) *
          S.projectedUnitValuation ((a 1 / a 3) ^ 4) := by
        unfold weightedFirstLogDerivDiff; rw [map_mul, map_mul, map_mul, map_pow (S.projectedUnitValuation) (a 0 / a 1), hA1, one_pow,
          mul_one]
      have e' : S.projectedUnitValuation (2 * ratioWeightedLambdaSquare D a) * S.projectedUnitValuation (a 1 / a 3) = S.projectedUnitValuation (lam D a) *
          S.projectedUnitValuation (4 * (a 1 / a 3) * lam D a) * S.projectedUnitValuation ((a 1 / a 3) ^ 4) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        exact congrArg S.projectedUnitValuation (by unfold ratioWeightedLambdaSquare; ring)
      rw [e, e']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le) zero_le
    have h : S.projectedUnitValuation (weightedFirstLogDerivDiff D a / 2) * S.projectedUnitValuation 2 < X * S.projectedUnitValuation 2 := by
      rw [← map_mul, div_mul_cancel₀ _ two_ne_zero, hXEqBaseLattice, mul_comm, ← map_mul]
      exact lt_of_le_of_lt hValFactor (mul_lt_of_lt_one_right
        (zero_lt_iff.2 (hw0 (mul_ne_zero two_ne_zero (fun h => hXPos13 (by rw [hXEqBaseLattice, h, map_zero])))))
        hM1)
    exact (mul_lt_mul_iff_of_pos_right hTwoSmall).1 h
  have hValLeX := lambda_term_eq_scaled_quadratic D a hAOneNeZero hAThreeNeZero
  rw [← hu] at hValLeX
  have hQ : Q D S.δ0 a = ratioWeightedLambdaSquare D a * (b ^ 2 + b) + weightedFirstLogDerivDiff D a / 2 := by rw [hb]; rfl
  rw [map_sub, show scaledLambdaSquare D a * ratioWeightedLambdaSquare D a - (algebraMap K F k - algebraMap K F approxConst) * ratioWeightedLambdaSquare D a +
      algebraMap K F k ^ 2 =
      (ratioWeightedLambdaSquare D a * (b + u) - algebraMap K F k) * (ratioWeightedLambdaSquare D a * (b + u) + algebraMap K F k) +
        2 * algebraMap K F k ^ 2 + ratioWeightedLambdaSquare D a * (ratioWeightedLambdaSquare D a * (b + u) - algebraMap K F k) -
        ratioWeightedLambdaSquare D a * (Q D S.δ0 a - algebraMap K F approxConst) + ratioWeightedLambdaSquare D a * (weightedFirstLogDerivDiff D a / 2) -
        2 * ratioWeightedLambdaSquare D a * (ratioWeightedLambdaSquare D a * b) * u by rw [hValLeX, hQ]; ring]
  have hSqPos : (0 : Γ) < X * X := mul_pos hXPos hXPos
  rw [sq X]
  refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hConstLt hAffineLeX zero_le hXPos
  · rw [map_mul, map_pow, hk, sq]; exact mul_lt_of_lt_one_left hSqPos h2
  · rw [map_mul, hLatticeVal2]; exact mul_lt_mul_of_pos_left hConstLt hXPos
  · rw [map_mul, hLatticeVal2]; exact mul_lt_mul_of_pos_left hApproxLt hXPos
  · rw [map_mul, hLatticeVal2]; exact mul_lt_mul_of_pos_left hHalfTermLt hXPos
  · rw [map_mul, map_mul, map_mul, hLatticeVal2]
    calc S.projectedUnitValuation 2 * X * S.projectedUnitValuation (ratioWeightedLambdaSquare D a * b) * S.projectedUnitValuation u ≤ S.projectedUnitValuation 2 * X * X * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_left hProdLe2 zero_le) hu1
      _ < X * X := by rw [mul_one, mul_assoc]; exact mul_lt_of_lt_one_left hSqPos h2

theorem eq_of_lex_coordinates_eq (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 →
      (x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y) (ho : secondaryOrder x = secondaryOrder y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | h'
    · exact absurd hl (ne_of_lt h')
    · exact absurd ho (ne_of_gt h'.2)
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | h'
    · exact absurd hl.symm (ne_of_lt h')
    · exact absurd ho (ne_of_lt h'.2)

theorem direction_eq_base_on_constants2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y < secondaryOrder x)))
    (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have hNonzero : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  exact eq_of_lex_coordinates_eq hlt ((Valuation.ne_zero_iff _).2 hNonzero) ((Valuation.ne_zero_iff _).2 hNonzero)
    (S.size d _) (by rw [S.const d c, S.real2])

theorem eq_of_pow_eq_nonzero_exponent {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le hn))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le hn))

theorem valuation_one_of_eighth_sub_one_lt {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w (x ^ 8 - 1) < 1) :
    w x = 1 := by
  have h1 : w (x ^ 8 - 1) < w 1 := by rwa [Valuation.map_one]
  have hMulLe33 : w (x ^ 8) = 1 := by
    rw [← sub_add_cancel (x ^ 8) 1, Valuation.map_add_eq_of_lt_right _ h1, Valuation.map_one]
  have hPowEq : w x ^ 8 = 1 ^ 8 := by rw [one_pow, ← Valuation.map_pow, hMulLe33]
  exact eq_of_pow_eq_nonzero_exponent (by norm_num) hPowEq

theorem both_values_eq_two_of_diff_product {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hxy : y - x = 2)
    (hp : w x * w y = w 2 ^ 2) : w x = w 2 ∧ w y = w 2 := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_left _ h]
    have h1 : w x * w y < w y * w y := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [hp, hy, ← sq] at h1
    exact lt_irrefl _ h1
  · rw [← h, ← sq] at hp
    have hx := eq_of_pow_eq_nonzero_exponent two_ne_zero hp
    exact ⟨hx, h ▸ hx⟩
  · exfalso
    have hx : w x = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_right _ h]
    have h1 : w y * w x < w x * w x := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [mul_comm, hp, hx, ← sq] at h1
    exact lt_irrefl _ h1

theorem coordinate_sup_eq_pair_max3 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  unfold maxCoordValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem second_pair_dominates_of_ratio_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (hMatched7 : NondegenerateSolution D a) (hem : firstPairMaxRatio w a < 1) :
    max (w (a 0)) (w (a 1)) < w (a 3) ∧ w (a 2) = w (a 3) ∧ maxCoordValuation w a = w (a 3) := by
  have hnA := coordinate_sup_eq_pair_max3 w a
  have hpos : 0 < maxCoordValuation w a := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hMatched7.ne 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm : max (w (a 0)) (w (a 1)) < maxCoordValuation w a := by
    have e : max (w (a 0)) (w (a 1)) = firstPairMaxRatio w a * maxCoordValuation w a := by
      rw [firstPairMaxRatio, div_mul_cancel₀ _ hpos.ne']
    rw [e]
    exact mul_lt_of_lt_one_left hpos hem
  have h23 : maxCoordValuation w a = max (w (a 2)) (w (a 3)) := by
    rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [hnA, max_eq_right h]
    · rw [hnA, max_eq_left h] at hm
      exact absurd hm (lt_irrefl _)
  rw [h23] at hm
  have hbe : w (a 2 ^ 8 - a 3 ^ 8) < max (w (a 2)) (w (a 3)) ^ 8 := by
    have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination (-1 : F) * hMatched7.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_) <;> rw [Valuation.map_pow] <;>
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hm) zero_le (by norm_num)
  rcases lt_trichotomy (w (a 2)) (w (a 3)) with h | h | h
  · exfalso
    have hMulLe33 : w (a 2 ^ 8) < w (a 3 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hMulLe33, Valuation.map_pow, max_eq_right h.le] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h, ?_⟩
    · rw [h, max_self] at hm
      exact hm
    · rw [h23, h, max_self]
  · exfalso
    have hMulLe33 : w (a 3 ^ 8) < w (a 2 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hMulLe33, Valuation.map_pow, max_eq_left h.le] at hbe
    exact lt_irrefl _ hbe

theorem exists_direction_both_gt_scale {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (X : Γ) (hX : X ≠ 0) (hOrderZero11 : secondaryOrder X = 0) (y M : F) (c : K)
    (hc : S.projectedUnitValuation (algebraMap K F c) = X) (hy : S.projectedUnitValuation y = X)
    (hs : ∀ d, S.w d (y * y + y * M + algebraMap K F c ^ 2) < X * X)
    (hp : ∃ d, X < S.w d M) : ∃ d, X < S.w d M ∧ X < S.w d y := by
  obtain ⟨-, hlt, hdir, hres, -⟩ := square_step_valuation_properties K F D S
  have hXPos13 : 0 < X := zero_lt_iff.2 hX
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X * X := fun d => by
    rw [Valuation.map_pow, direction_eq_base_on_constants2 S hlt, hc, sq]
  by_contra hno
  push Not at hno
  have hle : ∀ d, S.w d y ≤ X := by
    intro d
    by_cases hpd : X < S.w d M
    · exact hno d hpd
    push Not at hpd
    by_contra hgt
    push Not at hgt
    have hSqLt2 : X * X < S.w d (y * y) := by
      rw [Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right hgt hXPos13) (mul_lt_mul_of_pos_left hgt (hXPos13.trans hgt))
    have hCrossLt2 : S.w d (y * M) < S.w d (y * y) := by
      rw [Valuation.map_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpd zero_le)
        (mul_lt_mul_of_pos_left hgt (hXPos13.trans hgt))
    have h1 : S.w d (y * y + y * M) = S.w d (y * y) := Valuation.map_add_eq_of_lt_left _ hCrossLt2
    have hTwoValEq : S.w d (algebraMap K F c ^ 2) < S.w d (y * y + y * M) := by
      rw [hcd, h1]
      exact hSqLt2
    have h2 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * y) := by
      rw [Valuation.map_add_eq_of_lt_left _ hTwoValEq, h1]
    exact absurd (hs d) (not_lt.2 (by rw [h2]; exact hSqLt2.le))
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hy
    exact hX hy.symm
  obtain ⟨k, hk, hyk⟩ := hres y hy0 (fun d => by rw [hy]; exact hle d)
  have hYVal2 : ∀ d, S.w d y = X := by
    intro d
    have h1 : S.w d (y - algebraMap K F k) < X := (hdir d _ X hOrderZero11).1 (by rw [← hy]; exact hyk)
    have h2 : S.w d (algebraMap K F k) = X := by rw [direction_eq_base_on_constants2 S hlt, hk, hy]
    have h3 : S.w d (y - algebraMap K F k) < S.w d (algebraMap K F k) := by
      rw [h2]
      exact h1
    rw [← sub_add_cancel y (algebraMap K F k), Valuation.map_add_eq_of_lt_right _ h3, h2]
  obtain ⟨d, hd⟩ := hp
  have hCrossLt2 : X * X < S.w d (y * M) := by
    rw [Valuation.map_mul, hYVal2 d]
    exact mul_lt_mul_of_pos_left hd hXPos13
  have hSqLt2 : S.w d (y * y + algebraMap K F c ^ 2) ≤ X * X := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq ?_) (hcd d).le)
    rw [Valuation.map_mul, hYVal2 d]
  have hValEq : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * M) := by
    have e : y * y + y * M + algebraMap K F c ^ 2 = y * M + (y * y + algebraMap K F c ^ 2) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hSqLt2 hCrossLt2)]
  exact absurd (hs d) (not_lt.2 (by rw [hValEq]; exact hCrossLt2.le))

theorem contracted_direction_alternatives (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (hMatched7 : NondegenerateSolution D a) (hFlat3 : Flat S a X) (hst : normalizedField S a L) (hem : firstPairMaxRatio S.projectedUnitValuation a < 1)
    (hNormNeZero4 : ¬ LocalConfiguration S.projectedUnitValuation a) (hn : LocalConfiguration (S.w d0) a) (h1 : X = S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation a ^ 4 * L ^ 2)
    (hc : ∃ c c' : K, S.projectedUnitValuation (algebraMap K F c) = X ∧
      S.projectedUnitValuation (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a - algebraMap K F c' * ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2) < X ^ 2) :
    (∃ d, IsContractedDirection S a d ∧ S.w d (scaledLambdaSquare D a) = X) ∨
      (∃ d d', d ≠ d' ∧ IsContractedDirection S a d ∧ IsContractedDirection S a d') ∧ ∀ d, secondaryOrder (normalizedOcticDifference (S.w d) a) = 0 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hmul, hlt, hdir, hres, -⟩ := square_step_valuation_properties K F D S
  obtain ⟨hDir, hMaxNeZero2, hOddNeZero, hBound, -⟩ := flat_direction_and_base_bounds K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn
  have hX : X ≠ 0 := hFlat3.1
  have hOrderZero11 : secondaryOrder X = 0 := hFlat3.2.1
  have hXPos13 : 0 < X := zero_lt_iff.2 hX
  have hNonzero : ∀ i, a i ≠ 0 := hMatched7.ne
  have hAOneNeZero : a 1 ≠ 0 := hNonzero 1
  have hAThreeNeZero : a 3 ≠ 0 := hNonzero 3
  have hWitness : ∀ (w : Valuation F Γ) (g : F), g ≠ 0 → w g ≠ 0 :=
    fun w g hg => (Valuation.ne_zero_iff w).2 hg
  have hE : a 1 / a 3 ≠ 0 := div_ne_zero hAOneNeZero hAThreeNeZero
  have hRatioNe2 : ∀ w : Valuation F Γ, w (a 1 / a 3) ≠ 0 := fun w => hWitness w _ hE
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hTwoSmall : S.projectedUnitValuation 2 ≠ 0 := hWitness _ _ two_ne_zero
  have hcon : ∀ d (c : K), S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) :=
    direction_eq_base_on_constants2 S hlt
  have hTwoValEq : ∀ d, S.w d 2 = S.projectedUnitValuation 2 := fun d => by
    have h := hcon d 2
    rwa [map_ofNat] at h
  have hFourEq : ∀ d, S.w d 4 = S.projectedUnitValuation 4 := fun d => by
    have h := hcon d 4
    rwa [map_ofNat] at h
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 ^ 2 := by rw [← Valuation.map_pow]; norm_num
  have hFourLtOne2 : S.projectedUnitValuation 4 < 1 := by rw [h4]; exact pow_lt_one₀ zero_le h2 two_ne_zero
  have hFourVal : S.projectedUnitValuation 4 ≠ 0 := hWitness _ _ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : F, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : F, G = A ^ 8 - 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : F, P = (A ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : F, Q = (A ^ 4 + 1) / 2 := ⟨_, rfl⟩
  have hbe : octicDifference a = a 1 ^ 8 * G := by
    rw [hG, hA, octicDifference]
    field_simp
    try ring
  have hQP : Q = P + 1 := by rw [hQ, hP]; ring
  have hPQ : P * Q = G / 4 := by rw [hP, hQ, hG]; ring
  have hValLeX : scaledLambdaSquare D a = ratioWeightedLambdaSquare D a * (G / 4) := by
    rw [scaledLambdaSquare, ratioWeightedLambdaSquare, hbe]
    field_simp
    try ring
  have hLatticeProductFormula : scaledLambdaSquare D a * ratioWeightedLambdaSquare D a = (a 1 / a 3) ^ 8 * G * lam D a ^ 4 := by
    rw [hValLeX, ratioWeightedLambdaSquare]; ring
  have hLatticeProductFactor : scaledLambdaSquare D a * ratioWeightedLambdaSquare D a = P * ratioWeightedLambdaSquare D a * (Q * ratioWeightedLambdaSquare D a) := by
    rw [hValLeX, ← hPQ]; ring
  have hRatioCrit : ∀ w : Valuation F Γ, firstPairMaxRatio w a < 1 → w (a 0) = w (a 1) →
      firstPairMaxRatio w a = w (a 1 / a 3) ∧ pairMaxRatio w a = w (a 1 / a 3) ∧
        normalizedOcticDifference w a = w (a 1 / a 3) ^ 8 * w G ∧ w (a 2) = w (a 3) := by
    intro w hw hw01
    obtain ⟨hm, h23, hnA⟩ := second_pair_dominates_of_ratio_lt_one D w a hMatched7 hw
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [firstPairMaxRatio, hnA, hw01, max_self, Valuation.map_div]
    · rw [pairMaxRatio, hnA, h23, max_self, min_eq_left hm.le, hw01, max_self, Valuation.map_div]
    · rw [normalizedOcticDifference, hnA, hbe, Valuation.map_mul, Valuation.map_pow, Valuation.map_div, div_pow,
        mul_div_right_comm]
  have hw0 := hRatioCrit S.projectedUnitValuation hem hMaxNeZero2
  have hExcessNeZero : firstPairMaxRatio S.projectedUnitValuation a ≠ 0 := by rw [hw0.1]; exact hRatioNe2 _
  have hGEq : S.projectedUnitValuation G = S.projectedUnitValuation 4 := by
    have h := hOddNeZero
    rw [hw0.2.2.1, hw0.1] at h
    exact mul_left_cancel₀ (pow_ne_zero 8 (hRatioNe2 _)) (h.trans (mul_comm _ _))
  have hD := pair_values_and_minor_bound K F D S.projectedUnitValuation S.δ0 a h2 hMatched7 hem hBound (by
    rw [hOddNeZero, h4, sq, mul_assoc]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (mul_ne_zero hTwoSmall (pow_ne_zero 8 hExcessNeZero))) h2)
  have hLamNe5 : S.projectedUnitValuation (lam D a) = L := by
    have hs := hst.1
    rw [pairNormalizedMinorBound, hw0.2.1, ← hw0.1, ← hD.2.2.2.1, mul_div_cancel_right₀ _ hExcessNeZero] at hs
    exact hs
  have hNormalizedAux : S.projectedUnitValuation (ratioWeightedLambdaSquare D a) = X := by
    rw [h1, ratioWeightedLambdaSquare, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hLamNe5,
      ← hw0.1]
  have hLatticeNeZero : ratioWeightedLambdaSquare D a ≠ 0 := fun h => hX (by rw [← hNormalizedAux, h, Valuation.map_zero])
  have hLNeZero5 : L ≠ 0 := by
    rintro rfl
    apply hX
    rw [h1]
    simp
  have hDirCoordEq : ∀ d, S.w d (a 0) = S.w d (a 1) := by
    intro d
    have hGLt : S.projectedUnitValuation G < 1 := by rw [hGEq]; exact hFourLtOne2
    have hOcticLt2 : S.w d (A ^ 8 - 1) < 1 := by
      rw [← hG]
      exact (hdir d G 1 (by simpa using S.real2 1)).1 hGLt
    have hRatioValOne := valuation_one_of_eighth_sub_one_lt (S.w d) A hOcticLt2
    rw [hA, Valuation.map_div, div_eq_one_iff_eq (hWitness _ _ hAOneNeZero)] at hRatioValOne
    exact hRatioValOne
  have hDegEqAll : ∀ d, firstPairMaxRatio (S.w d) a = S.w d (a 1 / a 3) ∧ pairMaxRatio (S.w d) a = S.w d (a 1 / a 3) ∧
      normalizedOcticDifference (S.w d) a = S.w d (a 1 / a 3) ^ 8 * S.w d G ∧ S.w d (a 2) = S.w d (a 3) :=
    fun d => hRatioCrit (S.w d) (hDir d).2.1 (hDirCoordEq d)
  have hLamVal : ∀ d, S.w d (lam D a) = L := by
    intro d
    obtain ⟨κ, hκ⟩ := hst.2.2 hMaxNeZero2 hw0.2.2.2
    have hLamNeZero3 : S.projectedUnitValuation (lam D a) = S.projectedUnitValuation (algebraMap K F κ) := by
      rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ hκ]
    have hLamApprox : S.w d (lam D a - algebraMap K F κ) < S.w d (algebraMap K F κ) := by
      rw [hcon]
      exact (hdir d _ _ (S.real2 _)).1 hκ
    rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ hLamApprox,
      hcon, ← hLamNeZero3, hLamNe5]
  have hLatticeLtX : ∀ d, S.w d (ratioWeightedLambdaSquare D a) = S.projectedUnitValuation 2 * S.w d (a 1 / a 3) ^ 4 * L ^ 2 := by
    intro d
    rw [ratioWeightedLambdaSquare, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hTwoValEq,
      hLamVal]
  have hXFormula2 : X = S.projectedUnitValuation 2 * S.projectedUnitValuation (a 1 / a 3) ^ 4 * L ^ 2 := by
    rw [← hNormalizedAux, ratioWeightedLambdaSquare, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      hLamNe5]
  have hRatioGrow : ∀ d, X < S.w d (ratioWeightedLambdaSquare D a) → S.projectedUnitValuation (a 1 / a 3) < S.w d (a 1 / a 3) := by
    intro d hd
    by_contra hle
    push Not at hle
    have h' : S.w d (ratioWeightedLambdaSquare D a) ≤ X := by
      rw [hLatticeLtX, hXFormula2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le hle 4) zero_le) zero_le
    exact absurd hd (not_lt.2 h')
  have hEmOrderNeg : ∀ d, X < S.w d (ratioWeightedLambdaSquare D a) → secondaryOrder (firstPairMaxRatio (S.w d) a) < 0 := by
    intro d hd
    have h := hRatioGrow d hd
    rw [(hDegEqAll d).1]
    rcases (hlt _ _ (hRatioNe2 _) (hRatioNe2 _)).1 h with h' | h'
    · rw [S.size] at h'
      exact absurd h' (lt_irrefl _)
    · rw [S.real2] at h'
      exact h'.2
  obtain ⟨c, c', hConstLe, hWeighted⟩ := hc
  obtain ⟨remainder, hRemainder⟩ : ∃ remainder : F, remainder = scaledLambdaSquare D a * ratioWeightedLambdaSquare D a - algebraMap K F c' * ratioWeightedLambdaSquare D a +
      algebraMap K F c ^ 2 := ⟨_, rfl⟩
  rw [← hRemainder] at hWeighted
  have hXSqOrderZero : secondaryOrder (X ^ 2) = 0 := by simp [sq, (hmul X X hX hX).2, hOrderZero11]
  have hRemLt : ∀ d, S.w d remainder < X ^ 2 := fun d => (hdir d remainder _ hXSqOrderZero).1 hWeighted
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X ^ 2 := fun d => by
    rw [Valuation.map_pow, hcon, hConstLe]
  have hCSq : S.projectedUnitValuation (algebraMap K F c ^ 2) = X ^ 2 := by rw [Valuation.map_pow, hConstLe]
  have hBaseProductSq : S.projectedUnitValuation (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) = X ^ 2 := by
    rw [hValLeX, Valuation.map_mul, Valuation.map_mul, Valuation.map_div, hGEq, div_self hFourVal,
      mul_one, hNormalizedAux, sq]
  have hCLe : S.projectedUnitValuation (algebraMap K F c') ≤ X := by
    by_contra hgt
    push Not at hgt
    have e1 : algebraMap K F c' * ratioWeightedLambdaSquare D a = scaledLambdaSquare D a * ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2 - remainder := by
      rw [hRemainder]; ring
    have e2 : X ^ 2 < S.projectedUnitValuation (algebraMap K F c' * ratioWeightedLambdaSquare D a) := by
      rw [Valuation.map_mul, hNormalizedAux, sq]
      exact mul_lt_mul_of_pos_right hgt hXPos13
    have hValFactor : S.projectedUnitValuation (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2 - remainder) ≤ X ^ 2 :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le hBaseProductSq.le hCSq.le)) hWeighted.le)
    rw [e1] at e2
    exact absurd e2 (not_lt.2 hValFactor)
  have hExistsLarge : ∃ d, X < S.w d (ratioWeightedLambdaSquare D a) := by
    by_contra hno
    push Not at hno
    obtain ⟨ℓ, hℓ, hLatticeApprox⟩ := hres (ratioWeightedLambdaSquare D a) hLatticeNeZero (fun d => by rw [hNormalizedAux]; exact hno d)
    rw [hNormalizedAux] at hℓ hLatticeApprox
    have hMulLt : S.w d0 (a 1 / a 3) ^ 8 * S.w d0 G < S.projectedUnitValuation 4 * S.w d0 (a 1 / a 3) ^ 8 := by
      have h := hn
      unfold LocalConfiguration at h
      rwa [(hDegEqAll d0).2.2.1, (hDegEqAll d0).2.1, hFourEq] at h
    have hGQuarterLt : S.w d0 (G / 4) < 1 := by
      rw [Valuation.map_div, hFourEq]
      by_contra hControl4
      push Not at hControl4
      rw [le_div_iff₀ (zero_lt_iff.2 hFourVal), one_mul] at hControl4
      exact absurd hMulLt (not_lt.2 ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left hControl4 zero_le)))
    have hYNeZero5 : S.w d0 (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) < X ^ 2 := by
      rw [hValLeX, Valuation.map_mul, Valuation.map_mul, sq]
      calc S.w d0 (ratioWeightedLambdaSquare D a) * S.w d0 (G / 4) * S.w d0 (ratioWeightedLambdaSquare D a)
          ≤ X * S.w d0 (G / 4) * X := mul_le_mul' (mul_le_mul' (hno d0) le_rfl) (hno d0)
        _ < X * 1 * X := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hGQuarterLt hXPos13) hXPos13
        _ = X * X := by rw [mul_one]
    have hT : S.w d0 (algebraMap K F c' * ratioWeightedLambdaSquare D a - algebraMap K F c ^ 2) < X ^ 2 := by
      have e : algebraMap K F c' * ratioWeightedLambdaSquare D a - algebraMap K F c ^ 2 = scaledLambdaSquare D a * ratioWeightedLambdaSquare D a - remainder := by
        rw [hRemainder]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hYNeZero5 (hRemLt d0))
    have hCTermLt : S.w d0 (algebraMap K F c' * (ratioWeightedLambdaSquare D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, hcon, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCLe zero_le)
        (mul_lt_mul_of_pos_left ((hdir d0 _ X hOrderZero11).1 hLatticeApprox) hXPos13)
    have hm : S.projectedUnitValuation (algebraMap K F (c' * ℓ - c ^ 2)) < X ^ 2 := by
      rw [← hcon d0]
      have e : algebraMap K F (c' * ℓ - c ^ 2) = (algebraMap K F c' * ratioWeightedLambdaSquare D a -
          algebraMap K F c ^ 2) - algebraMap K F c' * (ratioWeightedLambdaSquare D a - algebraMap K F ℓ) := by
        simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT hCTermLt)
    have hShiftedProductLt : S.projectedUnitValuation (algebraMap K F c' * (ratioWeightedLambdaSquare D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCLe zero_le)
        (mul_lt_mul_of_pos_left hLatticeApprox hXPos13)
    have hProdLtSq : S.projectedUnitValuation (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) < X ^ 2 := by
      have e : scaledLambdaSquare D a * ratioWeightedLambdaSquare D a = algebraMap K F c' * (ratioWeightedLambdaSquare D a - algebraMap K F ℓ) +
          algebraMap K F (c' * ℓ - c ^ 2) + remainder := by
        rw [hRemainder]; simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hShiftedProductLt hm)) hWeighted)
    rw [hBaseProductSq] at hProdLtSq
    exact lt_irrefl _ hProdLtSq
  rcases eq_or_lt_of_le hCLe with hA' | hB'
  · left
    obtain ⟨d, hd⟩ := hExistsLarge
    have hCMul : S.w d (algebraMap K F c' * ratioWeightedLambdaSquare D a) = X * S.w d (ratioWeightedLambdaSquare D a) := by
      rw [Valuation.map_mul, hcon, hA']
    have hMaxLt3 : S.w d (algebraMap K F c ^ 2) < S.w d (algebraMap K F c' * ratioWeightedLambdaSquare D a) := by
      rw [hcd, hCMul, sq]
      exact mul_lt_mul_of_pos_left hd hXPos13
    have hRemLtDiff : S.w d remainder < S.w d (algebraMap K F c' * ratioWeightedLambdaSquare D a - algebraMap K F c ^ 2) := by
      rw [Valuation.map_sub_eq_of_lt_left _ hMaxLt3, hCMul]
      exact lt_trans (hRemLt d) (by rw [sq]; exact mul_lt_mul_of_pos_left hd hXPos13)
    have hDirProductEq : S.w d (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) = X * S.w d (ratioWeightedLambdaSquare D a) := by
      have e : scaledLambdaSquare D a * ratioWeightedLambdaSquare D a = remainder + (algebraMap K F c' * ratioWeightedLambdaSquare D a - algebraMap K F c ^ 2) := by
        rw [hRemainder]; ring
      rw [e, Valuation.map_add_eq_of_lt_right _ hRemLtDiff, Valuation.map_sub_eq_of_lt_left _ hMaxLt3,
        hCMul]
    have hDirLatticeNeZero : S.w d (ratioWeightedLambdaSquare D a) ≠ 0 := ne_of_gt (hXPos13.trans hd)
    have hDirFactorEqX : S.w d (scaledLambdaSquare D a) = X := by
      rw [Valuation.map_mul] at hDirProductEq
      exact mul_right_cancel₀ hDirLatticeNeZero hDirProductEq
    refine ⟨d, ⟨?_, hEmOrderNeg d hd⟩, hDirFactorEqX⟩
    unfold LocalConfiguration
    rw [(hDegEqAll d).2.2.1, (hDegEqAll d).2.1, hFourEq]
    have hq : S.w d (G / 4) < 1 := by
      by_contra hControl4
      push Not at hControl4
      have h' := le_mul_of_one_le_right (zero_le : (0 : Γ) ≤ S.w d (ratioWeightedLambdaSquare D a)) hControl4
      rw [← Valuation.map_mul, ← hValLeX, hDirFactorEqX] at h'
      exact absurd hd (not_lt.2 h')
    have hOcticLt2 : S.w d G < S.projectedUnitValuation 4 := by
      rw [← div_mul_cancel₀ G (show (4 : F) ≠ 0 by norm_num), Valuation.map_mul, hFourEq]
      exact mul_lt_of_lt_one_left (zero_lt_iff.2 hFourVal) hq
    rw [mul_comm (S.projectedUnitValuation 4)]
    exact mul_lt_mul_of_pos_left hOcticLt2 (zero_lt_iff.2 (pow_ne_zero 8 (hRatioNe2 _)))
  · right
    have hScaledLtX : ∀ d, S.w d (algebraMap K F c' * ratioWeightedLambdaSquare D a) < X ^ 2 := by
      intro d
      by_cases hc0 : c' = 0
      · rw [hc0, map_zero, zero_mul, Valuation.map_zero]
        exact zero_lt_iff.2 (pow_ne_zero 2 hX)
      have hne' : S.projectedUnitValuation (algebraMap K F c') ≠ 0 := hWitness _ _ ((map_ne_zero _).2 hc0)
      have hLatticeNe : S.w d (ratioWeightedLambdaSquare D a) ≠ 0 := hWitness _ _ hLatticeNeZero
      have hlg : size2 (S.projectedUnitValuation (algebraMap K F c')) < size2 X := by
        rcases (hlt _ _ hne' hX).1 hB' with h | h
        · exact h
        · rw [S.real2, hOrderZero11] at h
          exact absurd h.2 (lt_irrefl _)
      rw [Valuation.map_mul, hcon, sq]
      refine (hlt _ _ (mul_ne_zero hne' hLatticeNe) (mul_ne_zero hX hX)).2 (Or.inl ?_)
      rw [(hmul _ _ hne' hLatticeNe).1, (hmul _ _ hX hX).1, S.size, hNormalizedAux]
      linarith
    have hsB : ∀ d, S.w d (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : scaledLambdaSquare D a * ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2 = remainder + algebraMap K F c' * ratioWeightedLambdaSquare D a := by
        rw [hRemainder]; ring
      rw [e, ← sq]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hRemLt d) (hScaledLtX d))
    have hProdEqSq : ∀ d, S.w d (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) = X ^ 2 := by
      intro d
      have hs := hsB d
      rw [← sq] at hs
      rcases lt_trichotomy (S.w d (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a)) (X ^ 2) with h | h | h
      · have h' : S.w d (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) < S.w d (algebraMap K F c ^ 2) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ h', hcd] at hs
        exact absurd hs (lt_irrefl _)
      · exact h
      · have h' : S.w d (algebraMap K F c ^ 2) < S.w d (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ h'] at hs
        exact absurd (hs.trans h) (lt_irrefl _)
    have hRatioPowMulG : ∀ d, S.w d ((a 1 / a 3) ^ 8 * G) = S.projectedUnitValuation ((a 1 / a 3) ^ 8 * G) := by
      intro d
      have e1 : S.w d (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) = S.w d ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [hLatticeProductFormula, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, hLamVal]
      have e0 : S.projectedUnitValuation (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) = S.projectedUnitValuation ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [hLatticeProductFormula, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, hLamNe5]
      exact mul_right_cancel₀ (pow_ne_zero 4 hLNeZero5) (by rw [← e1, ← e0, hProdEqSq d, hBaseProductSq])
    have hOValEq : ∀ d, normalizedOcticDifference (S.w d) a = S.projectedUnitValuation ((a 1 / a 3) ^ 8 * G) := by
      intro d
      rw [(hDegEqAll d).2.2.1, ← Valuation.map_pow (S.w d), ← Valuation.map_mul (S.w d), hRatioPowMulG]
    have hLargeLattice : ∀ d, X < S.w d (ratioWeightedLambdaSquare D a) → IsContractedDirection S a d := by
      intro d hd
      refine ⟨?_, hEmOrderNeg d hd⟩
      unfold LocalConfiguration
      rw [hOValEq, Valuation.map_mul S.projectedUnitValuation, Valuation.map_pow S.projectedUnitValuation, hGEq, (hDegEqAll d).2.1, hFourEq,
        mul_comm (S.projectedUnitValuation 4)]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hRatioGrow d hd) zero_le (by norm_num))
        (zero_lt_iff.2 hFourVal)
    have hPQOne : S.projectedUnitValuation P = 1 ∧ S.projectedUnitValuation Q = 1 := by
      have hh := both_values_eq_two_of_diff_product S.projectedUnitValuation (A ^ 4 - 1) (A ^ 4 + 1) (by ring) (by
        rw [← Valuation.map_mul, ← h4, ← hGEq, hG]
        congr 1
        ring)
      refine ⟨?_, ?_⟩
      · rw [hP, Valuation.map_div, hh.1, div_self hTwoSmall]
      · rw [hQ, Valuation.map_div, hh.2, div_self hTwoSmall]
    have hPQuad : ∀ d, S.w d (P * ratioWeightedLambdaSquare D a * (P * ratioWeightedLambdaSquare D a) + P * ratioWeightedLambdaSquare D a * ratioWeightedLambdaSquare D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : P * ratioWeightedLambdaSquare D a * (P * ratioWeightedLambdaSquare D a) + P * ratioWeightedLambdaSquare D a * ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2 =
          scaledLambdaSquare D a * ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2 := by
        rw [hValLeX, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    have hQQuad : ∀ d, S.w d (Q * ratioWeightedLambdaSquare D a * (Q * ratioWeightedLambdaSquare D a) + Q * ratioWeightedLambdaSquare D a * -ratioWeightedLambdaSquare D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : Q * ratioWeightedLambdaSquare D a * (Q * ratioWeightedLambdaSquare D a) + Q * ratioWeightedLambdaSquare D a * -ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2 =
          scaledLambdaSquare D a * ratioWeightedLambdaSquare D a + algebraMap K F c ^ 2 := by
        rw [hValLeX, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    obtain ⟨d1, hPDir, hPDirSpec⟩ := exists_direction_both_gt_scale S X hX hOrderZero11 (P * ratioWeightedLambdaSquare D a) (ratioWeightedLambdaSquare D a) c hConstLe
      (by rw [Valuation.map_mul, hPQOne.1, one_mul, hNormalizedAux]) hPQuad hExistsLarge
    obtain ⟨d2, hQDir, hQBound2⟩ := exists_direction_both_gt_scale S X hX hOrderZero11 (Q * ratioWeightedLambdaSquare D a) (-ratioWeightedLambdaSquare D a) c hConstLe
      (by rw [Valuation.map_mul, hPQOne.2, one_mul, hNormalizedAux]) hQQuad
      (by
        obtain ⟨d, hd⟩ := hExistsLarge
        exact ⟨d, by rw [Valuation.map_neg]; exact hd⟩)
    rw [Valuation.map_neg] at hQDir
    refine ⟨⟨d1, d2, ?_, hLargeLattice d1 hPDir, hLargeLattice d2 hQDir⟩, fun d => by rw [hOValEq]; exact S.real2 _⟩
    intro h
    subst h
    have h' : X * X < S.w d1 (scaledLambdaSquare D a * ratioWeightedLambdaSquare D a) := by
      rw [hLatticeProductFactor, Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right hPDirSpec hXPos13)
        (mul_lt_mul_of_pos_left hQBound2 (hXPos13.trans hPDirSpec))
    rw [hProdEqSq d1, sq] at h'
    exact lt_irrefl _ h'

end ScaledEstimates

theorem contracted_flat_frame_reduction : Hypotheses2 ContractedFlatCase := by
  intro hTranslation5 _ _ K F _ _ _ _ _ D S a z X _ hMatched7 L d0 hFlat3 hst hem hNormNeZero4 hn
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -⟩ := ScaledEstimates.flat_direction_and_base_bounds K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn
  obtain ⟨h2, hRatioValEq, hBadPrimes2, hz2, hChartBound3, -⟩ := hdir d0
  have hR := (hTranslation5 K F (S.w d0) (S.δ d0) h2 (S.ap d0)).2
  have hb : primaryBoundSquared D (S.w d0) (S.δ d0) a ≤
      (S.w d0 2 * (firstPairMaxRatio (S.w d0) a * normalizedBracketSup D (S.w d0) a) ^ 2) ^ 2 := by
    by_contra hNotPrimaryLe
    have hChartLe4 : chartBoundSup D (S.w d0) (S.δ d0) a ≤ S.w d0 2 * X := by
      simpa only [secondaryBound, hNotPrimaryLe, ↓reduceIte] using hChartBound3
    obtain ⟨hlt, hProdLtX⟩ := ScaledEstimates.strict_bounds_of_large_primary K F D (S.w d0) (S.δ d0) a X h2 hMatched7 hRatioValEq hBadPrimes2 hn hFlat3.1
      hz2 hNotPrimaryLe hChartLe4
    exact (ne_of_lt hlt) (ScaledEstimates.chart_product_eq_of_large_primary K F D (S.w d0) (S.δ d0) a X h2 (S.ap d0) hR hMatched7 hRatioValEq hBadPrimes2 hn
      hz2 hNotPrimaryLe hProdLtX)
  have h1 := ScaledEstimates.flat_scale_eq_of_primary_bound K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn hb
  exact ⟨h1, ScaledEstimates.contracted_direction_alternatives K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn h1
    (ScaledEstimates.exists_quadratic_approx_constants K F D S a X L d0 hMatched7 hFlat3 hst hem hNormNeZero4 hn hTranslation5 h1)⟩

end ArithmeticCore.OcticBounds
