/- Reading edition
Factors the maximal pairwise combination through a kernel coefficient, shows normalized
combinations are units with residually equal values, and assembles these into the trace
congruence lifting statement.
-/

import P.Arithmetic.W.WronskMaximumStrictBounds
import P.Arithmetic.V.ValuationEdgeResidueConditions
import P.Arithmetic.V.ValuationComplexNormalization

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem div_sq_div_div_eq (X m N : Γ) (hm : m ≠ 0) (hN : N ≠ 0) : X / N ^ 2 / (m / N) = X / (m * N) := by
  have hmN : m / N ≠ 0 := div_ne_zero hm hN
  apply mul_right_cancel₀ (mul_ne_zero hm hN)
  rw [div_mul_cancel₀ X (mul_ne_zero hm hN)]
  rw [show m * N = m / N * N ^ 2 by rw [pow_two, ← mul_assoc, div_mul_cancel₀ m hN]]
  rw [← mul_assoc, div_mul_cancel₀ _ hmN, div_mul_cancel₀ X (pow_ne_zero 2 hN)]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem maxWronsk_eq_kernel_mul_max [CharZero F] {b : Fin 4 → F} (s : OcticBounds.NondegenerateSolution D b) (side : Bool)
    (hR : OcticBounds.IsAdmissibleBlock D v δ (OcticBounds.homogeneous_vanish_of_generic side b)) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (hSecondMax : v (b j) = max (v (b 2)) (v (b 3))) :
    maxMinorValuation D v b = OcticBounds.pairNormalizedMinorBound D v b * (max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3))) := by
  have hWitness : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness 0)) (le_max_left _ _))
  have hMaxNe13 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness 2)) (le_max_left _ _))
  have hN := maxValuation_eq_max_four v b
  have hMaxNeZero : maxCoordValuation v b ≠ 0 := by rw [hN]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hm1) (le_max_left _ _))
  have hMinNeZero : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 := by
    rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h] <;> assumption
  rw [OcticBounds.pairNormalizedMinorBound, normalized_max_eq_max_div_coord_sq, pairMaxRatio, div_sq_div_div_eq _ _ _ hMinNeZero hMaxNeZero, hN, min_mul_max, div_mul_cancel₀ _ (mul_ne_zero hm1 hMaxNe13)]

theorem normalizedWronsk_val_eq_one [CharZero F] {b : Fin 4 → F} (s : OcticBounds.NondegenerateSolution D b) (side : Bool)
    (hR : OcticBounds.IsAdmissibleBlock D v δ (OcticBounds.homogeneous_vanish_of_generic side b)) {basePoint46 : K} {L : Γ} (hL : OcticBounds.pairNormalizedMinorBound D v b = L)
    (hk : v (algebraMap K F basePoint46) = L) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (hSecondMax : v (b j) = max (v (b 2)) (v (b 3))) :
    v (normalizedDerivativeRatio D b basePoint46 i j) = 1 := by
  have hWitness : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := maxWronsk_eq_kernel_mul_max D v δ s side hR hi hj hmi hSecondMax
  have htop := (wronsk_max_attained_and_strict D v δ s side hR).1 i j hi hj hmi hSecondMax
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness 0)) (le_max_left _ _))
  have hMaxNe13 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness 2)) (le_max_left _ _))
  have hRatioNe15 : maxMinorValuation D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.exists_nondegenerate_index 0 1 (by decide)))) (minor_valuation_le_max D v b 0 1))
  have hDetNeZero : OcticBounds.pairNormalizedMinorBound D v b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hE; exact hRatioNe15 hE
  rw [normalizedDerivativeRatio, map_div₀, map_mul, map_mul, valuation_derivative_minor_swap D v b j i, htop, hE, hmi, hSecondMax, hk, ← hL,
    mul_comm (OcticBounds.pairNormalizedMinorBound D v b)]
  exact div_self (mul_ne_zero (mul_ne_zero hm1 hMaxNe13) hDetNeZero)


theorem normalizedWronsk_diff_lt_one [CharZero F] {b : Fin 4 → F} (s : OcticBounds.NondegenerateSolution D b) (side : Bool)
    (hR : OcticBounds.IsAdmissibleBlock D v δ (OcticBounds.homogeneous_vanish_of_generic side b)) {basePoint46 : K} {L : Γ} (hL : OcticBounds.pairNormalizedMinorBound D v b = L)
    (hk : v (algebraMap K F basePoint46) = L) {i j i' j' : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hi' : i' = 0 ∨ i' = 1) (hj' : j' = 2 ∨ j' = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (hSecondMax : v (b j) = max (v (b 2)) (v (b 3)))
    (hMaxZeroOne : v (b i') = max (v (b 0)) (v (b 1))) (hMaxTwoThree : v (b j') = max (v (b 2)) (v (b 3))) :
    v (normalizedDerivativeRatio D b basePoint46 i j - normalizedDerivativeRatio D b basePoint46 i' j') < 1 := by
  have hWitness : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := maxWronsk_eq_kernel_mul_max D v δ s side hR hi hj hmi hSecondMax
  rw [hL] at hE
  obtain ⟨-, hSideSpec, hSideAux⟩ := wronsk_max_attained_and_strict D v δ s side hR
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness 0)) (le_max_left _ _))
  have hMaxNe13 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hWitness 2)) (le_max_left _ _))
  have hRatioNe15 : maxMinorValuation D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.exists_nondegenerate_index 0 1 (by decide)))) (minor_valuation_le_max D v b 0 1))
  have hLNe7 : L ≠ 0 := by intro h0; rw [h0, zero_mul] at hE; exact hRatioNe15 hE
  have hAlgNeZero : algebraMap K F basePoint46 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hk; exact hLNe7 hk.symm
  have e : normalizedDerivativeRatio D b basePoint46 i j - normalizedDerivativeRatio D b basePoint46 i' j' =
      derivativeBracket D b i' i / (b i * b i' * algebraMap K F basePoint46) - derivativeBracket D b j' j / (b j * b j' * algebraMap K F basePoint46) := by
    have h1 := s.ne i
    have h2 := s.ne j
    have h3 := s.ne i'
    have h4 := s.ne j'
    simp only [normalizedDerivativeRatio, derivativeBracket]
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
  · by_cases hii : i' = i
    · rw [hii]; simp [derivativeBracket]
    have hp : v (derivativeBracket D b i' i) = v (derivativeBracket D b 0 1) := by
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · exact absurd rfl hii
      · exact valuation_derivative_minor_swap D v b 1 0
      · rfl
      · exact absurd rfl hii
    rw [map_div₀, map_mul, map_mul, hp, hmi, hMaxZeroOne, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm1 hm1) hLNe7))).2
    apply lt_of_mul_lt_mul_left_val (a := max (v (b 2)) (v (b 3)))
    calc max (v (b 2)) (v (b 3)) * v (derivativeBracket D b 0 1) < max (v (b 0)) (v (b 1)) * maxMinorValuation D v b := hSideSpec
      _ = max (v (b 2)) (v (b 3)) * (max (v (b 0)) (v (b 1)) * max (v (b 0)) (v (b 1)) * L) := by
        rw [hE]; ac_rfl
  · by_cases hJEq12 : j' = j
    · rw [hJEq12]; simp [derivativeBracket]
    have hp : v (derivativeBracket D b j' j) = v (derivativeBracket D b 2 3) := by
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl hJEq12
      · exact valuation_derivative_minor_swap D v b 3 2
      · rfl
      · exact absurd rfl hJEq12
    rw [map_div₀, map_mul, map_mul, hp, hSecondMax, hMaxTwoThree, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hMaxNe13 hMaxNe13) hLNe7))).2
    apply lt_of_mul_lt_mul_left_val (a := max (v (b 0)) (v (b 1)))
    calc max (v (b 0)) (v (b 1)) * v (derivativeBracket D b 2 3) < max (v (b 2)) (v (b 3)) * maxMinorValuation D v b := hSideAux
      _ = max (v (b 0)) (v (b 1)) * (max (v (b 2)) (v (b 3)) * max (v (b 2)) (v (b 3)) * L) := by
        rw [hE]; ac_rfl

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem dirValuation_const_eq_base (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  have n1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have hCValNeZero : S.projectedUnitValuation (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  apply le_antisymm
  · rw [le_iff_dim_lt_or_eq_and_order_ge2 n1 hCValNeZero]; exact Or.inr ⟨S.size d _, by rw [S.real2, S.const d c]⟩
  · rw [le_iff_dim_lt_or_eq_and_order_ge2 hCValNeZero n1]; exact Or.inr ⟨(S.size d _).symm, by rw [S.real2, S.const d c]⟩

theorem base_le_of_dir_max (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) {i : Fin 4} (k : Fin 4)
    (h : S.w d (b i) = max (S.w d (b k)) (S.w d (b i)) ∨ S.w d (b i) = max (S.w d (b i)) (S.w d (b k))) :
    S.projectedUnitValuation (b k) ≤ S.projectedUnitValuation (b i) := by
  apply base_indicator_le_of_direction_le2 S d
  rcases h with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end

theorem traceLifting_holds : Statement2.CommonUnitResidueForFlatStep := by
  intro K F _ _ _ _ _ _ D S b X L basePoint46 s hN _ hF hSt hk
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, -, hF0, hStable⟩ := hF
  obtain ⟨hLNe7, hStAux, -⟩ := hSt
  have hOrdEqL : ∀ d, S.w d (algebraMap K F basePoint46) = L := fun d => by rw [dirValuation_const_eq_base, hk]
  obtain ⟨⟨s0, hs0Spec, -⟩, -⟩ := hF0
  have hLocalSpec21 : ∀ d, ∃ sd, OcticBounds.IsAdmissibleBlock D (S.w d) (S.δ d) (OcticBounds.homogeneous_vanish_of_generic sd b) := fun d => by
    obtain ⟨⟨sd, hLocalSpec21, -⟩, -⟩ := hStable d
    exact ⟨sd, hLocalSpec21⟩
  have ex : ∀ w : Valuation F Γ, ∃ i j, (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧
      w (b i) = max (w (b 0)) (w (b 1)) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
    intro w
    obtain ⟨i, hi, hmi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ w (b i) = max (w (b 0)) (w (b 1)) := by
      rcases max_choice (w (b 0)) (w (b 1)) with h | h
      · exact ⟨0, Or.inl rfl, h.symm⟩
      · exact ⟨1, Or.inr rfl, h.symm⟩
    obtain ⟨j, hj, hSecondMax⟩ : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · exact ⟨2, Or.inl rfl, h.symm⟩
      · exact ⟨3, Or.inr rfl, h.symm⟩
    exact ⟨i, j, hi, hj, hmi, hSecondMax⟩
  have up : ∀ d i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → S.w d (b i) = max (S.w d (b 0)) (S.w d (b 1)) →
      S.w d (b j) = max (S.w d (b 2)) (S.w d (b 3)) →
      S.projectedUnitValuation (b i) = max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) ∧ S.projectedUnitValuation (b j) = max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) := by
    intro d i j hi hj hmi hSecondMax
    constructor
    · have a0 : S.projectedUnitValuation (b 0) ≤ S.projectedUnitValuation (b i) := base_indicator_le_of_direction_le2 S d (by rw [hmi]; exact le_max_left _ _)
      have a1 : S.projectedUnitValuation (b 1) ≤ S.projectedUnitValuation (b i) := base_indicator_le_of_direction_le2 S d (by rw [hmi]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a0 a1)
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have a2 : S.projectedUnitValuation (b 2) ≤ S.projectedUnitValuation (b j) := base_indicator_le_of_direction_le2 S d (by rw [hSecondMax]; exact le_max_left _ _)
      have a3 : S.projectedUnitValuation (b 3) ≤ S.projectedUnitValuation (b j) := base_indicator_le_of_direction_le2 S d (by rw [hSecondMax]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a2 a3)
      rcases hj with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  obtain ⟨i0, intToField, kernel, hj0, hCoeffNeZero, hjSpec⟩ := ex S.projectedUnitValuation
  have hBaseValOne : S.projectedUnitValuation (normalizedDerivativeRatio D b basePoint46 i0 intToField) = 1 := normalizedWronsk_val_eq_one D S.projectedUnitValuation S.δ0 s s0 hs0Spec hLNe7 hk kernel hj0 hCoeffNeZero hjSpec
  have hValLeOne : ∀ d, S.w d (normalizedDerivativeRatio D b basePoint46 i0 intToField) ≤ 1 := by
    intro d
    obtain ⟨i, j, hi, hj, hmi, hSecondMax⟩ := ex (S.w d)
    obtain ⟨sd, hR⟩ := hLocalSpec21 d
    obtain ⟨u1, hUnit36⟩ := up d i j hi hj hmi hSecondMax
    have h1 : S.w d (normalizedDerivativeRatio D b basePoint46 i j) = 1 := normalizedWronsk_val_eq_one D (S.w d) (S.δ d) s sd hR (hStAux d) (hOrdEqL d) hi hj hmi hSecondMax
    have h2 : S.w d (normalizedDerivativeRatio D b basePoint46 i0 intToField - normalizedDerivativeRatio D b basePoint46 i j) < 1 :=
      dir_lt_one_of_base_lt_one S d (normalizedWronsk_diff_lt_one D S.projectedUnitValuation S.δ0 s s0 hs0Spec hLNe7 hk kernel hj0 hi hj hCoeffNeZero hjSpec u1 hUnit36)
    calc S.w d (normalizedDerivativeRatio D b basePoint46 i0 intToField) = S.w d ((normalizedDerivativeRatio D b basePoint46 i0 intToField - normalizedDerivativeRatio D b basePoint46 i j) + normalizedDerivativeRatio D b basePoint46 i j) := by
          rw [sub_add_cancel]
      _ ≤ max (S.w d (normalizedDerivativeRatio D b basePoint46 i0 intToField - normalizedDerivativeRatio D b basePoint46 i j)) (S.w d (normalizedDerivativeRatio D b basePoint46 i j)) := (S.w d).map_add _ _
      _ ≤ 1 := max_le h2.le h1.le
  obtain ⟨c, hc⟩ := S.regular _ hValLeOne
  have hc1 : S.projectedUnitValuation (algebraMap K F c) = 1 := by
    have e2 : algebraMap K F c = normalizedDerivativeRatio D b basePoint46 i0 intToField - (normalizedDerivativeRatio D b basePoint46 i0 intToField - algebraMap K F c) := by ring
    rw [e2, Valuation.map_sub_eq_of_lt_left S.projectedUnitValuation (by rw [hBaseValOne]; exact hc), hBaseValOne]
  have hcNormOne : ‖c‖ = 1 := by
    have a := (hN c 1).1 (by rw [hc1, map_one, map_one])
    have b' := (hN 1 c).1 (by rw [hc1, map_one, map_one])
    simp at a b'
    exact le_antisymm a b'
  have hPairCond : HasMaximalPairResidue D b basePoint46 c S.projectedUnitValuation := by
    intro i j hi hj hmi hSecondMax
    have h2 := normalizedWronsk_diff_lt_one D S.projectedUnitValuation S.δ0 s s0 hs0Spec hLNe7 hk hi hj kernel hj0 hmi hSecondMax hCoeffNeZero hjSpec
    calc S.projectedUnitValuation (normalizedDerivativeRatio D b basePoint46 i j - algebraMap K F c)
        = S.projectedUnitValuation ((normalizedDerivativeRatio D b basePoint46 i j - normalizedDerivativeRatio D b basePoint46 i0 intToField) + (normalizedDerivativeRatio D b basePoint46 i0 intToField - algebraMap K F c)) := by ring_nf
      _ ≤ max _ _ := S.projectedUnitValuation.map_add _ _
      _ < 1 := max_lt h2 hc
  refine ⟨c, hcNormOne, hPairCond, fun d i j hi hj hmi hSecondMax => ?_⟩
  obtain ⟨u1, hUnit36⟩ := up d i j hi hj hmi hSecondMax
  exact dir_lt_one_of_base_lt_one S d (hPairCond i j hi hj u1 hUnit36)

end ArithmeticCore.GaussNorm
