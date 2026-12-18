/- Reading edition
Combines valuation estimates, logarithmic derivative identities and permutation arguments
to establish nonvanishing, permutation invariance and the submaximal pairing formula for
the quadrilateral radius.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical


namespace RadiusComparison

theorem coordinate_sup_ne_zero3 {F : Type} [Field F] (w : Valuation F Γ)
    (v : Fin 4 → F) (hWitness : ∀ k, v k ≠ 0) : supCoordValuation w v ≠ 0 := by
  have hle : w (v 0) ≤ supCoordValuation w v :=
    Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 0)
  intro h0
  rw [h0] at hle
  exact (w.ne_zero_iff.mpr (hWitness 0)) (le_antisymm hle zero_le)

theorem pair_weight_eq_log_deriv_product {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hD : D (v i / v j) ≠ 0) (hn : supCoordValuation w v ≠ 0) :
    pairValuationSup D w v ≠ 0 := by
  have hom : logDeriv2 D (v i / v j) ≠ 0 := div_ne_zero hD (div_ne_zero hi hj)
  have hp : pp D w v i j ≠ 0 :=
    div_ne_zero (w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hom)))
      (pow_ne_zero _ hn)
  have hle : pp D w v i j ≤ pairValuationSup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) hle)

theorem radius_term_ne_zero_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (hWitness : ∀ k, v k ≠ 0) (hValEq69 : v 0 + v 1 ≠ 0) (he : pairValuationSup D w v ≠ 0) : localValuationBound D w δ v ≠ 0 := by
  have hn := coordinate_sup_ne_zero3 w v hWitness
  have hpos : ∀ k, 0 < w (v k) := fun k => zero_lt_iff.mpr (w.ne_zero_iff.mpr (hWitness k))
  have hm : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≠ 0 :=
    ne_of_gt (lt_min (lt_of_lt_of_le (hpos 0) (le_max_left _ _))
      (lt_of_lt_of_le (hpos 2) (le_max_left _ _)))
  have hDegreeEq19 : pairMaxRatio w v ≠ 0 := div_ne_zero hm hn
  have hB : ((w (v 0 + v 1) / supCoordValuation w v) ^ 7 * pairValuationSup D w v ^ 2 / pairMaxRatio w v ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
      (w.ne_zero_iff.mpr hValEq69) hn)) (pow_ne_zero _ he)) (pow_ne_zero _ hDegreeEq19))
  have hle : ((w (v 0 + v 1) / supCoordValuation w v) ^ 7 * pairValuationSup D w v ^ 2 / pairMaxRatio w v ^ 5) ^ 7 ≤ localValuationBound D w δ v :=
    le_max_of_le_left (le_max_right _ _)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hB) hle)

theorem radius_ne_zero_of_matched {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : NondegenerateSolution D u)
    (hB : ∀ i j : Fin 3, pairValuationMax D w (permutePairing i u) < pairValuationSup D w u → pairValuationMax D w (permutePairing j u) < pairValuationSup D w u → i = j) :
    pairingGrowth D w δ u ≠ 0 ∧ (pairValuationMax D w u < pairValuationSup D w u → pairingGrowth D w δ u = localValuationBound D w δ u) := by
  obtain ⟨i, j, hij⟩ := hu.exists_nondegenerate_index
  have hNonzero := hu.ne
  have hu0 := coordinate_sup_ne_zero3 w u hNonzero
  have hep : pairValuationSup D w u ≠ 0 := pair_weight_eq_log_deriv_product D w u i j (hNonzero i) (hNonzero j) hij hu0
  have t0 : permutePairing 0 u = u := by
    funext k
    simp [permutePairing]
  refine ⟨?_, ?_⟩
  · unfold pairingGrowth
    split_ifs with hz
    · set c := hz.choose
      set σ := Equiv.swap (1 : Fin 4) c.succ
      have hσ : ∀ k, permutePairing c u (σ k) = u k := by
        intro k
        simp [permutePairing, σ]
      have hWitness : ∀ k, permutePairing c u k ≠ 0 := fun k => by
        simp only [permutePairing, Function.comp_apply]
        exact hNonzero _
      have h0 : permutePairing c u 0 = u 0 := by
        simp only [permutePairing, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero c).symm]
      have h1 : permutePairing c u 1 = u c.succ := by
        simp only [permutePairing, Function.comp_apply, Equiv.swap_apply_left]
      have hValEq69 : permutePairing c u 0 + permutePairing c u 1 ≠ 0 := by
        rw [h0, h1]
        exact hu.off 0 c.succ (Fin.succ_ne_zero c).symm
      have hScaledNeZero : pairValuationSup D w (permutePairing c u) ≠ 0 := by
        apply pair_weight_eq_log_deriv_product D w (permutePairing c u) (σ i) (σ j) (hWitness _) (hWitness _)
        · rw [hσ, hσ]
          exact hij
        · exact coordinate_sup_ne_zero3 w _ hWitness
      exact radius_term_ne_zero_of_nonzero D w δ (permutePairing c u) hWitness hValEq69 hScaledNeZero
    · exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hep) (le_max_left _ _)))
  · intro hn
    have hLt36 : pairValuationMax D w (permutePairing 0 u) < pairValuationSup D w u := by
      rw [t0]
      exact hn
    have hz : HasSubmaximalPairing D w u := ⟨0, hLt36⟩
    have hc : hz.choose = 0 := hB _ _ hz.choose_spec hLt36
    unfold pairingGrowth
    split_ifs
    rw [hc, t0]

theorem block_vector_div3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem coordinate_sup_comp_perm3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : supCoordValuation w (u ∘ σ) = supCoordValuation w u := by
  unfold supCoordValuation
  conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
  rfl

theorem pair_weight_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [coordinate_sup_comp_perm3]
  rfl

theorem pair_weight_eq_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4)
    (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u i j = w (u i * u j * (logDeriv2 D (u i) - logDeriv2 D (u j)) ^ 7) / supCoordValuation w u ^ 2 := by
  unfold pp
  rw [block_vector_div3 D _ _ hi hj]

theorem pair_weight_comm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  by_cases hj : u j = 0
  · simp [pp, hj]
  rw [pair_weight_eq_of_nonzero D w u i j hi hj, pair_weight_eq_of_nonzero D w u j i hj hi]
  congr 1
  rw [show u j * u i * (logDeriv2 D (u j) - logDeriv2 D (u i)) ^ 7 =
    -(u i * u j * (logDeriv2 D (u i) - logDeriv2 D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem pair_weight_self {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    pp D w u i i = 0 := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  · simp [pp, logDeriv2, div_self hi]

theorem pair_product_bound_of_max_bounds (firstVal secondVal2 thirdVal2 fourthVal rankA hRatio02 valRatio03 ratioOneThree ratioTwoThree : Γ)
    (h0 : firstVal ≠ 0) (h3 : fourthVal ≠ 0)
    (t1 : valRatio03 ≤ max rankA ratioOneThree) (t2 : valRatio03 ≤ max hRatio02 ratioTwoThree)
    (hPermFix2 : firstVal * valRatio03 ≤ max (secondVal2 * ratioOneThree) (thirdVal2 * ratioTwoThree)) (s0 : fourthVal * valRatio03 ≤ max (secondVal2 * rankA) (thirdVal2 * hRatio02))
    (hValEq69 : firstVal * secondVal2 * rankA ^ 7 < firstVal * fourthVal * valRatio03 ^ 7) (hThirdLtFourth : firstVal * thirdVal2 * hRatio02 ^ 7 < firstVal * fourthVal * valRatio03 ^ 7)
    (h13 : secondVal2 * fourthVal * ratioOneThree ^ 7 < firstVal * fourthVal * valRatio03 ^ 7) (h23 : thirdVal2 * fourthVal * ratioTwoThree ^ 7 < firstVal * fourthVal * valRatio03 ^ 7) :
    False := by
  have p0 : 0 < firstVal ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h0)
  have hPos71 : 0 < fourthVal ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h3)
  have e1 : secondVal2 < fourthVal ∨ secondVal2 < firstVal := by
    rcases le_max_iff.mp t1 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd hValEq69 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h13 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e2 : thirdVal2 < fourthVal ∨ thirdVal2 < firstVal := by
    rcases le_max_iff.mp t2 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd hThirdLtFourth (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h23 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e0 : firstVal < secondVal2 ∨ firstVal < thirdVal2 := by
    rcases le_max_iff.mp hPermFix2 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd h13 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc firstVal ^ 6 * (firstVal * fourthVal * valRatio03 ^ 7) = fourthVal * (firstVal * valRatio03) ^ 7 := by
            rw [mul_pow, pow_succ firstVal 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ fourthVal * (secondVal2 * ratioOneThree) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = secondVal2 ^ 6 * (secondVal2 * fourthVal * ratioOneThree ^ 7) := by
            rw [mul_pow, pow_succ secondVal2 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ firstVal ^ 6 * (secondVal2 * fourthVal * ratioOneThree ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h23 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc firstVal ^ 6 * (firstVal * fourthVal * valRatio03 ^ 7) = fourthVal * (firstVal * valRatio03) ^ 7 := by
            rw [mul_pow, pow_succ firstVal 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ fourthVal * (thirdVal2 * ratioTwoThree) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = thirdVal2 ^ 6 * (thirdVal2 * fourthVal * ratioTwoThree ^ 7) := by
            rw [mul_pow, pow_succ thirdVal2 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ firstVal ^ 6 * (thirdVal2 * fourthVal * ratioTwoThree ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  have hFourthCase2 : fourthVal < secondVal2 ∨ fourthVal < thirdVal2 := by
    rcases le_max_iff.mp s0 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd hValEq69 (not_lt.mpr ((mul_le_mul_iff_right₀ hPos71).mp ?_))
      calc fourthVal ^ 6 * (firstVal * fourthVal * valRatio03 ^ 7) = firstVal * (fourthVal * valRatio03) ^ 7 := by
            rw [mul_pow, pow_succ fourthVal 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ firstVal * (secondVal2 * rankA) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = secondVal2 ^ 6 * (firstVal * secondVal2 * rankA ^ 7) := by
            rw [mul_pow, pow_succ secondVal2 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ fourthVal ^ 6 * (firstVal * secondVal2 * rankA ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd hThirdLtFourth (not_lt.mpr ((mul_le_mul_iff_right₀ hPos71).mp ?_))
      calc fourthVal ^ 6 * (firstVal * fourthVal * valRatio03 ^ 7) = firstVal * (fourthVal * valRatio03) ^ 7 := by
            rw [mul_pow, pow_succ fourthVal 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ firstVal * (thirdVal2 * hRatio02) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = thirdVal2 ^ 6 * (firstVal * thirdVal2 * hRatio02 ^ 7) := by
            rw [mul_pow, pow_succ thirdVal2 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ fourthVal ^ 6 * (firstVal * thirdVal2 * hRatio02 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  rcases e0 with a | a <;> rcases e1 with b | b <;> rcases e2 with c | c <;>
    rcases hFourthCase2 with d | d <;> order

theorem pairing_value_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (k : Fin 3) :
    pairValuationMax D w (permutePairing k u) = max (pp D w u (swap 1 k.succ 0) (swap 1 k.succ 1))
      (pp D w u (swap 1 k.succ 2) (swap 1 k.succ 3)) := by
  unfold pairValuationMax permutePairing
  rw [pair_weight_comp_perm, pair_weight_comp_perm]

theorem pairing_bound_of_matched {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (a b c d : Fin 4)
    (h1 : pp D w u a b < pp D w u a d) (h2 : pp D w u a c < pp D w u a d)
    (h3 : pp D w u b d < pp D w u a d) (h4 : pp D w u c d < pp D w u a d)
    (hs : u a + u b + u c + u d = 0) : False := by
  have hNonzero := hu.ne
  have hN : 0 < supCoordValuation w u ^ 2 := by
    refine zero_lt_iff.mpr (pow_ne_zero _ fun h => hNonzero a ?_)
    have hle : w (u a) ≤ supCoordValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ a)
    rw [h] at hle
    exact (Valuation.zero_iff w).mp (le_antisymm hle zero_le)
  have q : ∀ i j, pp D w u i j =
      w (u i) * w (u j) * w (logDeriv2 D (u i) - logDeriv2 D (u j)) ^ 7 / supCoordValuation w u ^ 2 := fun i j => by
    rw [pair_weight_eq_of_nonzero D w u i j (hNonzero i) (hNonzero j)]
    simp only [map_mul, map_pow]
  rw [q, q, div_lt_div_iff_of_pos_right hN] at h1 h2 h3 h4
  have hx : ∀ i, D (u i) = u i * logDeriv2 D (u i) := fun i => by
    unfold logDeriv2
    field_simp [hNonzero i]
  have hD : u a * logDeriv2 D (u a) + u b * logDeriv2 D (u b) + u c * logDeriv2 D (u c) + u d * logDeriv2 D (u d) = 0 := by
    rw [← hx, ← hx, ← hx, ← hx, ← map_add, ← map_add, ← map_add, hs, map_zero]
  have t1 : w (logDeriv2 D (u a) - logDeriv2 D (u d)) ≤
      max (w (logDeriv2 D (u a) - logDeriv2 D (u b))) (w (logDeriv2 D (u b) - logDeriv2 D (u d))) := by
    rw [show logDeriv2 D (u a) - logDeriv2 D (u d) = (logDeriv2 D (u a) - logDeriv2 D (u b)) + (logDeriv2 D (u b) - logDeriv2 D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have t2 : w (logDeriv2 D (u a) - logDeriv2 D (u d)) ≤
      max (w (logDeriv2 D (u a) - logDeriv2 D (u c))) (w (logDeriv2 D (u c) - logDeriv2 D (u d))) := by
    rw [show logDeriv2 D (u a) - logDeriv2 D (u d) = (logDeriv2 D (u a) - logDeriv2 D (u c)) + (logDeriv2 D (u c) - logDeriv2 D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have hPermFix2 : w (u a) * w (logDeriv2 D (u a) - logDeriv2 D (u d)) ≤
      max (w (u b) * w (logDeriv2 D (u b) - logDeriv2 D (u d))) (w (u c) * w (logDeriv2 D (u c) - logDeriv2 D (u d))) := by
    have e : u a * (logDeriv2 D (u a) - logDeriv2 D (u d)) =
        -(u b * (logDeriv2 D (u b) - logDeriv2 D (u d))) + -(u c * (logDeriv2 D (u c) - logDeriv2 D (u d))) := by
      linear_combination hD - logDeriv2 D (u d) * hs
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  have s0 : w (u d) * w (logDeriv2 D (u a) - logDeriv2 D (u d)) ≤
      max (w (u b) * w (logDeriv2 D (u a) - logDeriv2 D (u b))) (w (u c) * w (logDeriv2 D (u a) - logDeriv2 D (u c))) := by
    have e : u d * (logDeriv2 D (u a) - logDeriv2 D (u d)) =
        -(u b * (logDeriv2 D (u a) - logDeriv2 D (u b))) + -(u c * (logDeriv2 D (u a) - logDeriv2 D (u c))) := by
      linear_combination logDeriv2 D (u a) * hs - hD
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  exact pair_product_bound_of_max_bounds (w (u a)) (w (u b)) (w (u c)) (w (u d)) _ _ _ _ _
    ((Valuation.ne_zero_iff w).mpr (hNonzero a)) ((Valuation.ne_zero_iff w).mpr (hNonzero d))
    t1 t2 hPermFix2 s0 h1 h2 h3 h4

theorem cross_pair_bound_of_matched {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (a b c d : Fin 4)
    (hAll14 : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) (hs : u a + u b + u c + u d = 0)
    (c1 c2 : Fin 4) (h1 : pp D w u a c < pp D w u c1 c2) (h2 : pp D w u a d < pp D w u c1 c2)
    (h3 : pp D w u b c < pp D w u c1 c2) (h4 : pp D w u b d < pp D w u c1 c2) : False := by
  rcases hAll14 c1 with e | e | e | e <;> rcases hAll14 c2 with e' | e' | e' | e' <;>
    rw [e, e'] at h1 h2 h3 h4 <;>
    first
      | (rw [pair_weight_self] at h1; exact absurd h1 (not_lt.mpr zero_le))
      | exact absurd h1 (lt_irrefl _)
      | exact absurd h2 (lt_irrefl _)
      | exact absurd h3 (lt_irrefl _)
      | exact absurd h4 (lt_irrefl _)
      | exact absurd h1 (by rw [pair_weight_comm D w u]; exact lt_irrefl _)
      | exact absurd h2 (by rw [pair_weight_comm D w u]; exact lt_irrefl _)
      | exact absurd h3 (by rw [pair_weight_comm D w u]; exact lt_irrefl _)
      | exact absurd h4 (by rw [pair_weight_comm D w u]; exact lt_irrefl _)
      | exact pairing_bound_of_matched D w u hu a c d b h1 h2 (by rw [pair_weight_comm D w u c b]; exact h3)
          (by rw [pair_weight_comm D w u d b]; exact h4) (by linear_combination hs)
      | exact pairing_bound_of_matched D w u hu b c d a h3 h4 (by rw [pair_weight_comm D w u c a]; exact h1)
          (by rw [pair_weight_comm D w u d a]; exact h2) (by linear_combination hs)
      | exact pairing_bound_of_matched D w u hu c a b d (by rw [pair_weight_comm D w u c a]; exact h1)
          (by rw [pair_weight_comm D w u c b]; exact h3) h2 h4 (by linear_combination hs)
      | exact pairing_bound_of_matched D w u hu d a b c (by rw [pair_weight_comm D w u d a]; exact h2)
          (by rw [pair_weight_comm D w u d b]; exact h4) h1 h3 (by linear_combination hs)

theorem pairing_sup_ne_zero {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (i j : Fin 3)
    (hi : pairValuationMax D w (permutePairing i u) < pairValuationSup D w u) (hj : pairValuationMax D w (permutePairing j u) < pairValuationSup D w u) : i = j := by
  by_contra hij
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : pairValuationSup D w u = pp D w u c.1 c.2 := hc
  rw [hep, pairing_value_reindex, max_lt_iff] at hi hj
  obtain ⟨hi1, hIRight⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Equiv.swap_apply_def] at hi1 hIRight hj1 hj2
  · exact cross_pair_bound_of_matched D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [pair_weight_comm D w u 3 2]; exact hIRight)
      (by rw [pair_weight_comm D w u 3 1]; exact hj2)
  · exact cross_pair_bound_of_matched D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      hj2
      hIRight
  · exact cross_pair_bound_of_matched D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [pair_weight_comm D w u 3 2]; exact hj2)
      (by rw [pair_weight_comm D w u 3 1]; exact hIRight)
  · exact cross_pair_bound_of_matched D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [pair_weight_comm D w u 1 2]; exact hj2)
      hIRight
  · exact cross_pair_bound_of_matched D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      hIRight
      hj2
  · exact cross_pair_bound_of_matched D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [pair_weight_comm D w u 1 2]; exact hIRight)
      hj2

theorem block_vector_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  by_cases hg : g = 0
  · simp [logDeriv2, hg]
  · unfold logDeriv2
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pair_weight_swap2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w u i j = ArithmeticCore.DiophantineExamples.pp D w u j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], block_vector_inv, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem valuation_sup_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : ArithmeticCore.ValuationComplexes.supCoordValuation w (u ∘ σ) = ArithmeticCore.ValuationComplexes.supCoordValuation w u := by
  unfold ArithmeticCore.ValuationComplexes.supCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem pair_weight_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : ArithmeticCore.DiophantineExamples.pp D w (u ∘ σ) i j = ArithmeticCore.DiophantineExamples.pp D w u (σ i) (σ j) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [valuation_sup_comp_perm]
  rfl

theorem pairing_sup_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  simp only [pair_weight_reindex]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

def SamePairing (a b c d a' b' c' d' : Fin 4) : Prop :=
  (((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧ ((c = c' ∧ d = d') ∨ (c = d' ∧ d = c'))) ∨
  (((a = c' ∧ b = d') ∨ (a = d' ∧ b = c')) ∧ ((c = a' ∧ d = b') ∨ (c = b' ∧ d = a')))

theorem pairing_value_eq_of_same_pairing {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (a b c d a' b' c' d' : Fin 4)
    (h : SamePairing a b c d a' b' c' d') :
    max (ArithmeticCore.DiophantineExamples.pp D w u a b) (ArithmeticCore.DiophantineExamples.pp D w u c d) =
      max (ArithmeticCore.DiophantineExamples.pp D w u a' b') (ArithmeticCore.DiophantineExamples.pp D w u c' d') := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [pair_weight_swap2 D w u, max_comm]

theorem exists_equivalent_standard_pairing : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i : Fin 3, ∃ j : Fin 3, SamePairing
      (![a, b, c, d] (Equiv.swap 1 i.succ 0)) (![a, b, c, d] (Equiv.swap 1 i.succ 1))
      (![a, b, c, d] (Equiv.swap 1 i.succ 2)) (![a, b, c, d] (Equiv.swap 1 i.succ 3))
      (Equiv.swap 1 j.succ 0) (Equiv.swap 1 j.succ 1) (Equiv.swap 1 j.succ 2)
      (Equiv.swap 1 j.succ 3) := by
  unfold SamePairing
  decide

theorem permuted_pairing_eq_standard {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i : Fin 3) : ∃ j : Fin 3,
      ArithmeticCore.DiophantineExamples.pairValuationMax D w (ArithmeticCore.ValuationComplexes.permutePairing i (u ∘ σ)) =
        ArithmeticCore.DiophantineExamples.pairValuationMax D w (ArithmeticCore.ValuationComplexes.permutePairing j u) := by
  have hf : (σ : Fin 4 → Fin 4) = ![σ 0, σ 1, σ 2, σ 3] := by
    funext k
    fin_cases k <;> rfl
  have hd : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l h => σ.injective.ne h
  obtain ⟨j, hj⟩ := exists_equivalent_standard_pairing (σ 0) (σ 1) (σ 2) (σ 3) (hd 0 1 (by decide))
    (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
    (hd 2 3 (by decide)) i
  refine ⟨j, ?_⟩
  rw [← hf] at hj
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax ArithmeticCore.ValuationComplexes.permutePairing
  rw [pair_weight_reindex D w (u ∘ σ) (Equiv.swap 1 i.succ) 0 1,
    pair_weight_reindex D w (u ∘ σ) (Equiv.swap 1 i.succ) 2 3, pair_weight_reindex D w u σ,
    pair_weight_reindex D w u σ, pair_weight_reindex D w u (Equiv.swap 1 j.succ) 0 1,
    pair_weight_reindex D w u (Equiv.swap 1 j.succ) 2 3]
  exact pairing_value_eq_of_same_pairing D w u _ _ _ _ _ _ _ _ hj

theorem submaximal_pairing_comp_perm {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    pairValuationSup D w (u ∘ σ) = pairValuationSup D w u ∧ (HasSubmaximalPairing D w (u ∘ σ) ↔ HasSubmaximalPairing D w u) ∧ (NondegenerateSolution D u → NondegenerateSolution D (u ∘ σ)) := by
  refine ⟨pairing_sup_comp_perm D w u σ, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := permuted_pairing_eq_standard D w u σ i
      refine ⟨j, ?_⟩
      rw [← hj, ← pairing_sup_comp_perm D w u σ]
      exact hi
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := permuted_pairing_eq_standard D w (u ∘ σ) σ⁻¹ i
      have hCompInv : (u ∘ σ) ∘ ⇑σ⁻¹ = u := by
        funext k
        simp
      rw [hCompInv] at hj
      refine ⟨j, ?_⟩
      rw [← hj, pairing_sup_comp_perm D w u σ]
      exact hi
  · intro hu
    refine ⟨?_, fun i => hu.ne (σ i), fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij), ?_⟩
    · rw [← hu.eq]
      exact Equiv.sum_comp σ u
    · obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
      exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem symbol_eq_log_deriv_expression {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * logDeriv2 D h - δ h / h * logDeriv2 D g := by
  unfold symbol logDeriv2
  field_simp

theorem block_vector_div_eq_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem normalized_product_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem valuation_half_le_one {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])


theorem rank_index_product_error_le {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (halfSymbol D δ (a / c) (b / c) - halfSymbol D δ (b / a) (c / a)) ≤
      max (w (logDeriv2 D (a / b))) (max (w (logDeriv2 D (b / c))) (w (logDeriv2 D (c / a)))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have E : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 :=
    fun g h hg hh => normalized_product_error_le w δ hap g h hg hh
  have e1 := E (a / c) c (div_ne_zero ha hc) hc
  have e2 := E (b / c) c (div_ne_zero hb hc) hc
  have hFourthCase2 := E (b / a) a (div_ne_zero hb ha) ha
  have hErrDef := E (c / a) a (div_ne_zero hc ha) ha
  have hCancel9 : a / c * c = a := by field_simp
  have hCancelB3 : b / c * c = b := by field_simp
  have hFieldIdent : b / a * a = b := by field_simp
  have hDivMul : c / a * a = c := by field_simp
  rw [hCancel9] at e1
  rw [hCancelB3] at e2
  rw [hFieldIdent] at hFourthCase2
  rw [hDivMul] at hErrDef
  obtain ⟨diffTerm, hDiffEq13, e1⟩ : ∃ x, x = δ a / a - δ (a / c) / (a / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e1⟩
  obtain ⟨E2, hHalfLe5, e2⟩ : ∃ x, x = δ b / b - δ (b / c) / (b / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e2⟩
  obtain ⟨errB3, hErrDef2, hFourthCase2⟩ : ∃ x, x = δ b / b - δ (b / a) / (b / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, hFourthCase2⟩
  obtain ⟨errorTerm, hErrorEq, hErrDef⟩ : ∃ x, x = δ c / c - δ (c / a) / (c / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, hErrDef⟩
  have key : halfSymbol D δ (a / c) (b / c) - halfSymbol D δ (b / a) (c / a) =
      -diffTerm / 2 * logDeriv2 D (b / c) + (errB3 - E2) / 2 * logDeriv2 D (c / a) + errorTerm / 2 * logDeriv2 D (a / b) := by
    unfold halfSymbol
    rw [symbol_eq_log_deriv_expression D δ _ _ (div_ne_zero ha hc) (div_ne_zero hb hc),
      symbol_eq_log_deriv_expression D δ _ _ (div_ne_zero hb ha) (div_ne_zero hc ha),
      block_vector_div_eq_sub D a c ha hc, block_vector_div_eq_sub D b c hb hc,
      block_vector_div_eq_sub D b a hb ha, block_vector_div_eq_sub D c a hc ha,
      block_vector_div_eq_sub D a b ha hb, hDiffEq13, hHalfLe5, hErrDef2, hErrorEq]
    ring
  have hb1 : w (-diffTerm / 2) ≤ 1 := by
    rw [neg_div, Valuation.map_neg]
    exact valuation_half_le_one w diffTerm e1
  have hb2 : w ((errB3 - E2) / 2) ≤ 1 :=
    valuation_half_le_one w _ ((Valuation.map_sub w _ _).trans (max_le hFourthCase2 e2))
  have hBoundLe20 : w (errorTerm / 2) ≤ 1 := valuation_half_le_one w errorTerm hErrDef
  rw [key]
  refine (Valuation.map_add w _ _).trans
    (max_le ((Valuation.map_add w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb1).trans (le_max_of_le_right (le_max_left _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb2).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hBoundLe20).trans (le_max_left _ _)

theorem max_scaled_pow_seven_eq (E A B X Y m : Γ) (hX : X ≤ max Y m) (hY : Y ≤ max X m)
    (hm : A * m ^ 7 / B ≤ E) : max E (A * X ^ 7 / B) = max E (A * Y ^ 7 / B) := by
  have mono : ∀ s t : Γ, s ≤ t → A * s ^ 7 / B ≤ A * t ^ 7 / B := by
    intro s t h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl
  have key : ∀ s t : Γ, s ≤ max t m → A * s ^ 7 / B ≤ max E (A * t ^ 7 / B) := by
    intro s t h
    have h' := mono _ _ h
    rcases max_choice t m with hc | hc <;> rw [hc] at h'
    · exact le_trans h' (le_max_right _ _)
    · exact le_trans h' (le_trans hm (le_max_left _ _))
  exact le_antisymm (max_le (le_max_left _ _) (key X Y hX)) (max_le (le_max_left _ _) (key Y X hY))

theorem rank_index_antisymm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  unfold ArithmeticCore.DiophantineExamples.halfSymbol ArithmeticCore.ValuationComplexes.symbol
  ring

theorem coordinate_max_perm2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : supCoordValuation w (u ∘ π) = supCoordValuation w u := by
  unfold ArithmeticCore.ValuationComplexes.supCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem rank_term_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : normalizedRankWeight D w δ (u ∘ π) =
      w ((∏ i, u i) * halfSymbol D δ (u (π 1) / u (π 3)) (u (π 2) / u (π 3)) ^ 7) / supCoordValuation w u ^ 4 := by
  unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight
  rw [coordinate_max_perm2]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp π u]

theorem pair_weight_bound_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4) (hab : a ≠ b) :
    w (∏ i, u i) * w (logDeriv2 D (u a / u b)) ^ 7 / supCoordValuation w u ^ 4 ≤ pairValuationSup D w u := by
  have hle : ∀ i, w (u i) ≤ supCoordValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : supCoordValuation w u ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hu 0 ((Valuation.zero_iff w).mp (le_antisymm h0 zero_le))
  have hP : w (∏ i, u i) ≤ w (u a) * w (u b) * supCoordValuation w u ^ 2 := by
    rw [map_prod]
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w (u i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => w (u i)) hb, ← mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hc : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => hle i
  calc w (∏ i, u i) * w (logDeriv2 D (u a / u b)) ^ 7 / supCoordValuation w u ^ 4
      ≤ w (u a) * w (u b) * supCoordValuation w u ^ 2 * w (logDeriv2 D (u a / u b)) ^ 7 / supCoordValuation w u ^ 4 := by
        rw [div_eq_mul_inv _ (supCoordValuation w u ^ 4), div_eq_mul_inv _ (supCoordValuation w u ^ 4)]
        exact mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl
    _ = supCoordValuation w u ^ 2 * (w (u a) * w (u b) * w (logDeriv2 D (u a / u b)) ^ 7) /
        (supCoordValuation w u ^ 2 * supCoordValuation w u ^ 2) := by
        rw [← pow_add]
        ac_rfl
    _ = pp D w u a b := by
        rw [mul_div_mul_left _ _ (pow_ne_zero 2 hN)]
        unfold ArithmeticCore.DiophantineExamples.pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ pairValuationSup D w u := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (a, b))

theorem triple_eq_of_swap_invariance {α : Type} (G : Fin 4 → Fin 4 → Fin 4 → α)
    (h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c)
    (h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a)
    (a b c m : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hmNeA : m ≠ a) (hmb : m ≠ b)
    (hmNeC : m ≠ c) : G a b c = G (m + 1) (m + 2) (m + 3) := by
  have hPermFix2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c a b := fun a b c x y z =>
    (h2 a b c x y z).trans (h2 b c a y (Ne.symm z) (Ne.symm x))
  have hSwapLast : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G a c b := fun a b c x y z =>
    (hPermFix2 a b c x y z).trans (h1 c a b (Ne.symm z) x (Ne.symm y))
  have hSwapOuter : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c b a := fun a b c x y z =>
    (h2 a b c x y z).trans (h1 b c a y (Ne.symm z) (Ne.symm x))
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;>
    first
    | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
    | exact absurd rfl hmNeA | exact absurd rfl hmb | exact absurd rfl hmNeC
    | rfl
    | exact h1 _ _ _ (by decide) (by decide) (by decide)
    | exact h2 _ _ _ (by decide) (by decide) (by decide)
    | exact hPermFix2 _ _ _ (by decide) (by decide) (by decide)
    | exact hSwapLast _ _ _ (by decide) (by decide) (by decide)
    | exact hSwapOuter _ _ _ (by decide) (by decide) (by decide)

theorem rank_sup_perm_invariant {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → w (halfSymbol D δ (a / c) (b / c) - halfSymbol D δ (b / a) (c / a)) ≤
      max (w (logDeriv2 D (a / b))) (max (w (logDeriv2 D (b / c))) (w (logDeriv2 D (c / a)))))
    (hu : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) (hep : pairValuationSup D w (u ∘ σ) = pairValuationSup D w u)
    (hz : ¬ HasSubmaximalPairing D w u) (hz' : ¬ HasSubmaximalPairing D w (u ∘ σ)) : pairingGrowth D w δ (u ∘ σ) = pairingGrowth D w δ u := by
  have hNonzero := hu.ne
  let G : Fin 4 → Fin 4 → Fin 4 → Γ := fun a b c =>
    max (pairValuationSup D w u) (w ((∏ i, u i) * halfSymbol D δ (u a / u c) (u b / u c) ^ 7) / supCoordValuation w u ^ 4)
  have h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c := by
    intro a b c _ _ _
    simp only [G]
    rw [rank_index_antisymm D δ (u a / u c),
      show ∀ x y : F, x * (-y) ^ 7 = -(x * y ^ 7) from fun x y => by ring, Valuation.map_neg]
  have h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a := by
    intro a b c hab hbc hac
    simp only [G]
    have hd := hD (u a) (u b) (u c) (hNonzero a) (hNonzero b) (hNonzero c)
    simp only [map_mul, map_pow]
    apply max_scaled_pow_seven_eq
    · calc w (halfSymbol D δ (u a / u c) (u b / u c))
          = w (halfSymbol D δ (u b / u a) (u c / u a) +
            (halfSymbol D δ (u a / u c) (u b / u c) - halfSymbol D δ (u b / u a) (u c / u a))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl hd
    · calc w (halfSymbol D δ (u b / u a) (u c / u a))
          = w (halfSymbol D δ (u a / u c) (u b / u c) +
            (halfSymbol D δ (u b / u a) (u c / u a) - halfSymbol D δ (u a / u c) (u b / u c))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl (by rw [Valuation.map_sub_swap]; exact hd)
    · rcases max_choice (w (logDeriv2 D (u a / u b))) (max (w (logDeriv2 D (u b / u c))) (w (logDeriv2 D (u c / u a))))
        with hc | hc <;> rw [hc]
      · exact pair_weight_bound_of_nonzero D w u hNonzero a b hab
      · rcases max_choice (w (logDeriv2 D (u b / u c))) (w (logDeriv2 D (u c / u a))) with hc' | hc' <;> rw [hc']
        · exact pair_weight_bound_of_nonzero D w u hNonzero b c hbc
        · exact pair_weight_bound_of_nonzero D w u hNonzero c a (Ne.symm hac)
  have hG : ∀ π : Equiv.Perm (Fin 4),
      max (pairValuationSup D w u) (normalizedRankWeight D w δ (u ∘ π)) = G (π 0 + 1) (π 0 + 2) (π 0 + 3) := by
    intro π
    rw [rank_term_comp_perm]
    exact triple_eq_of_swap_invariance G h1 h2 (π 1) (π 2) (π 3) (π 0) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have hK : ∀ π ρ : Equiv.Perm (Fin 4), π 0 = ρ 0 →
      max (pairValuationSup D w u) (normalizedRankWeight D w δ (u ∘ π)) = max (pairValuationSup D w u) (normalizedRankWeight D w δ (u ∘ ρ)) := by
    intro π ρ h
    rw [hG π, hG ρ, h]
  have hle : ∀ σ₁ σ₂ : Equiv.Perm (Fin 4),
      max (pairValuationSup D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)) ≤
        max (pairValuationSup D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k)) := by
    intro σ₁ σ₂
    refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    calc normalizedRankWeight D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)
        ≤ max (pairValuationSup D w u) (normalizedRankWeight D w δ (u ∘ ⇑(σ₁ * Equiv.swap 0 k))) := le_max_right _ _
      _ = max (pairValuationSup D w u) (normalizedRankWeight D w δ (u ∘ ⇑(σ₂ * Equiv.swap 0 (σ₂.symm (σ₁ k))))) :=
          hK _ _ (by simp [Equiv.Perm.mul_apply])
      _ ≤ _ := max_le_max le_rfl
          (Finset.le_sup (f := fun k => normalizedRankWeight D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k))
            (Finset.mem_univ (σ₂.symm (σ₁ k))))
  unfold ArithmeticCore.DiophantineExamples.pairingGrowth
  rw [dite_eq_right_of_eq_false (eq_false hz'), dite_eq_right_of_eq_false (eq_false hz), hep]
  congr 1
  exact le_antisymm (hle σ 1) (hle 1 σ)

theorem pairing_value_swap_first {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  have hinv : v j / v i = (v i / v j)⁻¹ := by rw [inv_div]
  have hom : ∀ x : F, logDeriv2 D x⁻¹ = -logDeriv2 D x := by
    intro x
    by_cases hx : x = 0
    · simp [logDeriv2, hx]
    · unfold logDeriv2
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
  rw [hinv, hom]
  have hneg : v j * v i * (-logDeriv2 D (v i / v j)) ^ 7 = -(v i * v j * logDeriv2 D (v i / v j) ^ 7) := by ring
  rw [hneg, Valuation.map_neg]

theorem coordinate_sup_reindex {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : supCoordValuation w (v ∘ π) = supCoordValuation w v := by
  unfold supCoordValuation
  calc (Finset.univ.sup fun i => w ((v ∘ π) i))
      = (Finset.univ.map π.toEmbedding).sup (fun i => w (v i)) := by rw [Finset.sup_map]; rfl
    _ = Finset.univ.sup (fun i => w (v i)) := by rw [Finset.univ_map_equiv_to_embedding]

theorem pairing_value_swap_last {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ π) i j = pp D w v (π i) (π j) := by
  unfold pp
  rw [coordinate_sup_reindex]
  rfl

theorem pairing_value_swap_pairs {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w v a b = pp D w v x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pairing_value_swap_first D w v _ _

theorem pairing_preserving_perm_decomposition : ∀ π : Equiv.Perm (Fin 4),
    ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ∃ l ∈ ([[], [0], [1], [0, 1], [2], [2, 0], [2, 1], [2, 0, 1]] : List (List (Fin 3))),
      (l.map ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3]).prod = π := by
  decide

theorem cross_pairing_perm_cases : ∀ π : Equiv.Perm (Fin 4),
    ¬ ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ((π 0 = 0 ∧ π 1 = 2 ∨ π 0 = 2 ∧ π 1 = 0) ∧ (π 2 = 1 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 1)) ∨
    ((π 0 = 1 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 1) ∧ (π 2 = 0 ∧ π 3 = 2 ∨ π 2 = 2 ∧ π 3 = 0)) ∨
    ((π 0 = 0 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 0) ∧ (π 2 = 2 ∧ π 3 = 1 ∨ π 2 = 1 ∧ π 3 = 2)) ∨
    ((π 0 = 2 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 2) ∧ (π 2 = 0 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 0)) := by
  decide

theorem pairing_perm_classification {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) :
    pairValuationMax D w (permutePairing 0 v) = pairValuationMax D w v ∧ pairValuationMax D w (permutePairing 1 v) = max (pp D w v 0 2) (pp D w v 1 3) ∧
      pairValuationMax D w (permutePairing 2 v) = max (pp D w v 0 3) (pp D w v 2 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : permutePairing 0 v = v := by
      funext x
      simp [permutePairing]
    rw [h]
  · show max (pp D w (v ∘ Equiv.swap 1 2) 0 1) (pp D w (v ∘ Equiv.swap 1 2) 2 3) = _
    rw [pairing_value_swap_last, pairing_value_swap_last]
    simp [Equiv.swap_apply_def]
  · show max (pp D w (v ∘ Equiv.swap 1 3) 0 1) (pp D w (v ∘ Equiv.swap 1 3) 2 3) = _
    rw [pairing_value_swap_last, pairing_value_swap_last]
    simp [Equiv.swap_apply_def]

theorem radius_eq_of_pairing_preserving_perm {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, NondegenerateSolution D v → pairValuationMax D w v < pairValuationSup D w v →
      localValuationBound D w δ (v ∘ Equiv.swap 0 1) = localValuationBound D w δ v ∧
      localValuationBound D w δ (v ∘ Equiv.swap 2 3) = localValuationBound D w δ v ∧ localValuationBound D w δ (swapPairs3 v) = localValuationBound D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pairValuationSup D w (v ∘ τ) = pairValuationSup D w v ∧
      (HasSubmaximalPairing D w (v ∘ τ) ↔ HasSubmaximalPairing D w v) ∧ (NondegenerateSolution D v → NondegenerateSolution D (v ∘ τ)))
    (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (hn : pairValuationMax D w v < pairValuationSup D w v) (x : Fin 3) :
    NondegenerateSolution D (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      pairValuationMax D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) <
        pairValuationSup D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      localValuationBound D w δ (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) =
        localValuationBound D w δ v := by
  refine ⟨(hC v _).2.2 hWitness, ?_, ?_⟩
  · rw [(hC v _).1]
    refine lt_of_eq_of_lt ?_ hn
    unfold pairValuationMax
    rw [pairing_value_swap_last, pairing_value_swap_last]
    fin_cases x
    · simp [Equiv.swap_apply_def, pairing_value_swap_first D w v 1 0]
    · simp [Equiv.swap_apply_def, pairing_value_swap_first D w v 3 2]
    · simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply, max_comm]
  · obtain ⟨h1, h2, h3⟩ := hgen v hWitness hn
    fin_cases x
    · exact h1
    · exact h2
    · have hac : v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) = swapPairs3 v := by
        funext i
        fin_cases i <;> simp [swapPairs3, Equiv.swap_apply_def]
      show localValuationBound D w δ (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) = localValuationBound D w δ v
      rw [hac]
      exact h3

theorem radius_eq_of_cross_pairing_perm {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, NondegenerateSolution D v → pairValuationMax D w v < pairValuationSup D w v →
      localValuationBound D w δ (v ∘ Equiv.swap 0 1) = localValuationBound D w δ v ∧
      localValuationBound D w δ (v ∘ Equiv.swap 2 3) = localValuationBound D w δ v ∧ localValuationBound D w δ (swapPairs3 v) = localValuationBound D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pairValuationSup D w (v ∘ τ) = pairValuationSup D w v ∧
      (HasSubmaximalPairing D w (v ∘ τ) ↔ HasSubmaximalPairing D w v) ∧ (NondegenerateSolution D v → NondegenerateSolution D (v ∘ τ))) :
    ∀ (l : List (Fin 3)) (v : Fin 4 → F), NondegenerateSolution D v → pairValuationMax D w v < pairValuationSup D w v →
      localValuationBound D w δ (v ∘ (l.map ![Equiv.swap 0 1, Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3]).prod) = localValuationBound D w δ v := by
  intro l
  induction l with
  | nil => intro v _ _; simp
  | cons x l ih =>
    intro v hWitness hn
    obtain ⟨hv', hn', hz'⟩ := radius_eq_of_pairing_preserving_perm D w δ hgen hC v hWitness hn x
    rw [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, ← Function.comp_assoc, ih _ hv' hn', hz']

theorem radius_perm_of_pairing_cases {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hB : ∀ v : Fin 4 → F, NondegenerateSolution D v → ∀ i j : Fin 3, pairValuationMax D w (permutePairing i v) < pairValuationSup D w v →
      pairValuationMax D w (permutePairing j v) < pairValuationSup D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, NondegenerateSolution D v → pairValuationMax D w v < pairValuationSup D w v →
      localValuationBound D w δ (v ∘ Equiv.swap 0 1) = localValuationBound D w δ v ∧
      localValuationBound D w δ (v ∘ Equiv.swap 2 3) = localValuationBound D w δ v ∧ localValuationBound D w δ (swapPairs3 v) = localValuationBound D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pairValuationSup D w (v ∘ τ) = pairValuationSup D w v ∧
      (HasSubmaximalPairing D w (v ∘ τ) ↔ HasSubmaximalPairing D w v) ∧ (NondegenerateSolution D v → NondegenerateSolution D (v ∘ τ)))
    (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (hn : pairValuationMax D w v < pairValuationSup D w v) (π : Equiv.Perm (Fin 4))
    (hπ : pairValuationMax D w (v ∘ π) < pairValuationSup D w v) : localValuationBound D w δ (v ∘ π) = localValuationBound D w δ v := by
  by_cases hP : (π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)
  · obtain ⟨l, -, hl⟩ := pairing_preserving_perm_decomposition π hP
    rw [← hl]
    exact radius_eq_of_cross_pairing_perm D w δ hgen hC l v hWitness hn
  · exfalso
    obtain ⟨hPairEq, hSecond, hThird⟩ := pairing_perm_classification D w v
    have h0 : pairValuationMax D w (permutePairing 0 v) < pairValuationSup D w v := by rwa [hPairEq]
    have hnn : pairValuationMax D w (v ∘ π) = max (pp D w v (π 0) (π 1)) (pp D w v (π 2) (π 3)) := by
      unfold pairValuationMax
      rw [pairing_value_swap_last, pairing_value_swap_last]
    rcases cross_pairing_perm_cases π hP with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : pairValuationMax D w (permutePairing 1 v) < pairValuationSup D w v := by
        rwa [hSecond, ← pairing_value_swap_pairs D w v _ _ _ _ ha, ← pairing_value_swap_pairs D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v hWitness 0 1 h0 h1) (by decide)
    · have h1 : pairValuationMax D w (permutePairing 1 v) < pairValuationSup D w v := by
        rwa [hSecond, ← pairing_value_swap_pairs D w v _ _ _ _ ha, ← pairing_value_swap_pairs D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v hWitness 0 1 h0 h1) (by decide)
    · have h2 : pairValuationMax D w (permutePairing 2 v) < pairValuationSup D w v := by
        rwa [hThird, ← pairing_value_swap_pairs D w v _ _ _ _ ha, ← pairing_value_swap_pairs D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v hWitness 0 2 h0 h2) (by decide)
    · have h2 : pairValuationMax D w (permutePairing 2 v) < pairValuationSup D w v := by
        rwa [hThird, ← pairing_value_swap_pairs D w v _ _ _ _ ha, ← pairing_value_swap_pairs D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v hWitness 0 2 h0 h2) (by decide)

theorem radius_properties_of_pairing_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hB : ∀ v : Fin 4 → F, NondegenerateSolution D v → ∀ i j : Fin 3, pairValuationMax D w (permutePairing i v) < pairValuationSup D w v →
      pairValuationMax D w (permutePairing j v) < pairValuationSup D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, NondegenerateSolution D v → pairValuationMax D w v < pairValuationSup D w v →
      localValuationBound D w δ (v ∘ Equiv.swap 0 1) = localValuationBound D w δ v ∧ localValuationBound D w δ (v ∘ Equiv.swap 2 3) = localValuationBound D w δ v ∧
      localValuationBound D w δ (swapPairs3 v) = localValuationBound D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pairValuationSup D w (v ∘ τ) = pairValuationSup D w v ∧
      (HasSubmaximalPairing D w (v ∘ τ) ↔ HasSubmaximalPairing D w v) ∧ (NondegenerateSolution D v → NondegenerateSolution D (v ∘ τ)))
    (hu : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) (hz : HasSubmaximalPairing D w u) (hz' : HasSubmaximalPairing D w (u ∘ σ)) :
    pairingGrowth D w δ (u ∘ σ) = pairingGrowth D w δ u := by
  rw [pairingGrowth, pairingGrowth, dif_pos hz', dif_pos hz]
  have hep : ∀ (a : Fin 4 → F) (i : Fin 3), pairValuationSup D w (permutePairing i a) = pairValuationSup D w a :=
    fun a i => (hC a (Equiv.swap 1 i.succ)).1
  have hWitness : NondegenerateSolution D (permutePairing hz.choose u) := (hC u (Equiv.swap 1 hz.choose.succ)).2.2 hu
  have hn : pairValuationMax D w (permutePairing hz.choose u) < pairValuationSup D w (permutePairing hz.choose u) := by
    rw [hep]
    exact hz.choose_spec
  have heq : permutePairing hz'.choose (u ∘ σ) =
      permutePairing hz.choose u ∘ (Equiv.swap 1 hz.choose.succ * σ * Equiv.swap 1 hz'.choose.succ) := by
    funext x
    simp [permutePairing]
  rw [heq]
  refine radius_perm_of_pairing_cases D w δ hB hgen hC _ hWitness hn _ ?_
  rw [← heq, hep]
  exact lt_of_lt_of_eq hz'.choose_spec (hC u σ).1

theorem block_vector_quotient2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem block_vector_inverse_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D g⁻¹ = - logDeriv2 D g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [logDeriv2]
  · unfold logDeriv2
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem rank_index_swap_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : halfSymbol D δ g h = - halfSymbol D δ h g := by
  unfold halfSymbol symbol
  rw [mul_comm h g]
  ring

theorem max_valuation_eq_of_add_le {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a + b) ≤ e) : max (w a) e = max (w b) e := by
  have key : ∀ x y : F, w (x + y) ≤ e → w x ≤ max (w y) e := by
    intro x y hxy
    calc w x = w ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (w (x + y)) (w (-y)) := w.map_add _ _
      _ ≤ max (w y) e := by
        rw [Valuation.map_neg]; exact max_le (le_max_of_le_right hxy) (le_max_left _ _)
  have h' : w (b + a) ≤ e := by rwa [add_comm]
  exact le_antisymm (max_le (key a b h) (le_max_right _ _)) (max_le (key b a h') (le_max_right _ _))

theorem max_valuation_eq_of_sub_le {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a - b) ≤ e) : max (w a) e = max (w b) e := by
  have := max_valuation_eq_of_add_le w (a := a) (b := -b) (e := e) (by rwa [← sub_eq_add_neg])
  rwa [Valuation.map_neg] at this

theorem max_eq_of_mul_max_eq {x y e c : Γ} (hc : c ≠ 0)
    (h : max (c * x) (c * e) = max (c * y) (c * e)) : max x e = max y e := by
  rw [← mul_max, ← mul_max] at h
  exact mul_left_cancel₀ hc h

theorem max_eq_of_threshold_le {x y e1 e : Γ} (h : max x e1 = max y e1) (he : e1 ≤ e) :
    max x e = max y e := by
  calc max x e = max (max x e1) e := by rw [max_assoc, max_eq_right he]
    _ = max (max y e1) e := by rw [h]
    _ = max y e := by rw [max_assoc, max_eq_right he]

theorem max_eq_map_of_monotone {x y e : Γ} (f : Γ → Γ) (hf : Monotone f) (h : max x e = max y e) :
    max (f x) (f e) = max (f y) (f e) := by
  rw [← hf.map_max, ← hf.map_max, h]

theorem radius_max_eq_of_truncated_eq (T s e n J J' : Γ) (hn : n ≤ e) (hT : (s * e) ^ 14 ≤ T)
    (hIndexJ : max J (max (s * e) n) = max J' (max (s * e) n)) :
    max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J ^ 8) (J ^ 14)) =
      max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J' ^ 8) (J' ^ 14)) := by
  set m := max (s * e) n with hm
  have hPowBound2 : m ^ 14 ≤ max ((e * n) ^ 7) T := by
    rcases le_total (s * e) n with h | h
    · rw [hm, max_eq_right h]
      have : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [show n ^ 14 = (n * n) ^ 7 by rw [mul_pow, ← pow_add]]
        exact pow_le_pow_left' (mul_le_mul_left hn n) 7
      exact le_max_of_le_left this
    · rw [hm, max_eq_left h]; exact le_max_of_le_right hT
  have small : ∀ X : Γ, X ≤ m → max ((s * e) ^ 6 * X ^ 8) (X ^ 14) ≤ max ((e * n) ^ 7) T := by
    intro X hX
    have hMulLe85 : s * e ≤ m := le_max_left _ _
    refine max_le (le_trans ?_ hPowBound2) (le_trans (pow_le_pow_left' hX 14) hPowBound2)
    calc (s * e) ^ 6 * X ^ 8 ≤ m ^ 6 * m ^ 8 :=
          mul_le_mul' (pow_le_pow_left' hMulLe85 6) (pow_le_pow_left' hX 8)
      _ = m ^ 14 := by rw [← pow_add]
  by_cases hJLe17 : J ≤ m
  · by_cases hNotLe3 : J' ≤ m
    · rw [max_eq_left (small J hJLe17), max_eq_left (small J' hNotLe3)]
    · exfalso
      rw [max_eq_right hJLe17, max_eq_left (le_of_lt (not_le.mp hNotLe3))] at hIndexJ
      exact hNotLe3 (le_of_eq hIndexJ.symm)
  · have hlt := not_le.mp hJLe17
    rw [max_eq_left hlt.le] at hIndexJ
    have : J' = J := by
      by_cases h' : J' ≤ m
      · rw [max_eq_right h'] at hIndexJ; exact absurd hIndexJ (ne_of_gt hlt)
      · rw [max_eq_left (not_le.mp h').le] at hIndexJ; exact hIndexJ.symm
    rw [this]

theorem rank_index_approximation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {a b c d : F}
    {N : Γ} (hs : a + b + c + d = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hControlled9 : w a ≤ N) (hbLe12 : w b ≤ N) (hcLe13 : w c ≤ N) (hdLe8 : w d ≤ N) :
    w (b * halfSymbol D δ (b / d) (c / d) + a * halfSymbol D δ (a / d) (c / d)) ≤ N * w (logDeriv2 D (c / d)) := by
  have e0 : a = a / d * d := (div_mul_cancel₀ a hd).symm
  have e1 : b = b / d * d := (div_mul_cancel₀ b hd).symm
  have e2 : c = c / d * d := (div_mul_cancel₀ c hd).symm
  generalize a / d = ratioX at e0 ⊢
  generalize b / d = ratioY at e1 ⊢
  generalize c / d = r at e2 ⊢
  subst e0 e1 e2
  have hy0 : ratioX ≠ 0 := left_ne_zero_of_mul ha
  have hy1 : ratioY ≠ 0 := left_ne_zero_of_mul hb
  have hr : r ≠ 0 := left_ne_zero_of_mul hc
  have hsum : ratioX + ratioY + r = -1 := by
    have : (ratioX + ratioY + r + 1) * d = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hd
  have hD0 : D ratioX + D ratioY + D r = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have hD1 : D ratioY = - D ratioX - D r := by linear_combination hD0
  have hIdentity19 : ratioY * d * halfSymbol D δ ratioY r + ratioX * d * halfSymbol D δ ratioX r =
      d * ((δ ratioX + δ ratioY + δ r) / 2) * logDeriv2 D r := by
    unfold halfSymbol symbol logDeriv2
    rw [hD1]
    field_simp
    ring
  rw [hIdentity19]
  have hDeltaZero : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    rwa [show δ 1 - δ 1 - δ 1 = - δ 1 by ring, Valuation.map_neg] at this
  have hSmall9 : w (δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simp only [add_neg_cancel, hDeltaZero, map_one, Valuation.map_neg, max_self, mul_one] at this
    have h' : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [h']
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rwa [Valuation.map_neg]
  set M' : Γ := max (max 1 (w ratioX)) (max (w ratioY) (w r)) with hM'
  have hE : w (δ ratioX + δ ratioY + δ r) ≤ w 2 * M' := by
    have eq : δ ratioX + δ ratioY + δ r = δ (-1) - (δ (ratioX + ratioY) - δ ratioX - δ ratioY)
        - (δ (ratioX + ratioY + r) - δ (ratioX + ratioY) - δ r) := by rw [hsum]; ring
    rw [eq]
    have a1 : w (δ (-1)) ≤ w 2 * M' :=
      le_trans hSmall9 (le_mul_of_one_le_right' (le_trans (le_max_left _ _) (le_max_left _ _)))
    have a2 : w (δ (ratioX + ratioY) - δ ratioX - δ ratioY) ≤ w 2 * M' := by
      refine le_trans (hap.add ratioX ratioY) (mul_le_mul_right ?_ _)
      exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have a3 : w (δ (ratioX + ratioY + r) - δ (ratioX + ratioY) - δ r) ≤ w 2 * M' := by
      refine le_trans (hap.add (ratioX + ratioY) r) (mul_le_mul_right ?_ _)
      refine max_le (le_trans (w.map_add _ _) (max_le ?_ ?_))
        (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le a1 a2)) a3)
  have hTwoPos4 : (0 : Γ) < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h2
  have hHalfLe5 : w ((δ ratioX + δ ratioY + δ r) / 2) ≤ M' := by
    rw [Valuation.map_div, div_le_iff₀ hTwoPos4, mul_comm]; exact hE
  have hScaledLe : w d * M' ≤ N := by
    rw [hM', mul_max, mul_max, mul_max, mul_one]
    refine max_le (max_le hdLe8 ?_) (max_le ?_ ?_)
    · rw [← map_mul, mul_comm]; exact hControlled9
    · rw [← map_mul, mul_comm]; exact hbLe12
    · rw [← map_mul, mul_comm]; exact hcLe13
  rw [map_mul, map_mul]
  exact mul_le_mul_left (le_trans (mul_le_mul_right hHalfLe5 _) hScaledLe) _

theorem max_pow_seven (x y : Γ) : (max x y) ^ 7 = max (x ^ 7) (y ^ 7) :=
  (show Monotone (fun z : Γ => z ^ 7) from fun _ _ h => pow_le_pow_left' h 7).map_max

theorem cross_bound_of_strict_coordinate_gap (N a1 a2 rankA hRatio02 valRatio03 ratioOneTwo ratioOneThree ratioTwoThree : Γ) (hN : 0 < N) (h1 : a1 < N)
    (h2 : a2 ≤ N) (ha : N * hRatio02 ≤ max (a1 * ratioOneTwo) (N * ratioTwoThree)) (hb : ratioOneTwo ≤ max rankA hRatio02)
    (hc : N * ratioOneThree ≤ max (N * rankA) (a2 * ratioOneTwo)) (hd : N * valRatio03 ≤ max (a1 * ratioOneThree) (a2 * ratioTwoThree)) :
    let n := max (N * a1 * rankA ^ 7) (a2 * N * ratioTwoThree ^ 7)
    N * a2 * hRatio02 ^ 7 ≤ n ∧ a1 * a2 * ratioOneTwo ^ 7 ≤ n ∧ a1 * N * ratioOneThree ^ 7 ≤ n ∧ N * N * valRatio03 ^ 7 ≤ n := by
  intro n
  have hNPowPos : 0 < N ^ 6 := pow_pos hN 6
  have hPowLt : a1 ^ 6 < N ^ 6 := pow_lt_pow_left₀ h1 zero_le (by norm_num)
  have hPowLe2 : a2 ^ 6 ≤ N ^ 6 := pow_le_pow_left' h2 6
  have hProdLeMax : N ^ 6 * (N * a2 * hRatio02 ^ 7) ≤
      max (a1 ^ 6 * (a1 * a2 * ratioOneTwo ^ 7)) (N ^ 6 * (a2 * N * ratioTwoThree ^ 7)) := by
    calc N ^ 6 * (N * a2 * hRatio02 ^ 7) = a2 * (N * hRatio02) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a2 * (max (a1 * ratioOneTwo) (N * ratioTwoThree)) ^ 7 := mul_le_mul_right (pow_le_pow_left' ha 7) a2
      _ = max (a1 ^ 6 * (a1 * a2 * ratioOneTwo ^ 7)) (N ^ 6 * (a2 * N * ratioTwoThree ^ 7)) := by
          rw [max_pow_seven, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hTripleLeMax : N * (a1 * a2 * ratioOneTwo ^ 7) ≤ max (a2 * (N * a1 * rankA ^ 7)) (a1 * (N * a2 * hRatio02 ^ 7)) := by
    calc N * (a1 * a2 * ratioOneTwo ^ 7) ≤ N * (a1 * a2 * (max rankA hRatio02) ^ 7) :=
          mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hb 7) _) _
      _ = max (a2 * (N * a1 * rankA ^ 7)) (a1 * (N * a2 * hRatio02 ^ 7)) := by
          rw [max_pow_seven, mul_max, mul_max]
          congr 1 <;> ac_rfl
  have sc : N ^ 6 * (a1 * N * ratioOneThree ^ 7) ≤
      max (N ^ 6 * (N * a1 * rankA ^ 7)) (a2 ^ 6 * (a1 * a2 * ratioOneTwo ^ 7)) := by
    calc N ^ 6 * (a1 * N * ratioOneThree ^ 7) = a1 * (N * ratioOneThree) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a1 * (max (N * rankA) (a2 * ratioOneTwo)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hc 7) a1
      _ = max (N ^ 6 * (N * a1 * rankA ^ 7)) (a2 ^ 6 * (a1 * a2 * ratioOneTwo ^ 7)) := by
          rw [max_pow_seven, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have sd : N ^ 6 * (N * N * valRatio03 ^ 7) ≤
      max (a1 ^ 6 * (a1 * N * ratioOneThree ^ 7)) (a2 ^ 6 * (a2 * N * ratioTwoThree ^ 7)) := by
    calc N ^ 6 * (N * N * valRatio03 ^ 7) = N * (N * valRatio03) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ N * (max (a1 * ratioOneThree) (a2 * ratioTwoThree)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) N
      _ = max (a1 ^ 6 * (a1 * N * ratioOneThree ^ 7)) (a2 ^ 6 * (a2 * N * ratioTwoThree ^ 7)) := by
          rw [max_pow_seven, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hn1 : N * a1 * rankA ^ 7 ≤ n := le_max_left _ _
  have hn2 : a2 * N * ratioTwoThree ^ 7 ≤ n := le_max_right _ _
  have hX : max (N * a2 * hRatio02 ^ 7) (a1 * a2 * ratioOneTwo ^ 7) ≤ n := by
    by_contra hc'
    have hlt := not_le.mp hc'
    have hpos : 0 < max (N * a2 * hRatio02 ^ 7) (a1 * a2 * ratioOneTwo ^ 7) := lt_of_le_of_lt zero_le hlt
    rcases le_total (a1 * a2 * ratioOneTwo ^ 7) (N * a2 * hRatio02 ^ 7) with h | h
    · rw [max_eq_left h] at hlt hpos
      have e1 : a1 ^ 6 * (a1 * a2 * ratioOneTwo ^ 7) < N ^ 6 * (N * a2 * hRatio02 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right hPowLt hpos)
      have e2 : N ^ 6 * (a2 * N * ratioTwoThree ^ 7) < N ^ 6 * (N * a2 * hRatio02 ^ 7) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hn2 hlt) hNPowPos
      exact absurd hProdLeMax (not_le.mpr (max_lt e1 e2))
    · rw [max_eq_right h] at hlt hpos
      have e1 : a2 * (N * a1 * rankA ^ 7) < N * (a1 * a2 * ratioOneTwo ^ 7) :=
        lt_of_le_of_lt (mul_le_mul' h2 hn1) (mul_lt_mul_of_pos_left hlt hN)
      have e2 : a1 * (N * a2 * hRatio02 ^ 7) < N * (a1 * a2 * ratioOneTwo ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h1 hpos)
      exact absurd hTripleLeMax (not_le.mpr (max_lt e1 e2))
  have hLeftBound3 := le_trans (le_max_left _ _) hX
  have hRightBound := le_trans (le_max_right _ _) hX
  have hFirstBound27 : a1 * N * ratioOneThree ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sc (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul_right hn1 _) (mul_lt_mul_of_pos_left h hNPowPos)
    · exact lt_of_le_of_lt (mul_le_mul' hPowLe2 hRightBound) (mul_lt_mul_of_pos_left h hNPowPos)
  have hProdLe34 : N * N * valRatio03 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sd (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul' hPowLt.le hFirstBound27) (mul_lt_mul_of_pos_left h hNPowPos)
    · exact lt_of_le_of_lt (mul_le_mul' hPowLe2 hn2) (mul_lt_mul_of_pos_left h hNPowPos)
  exact ⟨hLeftBound3, hRightBound, hFirstBound27, hProdLe34⟩

theorem coordinate_sup_perm_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : supCoordValuation w (u ∘ σ) = supCoordValuation w u := by
  unfold supCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem valuation_le_coordinate_sup2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ supCoordValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem exists_valuation_eq_coordinate_sup {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i, w (u i) = supCoordValuation w u := by
  obtain ⟨i, -, h⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, h.symm⟩

theorem pair_weight_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = w (u i) * w (u j) * w (logDeriv2 D (u i / u j)) ^ 7 / supCoordValuation w u ^ 2 := by
  unfold pp; rw [map_mul, map_mul, map_pow]

theorem valuation_block_vector_div_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (g h : F) : w (logDeriv2 D (h / g)) = w (logDeriv2 D (g / h)) := by
  rw [← inv_div g h, block_vector_inverse_neg, Valuation.map_neg]

theorem pair_weight_symm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u j i = pp D w u i j := by
  rw [pair_weight_formula, pair_weight_formula, valuation_block_vector_div_swap D w (u i) (u j), mul_comm (w (u j))]

theorem pair_weight_bound_of_coordinates {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (i : Fin 4) : pp D w u i i = 0 := by
  rw [pair_weight_formula, div_self (hNonzero i)]
  simp [logDeriv2]

theorem pair_weight_le_sup {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ pairValuationSup D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem valuation_le_max_three_of_sum_zero {F : Type} [Field F] (w : Valuation F Γ) {x y z t : F}
    (h : x + y + z + t = 0) : w x ≤ max (w y) (max (w z) (w t)) := by
  have : x = -(y + (z + t)) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact le_trans (w.map_add _ _) (max_le_max le_rfl (w.map_add _ _))

theorem not_unique_max_of_four_sum_zero {F : Type} [Field F] (w : Valuation F Γ) {a b c d : F}
    (hs : a + b + c + d = 0) (hb : w b < w a) (hc : w c < w a) (hd : w d < w a) : False :=
  absurd (valuation_le_max_three_of_sum_zero w hs) (not_le.mpr (max_lt hb (max_lt hc hd)))

theorem valuation_eq_of_add_lt_left {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w a = w b := by
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact absurd h (not_lt.mpr h'.le)
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_irrefl _ h

theorem max_le_valuation_add_of_right_le {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  by_contra h'
  have hlt := not_le.mp h'
  have := valuation_eq_of_add_lt_left w hlt
  rw [this] at hlt
  exact absurd h (not_le.mpr hlt)

theorem weighted_log_deriv_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (hNonzero : ∀ i, u i ≠ 0) (b : Fin 4) :
    u 0 * logDeriv2 D (u 0 / u b) + u 1 * logDeriv2 D (u 1 / u b) + u 2 * logDeriv2 D (u 2 / u b) +
      u 3 * logDeriv2 D (u 3 / u b) = 0 := by
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hs; simpa [map_add] using this
  have key : ∀ i, u i * logDeriv2 D (u i / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [block_vector_quotient2 D (hNonzero i) (hNonzero b)]
    unfold logDeriv2
    rw [mul_sub, mul_div_cancel₀ _ (hNonzero i)]
  rw [key, key, key, key]
  linear_combination hDs - (D (u b) / u b) * hs

theorem coordinate_bound_of_pairing_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (hn : pairValuationMax D w v < pairValuationSup D w v)
    (h0 : w (v 0) = supCoordValuation w v) (h3 : w (v 3) = supCoordValuation w v) (h1 : w (v 1) < supCoordValuation w v)
    (h2 : w (v 2) < supCoordValuation w v) : False := by
  have hNonzero := hWitness.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hWitness.eq; rwa [Fin.sum_univ_four] at this
  set N := supCoordValuation w v with hdLe8
  have hN : 0 < N := by rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 0))
  have hBlockSelfZero : ∀ i, w (logDeriv2 D (v i / v i)) = 0 := by
    intro i; rw [div_self (hNonzero i)]; simp [logDeriv2]
  have hValMulSplit : ∀ i j, w (v i * logDeriv2 D (v i / v j)) = w (v i) * w (logDeriv2 D (v i / v j)) :=
    fun i j => map_mul _ _ _
  have ia : N * w (logDeriv2 D (v 0 / v 2)) ≤
      max (w (v 1) * w (logDeriv2 D (v 1 / v 2))) (N * w (logDeriv2 D (v 2 / v 3))) := by
    have := valuation_le_max_three_of_sum_zero w (weighted_log_deriv_sum_zero D v hs hNonzero 2)
    rw [hValMulSplit, hValMulSplit, hValMulSplit, hValMulSplit, hBlockSelfZero, mul_zero, h0, h3, valuation_block_vector_div_swap D w (v 2) (v 3),
      max_eq_right zero_le] at this
    exact this
  have ib : w (logDeriv2 D (v 1 / v 2)) ≤ max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 0 / v 2))) := by
    have e : logDeriv2 D (v 1 / v 2) = logDeriv2 D (v 1 / v 0) + logDeriv2 D (v 0 / v 2) := by
      rw [block_vector_quotient2 D (hNonzero 1) (hNonzero 2), block_vector_quotient2 D (hNonzero 1) (hNonzero 0),
        block_vector_quotient2 D (hNonzero 0) (hNonzero 2)]; ring
    rw [e, ← valuation_block_vector_div_swap D w (v 0) (v 1)]
    exact w.map_add _ _
  have hScaledBlockLe : N * w (logDeriv2 D (v 1 / v 3)) ≤
      max (N * w (logDeriv2 D (v 0 / v 1))) (w (v 2) * w (logDeriv2 D (v 1 / v 2))) := by
    have hb1 := weighted_log_deriv_sum_zero D v hs hNonzero 1
    have := valuation_le_max_three_of_sum_zero w (x := v 3 * logDeriv2 D (v 3 / v 1)) (y := v 0 * logDeriv2 D (v 0 / v 1))
      (z := v 2 * logDeriv2 D (v 2 / v 1)) (t := v 1 * logDeriv2 D (v 1 / v 1)) (by linear_combination hb1)
    rw [hValMulSplit, hValMulSplit, hValMulSplit, hValMulSplit, hBlockSelfZero, mul_zero, h0, h3, valuation_block_vector_div_swap D w (v 1) (v 3),
      valuation_block_vector_div_swap D w (v 1) (v 2), max_eq_left zero_le] at this
    exact this
  have id : N * w (logDeriv2 D (v 0 / v 3)) ≤
      max (w (v 1) * w (logDeriv2 D (v 1 / v 3))) (w (v 2) * w (logDeriv2 D (v 2 / v 3))) := by
    have := valuation_le_max_three_of_sum_zero w (weighted_log_deriv_sum_zero D v hs hNonzero 3)
    rw [hValMulSplit, hValMulSplit, hValMulSplit, hValMulSplit, hBlockSelfZero, mul_zero, h0, max_eq_left zero_le] at this
    exact this
  obtain ⟨hLeftBound3, hRightBound, hFirstBound27, hProdLe34⟩ := cross_bound_of_strict_coordinate_gap N (w (v 1)) (w (v 2)) _ _ _ _ _ _ hN h1 h2.le
    ia ib hScaledBlockLe id
  have hnn : pairValuationMax D w v = max (N * w (v 1) * w (logDeriv2 D (v 0 / v 1)) ^ 7 / N ^ 2)
      (w (v 2) * N * w (logDeriv2 D (v 2 / v 3)) ^ 7 / N ^ 2) := by
    unfold pairValuationMax; rw [pair_weight_formula, pair_weight_formula, h0, h3]
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN 2
  have key : ∀ Q : Γ, Q ≤ max (N * w (v 1) * w (logDeriv2 D (v 0 / v 1)) ^ 7)
      (w (v 2) * N * w (logDeriv2 D (v 2 / v 3)) ^ 7) → Q / N ^ 2 ≤ pairValuationMax D w v := by
    intro Q hQ
    rw [hnn]
    rcases le_max_iff.mp hQ with h | h
    · exact le_max_of_le_left ((div_le_div_iff_of_pos_right hN2).mpr h)
    · exact le_max_of_le_right ((div_le_div_iff_of_pos_right hN2).mpr h)
  have hPairLe3 : pp D w v 0 1 ≤ pairValuationMax D w v := le_max_left _ _
  have hPairTwoThreeLe : pp D w v 2 3 ≤ pairValuationMax D w v := le_max_right _ _
  have hPair02Le : pp D w v 0 2 ≤ pairValuationMax D w v := by rw [pair_weight_formula, h0]; exact key _ hLeftBound3
  have hPair12Le : pp D w v 1 2 ≤ pairValuationMax D w v := by rw [pair_weight_formula]; exact key _ hRightBound
  have hPair13Le : pp D w v 1 3 ≤ pairValuationMax D w v := by rw [pair_weight_formula, h3]; exact key _ hFirstBound27
  have hPair03Le : pp D w v 0 3 ≤ pairValuationMax D w v := by rw [pair_weight_formula, h0, h3]; exact key _ hProdLe34
  have hPairSymm : ∀ i j, pp D w v i j ≤ pairValuationMax D w v → pp D w v j i ≤ pairValuationMax D w v := by
    intro i j h; rw [pair_weight_symm]; exact h
  have dg : ∀ i, pp D w v i i ≤ pairValuationMax D w v := by
    intro i; rw [pair_weight_bound_of_coordinates D w v hNonzero]; exact zero_le
  have hPairLeSup : ∀ i j, pp D w v i j ≤ pairValuationMax D w v := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact dg _ | exact hPairLe3 | exact hPair02Le | exact hPair03Le | exact hPair12Le | exact hPair13Le | exact hPairTwoThreeLe
      | exact hPairSymm _ _ hPairLe3 | exact hPairSymm _ _ hPair02Le | exact hPairSymm _ _ hPair03Le | exact hPairSymm _ _ hPair12Le
      | exact hPairSymm _ _ hPair13Le | exact hPairSymm _ _ hPairTwoThreeLe
  have hep : pairValuationSup D w v ≤ pairValuationMax D w v := Finset.sup_le fun c _ => hPairLeSup c.1 c.2
  exact absurd hn (not_lt.mpr hep)

theorem normalized_pair_product_factor (x y p q o N : Γ) (hN : N ≠ 0) :
    x * y * (p * q) * o ^ 7 / N ^ 4 = (x * y / N ^ 2) * (p * q * o ^ 7 / N ^ 2) := by
  rw [div_mul_div_comm, div_eq_div_iff (pow_ne_zero _ hN)
    (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hN))]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem normalized_pair_product_le (x y p q o N : Γ) (hN : 0 < N) (hx : x ≤ N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ p * q * o ^ 7 / N ^ 2 := by
  rw [normalized_pair_product_factor x y p q o N hN.ne']
  refine mul_le_of_le_one_left' ((div_le_one₀ (pow_pos hN 2)).mpr ?_)
  rw [sq]; exact mul_le_mul' hx hy

theorem normalized_pair_product_le_scaled (x y p q o N : Γ) (hN : 0 < N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ x / N * (p * q * o ^ 7 / N ^ 2) := by
  rw [normalized_pair_product_factor x y p q o N hN.ne']
  refine mul_le_mul_left ?_ _
  rw [sq, ← div_mul_div_comm]
  exact mul_le_of_le_one_right' ((div_le_one₀ hN).mpr hy)

theorem rank_term_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    normalizedRankWeight D w δ u = w (∏ i, u i) * w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / supCoordValuation w u ^ 4 := by
  unfold normalizedRankWeight; rw [map_mul, map_pow]

theorem prod_four_comp_perm {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u

theorem pair_weight_perm_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [coordinate_sup_perm_eq]; rfl

theorem monotone_max_le (f : Γ → Γ) (hf : Monotone f) {a b c : Γ} (ha : f a ≤ c) (hb : f b ≤ c) :
    f (max a b) ≤ c := by
  rw [hf.map_max]; exact max_le ha hb

theorem swap_pairs_eq_comp_perm4 {F : Type} (u : Fin 4 → F) :
    swapPairs3 u = u ∘ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem swap_pairs_after_swap_first {F : Type} (u : Fin 4 → F) :
    swapPairs3 (u ∘ Equiv.swap 0 1) =
      u ∘ ((Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 1 3) : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem rank_term_bound_of_matched {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v)
    (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (hn : pairValuationMax D w v < pairValuationSup D w v)
    (hN : ¬ LocalConfiguration D w v) (hN' : ¬ LocalConfiguration D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) = supCoordValuation w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (halfSymbol D δ (a / c) (b / c) - halfSymbol D δ (b / a) (c / a)) ≤
        max (w (logDeriv2 D (a / b))) (max (w (logDeriv2 D (b / c))) (w (logDeriv2 D (c / a))))) :
    max (symbolOrMinorSize D w δ (v ∘ Equiv.swap 0 1)) (max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v)) =
      max (symbolOrMinorSize D w δ v) (max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v)) := by
  have hNonzero := hWitness.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hWitness.eq; rwa [Fin.sum_univ_four] at this
  set N := supCoordValuation w v with hdLe8
  have hNPos52 : 0 < N := by
    rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 0))
  have hle : ∀ i, w (v i) ≤ N := fun i => valuation_le_coordinate_sup2 w v i
  set P := w (∏ i, v i) with hNatDegEq
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [hNatDegEq, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos hNPos52 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hSizeEq8 : symbolOrMinorSize D w δ v = P * w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
    unfold symbolOrMinorSize; rw [if_neg hN, if_pos h0, rank_term_formula]
  have hPairLeMax : pairValuationMax D w v ≤ m := le_max_right _ _
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (logDeriv2 D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => pair_weight_formula D w v i j
  by_cases h1 : w (v 1) = N
  · have hjs : symbolOrMinorSize D w δ (v ∘ Equiv.swap 0 1) =
        P * w (halfSymbol D δ (v 0 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      unfold symbolOrMinorSize
      rw [if_neg hN', if_pos (by rw [coordinate_sup_perm_eq]; exact h1), rank_term_formula,
        prod_four_comp_perm, coordinate_sup_perm_eq]
      rfl
    have k := rank_index_approximation_bound D w δ hap h2 (a := v 0) (b := v 1) (c := v 2) (d := v 3) (N := N)
      hs (hNonzero 0) (hNonzero 1) (hNonzero 2) (hNonzero 3) (hle 0) (hle 1) (hle 2) (hle 3)
    have e1 := max_valuation_eq_of_add_le w k
    rw [map_mul, map_mul, h1, h0] at e1
    have hFourthCase2 := max_eq_map_of_monotone _ hf (max_eq_of_mul_max_eq hNPos52.ne' e1)
    have hb : P * w (logDeriv2 D (v 2 / v 3)) ^ 7 / N ^ 4 ≤ m := by
      have hPa : P = w (v 0) * w (v 1) * (w (v 2) * w (v 3)) := by rw [hP]; ac_rfl
      rw [hPa]
      refine le_trans (normalized_pair_product_le _ _ _ _ _ _ hNPos52 (hle 0) (hle 1)) (le_trans ?_ hPairLeMax)
      rw [← hpp]; unfold pairValuationMax; exact le_max_right _ _
    rw [hjs, hSizeEq8]
    exact (max_eq_of_threshold_le hFourthCase2 hb).symm
  · have hLtN2 : w (v 1) < N := lt_of_le_of_ne (hle 1) h1
    have hjs : symbolOrMinorSize D w δ (v ∘ Equiv.swap 0 1) =
        P * w (halfSymbol D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
      unfold symbolOrMinorSize
      rw [if_neg hN', if_neg (by rw [coordinate_sup_perm_eq]; exact h1), swap_pairs_after_swap_first,
        rank_term_formula, prod_four_comp_perm, coordinate_sup_perm_eq]
      rfl
    by_cases h2' : w (v 2) = N
    · have hDegreeEq19 : pairMaxRatio w v = 1 := by
        unfold pairMaxRatio
        rw [← hdLe8, show max (w (v 0)) (w (v 1)) = N by rw [h0]; exact max_eq_left (hle 1),
          show max (w (v 2)) (w (v 3)) = N by rw [h2']; exact max_eq_left (hle 3), min_self,
          div_self hNPos52.ne']
      have hQRatioLeM : pairValuationSup D w v ≤ m := by rw [hm, hDegreeEq19, one_mul]; exact le_max_left _ _
      have k := rank_index_approximation_bound D w δ hap h2 (a := v 2) (b := v 0) (c := v 1) (d := v 3) (N := N)
        (by linear_combination hs) (hNonzero 2) (hNonzero 0) (hNonzero 1) (hNonzero 3) (hle 2) (hle 0) (hle 1) (hle 3)
      rw [rank_index_swap_neg D δ (v 2 / v 3) (v 1 / v 3)] at k
      have e1 := max_valuation_eq_of_add_le w k
      rw [map_mul, map_mul, Valuation.map_neg, h0, h2'] at e1
      have eA := max_eq_of_mul_max_eq hNPos52.ne' e1
      have hDRel := hD (v 0) (v 1) (v 3) (hNonzero 0) (hNonzero 1) (hNonzero 3)
      rw [rank_index_swap_neg D δ (v 1 / v 0) (v 3 / v 0)] at hDRel
      have eB := max_valuation_eq_of_sub_le w hDRel
      rw [Valuation.map_neg] at eB
      have hMaxEq12 := (max_eq_of_threshold_le eA (le_max_left _ (max (w (logDeriv2 D (v 0 / v 1)))
        (max (w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 3 / v 0))))))).symm.trans
        (max_eq_of_threshold_le eB (le_max_right (w (logDeriv2 D (v 1 / v 3))) _))
      have hFourthCase2 := max_eq_map_of_monotone _ hf hMaxEq12
      have hBlockThreeLe2 : P * w (logDeriv2 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (normalized_pair_product_le _ _ _ _ _ _ hNPos52 (hle 0) (hle 2)) (le_trans ?_ hQRatioLeM)
        rw [← hpp]; exact pair_weight_le_sup D w v 1 3
      have hBlockOneLe : P * w (logDeriv2 D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (normalized_pair_product_le _ _ _ _ _ _ hNPos52 (hle 2) (hle 3)) (le_trans ?_ hQRatioLeM)
        rw [← hpp]; exact pair_weight_le_sup D w v 0 1
      have hScaledBlockLeM : P * w (logDeriv2 D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (normalized_pair_product_le _ _ _ _ _ _ hNPos52 (hle 1) (hle 2)) (le_trans ?_ hQRatioLeM)
        rw [← hpp]; exact pair_weight_le_sup D w v 3 0
      have hb := monotone_max_le _ hf hBlockThreeLe2 (monotone_max_le _ hf hBlockOneLe (monotone_max_le _ hf hBlockThreeLe2 hScaledBlockLeM))
      rw [hjs, hSizeEq8]
      exact (max_eq_of_threshold_le hFourthCase2 hb).symm
    · have hV2LtSup2 : w (v 2) < N := lt_of_le_of_ne (hle 2) h2'
      have h3 : w (v 3) = N := by
        by_contra h3
        exact not_unique_max_of_four_sum_zero w hs (by rw [h0]; exact hLtN2) (by rw [h0]; exact hV2LtSup2)
          (by rw [h0]; exact lt_of_le_of_ne (hle 3) h3)
      exact (coordinate_bound_of_pairing_gap D w v hWitness hn h0 h3 hLtN2 hV2LtSup2).elim

theorem rank_term_bound_after_pair_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v)
    (hN : ¬ LocalConfiguration D w v) (hN' : ¬ LocalConfiguration D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) < supCoordValuation w v)
    (h1 : w (v 1) < supCoordValuation w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (halfSymbol D δ (a / c) (b / c) - halfSymbol D δ (b / a) (c / a)) ≤
        max (w (logDeriv2 D (a / b))) (max (w (logDeriv2 D (b / c))) (w (logDeriv2 D (c / a))))) :
    max (symbolOrMinorSize D w δ (v ∘ Equiv.swap 0 1)) (max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v)) =
      max (symbolOrMinorSize D w δ v) (max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v)) := by
  have hNonzero := hWitness.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hWitness.eq; rwa [Fin.sum_univ_four] at this
  set N := supCoordValuation w v with hdLe8
  have hNPos52 : 0 < N := lt_of_le_of_lt zero_le (lt_of_le_of_lt' h0.le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 0))))
  have hle : ∀ i, w (v i) ≤ N := fun i => valuation_le_coordinate_sup2 w v i
  have h23 : w (v 2) = N ∧ w (v 3) = N := by
    obtain ⟨i, hi⟩ := exists_valuation_eq_coordinate_sup w v
    fin_cases i
    · exact absurd hi (ne_of_lt h0)
    · exact absurd hi (ne_of_lt h1)
    · have hi' : w (v 2) = N := hi
      refine ⟨hi', ?_⟩
      by_contra h3
      exact not_unique_max_of_four_sum_zero w (a := v 2) (b := v 0) (c := v 1) (d := v 3)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 3) h3)
    · have hi' : w (v 3) = N := hi
      refine ⟨?_, hi'⟩
      by_contra h2
      exact not_unique_max_of_four_sum_zero w (a := v 3) (b := v 0) (c := v 1) (d := v 2)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 2) h2)
  obtain ⟨h2, h3⟩ := h23
  set P := w (∏ i, v i) with hNatDegEq
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [hNatDegEq, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos hNPos52 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (logDeriv2 D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => pair_weight_formula D w v i j
  have hSizeEq8 : symbolOrMinorSize D w δ v = P * w (halfSymbol D δ (v 3 / v 1) (v 0 / v 1)) ^ 7 / N ^ 4 := by
    unfold symbolOrMinorSize
    rw [if_neg hN, if_neg h0.ne, swap_pairs_eq_comp_perm4, rank_term_formula, prod_four_comp_perm,
      coordinate_sup_perm_eq]
    rfl
  have hjs : symbolOrMinorSize D w δ (v ∘ Equiv.swap 0 1) =
      P * w (halfSymbol D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
    unfold symbolOrMinorSize
    rw [if_neg hN', if_neg (by rw [coordinate_sup_perm_eq]; exact h1.ne), swap_pairs_after_swap_first,
      rank_term_formula, prod_four_comp_perm, coordinate_sup_perm_eq]
    rfl
  have hDegreeEq19 : pairMaxRatio w v = max (w (v 0)) (w (v 1)) / N := by
    unfold pairMaxRatio
    rw [← hdLe8, show max (w (v 2)) (w (v 3)) = N by rw [h2, h3, max_self],
      min_eq_left (max_le (hle 0) (hle 1))]
  have d1 := hD (v 3) (v 0) (v 1) (hNonzero 3) (hNonzero 0) (hNonzero 1)
  have d2 := hD (v 0) (v 1) (v 3) (hNonzero 0) (hNonzero 1) (hNonzero 3)
  rw [rank_index_swap_neg D δ (v 1 / v 0) (v 3 / v 0)] at d2
  have eA := max_valuation_eq_of_sub_le w d1
  have eB := max_valuation_eq_of_sub_le w d2
  rw [Valuation.map_neg] at eB
  have hMaxEq12 := (max_eq_of_threshold_le eA (le_max_left _ (max (w (logDeriv2 D (v 0 / v 1)))
    (max (w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 3 / v 0))))))).trans
    (max_eq_of_threshold_le eB (le_max_right (max (w (logDeriv2 D (v 3 / v 0)))
      (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3))))) _))
  have hFourthCase2 := max_eq_map_of_monotone _ hf hMaxEq12
  have hScaledBlockLeM : P * w (logDeriv2 D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (normalized_pair_product_le_scaled _ _ _ _ _ _ hNPos52 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, hDegreeEq19]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right hNPos52).mpr (le_max_right _ _))
      (pair_weight_le_sup D w v 3 0)
  have hBlockThreeLe2 : P * w (logDeriv2 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (normalized_pair_product_le_scaled _ _ _ _ _ _ hNPos52 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, hDegreeEq19]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right hNPos52).mpr (le_max_left _ _))
      (pair_weight_le_sup D w v 1 3)
  have hBlockOneLe : P * w (logDeriv2 D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (normalized_pair_product_le _ _ _ _ _ _ hNPos52 (hle 2) (hle 3))
      (le_trans ?_ (le_max_right _ _))
    rw [← hpp]; unfold pairValuationMax; exact le_max_left _ _
  have hb := monotone_max_le _ hf (monotone_max_le _ hf hScaledBlockLeM (monotone_max_le _ hf hBlockOneLe hBlockThreeLe2))
    (monotone_max_le _ hf hBlockOneLe (monotone_max_le _ hf hBlockThreeLe2 hScaledBlockLeM))
  rw [hjs, hSizeEq8]
  exact (max_eq_of_threshold_le hFourthCase2 hb).symm

theorem radius_comparison_of_pair_swap {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : LocalSymbolBounds) (hWitness : NondegenerateSolution D v)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hn : pairValuationMax D w v < pairValuationSup D w v)
    (hN : ¬ LocalConfiguration D w v) : localValuationBound D w δ (v ∘ Equiv.swap 0 1) = localValuationBound D w δ v := by
  have hNonzero := hWitness.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hWitness.eq; rwa [Fin.sum_univ_four] at this
  have h2 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (halfSymbol D δ (a / c) (b / c) - halfSymbol D δ (b / a) (c / a)) ≤
        max (w (logDeriv2 D (a / b))) (max (w (logDeriv2 D (b / c))) (w (logDeriv2 D (c / a)))) :=
    fun a b c ha hb hc => rank_index_product_error_le D w δ hw hap a b c ha hb hc
  have hNPos52 : 0 < supCoordValuation w v := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 0)))
    (valuation_le_coordinate_sup2 w v 0)
  have hnA : supCoordValuation w (v ∘ Equiv.swap 0 1) = supCoordValuation w v := coordinate_sup_perm_eq w v _
  have hep : pairValuationSup D w (v ∘ Equiv.swap 0 1) = pairValuationSup D w v := (submaximal_pairing_comp_perm D w v (Equiv.swap 0 1)).1
  have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have hPermFix2 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hnn : pairValuationMax D w (v ∘ Equiv.swap 0 1) = pairValuationMax D w v := by
    unfold pairValuationMax
    rw [pair_weight_perm_eq, pair_weight_perm_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, s2, hPermFix2,
      pair_weight_symm]
  have hDegreeEq19 : pairMaxRatio w (v ∘ Equiv.swap 0 1) = pairMaxRatio w v := by
    unfold pairMaxRatio; rw [hnA]; congr 2; exact max_comm _ _
  have hbe : w ((v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1) = w (v 0 + v 1) := by
    show w (v 1 + v 0) = _; rw [add_comm]
  have hN' : ¬ LocalConfiguration D w (v ∘ Equiv.swap 0 1) := by
    rintro ⟨-, hSumLt, hOther⟩
    change w (v 1 + v 0) < w (v 0) at hSumLt
    change w (v 1 + v 0) < w (v 3) at hOther
    rw [add_comm] at hSumLt hOther
    have := valuation_eq_of_add_lt_left w hSumLt
    exact hN ⟨hn, this ▸ hSumLt, hOther⟩
  have hsN : pairMaxRatio w v ≤ w (v 0 + v 1) / supCoordValuation w v := by
    unfold pairMaxRatio
    refine (div_le_div_iff_of_pos_right hNPos52).mpr ?_
    by_cases hb1 : w (v 0 + v 1) < w (v 1)
    · have hBoundLe20 : w (v 3) ≤ w (v 0 + v 1) := not_lt.mp (fun h => hN ⟨hn, hb1, h⟩)
      refine min_le_of_right_le ?_
      have e : w (v 0 + v 1) = w (v 2 + v 3) := by
        rw [show v 0 + v 1 = -(v 2 + v 3) by linear_combination hs, Valuation.map_neg]
      rw [e] at hBoundLe20 ⊢; exact max_le_valuation_add_of_right_le w hBoundLe20
    · exact min_le_of_left_le (max_le_valuation_add_of_right_le w (not_lt.mp hb1))
  have hs0 : 0 < pairMaxRatio w v := by
    unfold pairMaxRatio
    refine zero_lt_iff.mpr (div_ne_zero (ne_of_gt (lt_min ?_ ?_)) hNPos52.ne')
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 0)))
        (le_max_left _ _)
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 2)))
        (le_max_left _ _)
  have hT : (pairMaxRatio w v * pairValuationSup D w v) ^ 14 ≤
      ((w (v 0 + v 1) / supCoordValuation w v) ^ 7 * pairValuationSup D w v ^ 2 / pairMaxRatio w v ^ 5) ^ 7 := by
    rw [show (pairMaxRatio w v * pairValuationSup D w v) ^ 14 = ((pairMaxRatio w v * pairValuationSup D w v) ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    have e : (pairMaxRatio w v * pairValuationSup D w v) ^ 2 = pairMaxRatio w v ^ 7 * pairValuationSup D w v ^ 2 / pairMaxRatio w v ^ 5 := by
      rw [eq_div_iff (pow_ne_zero 5 hs0.ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e]
    exact (div_le_div_iff_of_pos_right (pow_pos hs0 5)).mpr
      (mul_le_mul_left (pow_le_pow_left' hsN 7) _)
  have hIndexJ : max (symbolOrMinorSize D w δ (v ∘ Equiv.swap 0 1)) (max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v)) =
      max (symbolOrMinorSize D w δ v) (max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v)) := by
    by_cases h0 : w (v 0) = supCoordValuation w v
    · exact rank_term_bound_of_matched D w δ v hWitness hap h2 hn hN hN' h0 hD
    · by_cases h1 : w (v 1) = supCoordValuation w v
      · have hu : NondegenerateSolution D (v ∘ Equiv.swap 0 1) := (submaximal_pairing_comp_perm D w v _).2.2 hWitness
        have hSwapInvol : (v ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = v := by
          funext i; simp [Equiv.swap_apply_self]
        have := rank_term_bound_of_matched D w δ (v ∘ Equiv.swap 0 1) hu hap h2 (by rw [hnn, hep]; exact hn)
          hN' (by rw [hSwapInvol]; exact hN) (by rw [hnA]; exact h1) hD
        rw [hSwapInvol, hDegreeEq19, hep, hnn] at this
        exact this.symm
      · exact rank_term_bound_after_pair_swap D w δ v hWitness hN hN' (lt_of_le_of_ne (valuation_le_coordinate_sup2 w v 0) h0)
          (lt_of_le_of_ne (valuation_le_coordinate_sup2 w v 1) h1) hD
  unfold localValuationBound
  rw [hep, hnn, hDegreeEq19, hbe, hnA]
  exact radius_max_eq_of_truncated_eq _ _ _ _ _ _ hn.le hT hIndexJ

theorem mixed_power_bounds_of_small_index (pairSupValue nn sc j : Γ) (hNonzero : nn ≤ pairSupValue) (hDegreeEq19 : sc ≤ 1) (hj : j ≤ nn) :
    (sc * pairSupValue) ^ 6 * j ^ 8 ≤ (pairSupValue * nn) ^ 7 ∧ j ^ 14 ≤ (pairSupValue * nn) ^ 7 := by
  constructor
  · calc (sc * pairSupValue) ^ 6 * j ^ 8 ≤ (1 * pairSupValue) ^ 6 * nn ^ 8 := by gcongr
      _ = pairSupValue ^ 6 * nn ^ 7 * nn := by rw [one_mul, pow_succ nn      7, mul_assoc]
      _ ≤ pairSupValue ^ 6 * nn ^ 7 * pairSupValue := by gcongr
      _ = (pairSupValue * nn) ^ 7 := by rw [mul_pow, pow_succ pairSupValue 6, mul_right_comm]
  · calc j ^ 14 ≤ nn ^ 14 := by gcongr
      _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
      _ ≤ pairSupValue ^ 7 * nn ^ 7 := by gcongr
      _ = (pairSupValue * nn) ^ 7 := by rw [mul_pow]

theorem mixed_power_bound_of_scaled_index (pairSupValue sc j γ : Γ) (hDegreeEq19 : sc ≠ 0) (hγ : γ ≤ sc)
    (hj : j * sc ^ 6 ≤ γ ^ 7 * pairSupValue) :
    (sc * pairSupValue) ^ 6 * j ^ 8 ≤ (γ ^ 7 * pairSupValue ^ 2 / sc ^ 5) ^ 7 ∧
      j ^ 14 ≤ (γ ^ 7 * pairSupValue ^ 2 / sc ^ 5) ^ 7 := by
  have hs : (0 : Γ) < sc := zero_lt_iff.2 hDegreeEq19
  have hScPowPos : (0 : Γ) < sc ^ 35 := pow_pos hs 35
  have e : (γ ^ 7 * pairSupValue ^ 2 / sc ^ 5) ^ 7 = γ ^ 49 * pairSupValue ^ 14 / sc ^ 35 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  constructor
  · rw [le_div_iff₀ hScPowPos]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 7)).1 ?_
    calc (sc * pairSupValue) ^ 6 * j ^ 8 * sc ^ 35 * sc ^ 7 = pairSupValue ^ 6 * (j * sc ^ 6) ^ 8 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ pairSupValue ^ 6 * (γ ^ 7 * pairSupValue) ^ 8 := by gcongr
      _ = γ ^ 49 * pairSupValue ^ 14 * γ ^ 7 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * pairSupValue ^ 14 * sc ^ 7 := by gcongr
  · rw [le_div_iff₀ hScPowPos]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 49)).1 ?_
    calc j ^ 14 * sc ^ 35 * sc ^ 49 = (j * sc ^ 6) ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ (γ ^ 7 * pairSupValue) ^ 14 := by gcongr
      _ = γ ^ 49 * γ ^ 49 * pairSupValue ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * sc ^ 49 * pairSupValue ^ 14 := by gcongr
      _ = γ ^ 49 * pairSupValue ^ 14 * sc ^ 49 := by rw [mul_right_comm]

theorem sup_four_comp_perm {α : Type} [SemilatticeSup α] [OrderBot α] (f : Fin 4 → α)
    (σ : Equiv.Perm (Fin 4)) : (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem block_vector_div_eq_deriv_sub {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : logDeriv2 D (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  unfold logDeriv2
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  field_simp
  field_simp at h
  linear_combination (-1) * h

theorem valuation_delta_neg_one_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have h2 : w (δ (1 + -1) - δ 1 - δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simpa using this
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, h0]; ring
  rw [e]
  exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2) h1

theorem delta_sub_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (b g : F) (hbg : w b ≤ w g) : w (δ (b - g) - δ b + δ g) ≤ w 2 * w g := by
  have h1 : w (δ (b + -g) - δ b - δ (-g)) ≤ w 2 * w g := by
    have := hap.add b (-g)
    rwa [Valuation.map_neg, max_eq_right hbg] at this
  have h2 : w (δ (-1 * g) - -1 * δ g - g * δ (-1)) ≤ w 2 * w g := by
    have := hap.mul (-1) g
    rwa [Valuation.map_neg, map_one, one_mul] at this
  have h3 : w (g * δ (-1)) ≤ w 2 * w g := by
    rw [map_mul, mul_comm]; exact mul_le_mul' (valuation_delta_neg_one_le w δ hap) le_rfl
  have e : δ (b - g) - δ b + δ g = (δ (b + -g) - δ b - δ (-g)) +
      (δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by
    rw [neg_one_mul, ← sub_eq_add_neg]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ h1 h2) h3

theorem rank_index_sub_error_le {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (u0 u1 denom17 : F)
    (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h3 : denom17 ≠ 0) (hbe : u0 + u1 ≠ 0) (hlt : w (u0 + u1) ≤ w u1)
    (heq : w u0 = w u1) :
    w ((u1 + u0) * halfSymbol D δ (u0 / denom17) ((u1 + u0) / denom17) / (u0 * denom17) +
      (u1 / u0) ^ 2 * ((u0 + u1) * halfSymbol D δ (u1 / denom17) ((u0 + u1) / denom17) / (u1 * denom17))) * w u1 ≤
      w (D ((u0 + u1) / denom17)) := by
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  rw [add_comm u1 u0]
  have hbg : w ((u0 + u1) / denom17) ≤ w (u1 / denom17) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hlt zero_le
  have hh : u0 / denom17 = (u0 + u1) / denom17 - u1 / denom17 := by ring
  have hDeltaBound := delta_sub_error_le w δ hap _ _ hbg
  rw [← hh] at hDeltaBound
  have hD : D (u0 / denom17) = D ((u0 + u1) / denom17) - D (u1 / denom17) := by rw [hh, map_sub]
  have hδ : δ (u0 / denom17) = (δ (u0 / denom17) - δ ((u0 + u1) / denom17) + δ (u1 / denom17)) +
      δ ((u0 + u1) / denom17) - δ (u1 / denom17) := by ring
  have key : (u0 + u1) * halfSymbol D δ (u0 / denom17) ((u0 + u1) / denom17) / (u0 * denom17) +
      (u1 / u0) ^ 2 * ((u0 + u1) * halfSymbol D δ (u1 / denom17) ((u0 + u1) / denom17) / (u1 * denom17)) =
      (δ (u0 / denom17) - δ ((u0 + u1) / denom17) + δ (u1 / denom17)) * D ((u0 + u1) / denom17) * denom17 /
        (2 * u0 ^ 2) := by
    unfold halfSymbol symbol
    rw [hD]
    generalize δ (u0 / denom17) - δ ((u0 + u1) / denom17) + δ (u1 / denom17) = e at hδ ⊢
    rw [hδ]
    generalize δ ((u0 + u1) / denom17) = P
    generalize δ (u1 / denom17) = Q
    generalize D ((u0 + u1) / denom17) = R
    generalize D (u1 / denom17) = S
    field_simp
    ring
  rw [key]
  generalize δ (u0 / denom17) - δ ((u0 + u1) / denom17) + δ (u1 / denom17) = e at hDeltaBound ⊢
  have hTwoPos4 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hw1 : (0 : Γ) < w u1 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h1)
  have hValPos : (0 : Γ) < w denom17 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h3)
  have he : w e * w denom17 ≤ w 2 * w u1 := by
    rw [map_div₀] at hDeltaBound
    have := mul_le_mul' hDeltaBound (le_refl (w denom17))
    rwa [mul_assoc, div_mul_cancel₀ _ hValPos.ne'] at this
  rw [map_div₀, map_mul, map_mul, map_mul, map_pow, heq, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos hTwoPos4 (pow_pos hw1 2))]
  calc w e * w (D ((u0 + u1) / denom17)) * w denom17 * w u1 =
        (w e * w denom17) * (w (D ((u0 + u1) / denom17)) * w u1) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
    _ ≤ (w 2 * w u1) * (w (D ((u0 + u1) / denom17)) * w u1) := by gcongr
    _ = w (D ((u0 + u1) / denom17)) * (w 2 * w u1 ^ 2) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel

theorem coordinate_sup_eq_max_of_pairs2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hValEq69 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) :
    supCoordValuation w v = max (w (v 1)) (w (v 3)) ∧ pairMaxRatio w v = min (w (v 1)) (w (v 3)) / supCoordValuation w v := by
  have hnA : supCoordValuation w v = max (w (v 1)) (w (v 3)) := by
    unfold supCoordValuation
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · show w (v 0) ≤ _; rw [hValEq69]; exact le_max_left _ _
      · exact le_max_left _ _
      · show w (v 2) ≤ _; rw [h23]; exact le_max_right _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  refine ⟨hnA, ?_⟩
  unfold pairMaxRatio; rw [hValEq69, h23, max_self, max_self]

theorem valuation_eq_of_unit_mul2 {F : Type} [Field F] (w : Valuation F Γ) {A B r : F} (hr : w r = 1)
    (h : A = r * B) : w A = w B := by
  rw [h, map_mul, hr, one_mul]

theorem valuation_mul_pow_seven_mono {F : Type} [Field F] (w : Valuation F Γ) (A z z' : F) (h : w z ≤ w z') :
    w (A * z ^ 7) ≤ w (A * z' ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]; gcongr

theorem weighted_deriv_quotient_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a3 : F} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0) :
    a3 * D ((a0 + a1) / a3) = (a0 + a1) * logDeriv2 D (a1 / a3) + a0 * logDeriv2 D (a0 / a1) := by
  rw [block_vector_div_eq_deriv_sub D h1 h3, block_vector_div_eq_deriv_sub D h0 h1, Derivation.leibniz_div, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem deriv_pair_identity_of_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a2 a3 : F} (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) (hs : a0 + a1 + a2 + a3 = 0) :
    D ((a0 + a1) / a3) = -((a2 / a3) * logDeriv2 D (a2 / a3)) := by
  have e : a0 + a1 = -(a2 + a3) := by linear_combination hs
  rw [e, block_vector_div_eq_deriv_sub D h2 h3, Derivation.leibniz_div, map_neg, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem pair_weight_bound_of_equal_values {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (hValEq69 : w (v 0) = w (v 1))
    (h23 : w (v 2) = w (v 3)) (y : F) (hy : w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3))) :
    w ((∏ i, v i) * y ^ 7) * supCoordValuation w v ^ 3 ≤ pairValuationMax D w v ∨
      w ((∏ i, v i) * y ^ 7) * supCoordValuation w v ^ 3 * pairMaxRatio w v ^ 6 ≤
        (w (v 0 + v 1) / supCoordValuation w v) ^ 7 * pairValuationSup D w v := by
  have n0 := hWitness.ne 0
  have n1 := hWitness.ne 1
  have hNe2 := hWitness.ne 2
  have hEntryThree3 := hWitness.ne 3
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hWitness.eq; rwa [Fin.sum_univ_four] at this
  have hProdEq54 : ∏ i, v i = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  obtain ⟨hnA, hDegreeEq19⟩ := coordinate_sup_eq_max_of_pairs2 w v hValEq69 h23
  have hpp : ∀ i j, pp D w v i j ≤ pairValuationSup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hRatio01Val : w (v 0 / v 1) = 1 := by
    rw [map_div₀, hValEq69, div_self ((Valuation.ne_zero_iff w).2 n1)]
  have hRatio23Val : w (v 2 / v 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 hEntryThree3)]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have hPos71 : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hEntryThree3)
  have hBoundPair := deriv_pair_identity_of_sum_zero D hNe2 hEntryThree3 hs
  rcases le_total (w (v 3)) (w (v 1)) with hA | hB
  ·
    left
    unfold pairValuationMax
    refine le_trans ?_ (le_max_right (pp D w v 0 1) (pp D w v 2 3))
    unfold pp
    rw [hnA, max_eq_left hA, le_div_iff₀ (pow_pos p1 2)]
    have key : w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) ≤ w (v 2 * v 3 * logDeriv2 D (v 2 / v 3) ^ 7) := by
      calc w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) = w ((∏ i, v i) / v 1 ^ 2 * (y * v 1) ^ 7) := by
            congr 1; field_simp
        _ ≤ w ((∏ i, v i) / v 1 ^ 2 * D ((v 0 + v 1) / v 3) ^ 7) :=
            valuation_mul_pow_seven_mono w _ _ _ (by rw [map_mul]; exact hy)
        _ = w (v 2 * v 3 * logDeriv2 D (v 2 / v 3) ^ 7) := by
            apply valuation_eq_of_unit_mul2 w (r := -((v 0 / v 1) * (v 2 / v 3) ^ 7))
              (by rw [Valuation.map_neg, map_mul, map_pow, hRatio01Val, hRatio23Val, one_pow, one_mul])
            rw [hBoundPair, hProdEq54]; field_simp
    simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key
  ·
    have hW := weighted_deriv_quotient_identity D n0 n1 hEntryThree3
    have hYLe2 : w (y * v 1 * v 3) ≤ w (v 3 * D ((v 0 + v 1) / v 3)) := by
      rw [map_mul, map_mul, map_mul, mul_comm (w (v 3))]; exact mul_le_mul' hy le_rfl
    have hDerivLeMax : w (v 3 * D ((v 0 + v 1) / v 3)) ≤
        max (w ((v 0 + v 1) * logDeriv2 D (v 1 / v 3))) (w (v 0 * logDeriv2 D (v 0 / v 1))) := by
      rw [hW]; exact Valuation.map_add _ _ _
    rcases le_max_iff.1 (hYLe2.trans hDerivLeMax) with hi | hi
    · right
      refine le_trans ?_ (mul_le_mul' le_rfl (hpp 1 3))
      unfold pp
      rw [hDegreeEq19, hnA, max_eq_right hB, min_eq_left hB]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) ≤
          w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * logDeriv2 D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) =
              w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                ((v 0 + v 1) * logDeriv2 D (v 1 / v 3)) ^ 7) := valuation_mul_pow_seven_mono w _ _ _ hi
          _ = w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * logDeriv2 D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
              apply valuation_eq_of_unit_mul2 w (r := (v 0 / v 1) * (v 2 / v 3))
                (by rw [map_mul, hRatio01Val, hRatio23Val, one_mul])
              rw [hProdEq54]; field_simp
      simpa only [map_mul, map_pow, map_div₀] using key
    · left
      unfold pairValuationMax
      refine le_trans ?_ (le_max_left (pp D w v 0 1) (pp D w v 2 3))
      unfold pp
      rw [hnA, max_eq_right hB, le_div_iff₀ (pow_pos hPos71 2)]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) ≤ w (v 0 * v 1 * logDeriv2 D (v 0 / v 1) ^ 7) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) =
              w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (v 0 * logDeriv2 D (v 0 / v 1)) ^ 7) :=
              valuation_mul_pow_seven_mono w _ _ _ hi
          _ = w (v 0 * v 1 * logDeriv2 D (v 0 / v 1) ^ 7) := by
              apply valuation_eq_of_unit_mul2 w (r := (v 0 / v 1) ^ 7 * (v 2 / v 3))
                (by rw [map_mul, map_pow, hRatio01Val, hRatio23Val, one_pow, one_mul])
              rw [hProdEq54]; field_simp
      simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key

theorem radius_comparison_of_equal_pairs {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : LocalSymbolBounds) (hWitness : NondegenerateSolution D v)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hn : pairValuationMax D w v < pairValuationSup D w v)
    (hN : LocalConfiguration D w v) : localValuationBound D w δ (v ∘ Equiv.swap 0 1) = localValuationBound D w δ v := by
  have n0 := hWitness.ne 0
  have n1 := hWitness.ne 1
  have hEntryThree3 := hWitness.ne 3
  have hbe : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hWitness.eq; rwa [Fin.sum_univ_four] at this
  have hb1 : w (v 0 + v 1) < w (v 1) := hN.2.1
  have hBoundLe20 : w (v 0 + v 1) < w (v 3) := hN.2.2
  have hValEq69 : w (v 0) = w (v 1) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h23 : w (v 2) = w (v 3) := by
    have e : v 2 = -(v 0 + v 1) + -v 3 := by linear_combination hs
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have hPos71 : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hEntryThree3)
  obtain ⟨hnA, hDegreeEq19⟩ := coordinate_sup_eq_max_of_pairs2 w v hValEq69 h23
  have e0 : (v ∘ Equiv.swap 0 1) 0 = v 1 := by simp
  have e1 : (v ∘ Equiv.swap 0 1) 1 = v 0 := by simp
  have e2 : (v ∘ Equiv.swap 0 1) 2 = v 2 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hFourthCase2 : (v ∘ Equiv.swap 0 1) 3 = v 3 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hMaxSwap2 : supCoordValuation w (v ∘ Equiv.swap 0 1) = supCoordValuation w v :=
    sup_four_comp_perm (fun i => w (v i)) (Equiv.swap 0 1)
  have hSwapEq3 : pairValuationSup D w (v ∘ Equiv.swap 0 1) = pairValuationSup D w v := (submaximal_pairing_comp_perm D w v (Equiv.swap 0 1)).1
  have hPair01Swap : pp D w (v ∘ Equiv.swap 0 1) 0 1 = pp D w v 0 1 := by
    unfold pp
    rw [hMaxSwap2, e0, e1]
    congr 1
    rw [block_vector_div_eq_deriv_sub D n1 n0, block_vector_div_eq_deriv_sub D n0 n1]
    have e : v 1 * v 0 * (D (v 1) / v 1 - D (v 0) / v 0) ^ 7 =
        -(v 0 * v 1 * (D (v 0) / v 0 - D (v 1) / v 1) ^ 7) := by ring
    rw [e, Valuation.map_neg]
  have hPair23Swap : pp D w (v ∘ Equiv.swap 0 1) 2 3 = pp D w v 2 3 := by
    unfold pp
    rw [hMaxSwap2, e2, hFourthCase2]
  have hnn' : pairValuationMax D w (v ∘ Equiv.swap 0 1) = pairValuationMax D w v := by
    unfold pairValuationMax
    rw [hPair01Swap, hPair23Swap]
  have hDegreeSwap : pairMaxRatio w (v ∘ Equiv.swap 0 1) = pairMaxRatio w v := by
    unfold pairMaxRatio
    rw [hMaxSwap2, e0, e1, e2, hFourthCase2, max_comm (w (v 1))]
  have hSumSwap : (v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1 = v 0 + v 1 := by
    rw [e0, e1, add_comm]
  have hN' : LocalConfiguration D w (v ∘ Equiv.swap 0 1) := by
    refine ⟨by rw [hnn', hSwapEq3]; exact hn, ?_, ?_⟩
    · rw [hSumSwap, e1, hValEq69]; exact hb1
    · rw [hSumSwap, hFourthCase2]; exact hBoundLe20
  have hProdSwap : ∏ i, (v ∘ Equiv.swap 0 1) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 1) v
  have hjs : symbolOrMinorSize D w δ v = w ((∏ i, v i) * scaledPairSumHalfSymbol D δ v ^ 7) * supCoordValuation w v ^ 3 := by
    unfold symbolOrMinorSize; rw [if_pos hN]
  have hJScaled : symbolOrMinorSize D w δ (v ∘ Equiv.swap 0 1) =
      w ((∏ i, v i) * scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 0 1) ^ 7) * supCoordValuation w v ^ 3 := by
    unfold symbolOrMinorSize; rw [if_pos hN', hProdSwap, hMaxSwap2]
  have hDegreeLeOne2 : pairMaxRatio w v ≤ 1 := by
    rw [hDegreeEq19, div_le_one₀ (by rw [hnA]; exact lt_max_of_lt_left p1), hnA]; exact min_le_max
  have hDegreeNeZero3 : pairMaxRatio w v ≠ 0 := by
    rw [hDegreeEq19]
    exact div_ne_zero (lt_min p1 hPos71).ne' (by rw [hnA]; exact (lt_max_of_lt_left p1).ne')
  have hγ : w (v 0 + v 1) / supCoordValuation w v ≤ pairMaxRatio w v := by
    rw [hDegreeEq19]; exact div_le_div_of_nonneg_right (le_min hb1.le hBoundLe20.le) zero_le
  have hYBound2 : ∀ y, w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) →
      max ((pairMaxRatio w v * pairValuationSup D w v) ^ 6 * (w ((∏ i, v i) * y ^ 7) * supCoordValuation w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * y ^ 7) * supCoordValuation w v ^ 3) ^ 14) ≤
      max ((pairValuationSup D w v * pairValuationMax D w v) ^ 7)
        (((w (v 0 + v 1) / supCoordValuation w v) ^ 7 * pairValuationSup D w v ^ 2 / pairMaxRatio w v ^ 5) ^ 7) := by
    intro y hy
    rcases pair_weight_bound_of_equal_values D w v hWitness hValEq69 h23 y hy with h | h
    · have := mixed_power_bounds_of_small_index (pairValuationSup D w v) (pairValuationMax D w v) (pairMaxRatio w v) _ hn.le hDegreeLeOne2 h
      exact max_le (this.1.trans (le_max_left _ _)) (this.2.trans (le_max_left _ _))
    · have := mixed_power_bound_of_scaled_index (pairValuationSup D w v) (pairMaxRatio w v) _ _ hDegreeNeZero3 hγ h
      exact max_le (this.1.trans (le_max_right _ _)) (this.2.trans (le_max_right _ _))
  have hz : localValuationBound D w δ v = max (max ((pairValuationSup D w v * pairValuationMax D w v) ^ 7)
      (((w (v 0 + v 1) / supCoordValuation w v) ^ 7 * pairValuationSup D w v ^ 2 / pairMaxRatio w v ^ 5) ^ 7))
      (max ((pairMaxRatio w v * pairValuationSup D w v) ^ 6 * (w ((∏ i, v i) * scaledPairSumHalfSymbol D δ v ^ 7) * supCoordValuation w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * scaledPairSumHalfSymbol D δ v ^ 7) * supCoordValuation w v ^ 3) ^ 14)) := by
    unfold localValuationBound; rw [hjs]
  have hz' : localValuationBound D w δ (v ∘ Equiv.swap 0 1) = max (max ((pairValuationSup D w v * pairValuationMax D w v) ^ 7)
      (((w (v 0 + v 1) / supCoordValuation w v) ^ 7 * pairValuationSup D w v ^ 2 / pairMaxRatio w v ^ 5) ^ 7))
      (max ((pairMaxRatio w v * pairValuationSup D w v) ^ 6 *
          (w ((∏ i, v i) * scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 0 1) ^ 7) * supCoordValuation w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 0 1) ^ 7) * supCoordValuation w v ^ 3) ^ 14)) := by
    unfold localValuationBound; rw [hJScaled, hSwapEq3, hnn', hDegreeSwap, hSumSwap, hMaxSwap2]
  by_cases hX : w (scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 0 1)) = w (scaledPairSumHalfSymbol D δ v)
  · rw [hz, hz']
    simp only [map_mul, map_pow, hX]
  · have hk : w (scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 0 1) + (v 1 / v 0) ^ 2 * scaledPairSumHalfSymbol D δ v) * w (v 1) ≤
        w (D ((v 0 + v 1) / v 3)) := by
      have hX' : scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 0 1) =
          (v 1 + v 0) * halfSymbol D δ (v 0 / v 3) ((v 1 + v 0) / v 3) / (v 0 * v 3) := by
        unfold scaledPairSumHalfSymbol; rw [e0, e1, hFourthCase2]
      rw [hX']
      exact rank_index_sub_error_le D w δ hap (v 0) (v 1) (v 3) n0 n1 hEntryThree3 hbe hb1.le hValEq69
    have hValScaledSymbol : w ((v 1 / v 0) ^ 2 * scaledPairSumHalfSymbol D δ v) = w (scaledPairSumHalfSymbol D δ v) := by
      rw [map_mul, map_pow, map_div₀, hValEq69, div_self p1.ne', one_pow, one_mul]
    rw [Valuation.map_add_of_distinct_val _ (by rw [hValScaledSymbol]; exact hX)] at hk
    have hy' : w (scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 0 1)) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) :=
      le_trans (mul_le_mul' (le_max_left _ _) le_rfl) hk
    have hy : w (scaledPairSumHalfSymbol D δ v) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) := by
      rw [← hValScaledSymbol]; exact le_trans (mul_le_mul' (le_max_right _ _) le_rfl) hk
    rw [hz, hz', max_eq_left (hYBound2 _ hy), max_eq_left (hYBound2 _ hy')]

theorem two_ne_zero_of_char_zero_algebra {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem block_vector_div_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : logDeriv2 D (a / b) = logDeriv2 D a - logDeriv2 D b := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem block_vector_div_self {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a : F} (ha : a ≠ 0) : logDeriv2 D (a / a) = 0 := by
  simp [logDeriv2, div_self ha]

theorem block_vector_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [block_vector_div_of_ne_zero D (hu i) (hu j), block_vector_div_of_ne_zero D (hu j) (hu i),
    show u j * u i * (logDeriv2 D (u j) - logDeriv2 D (u i)) ^ 7 =
      -(u i * u j * (logDeriv2 D (u i) - logDeriv2 D (u j)) ^ 7) by ring,
    Valuation.map_neg]

theorem rank_index_ratio_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (halfSymbol D δ (a / c) (b / c) - ((δ a / a - δ c / c) * (logDeriv2 D b - logDeriv2 D c) -
      (δ b / b - δ c / c) * (logDeriv2 D a - logDeriv2 D c)) / 2) ≤
      max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c))) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_char_zero_algebra (K := K)
  have hTwoPos4 : 0 < w 2 := (Valuation.pos_iff w).mpr h2
  have hErrorALe : w (δ a - a / c * δ c - c * δ (a / c)) ≤ w 2 * w a := by
    have := hap.mul (a / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ a hc] at this
  have hErrorBLe : w (δ b - b / c * δ c - c * δ (b / c)) ≤ w 2 * w b := by
    have := hap.mul (b / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ b hc] at this
  have key : halfSymbol D δ (a / c) (b / c) - ((δ a / a - δ c / c) * logDeriv2 D (b / c) -
      (δ b / b - δ c / c) * logDeriv2 D (a / c)) / 2 =
      ((δ b - b / c * δ c - c * δ (b / c)) / b * logDeriv2 D (a / c) -
        (δ a - a / c * δ c - c * δ (a / c)) / a * logDeriv2 D (b / c)) / 2 := by
    unfold halfSymbol symbol logDeriv2
    field_simp
    ring
  rw [← block_vector_div_of_ne_zero D hb hc, ← block_vector_div_of_ne_zero D ha hc, key, map_div₀,
    div_le_iff₀ hTwoPos4]
  refine (w.map_sub _ _).trans ?_
  have hb' : w ((δ b - b / c * δ c - c * δ (b / c)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr hb)]; exact hErrorBLe
  have ha' : w ((δ a - a / c * δ c - c * δ (a / c)) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr ha)]; exact hErrorALe
  rw [Valuation.map_mul, Valuation.map_mul]
  apply max_le
  · calc _ ≤ w 2 * w (logDeriv2 D (a / c)) := mul_le_mul' hb' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_left _ _) le_rfl
  · calc _ ≤ w 2 * w (logDeriv2 D (b / c)) := mul_le_mul' ha' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_right _ _) le_rfl

theorem coordinate_sup_pos2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : 0 < supCoordValuation w u := by
  exact lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hu i))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))

theorem coordinate_le_sup {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ supCoordValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem sup_coordinates_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : supCoordValuation w (u ∘ σ) = supCoordValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => coordinate_le_sup w u (σ i)
  · refine Finset.sup_le fun i _ => ?_
    have := coordinate_le_sup w (u ∘ σ) (σ.symm i)
    simpa using this

theorem pair_product_bound_of_factorization {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) :
    w ((∏ m, u m) * logDeriv2 D (u i / u j) ^ 7) / supCoordValuation w u ^ 4 =
      pp D w u i j * (w (u k * u l) / supCoordValuation w u ^ 2) := by
  unfold pp
  rw [hP, show u i * u j * (u k * u l) * logDeriv2 D (u i / u j) ^ 7 =
      u i * u j * logDeriv2 D (u i / u j) ^ 7 * (u k * u l) by ring, Valuation.map_mul,
    show supCoordValuation w u ^ 4 = supCoordValuation w u ^ 2 * supCoordValuation w u ^ 2 by rw [← pow_add], mul_div_mul_comm]

theorem cross_coordinate_product_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) :
    w (u k * u l) / supCoordValuation w u ^ 2 ≤ pairMaxRatio w u := by
  have hn := coordinate_sup_pos2 w u hu 0
  have hA : w (u k) ≤ max (w (u 0)) (w (u 1)) := by
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hB : w (u l) ≤ max (w (u 2)) (w (u 3)) := by
    rcases hl with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM : max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ supCoordValuation w u :=
    max_le (max_le (coordinate_le_sup w u 0) (coordinate_le_sup w u 1))
      (max_le (coordinate_le_sup w u 2) (coordinate_le_sup w u 3))
  unfold pairMaxRatio
  rw [div_le_iff₀ (pow_pos hn 2), Valuation.map_mul]
  calc w (u k) * w (u l) ≤ max (w (u 0)) (w (u 1)) * max (w (u 2)) (w (u 3)) := mul_le_mul' hA hB
    _ = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) *
        max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := (min_mul_max _ _).symm
    _ ≤ min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) * supCoordValuation w u := mul_le_mul' le_rfl hM
    _ = _ := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hn.ne']

theorem weighted_pair_bound_of_factorization {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hr : w (u k * u l) / supCoordValuation w u ^ 2 ≤ pairMaxRatio w u) :
    w ((∏ m, u m) * logDeriv2 D (u i / u j) ^ 7) / supCoordValuation w u ^ 4 ≤
      max (pairMaxRatio w u * pairValuationSup D w u) (pairValuationMax D w u) := by
  rw [pair_product_bound_of_factorization D w u i j k l hP, mul_comm (pairMaxRatio w u)]
  exact le_max_of_le_left (mul_le_mul'
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hr)

theorem scaled_pair_bound_of_factorization {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hpp : pp D w u i j ≤ pairValuationMax D w u)
    (hu : ∀ i, u i ≠ 0) :
    w ((∏ m, u m) * logDeriv2 D (u i / u j) ^ 7) / supCoordValuation w u ^ 4 ≤
      max (pairMaxRatio w u * pairValuationSup D w u) (pairValuationMax D w u) := by
  rw [pair_product_bound_of_factorization D w u i j k l hP]
  have hn := coordinate_sup_pos2 w u hu 0
  have hr : w (u k * u l) / supCoordValuation w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), Valuation.map_mul, pow_two]
    exact mul_le_mul' (coordinate_le_sup w u k) (coordinate_le_sup w u l)
  exact le_max_of_le_right (by simpa using mul_le_mul' hpp hr)

theorem pair_product_bound_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w ((∏ m, u m) * logDeriv2 D (u i / u j) ^ 7) / supCoordValuation w u ^ 4 ≤
      max (pairMaxRatio w u * pairValuationSup D w u) (pairValuationMax D w u) := by
  have hValEq69 : pp D w u 0 1 ≤ pairValuationMax D w u := le_max_left _ _
  have hValEq61 : pp D w u 1 0 ≤ pairValuationMax D w u := (block_vector_ratio_bound D w u hu 1 0).trans_le hValEq69
  have h23 : pp D w u 2 3 ≤ pairValuationMax D w u := le_max_right _ _
  have h32 : pp D w u 3 2 ≤ pairValuationMax D w u := (block_vector_ratio_bound D w u hu 3 2).trans_le h23
  have hCross02 := cross_coordinate_product_bound w u hu 0 2 (by simp) (by simp)
  have hCross03 := cross_coordinate_product_bound w u hu 0 3 (by simp) (by simp)
  have hWeightLe4 := cross_coordinate_product_bound w u hu 1 2 (by simp) (by simp)
  have hDiffOneThreeBound := cross_coordinate_product_bound w u hu 1 3 (by simp) (by simp)
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (rw [div_self (hu _)]; simp [logDeriv2])
    | (refine scaled_pair_bound_of_factorization D w u _ _ 2 3 ?_ hValEq69 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine scaled_pair_bound_of_factorization D w u _ _ 2 3 ?_ hValEq61 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine scaled_pair_bound_of_factorization D w u _ _ 0 1 ?_ h23 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine scaled_pair_bound_of_factorization D w u _ _ 0 1 ?_ h32 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine weighted_pair_bound_of_factorization D w u _ _ 0 2 ?_ hCross02; simp only [Fin.prod_univ_four]; ring1)
    | (refine weighted_pair_bound_of_factorization D w u _ _ 0 3 ?_ hCross03; simp only [Fin.prod_univ_four]; ring1)
    | (refine weighted_pair_bound_of_factorization D w u _ _ 1 2 ?_ hWeightLe4; simp only [Fin.prod_univ_four]; ring1)
    | (refine weighted_pair_bound_of_factorization D w u _ _ 1 3 ?_ hDiffOneThreeBound; simp only [Fin.prod_univ_four]; ring1)

theorem valuation_prod_four_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    w (∏ m, u m) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2))) ^ 7 /
      supCoordValuation w u ^ 4 ≤ max (pairMaxRatio w u * pairValuationSup D w u) (pairValuationMax D w u) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w (logDeriv2 D (u c.1 / u c.2)))
  rw [hc]
  have := pair_product_bound_of_nonzero D w u hu c.1 c.2
  rwa [Valuation.map_mul, Valuation.map_pow] at this

theorem max_pow_seven_eq_of_unit_add {F : Type} [Field F] (w : Valuation F Γ) (P : F) (N T E : Γ) (x y ζ : F)
    (hζ : w ζ = 1) (h : w (x + ζ * y) ≤ E) (hE : w P * E ^ 7 / N ≤ T) :
    max (w (P * x ^ 7) / N) T = max (w (P * y ^ 7) / N) T := by
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  by_cases hxy : w x = w y
  · rw [hxy]
  · have hy' : w (ζ * y) = w y := by rw [Valuation.map_mul, hζ, one_mul]
    have hmax : w (x + ζ * y) = max (w x) (w y) := by
      rw [← hy']; exact w.map_add_of_distinct_val (by rwa [hy'])
    have hx : w x ≤ E := (le_max_left _ _).trans (hmax ▸ h)
    have hy : w y ≤ E := (le_max_right _ _).trans (hmax ▸ h)
    have mono : ∀ t, t ≤ E → w P * t ^ 7 / N ≤ T := fun t ht => le_trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' ht 7)) le_rfl) hE
    rw [max_eq_right (mono _ hx), max_eq_right (mono _ hy)]

theorem mixed_power_max_eq_of_scale_bound (e n s j t : Γ) (hn : n ≤ e) (ht : s ^ 14 ≤ t) :
    max (max ((e * n) ^ 7) t) (max (s ^ 6 * j ^ 8) (j ^ 14)) =
      max (max ((e * n) ^ 7) t) (max j (max s n) ^ 14) := by
  have hp : ∀ a b : Γ, max a b ^ 14 = max (a ^ 14) (b ^ 14) := fun a b =>
    (pow_left_mono 14).map_max
  rw [hp, hp]
  have hnn : n ^ 14 ≤ (e * n) ^ 7 := by
    rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
  have hsj : s ^ 6 * j ^ 8 ≤ max (s ^ 14) (j ^ 14) := by
    rcases le_total s j with h | h
    · calc s ^ 6 * j ^ 8 ≤ j ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' h 6) le_rfl
        _ = j ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_right _ _
    · calc s ^ 6 * j ^ 8 ≤ s ^ 6 * s ^ 8 := mul_le_mul' le_rfl (pow_le_pow_left' h 8)
        _ = s ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_left _ _
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply max_le
    · refine hsj.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))
      · exact le_max_of_le_right (le_max_of_le_left le_rfl)
    · exact le_max_of_le_right (le_max_of_le_left le_rfl)
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact le_max_of_le_right (le_max_right _ _)
    · apply max_le
      · exact le_max_of_le_left (le_max_of_le_right ht)
      · exact le_max_of_le_left (le_max_of_le_left hnn)

theorem coordinate_scale_pos {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) : 0 < pairMaxRatio w u := by
  have h0 := (Valuation.pos_iff w).mpr (hu 0)
  have h2 := (Valuation.pos_iff w).mpr (hu 2)
  unfold pairMaxRatio
  exact zero_lt_iff.mpr (div_ne_zero
    (lt_min (lt_max_of_lt_left h0) (lt_max_of_lt_left h2)).ne'
    (coordinate_sup_pos2 w u hu 0).ne')

theorem pair_bound_of_min_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1)) :
    (pairMaxRatio w u * pairValuationSup D w u) ^ 14 ≤
      ((w (u 0 + u 1) / supCoordValuation w u) ^ 7 * pairValuationSup D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 := by
  have hDegreeEq19 := coordinate_scale_pos w u hu
  have h1 : pairMaxRatio w u ≤ w (u 0 + u 1) / supCoordValuation w u := by
    unfold pairMaxRatio; rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hs le_rfl
  have e1 : pairMaxRatio w u ^ 7 * pairValuationSup D w u ^ 2 / pairMaxRatio w u ^ 5 = (pairMaxRatio w u * pairValuationSup D w u) ^ 2 := by
    rw [show pairMaxRatio w u ^ 7 = pairMaxRatio w u ^ 5 * pairMaxRatio w u ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hDegreeEq19.ne'), mul_pow]
  calc (pairMaxRatio w u * pairValuationSup D w u) ^ 14 = ((pairMaxRatio w u * pairValuationSup D w u) ^ 2) ^ 7 := by rw [← pow_mul]
    _ = (pairMaxRatio w u ^ 7 * pairValuationSup D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7 := by rw [e1]
    _ ≤ _ := pow_le_pow_left' (by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h1 7) le_rfl)                     le_rfl) 7

theorem max_valuation_le_add {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  have := w.map_sub (a + b) b
  rw [add_sub_cancel_right] at this
  exact this.trans (max_le le_rfl h)

theorem valuation_right_eq_of_add_lt {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w (a + b) < w a) : w b = w a := by
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with hlt | hgt
  · rw [w.map_add_eq_of_lt_left hlt] at h; exact lt_irrefl _ h
  · rw [w.map_add_eq_of_lt_right hgt] at h; exact lt_irrefl _ (h.trans hgt)

theorem pair_cancellation_of_pairing_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (hn : pairValuationMax D w u < pairValuationSup D w u)
    (hN : ¬ LocalConfiguration D w u) :
    min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1) := by
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination heq
  unfold LocalConfiguration at hN
  push Not at hN
  by_cases h1 : w (u 0 + u 1) < w (u 1)
  · have h3 := hN hn h1
    refine min_le_of_right_le ?_
    have := max_valuation_le_add w (u 2) (u 3) (by rw [h23, Valuation.map_neg]; exact h3)
    rwa [h23, Valuation.map_neg] at this
  · exact min_le_of_left_le (max_valuation_le_add w (u 0) (u 1) (not_lt.mp h1))

theorem four_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : a + b ≠ 0)
    (hsum : a + b + c + d = 0) :
    logDeriv2 D (a / c) = logDeriv2 D (a / b) * (b / (a + b)) - logDeriv2 D (c / d) * (d / (c + d)) := by
  rw [block_vector_div_of_ne_zero D ha hc, block_vector_div_of_ne_zero D ha hb, block_vector_div_of_ne_zero D hc hd]
  obtain rfl : d = -(a + b + c) := by linear_combination hsum
  rw [show c + -(a + b + c) = -(a + b) by ring]
  have hab' : -(a + b) ≠ 0 := neg_ne_zero.mpr hab
  have habc : a + b + c ≠ 0 := fun h => hd (by rw [h, neg_zero])
  have hcab : c + a + b ≠ 0 := fun h => habc (by linear_combination h)
  unfold logDeriv2
  simp only [map_neg, map_add]
  field_simp
  ring

theorem valuation_div_le_one_of_sup {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x s : F)
    (hx : w x ≤ supCoordValuation w u) (hs : supCoordValuation w u ≤ w s) (hs0 : s ≠ 0) : w (x / s) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).mpr hs0)]
  exact hx.trans hs

theorem cross_ratio_block_vector_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i i' j j' : Fin 4)
    (hsum : u i + u i' + u j + u j' = 0) (hs : supCoordValuation w u ≤ w (u i + u i')) :
    pp D w u i j ≤ max (pp D w u i i') (pp D w u j j') := by
  have hn := coordinate_sup_pos2 w u hu 0
  have hab : u i + u i' ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hs; exact (not_le.mpr hn) hs
  have hcd : u j + u j' = -(u i + u i') := by linear_combination hsum
  have hSumNeZero : u j + u j' ≠ 0 := by rw [hcd]; exact neg_ne_zero.mpr hab
  have hs' : supCoordValuation w u ≤ w (u j + u j') := by rwa [hcd, Valuation.map_neg]
  have hX : w (u i * u j * (logDeriv2 D (u i / u i') * (u i' / (u i + u i'))) ^ 7) ≤
      w (u i * u i' * logDeriv2 D (u i / u i') ^ 7) := by
    have e : u i * u j * (logDeriv2 D (u i / u i') * (u i' / (u i + u i'))) ^ 7 =
        u i * u i' * logDeriv2 D (u i / u i') ^ 7 * (u j / (u i + u i') * (u i' / (u i + u i')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (valuation_div_le_one_of_sup w u _ _ (coordinate_le_sup w u j) hs hab)
      (pow_le_one' (valuation_div_le_one_of_sup w u _ _ (coordinate_le_sup w u i') hs hab) 6)
  have hY : w (u i * u j * (logDeriv2 D (u j / u j') * (u j' / (u j + u j'))) ^ 7) ≤
      w (u j * u j' * logDeriv2 D (u j / u j') ^ 7) := by
    have e : u i * u j * (logDeriv2 D (u j / u j') * (u j' / (u j + u j'))) ^ 7 =
        u j * u j' * logDeriv2 D (u j / u j') ^ 7 * (u i / (u j + u j') * (u j' / (u j + u j')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (valuation_div_le_one_of_sup w u _ _ (coordinate_le_sup w u i) hs' hSumNeZero)
      (pow_le_one' (valuation_div_le_one_of_sup w u _ _ (coordinate_le_sup w u j') hs' hSumNeZero) 6)
  have key : ∀ X Y : F, w (u i * u j * (X - Y) ^ 7) ≤
      max (w (u i * u j * X ^ 7)) (w (u i * u j * Y ^ 7)) := by
    intro X Y
    simp only [Valuation.map_mul, Valuation.map_pow]
    rcases le_total (w X) (w Y) with h | h
    · exact le_max_of_le_right (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le h le_rfl)) 7))
    · exact le_max_of_le_left (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le le_rfl h)) 7))
  have mono : Monotone fun x : Γ => x / supCoordValuation w u ^ 2 := fun a b h => by
    simp only [div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  unfold pp
  rw [four_log_deriv_identity D (hu i) (hu i') (hu j) (hu j') hab hsum, ← mono.map_max]
  exact mono ((key _ _).trans (max_le_max hX hY))

theorem pair_bound_of_coordinate_sup {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (hs : supCoordValuation w u ≤ w (u 0 + u 1)) :
    pairValuationSup D w u ≤ pairValuationMax D w u := by
  have hNonzero := hu.ne
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : supCoordValuation w u ≤ w (u 2 + u 3) := by
    rwa [show u 2 + u 3 = -(u 0 + u 1) by linear_combination heq, Valuation.map_neg]
  have hValEq61 : supCoordValuation w u ≤ w (u 1 + u 0) := by rwa [add_comm]
  have h32 : supCoordValuation w u ≤ w (u 3 + u 2) := by rwa [add_comm]
  have hPairLe3 : pp D w u 0 1 ≤ pairValuationMax D w u := le_max_left _ _
  have hPair10Le : pp D w u 1 0 ≤ pairValuationMax D w u := (block_vector_ratio_bound D w u hNonzero 1 0).trans_le hPairLe3
  have hPairTwoThreeLe : pp D w u 2 3 ≤ pairValuationMax D w u := le_max_right _ _
  have hPair32Le : pp D w u 3 2 ≤ pairValuationMax D w u := (block_vector_ratio_bound D w u hNonzero 3 2).trans_le hPairTwoThreeLe
  unfold pairValuationSup
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (unfold pp; rw [div_self (hNonzero _)]; simp [logDeriv2])
    | exact hPairLe3 | exact hPair10Le | exact hPairTwoThreeLe | exact hPair32Le
    | exact (cross_ratio_block_vector_bound D w u hNonzero 0 1 2 3 (by linear_combination heq) hs).trans
        (max_le hPairLe3 hPairTwoThreeLe)
    | exact (cross_ratio_block_vector_bound D w u hNonzero 0 1 3 2 (by linear_combination heq) hs).trans
        (max_le hPairLe3 hPair32Le)
    | exact (cross_ratio_block_vector_bound D w u hNonzero 1 0 2 3 (by linear_combination heq) hValEq61).trans
        (max_le hPair10Le hPairTwoThreeLe)
    | exact (cross_ratio_block_vector_bound D w u hNonzero 1 0 3 2 (by linear_combination heq) hValEq61).trans
        (max_le hPair10Le hPair32Le)
    | exact (cross_ratio_block_vector_bound D w u hNonzero 2 3 0 1 (by linear_combination heq) h23).trans
        (max_le hPairTwoThreeLe hPairLe3)
    | exact (cross_ratio_block_vector_bound D w u hNonzero 2 3 1 0 (by linear_combination heq) h23).trans
        (max_le hPairTwoThreeLe hPair10Le)
    | exact (cross_ratio_block_vector_bound D w u hNonzero 3 2 0 1 (by linear_combination heq) h32).trans
        (max_le hPair32Le hPairLe3)
    | exact (cross_ratio_block_vector_bound D w u hNonzero 3 2 1 0 (by linear_combination heq) h32).trans
        (max_le hPair32Le hPair10Le)

theorem valuation_block_vector_ratio_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w (logDeriv2 D (u i / u j)) ≤ Finset.univ.sup fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)) :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2))) (Finset.mem_univ (i, j))

theorem valuation_mul_le_of_bounds {F : Type} [Field F] (w : Valuation F Γ) (t e : F) (N E : Γ)
    (ht : w t ≤ N) (he : w e ≤ E) : w (t * e) ≤ E * N := by
  rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' he ht

theorem four_term_determinant_identity {F : Type} [Field F] (a0 a1 a2 a3 lCoeffFirst L1 L2 lCoeffLast M0 mOne M2 mCoeffLast : F)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) :
    ((lCoeffLast - L1) * (M0 - mOne) - (lCoeffFirst - L1) * (mCoeffLast - mOne)) / 2 + a2 / a3 * (((L2 - L1) * (M0 - mOne) - (lCoeffFirst -
        L1) * (M2 - mOne)) / 2) =
      (a1 * ((L1 - lCoeffLast) * (M0 - mCoeffLast) - (lCoeffFirst - lCoeffLast) * (mOne - mCoeffLast)) / 2 + a2 * ((L2 - lCoeffLast) * (M0 - mCoeffLast) -
          (lCoeffFirst - lCoeffLast) * (M2 - mCoeffLast)) / 2 -
        a0 * ((lCoeffFirst - lCoeffLast) * (mOne - mCoeffLast) - (L1 - lCoeffLast) * (M0 - mCoeffLast)) / 2 - a2 * ((L2 - lCoeffLast) * (mOne - mCoeffLast) -
            (L1 - lCoeffLast) * (M2 - mCoeffLast)) / 2) / a3 := by
  obtain rfl : a0 = -(a1 + a2 + a3) := by linear_combination h
  field_simp
  ring

theorem swap_pairs_eq_permutation {F : Type} [Field F] (u : Fin 4 → F) :
    swapPairs3 u = u ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 :
      Equiv.Perm (Fin 4)) := by
  funext i
  fin_cases i <;> simp [swapPairs3, Equiv.swap_apply_of_ne_of_ne]

theorem coordinate_sup_swap_pairs3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    supCoordValuation w (swapPairs3 u) = supCoordValuation w u := by
  rw [swap_pairs_eq_permutation, sup_coordinates_comp_perm]

theorem prod_swap_pairs {F : Type} [Field F] (u : Fin 4 → F) :
    ∏ m, swapPairs3 u m = ∏ m, u m := by
  simp [swapPairs3, Fin.prod_univ_four]; ring

theorem rank_term_swap_pairs_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (hn : pairValuationMax D w u < pairValuationSup D w u)
    (hN : ¬ LocalConfiguration D w u) :
    localValuationBound D w δ u = max (max ((pairValuationSup D w u * pairValuationMax D w u) ^ 7)
      (((w (u 0 + u 1) / supCoordValuation w u) ^ 7 * pairValuationSup D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7))
      (max (symbolOrMinorSize D w δ u) (max (pairMaxRatio w u * pairValuationSup D w u) (pairValuationMax D w u)) ^ 14) := by
  unfold localValuationBound
  exact mixed_power_max_eq_of_scale_bound _ _ _ _ _ hn.le
    (pair_bound_of_min_coordinate D w u hu.ne (pair_cancellation_of_pairing_gap D w u hu hn hN))

theorem determinant_approximation_bound {F : Type} [Field F] (w : Valuation F Γ) (x y L1 L2 lCoeffLast mOne M2 mCoeffLast : F)
    (E : Γ) (hx : w (x - ((L1 - lCoeffLast) * (M2 - mCoeffLast) - (L2 - lCoeffLast) * (mOne - mCoeffLast)) / 2) ≤ E)
    (hy : w (y - ((L1 - L2) * (mCoeffLast - M2) - (lCoeffLast - L2) * (mOne - M2)) / 2) ≤ E) :
    w (x + 1 * y) ≤ E := by
  rw [show x + 1 * y = (x - ((L1 - lCoeffLast) * (M2 - mCoeffLast) - (L2 - lCoeffLast) * (mOne - mCoeffLast)) / 2) +
    (y - ((L1 - L2) * (mCoeffLast - M2) - (lCoeffLast - L2) * (mOne - M2)) / 2) by ring]
  exact Valuation.map_add_le w hx hy

theorem determinant_error_of_four_sum_zero {F : Type} [Field F] (w : Valuation F Γ)
    (x y p1 p2 r1 r2 a0 a1 a2 a3 lCoeffFirst L1 L2 lCoeffLast M0 mOne M2 mCoeffLast : F) (E : Γ)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) (hζ : w (a2 / a3) = 1)
    (ha0 : w a0 ≤ w a3) (ha1Le : w a1 ≤ w a3) (ha2Le : w a2 ≤ w a3)
    (hx : w (x - ((lCoeffLast - L1) * (M0 - mOne) - (lCoeffFirst - L1) * (mCoeffLast - mOne)) / 2) ≤ E)
    (hy : w (y - ((L2 - L1) * (M0 - mOne) - (lCoeffFirst - L1) * (M2 - mOne)) / 2) ≤ E)
    (hp1 : w (p1 - ((L1 - lCoeffLast) * (M0 - mCoeffLast) - (lCoeffFirst - lCoeffLast) * (mOne - mCoeffLast)) / 2) ≤ E)
    (hp2 : w (p2 - ((L2 - lCoeffLast) * (M0 - mCoeffLast) - (lCoeffFirst - lCoeffLast) * (M2 - mCoeffLast)) / 2) ≤ E)
    (hr1 : w (r1 - ((lCoeffFirst - lCoeffLast) * (mOne - mCoeffLast) - (L1 - lCoeffLast) * (M0 - mCoeffLast)) / 2) ≤ E)
    (hCrossMax : w (r2 - ((L2 - lCoeffLast) * (mOne - mCoeffLast) - (L1 - lCoeffLast) * (M2 - mCoeffLast)) / 2) ≤ E)
    (hFirstComboLe : w (a1 * p1 + a2 * p2) ≤ E * w a3) (hSecondLe8 : w (a0 * r1 + a2 * r2) ≤ E * w a3) :
    w (x + a2 / a3 * y) ≤ E := by
  have hIdentity19 := four_term_determinant_identity a0 a1 a2 a3 lCoeffFirst L1 L2 lCoeffLast M0 mOne M2 mCoeffLast h h3
  rw [show x + a2 / a3 * y = (x - ((lCoeffLast - L1) * (M0 - mOne) - (lCoeffFirst - L1) * (mCoeffLast - mOne)) / 2) +
      a2 / a3 * (y - ((L2 - L1) * (M0 - mOne) - (lCoeffFirst - L1) * (M2 - mOne)) / 2) +
      ((a1 * p1 + a2 * p2) - a1 * (p1 - ((L1 - lCoeffLast) * (M0 - mCoeffLast) - (lCoeffFirst - lCoeffLast) * (mOne - mCoeffLast)) / 2) -
        a2 * (p2 - ((L2 - lCoeffLast) * (M0 - mCoeffLast) - (lCoeffFirst - lCoeffLast) * (M2 - mCoeffLast)) / 2) - (a0 * r1 + a2 * r2) +
        a0 * (r1 - ((lCoeffFirst - lCoeffLast) * (mOne - mCoeffLast) - (L1 - lCoeffLast) * (M0 - mCoeffLast)) / 2) +
        a2 * (r2 - ((L2 - lCoeffLast) * (mOne - mCoeffLast) - (L1 - lCoeffLast) * (M2 - mCoeffLast)) / 2)) / a3 by
      linear_combination hIdentity19]
  have hpos : 0 < w a3 := (Valuation.pos_iff w).mpr h3
  refine Valuation.map_add_le w (Valuation.map_add_le w hx ?_) ?_
  · rw [Valuation.map_mul, hζ, one_mul]; exact hy
  · rw [map_div₀, div_le_iff₀ hpos]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (Valuation.map_sub_le w hFirstComboLe ?_) ?_) hSecondLe8) ?_) ?_
    · exact valuation_mul_le_of_bounds w _ _ _ _ ha1Le hp1
    · exact valuation_mul_le_of_bounds w _ _ _ _ ha2Le hp2
    · exact valuation_mul_le_of_bounds w _ _ _ _ ha0 hr1
    · exact valuation_mul_le_of_bounds w _ _ _ _ ha2Le hCrossMax

theorem radius_bound_of_determinant_error {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : LocalSymbolBounds) (hWitness : NondegenerateSolution D v)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hn : pairValuationMax D w v < pairValuationSup D w v)
    (hN : ¬ LocalConfiguration D w v) : localValuationBound D w δ (v ∘ Equiv.swap 2 3) = localValuationBound D w δ v := by
  have hNonzero := hWitness.ne
  have heq : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hWitness.eq
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have hFourthCase2 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hv' : NondegenerateSolution D (v ∘ Equiv.swap 2 3) := (submaximal_pairing_comp_perm D w v (Equiv.swap 2 3)).2.2 hWitness
  have hnA : supCoordValuation w (v ∘ Equiv.swap 2 3) = supCoordValuation w v := sup_coordinates_comp_perm w v _
  have hep : pairValuationSup D w (v ∘ Equiv.swap 2 3) = pairValuationSup D w v := (submaximal_pairing_comp_perm D w v (Equiv.swap 2 3)).1
  have hPairEq12 : pp D w (v ∘ Equiv.swap 2 3) 0 1 = pp D w v 0 1 := by unfold pp; rw [e0, e1, hnA]
  have hPairSwap2 : pp D w (v ∘ Equiv.swap 2 3) 2 3 = pp D w v 2 3 := by
    rw [← block_vector_ratio_bound D w v hNonzero 3 2]; unfold pp; rw [e2, hFourthCase2, hnA]
  have hnn : pairValuationMax D w (v ∘ Equiv.swap 2 3) = pairValuationMax D w v := by unfold pairValuationMax; rw [hPairEq12, hPairSwap2]
  have hDegreeEq19 : pairMaxRatio w (v ∘ Equiv.swap 2 3) = pairMaxRatio w v := by
    unfold pairMaxRatio; rw [e0, e1, e2, hFourthCase2, hnA, max_comm (w (v 3))]
  have hProdEq54 : ∏ m, (v ∘ Equiv.swap 2 3) m = ∏ m, v m := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, hFourthCase2]; ring
  have h23 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination heq
  have hN' : ¬ LocalConfiguration D w (v ∘ Equiv.swap 2 3) := by
    intro h
    apply hN
    unfold LocalConfiguration at h ⊢
    rw [hnn, hep, e0, e1, hFourthCase2] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have : w (v 2 + v 3) < w (v 2) := by rw [h23, Valuation.map_neg]; exact h.2.2
    rw [valuation_right_eq_of_add_lt w (v 2) (v 3) this]; exact h.2.2
  have hn' : pairValuationMax D w (v ∘ Equiv.swap 2 3) < pairValuationSup D w (v ∘ Equiv.swap 2 3) := by
    rw [hnn, hep]; exact hn
  rw [rank_term_swap_pairs_bound D w δ _ hv' hn' hN', rank_term_swap_pairs_bound D w δ v hWitness hn hN,
    hep, hnn, hDegreeEq19, hnA, e0, e1]
  suffices hjs : max (symbolOrMinorSize D w δ (v ∘ Equiv.swap 2 3)) (max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v)) =
      max (symbolOrMinorSize D w δ v) (max (pairMaxRatio w v * pairValuationSup D w v) (pairValuationMax D w v)) by rw [hjs]
  have hBound := valuation_prod_four_bound D w v hNonzero
  unfold symbolOrMinorSize
  rw [if_neg hN', if_neg hN, e0, hnA]
  by_cases h0 : w (v 0) = supCoordValuation w v
  · rw [if_pos h0, if_pos h0]
    unfold normalizedRankWeight
    rw [hProdEq54, hnA, e1, e2, hFourthCase2]
    refine (max_pow_seven_eq_of_unit_add w _ _ _ _ _ _ 1 (by simp) ?_ hBound).symm
    have h1 := rank_index_ratio_bound D w δ hap (hNonzero 1) (hNonzero 2) (hNonzero 3)
    have h2 := rank_index_ratio_bound D w δ hap (hNonzero 1) (hNonzero 3) (hNonzero 2)
    exact determinant_approximation_bound w _ _ _ _ _ _ _ _ _
      (h1.trans (max_le (valuation_block_vector_ratio_le D w v 1 3) (valuation_block_vector_ratio_le D w v 2 3)))
      (h2.trans (max_le (valuation_block_vector_ratio_le D w v 1 2) (valuation_block_vector_ratio_le D w v 3 2)))
  · rw [if_neg h0, if_neg h0]
    have hV0LtSup2 : w (v 0) < supCoordValuation w v := lt_of_le_of_ne (coordinate_le_sup w v 0) h0
    have hlt : w (v 0 + v 1) < supCoordValuation w v := by
      by_contra hc
      exact (not_le.mpr hn) (pair_bound_of_coordinate_sup D w v hWitness (not_lt.mp hc))
    have hV1LtSup : w (v 1) < supCoordValuation w v := by
      refine lt_of_le_of_ne (coordinate_le_sup w v 1) fun h1 => ?_
      rw [w.map_add_eq_of_lt_right (h1 ▸ hV0LtSup2)] at hlt
      exact lt_irrefl _ (h1 ▸ hlt)
    have hSum23LtSup : w (v 2 + v 3) < supCoordValuation w v := by rw [h23, Valuation.map_neg]; exact hlt
    have hEqMax : w (v 2) = supCoordValuation w v ∧ w (v 3) = supCoordValuation w v := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
        Finset.univ_nonempty (fun i => w (v i))
      change supCoordValuation w v = w (v i) at hi
      fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue] at hi
      · exact absurd hi.symm (ne_of_lt hV0LtSup2)
      · exact absurd hi.symm (ne_of_lt hV1LtSup)
      · refine ⟨hi.symm, ?_⟩
        by_contra h3
        have hV3LtV2 : w (v 3) < w (v 2) := hi ▸ lt_of_le_of_ne (coordinate_le_sup w v 3) h3
        rw [w.map_add_eq_of_lt_left hV3LtV2, ← hi] at hSum23LtSup
        exact lt_irrefl _ hSum23LtSup
      · refine ⟨?_, hi.symm⟩
        by_contra h2
        have h2' : w (v 2) < w (v 3) := hi ▸ lt_of_le_of_ne (coordinate_le_sup w v 2) h2
        rw [w.map_add_eq_of_lt_right h2', ← hi] at hSum23LtSup
        exact lt_irrefl _ hSum23LtSup
    have hValThreePos2 : 0 < w (v 3) := (Valuation.pos_iff w).mpr (hNonzero 3)
    have hFormulaEq : normalizedRankWeight D w δ (swapPairs3 v) =
        w ((∏ m, v m) * halfSymbol D δ (v 3 / v 1) (v 0 / v 1) ^ 7) / supCoordValuation w v ^ 4 := by
      unfold normalizedRankWeight; rw [prod_swap_pairs, coordinate_sup_swap_pairs3]; rfl
    have ea' : normalizedRankWeight D w δ (swapPairs3 (v ∘ Equiv.swap 2 3)) =
        w ((∏ m, v m) * halfSymbol D δ (v 2 / v 1) (v 0 / v 1) ^ 7) / supCoordValuation w v ^ 4 := by
      unfold normalizedRankWeight; rw [prod_swap_pairs, coordinate_sup_swap_pairs3, hProdEq54, hnA]; rfl
    rw [hFormulaEq, ea']
    have hζ : w (v 2 / v 3) = 1 := by
      rw [map_div₀, hEqMax.1, hEqMax.2, div_self (coordinate_sup_pos2 w v hNonzero 0).ne']
    refine (max_pow_seven_eq_of_unit_add w _ _ _ _ _ _ (v 2 / v 3) hζ ?_ hBound).symm
    have hJet13Le : w (v 1 * halfSymbol D δ (v 1 / v 3) (v 0 / v 3) + v 2 * halfSymbol D δ (v 2 / v 3) (v 0 / v 3)) ≤
        w (v 3 * logDeriv2 D (v 0 / v 3)) := by
      have := hA.2.2.1 K F D (v ∘ Equiv.swap 0 2) ((submaximal_pairing_comp_perm D w v _).2.2 hWitness) w δ q hw hap hfr
        (by rw [sup_coordinates_comp_perm]; simpa [Equiv.swap_apply_of_ne_of_ne] using hEqMax.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have hJet03Le : w (v 0 * halfSymbol D δ (v 0 / v 3) (v 1 / v 3) + v 2 * halfSymbol D δ (v 2 / v 3) (v 1 / v 3)) ≤
        w (v 3 * logDeriv2 D (v 1 / v 3)) := by
      have := hA.2.2.1 K F D
        (v ∘ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2 : Equiv.Perm (Fin 4)))
        ((submaximal_pairing_comp_perm D w v _).2.2 hWitness) w δ q hw hap hfr
        (by rw [sup_coordinates_comp_perm]; simpa [Equiv.swap_apply_of_ne_of_ne] using hEqMax.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have hx := rank_index_ratio_bound D w δ hap (hNonzero 3) (hNonzero 0) (hNonzero 1)
    have hy := rank_index_ratio_bound D w δ hap (hNonzero 2) (hNonzero 0) (hNonzero 1)
    have hRatio103 := rank_index_ratio_bound D w δ hap (hNonzero 1) (hNonzero 0) (hNonzero 3)
    have hRatio203 := rank_index_ratio_bound D w δ hap (hNonzero 2) (hNonzero 0) (hNonzero 3)
    have c1 := rank_index_ratio_bound D w δ hap (hNonzero 0) (hNonzero 1) (hNonzero 3)
    have c2 := rank_index_ratio_bound D w δ hap (hNonzero 2) (hNonzero 1) (hNonzero 3)
    have hLeV3 : ∀ i, w (v i) ≤ w (v 3) := fun i => hEqMax.2 ▸ coordinate_le_sup w v i
    have lo := valuation_block_vector_ratio_le D w v
    exact determinant_error_of_four_sum_zero w _ _ _ _ _ _ (v 0) (v 1) (v 2) (v 3) _ _ _ _ _ _ _ _ _ heq (hNonzero 3) hζ
      (hLeV3 0) (hLeV3 1) (hLeV3 2) (hx.trans (max_le (lo 3 1) (lo 0 1)))
      (hy.trans (max_le (lo 2 1) (lo 0 1))) (hRatio103.trans (max_le (lo 1 3) (lo 0 3)))
      (hRatio203.trans (max_le (lo 2 3) (lo 0 3))) (c1.trans (max_le (lo 0 3) (lo 1 3)))
      (c2.trans (max_le (lo 2 3) (lo 1 3)))
      (hJet13Le.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 0 3) le_rfl))
      (hJet03Le.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 1 3) le_rfl))

theorem mixed_power_bound_of_max_index (pairSupValue to_absolute_value_apply scaleFactor29 τ j : Γ) (hNonzero : to_absolute_value_apply ≤ pairSupValue) (hs1 : scaleFactor29 ≤ 1) (hτ : τ ≤ scaleFactor29)
    (hs0 : scaleFactor29 ≠ 0) (hj : j ≤ max to_absolute_value_apply ((τ / scaleFactor29) ^ 7 * (scaleFactor29 * pairSupValue))) :
    max ((scaleFactor29 * pairSupValue) ^ 6 * j ^ 8) (j ^ 14) ≤ max ((pairSupValue * to_absolute_value_apply) ^ 7) ((τ ^ 7 * pairSupValue ^ 2 / scaleFactor29 ^ 5) ^ 7) := by
  have h0 : 0 < scaleFactor29 := zero_lt_iff.2 hs0
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = ρ * scaleFactor29 := ⟨τ / scaleFactor29, (div_mul_cancel₀ τ hs0).symm⟩
  have hRhoLeOne : ρ ≤ 1 := by
    have : ρ * scaleFactor29 ≤ 1 * scaleFactor29 := by rwa [one_mul]
    exact (mul_le_mul_iff_of_pos_right h0).1 this
  have hq : ρ * scaleFactor29 / scaleFactor29 = ρ := by field_simp
  have hT : ((ρ * scaleFactor29) ^ 7 * pairSupValue ^ 2 / scaleFactor29 ^ 5) ^ 7 = (ρ ^ 7) ^ 7 * (scaleFactor29 * pairSupValue) ^ 14 := by field_simp
  rw [hq] at hj
  rw [hT]
  have hMulLe85 : scaleFactor29 * pairSupValue ≤ pairSupValue := by simpa using mul_le_mul_left hs1 pairSupValue
  rcases le_max_iff.1 hj with h | h
  · apply le_max_of_le_left
    apply max_le
    · calc (scaleFactor29 * pairSupValue) ^ 6 * j ^ 8 ≤ pairSupValue ^ 6 * (to_absolute_value_apply ^ 7 * to_absolute_value_apply) := by
            rw [← pow_succ]; exact mul_le_mul' (pow_le_pow_left' hMulLe85 6) (pow_le_pow_left' h 8)
        _ ≤ pairSupValue ^ 6 * (to_absolute_value_apply ^ 7 * pairSupValue) := mul_le_mul_right (mul_le_mul_right hNonzero _) _
        _ = (pairSupValue * to_absolute_value_apply) ^ 7 := by field_simp
    · calc j ^ 14 ≤ to_absolute_value_apply ^ 7 * to_absolute_value_apply ^ 7 := by rw [← pow_add]; exact pow_le_pow_left' h 14
        _ ≤ pairSupValue ^ 7 * to_absolute_value_apply ^ 7 := mul_le_mul_left (pow_le_pow_left' hNonzero 7) _
        _ = (pairSupValue * to_absolute_value_apply) ^ 7 := (mul_pow _ _ _).symm
  · apply le_max_of_le_right
    have hr : ρ ^ 7 ≤ 1 := pow_le_one' hRhoLeOne 7
    apply max_le
    · calc (scaleFactor29 * pairSupValue) ^ 6 * j ^ 8 ≤ (scaleFactor29 * pairSupValue) ^ 6 * (ρ ^ 7 * (scaleFactor29 * pairSupValue)) ^ 8 :=
            mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (ρ ^ 7) ^ 7 * (ρ ^ 7 * (scaleFactor29 * pairSupValue) ^ 14) := by field_simp
        _ ≤ (ρ ^ 7) ^ 7 * (1 * (scaleFactor29 * pairSupValue) ^ 14) := mul_le_mul_right (mul_le_mul_left hr _) _
        _ = (ρ ^ 7) ^ 7 * (scaleFactor29 * pairSupValue) ^ 14 := by rw [one_mul]
    · calc j ^ 14 ≤ (ρ ^ 7 * (scaleFactor29 * pairSupValue)) ^ 14 := pow_le_pow_left' h 14
        _ = (ρ ^ 7) ^ 7 * ((ρ ^ 7) ^ 7 * (scaleFactor29 * pairSupValue) ^ 14) := by field_simp
        _ ≤ 1 * ((ρ ^ 7) ^ 7 * (scaleFactor29 * pairSupValue) ^ 14) := mul_le_mul_left (pow_le_one' hr 7) _
        _ = (ρ ^ 7) ^ 7 * (scaleFactor29 * pairSupValue) ^ 14 := one_mul _

theorem weighted_cross_pair_power_bound (a c t n cScaledBound aScaledBound pairBound tScaledBound W pairSupValue to_absolute_value_apply : Γ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hn : n = max a c) (hPairEq12 : a * a * cScaledBound ^ 7 / n ^ 2 ≤ to_absolute_value_apply)
    (hPairSwap2 : c * c * aScaledBound ^ 7 / n ^ 2 ≤ to_absolute_value_apply) (hCrossPairLe : a * c * pairBound ^ 7 / n ^ 2 ≤ pairSupValue)
    (hPairOneThreeLe : a * c * tScaledBound ^ 7 / n ^ 2 ≤ pairSupValue) (hr1 : a * cScaledBound ≤ max (c * aScaledBound) (t * tScaledBound))
    (hCrossMax : c * aScaledBound ≤ max (a * cScaledBound) (t * tScaledBound))
    (hW : a * c ^ 2 * W ≤
      max (max (c * a * cScaledBound) (c ^ 2 * aScaledBound)) (max (t * c * tScaledBound) (t * c * pairBound))) :
    a * a * c * c * W ^ 7 * n ^ 3 ≤
      max to_absolute_value_apply ((t / n / (min a c / n)) ^ 7 * (min a c / n * pairSupValue)) := by
  have ha0 : 0 < a := zero_lt_iff.2 ha
  have hc0 : 0 < c := zero_lt_iff.2 hc
  have hLt36 : n ≠ 0 := (lt_of_lt_of_le ha0 (hn ▸ le_max_left a c)).ne'
  have hm0 : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have hm : a * c = n * min a c := by
    rcases le_total a c with h | h
    · rw [hn, max_eq_right h, min_eq_left h, mul_comm]
    · rw [hn, max_eq_left h, min_eq_right h]
  have hCancelAux : ∀ O, a * c * O ^ 7 / n ^ 2 ≤ pairSupValue → a * c ^ 2 * W ≤ t * c * O →
      a * a * c * c * W ^ 7 * n ^ 3 ≤ (t / n / (min a c / n)) ^ 7 * (min a c / n * pairSupValue) := by
    intro O hO h
    have h1 : a * c * W ≤ t * O := by
      have : a * c * W * c ≤ t * O * c := by
        calc a * c * W * c = a * c ^ 2 * W := by rw [sq]; ac_rfl
          _ ≤ t * c * O := h
          _ = t * O * c := mul_right_comm _ _ _
      exact (mul_le_mul_iff_of_pos_right hc0).1 this
    calc a * a * c * c * W ^ 7 * n ^ 3 = (a * c * W) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by
          field_simp
      _ ≤ (t * O) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by gcongr; exact zero_le
      _ = t ^ 7 * (a * c * O ^ 7 / n ^ 2) * n ^ 5 / (a * c) ^ 6 := by field_simp
      _ ≤ t ^ 7 * pairSupValue * n ^ 5 / (a * c) ^ 6 := by gcongr; exact zero_le
      _ = (t / n / (min a c / n)) ^ 7 * (min a c / n * pairSupValue) := by rw [hm]; field_simp
  have general_type_of_same_relations : n = c → c * W ≤ cScaledBound → a * a * c * c * W ^ 7 * n ^ 3 ≤ to_absolute_value_apply := by
    intro hnc h
    calc a * a * c * c * W ^ 7 * n ^ 3 = a * a * (c * W) ^ 7 / n ^ 2 := by rw [hnc]; field_simp
      _ ≤ a * a * cScaledBound ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ to_absolute_value_apply := hPairEq12
  have hWeightBound : n = a → a * W ≤ aScaledBound → a * a * c * c * W ^ 7 * n ^ 3 ≤ to_absolute_value_apply := by
    intro hna h
    calc a * a * c * c * W ^ 7 * n ^ 3 = c * c * (a * W) ^ 7 / n ^ 2 := by rw [hna]; field_simp
      _ ≤ c * c * aScaledBound ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ to_absolute_value_apply := hPairSwap2
  have hCancelA : a * c ^ 2 * W ≤ c * a * cScaledBound → c * W ≤ cScaledBound := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero ha hc))).1
      (by calc c * W * (a * c) = a * c ^ 2 * W := by rw [sq]; ac_rfl
            _ ≤ c * a * cScaledBound := h
            _ = cScaledBound * (a * c) := by ac_rfl)
  have hCancelC : a * c ^ 2 * W ≤ c ^ 2 * aScaledBound → a * W ≤ aScaledBound := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hc))).1
      (by calc a * W * c ^ 2 = a * c ^ 2 * W := by ac_rfl
            _ ≤ c ^ 2 * aScaledBound := h
            _ = aScaledBound * c ^ 2 := mul_comm _ _)
  rcases le_max_iff.1 hW with h | h
  · rcases le_max_iff.1 h with h | h
    · rcases le_total a c with hac | hca
      · exact le_max_of_le_left (general_type_of_same_relations (by rw [hn, max_eq_right hac]) (hCancelA h))
      · have hna : n = a := by rw [hn, max_eq_left hca]
        rcases le_max_iff.1 hr1 with r | r
        · refine le_max_of_le_left (hWeightBound hna (hCancelC ?_))
          calc a * c ^ 2 * W ≤ c * a * cScaledBound := h
            _ = c * (a * cScaledBound) := mul_assoc _ _ _
            _ ≤ c * (c * aScaledBound) := mul_le_mul_right r _
            _ = c ^ 2 * aScaledBound := by rw [sq, mul_assoc]
        · refine le_max_of_le_right (hCancelAux tScaledBound hPairOneThreeLe ?_)
          calc a * c ^ 2 * W ≤ c * a * cScaledBound := h
            _ = c * (a * cScaledBound) := mul_assoc _ _ _
            _ ≤ c * (t * tScaledBound) := mul_le_mul_right r _
            _ = t * c * tScaledBound := by ac_rfl
    · rcases le_total c a with hca | hac
      · exact le_max_of_le_left (hWeightBound (by rw [hn, max_eq_left hca]) (hCancelC h))
      · have hnc : n = c := by rw [hn, max_eq_right hac]
        rcases le_max_iff.1 hCrossMax with r | r
        · refine le_max_of_le_left (general_type_of_same_relations hnc (hCancelA ?_))
          calc a * c ^ 2 * W ≤ c ^ 2 * aScaledBound := h
            _ = c * (c * aScaledBound) := by rw [sq, mul_assoc]
            _ ≤ c * (a * cScaledBound) := mul_le_mul_right r _
            _ = c * a * cScaledBound := (mul_assoc _ _ _).symm
        · refine le_max_of_le_right (hCancelAux tScaledBound hPairOneThreeLe ?_)
          calc a * c ^ 2 * W ≤ c ^ 2 * aScaledBound := h
            _ = c * (c * aScaledBound) := by rw [sq, mul_assoc]
            _ ≤ c * (t * tScaledBound) := mul_le_mul_right r _
            _ = t * c * tScaledBound := by ac_rfl
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_right (hCancelAux tScaledBound hPairOneThreeLe h)
    · exact le_max_of_le_right (hCancelAux pairBound hCrossPairLe h)

theorem deriv_cross_eq_neg_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : x * D y - y * D x = -(x * y * logDeriv2 D (x / y)) := by
  unfold logDeriv2; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring

theorem block_vector_div_swap_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (y / x) = -logDeriv2 D (x / y) := by
  unfold logDeriv2; rw [Derivation.leibniz_div, Derivation.leibniz_div]; simp only [smul_eq_mul]
  field_simp; ring

theorem cross_deriv_identity_of_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (hNonzero : ∀ i, u i ≠ 0) :
    u 0 * logDeriv2 D (u 0 / u 1) + u 2 * logDeriv2 D (u 2 / u 3) + (u 0 + u 1) * logDeriv2 D (u 1 / u 3) = 0 := by
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have key : u 0 * logDeriv2 D (u 0 / u 1) + u 2 * logDeriv2 D (u 2 / u 3) + (u 0 + u 1) * logDeriv2 D (u 1 / u 3) =
      (D (u 0) + D (u 1) + D (u 2) + D (u 3)) - D (u 3) / u 3 * (u 0 + u 1 + u 2 + u 3) := by
    unfold logDeriv2; simp only [Derivation.leibniz_div, smul_eq_mul]; field_simp; ring
  rw [key, hD, hs]; simp

theorem symbol_quotient_identity2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (X S Z Z' : F) (hX : X ≠ 0) (hS : S ≠ 0) (hDataZ : Z ≠ 0) (hZ' : Z' ≠ 0)
    (h2 : (2 : F) ≠ 0) (hsum : Z' = -S - Z) :
    2 * X ^ 2 * (S * halfSymbol D δ (X / Z') (S / Z') / (X * Z') * Z' ^ 2 +
      S * halfSymbol D δ (X / Z) (S / Z) / (X * Z) * Z ^ 2) =
    (δ Z' + δ S + δ Z) * (S * D X - X * D S)
      - (δ X - X / Z * δ Z - Z * δ (X / Z)) * (Z * D S - S * D Z)
      + (δ S - S / Z * δ Z - Z * δ (S / Z)) * (Z * D X - X * D Z)
      - (δ X - X / Z' * δ Z' - Z' * δ (X / Z')) * (Z' * D S - S * D Z')
      + (δ S - S / Z' * δ Z' - Z' * δ (S / Z')) * (Z' * D X - X * D Z') := by
  subst hsum
  unfold halfSymbol symbol
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem delta_neg_add_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (y z : F) : w (δ (-(y + z)) + δ y + δ z) ≤ w 2 * max (w y) (w z) := by
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -h'
  have h1 := hap.add (-(y + z)) (y + z)
  have h2 := hap.add y z
  rw [neg_add_cancel, h0, Valuation.map_neg, max_self] at h1
  simp only [Nat.cast_ofNat] at h1 h2
  have e : δ (-(y + z)) + δ y + δ z =
      -(0 - δ (-(y + z)) - δ (y + z)) - (δ (y + z) - δ y - δ z) := by ring
  rw [e]
  refine Valuation.map_sub_le w ?_ h2
  rw [Valuation.map_neg]
  exact h1.trans (mul_le_mul_right (Valuation.map_add w y z) _)

theorem delta_quotient_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (X Z : F) (hDataZ : Z ≠ 0) :
    w (δ X - X / Z * δ Z - Z * δ (X / Z)) ≤ w 2 * w X := by
  have h := hap.mul (X / Z) Z
  rw [div_mul_cancel₀ X hDataZ, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).2 hDataZ)] at h
  simpa using h

theorem coordinate_max_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : supCoordValuation w (u ∘ σ) = supCoordValuation w u := by
  unfold supCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem radius_bound_of_quotient_error {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : LocalSymbolBounds) (hWitness : NondegenerateSolution D v)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hn : pairValuationMax D w v < pairValuationSup D w v)
    (hN : LocalConfiguration D w v) : localValuationBound D w δ (v ∘ Equiv.swap 2 3) = localValuationBound D w δ v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hWitness.eq
  obtain ⟨hn', hValEq69, hNThird⟩ := hN
  have hNonzero := hWitness.ne
  have hS0 : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_def]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_def]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have hFourthCase2 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hw01 : w (v 0) = w (v 1) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [this] at hValEq69
    exact (not_lt.2 (le_max_right _ _)) hValEq69
  have hSum23Eq : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  have hEqMax : w (v 2) = w (v 3) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [hSum23Eq, Valuation.map_neg] at this
    rw [this] at hNThird
    exact (not_lt.2 (le_max_right _ _)) hNThird
  have ha : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero 1)
  have hc : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero 3)
  have hnA : supCoordValuation w v = max (w (v 1)) (w (v 3)) := by
    unfold supCoordValuation
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [hw01, hEqMax]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have hLt36 : supCoordValuation w v ≠ 0 := by
    rw [hnA]; exact (lt_of_lt_of_le (zero_lt_iff.2 ha) (le_max_left _ _)).ne'
  have hMaxSwap2 : supCoordValuation w (v ∘ Equiv.swap 2 3) = supCoordValuation w v := coordinate_max_comp_perm w v _
  have hSwapEq3 : pairValuationSup D w (v ∘ Equiv.swap 2 3) = pairValuationSup D w v := (submaximal_pairing_comp_perm D w v _).1
  have hpp : ∀ (u : Fin 4 → F) (i j : Fin 4),
      pp D w u i j = w (u i) * w (u j) * w (logDeriv2 D (u i / u j)) ^ 7 / supCoordValuation w u ^ 2 := by
    intro u i j; unfold pp; rw [map_mul, map_mul, map_pow]
  have hBlockInvEq : w (logDeriv2 D (v 3 / v 2)) = w (logDeriv2 D (v 2 / v 3)) := by
    rw [block_vector_div_swap_neg D (v 2) (v 3) (hNonzero 2) (hNonzero 3), Valuation.map_neg]
  have hnn' : pairValuationMax D w (v ∘ Equiv.swap 2 3) = pairValuationMax D w v := by
    unfold pairValuationMax; simp only [hpp]; rw [hMaxSwap2, e0, e1, e2, hFourthCase2, hBlockInvEq, mul_comm (w (v 3))]
  have hDegreeSwap : pairMaxRatio w (v ∘ Equiv.swap 2 3) = pairMaxRatio w v := by
    unfold pairMaxRatio; rw [hMaxSwap2, e0, e1, e2, hFourthCase2, max_comm (w (v 3))]
  have hDegreeEq19 : pairMaxRatio w v = min (w (v 1)) (w (v 3)) / supCoordValuation w v := by
    unfold pairMaxRatio; rw [hw01, hEqMax, max_self, max_self]
  have hN' : LocalConfiguration D w (v ∘ Equiv.swap 2 3) := by
    refine ⟨by rw [hnn', hSwapEq3]; exact hn', ?_, ?_⟩
    · rw [e0, e1]; exact hValEq69
    · rw [e0, e1, hFourthCase2, hEqMax]; exact hNThird
  have hjs : symbolOrMinorSize D w δ v = w (v 1) * w (v 1) * w (v 3) * w (v 3) * w (scaledPairSumHalfSymbol D δ v) ^ 7 *
      supCoordValuation w v ^ 3 := by
    unfold symbolOrMinorSize; rw [if_pos ⟨hn', hValEq69, hNThird⟩, Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [hw01, hEqMax]
  have hJScaled : symbolOrMinorSize D w δ (v ∘ Equiv.swap 2 3) = w (v 1) * w (v 1) * w (v 3) * w (v 3) *
      w (scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 2 3)) ^ 7 * supCoordValuation w v ^ 3 := by
    unfold symbolOrMinorSize; rw [if_pos hN', Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [e0, e1, e2, hFourthCase2, hw01, hEqMax, hMaxSwap2]
  have hJ' : scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 2 3) =
      (v 0 + v 1) * halfSymbol D δ (v 1 / v 2) ((v 0 + v 1) / v 2) / (v 1 * v 2) := by
    unfold scaledPairSumHalfSymbol; rw [e0, e1, hFourthCase2]
  have hIndexJ : scaledPairSumHalfSymbol D δ v = (v 0 + v 1) * halfSymbol D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3) := rfl
  have h2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h
  have hTwoPos4 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have hIdentity19 := symbol_quotient_identity2 D δ (v 1) (v 0 + v 1) (v 3) (v 2) (hNonzero 1) hS0 (hNonzero 3) (hNonzero 2) h2
    (by linear_combination hs)
  rw [← hJ', ← hIndexJ] at hIdentity19
  have hDerivSum01 : (v 0 + v 1) * D (v 1) - v 1 * D (v 0 + v 1) = -(v 0 * v 1 * logDeriv2 D (v 0 / v 1)) := by
    rw [← deriv_cross_eq_neg_log_deriv D _ _ (hNonzero 0) (hNonzero 1), map_add]; ring
  have hSum01Eq : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
  have hDerivSum23 : v 3 * D (v 0 + v 1) - (v 0 + v 1) * D (v 3) = -(v 2 * v 3 * logDeriv2 D (v 2 / v 3)) := by
    rw [← deriv_cross_eq_neg_log_deriv D _ _ (hNonzero 2) (hNonzero 3), hSum01Eq]; simp only [map_neg, map_add]; ring
  have hDiffOneThreeBound : v 3 * D (v 1) - v 1 * D (v 3) = v 1 * v 3 * logDeriv2 D (v 1 / v 3) := by
    linear_combination -(deriv_cross_eq_neg_log_deriv D _ _ (hNonzero 1) (hNonzero 3))
  have hDiffTwo : v 2 * D (v 0 + v 1) - (v 0 + v 1) * D (v 2) = v 2 * v 3 * logDeriv2 D (v 2 / v 3) := by
    have h := deriv_cross_eq_neg_log_deriv D _ _ (hNonzero 2) (hNonzero 3)
    rw [hSum01Eq]; simp only [map_neg, map_add]; linear_combination -h
  have hWeightLe4 : v 2 * D (v 1) - v 1 * D (v 2) = v 1 * v 2 * logDeriv2 D (v 1 / v 2) := by
    linear_combination -(deriv_cross_eq_neg_log_deriv D _ _ (hNonzero 1) (hNonzero 2))
  rw [hDerivSum01, hDerivSum23, hDiffOneThreeBound, hDiffTwo, hWeightLe4] at hIdentity19
  have hk := delta_neg_add_error_le w δ hap (v 0 + v 1) (v 3)
  rw [show -(v 0 + v 1 + v 3) = v 2 by linear_combination -hs, max_eq_right hNThird.le] at hk
  have hm1 := delta_quotient_error_le w δ hap (v 1) (v 3) (hNonzero 3)
  have hErr013 := delta_quotient_error_le w δ hap (v 0 + v 1) (v 3) (hNonzero 3)
  have hErr12 := delta_quotient_error_le w δ hap (v 1) (v 2) (hNonzero 2)
  have hErr012 := delta_quotient_error_le w δ hap (v 0 + v 1) (v 2) (hNonzero 2)
  set symbolSum := scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 + scaledPairSumHalfSymbol D δ v * v 3 ^ 2 with hSBasic
  have hG : w (2 * v 1 ^ 2 * symbolSum) ≤ w 2 * (w (v 1) * max (max (w (v 3) * w (v 1) *
      w (logDeriv2 D (v 0 / v 1))) (w (v 3) ^ 2 * w (logDeriv2 D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 2))))) := by
    rw [hIdentity19]
    refine Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hw01]
      calc _ ≤ (w 2 * w (v 3)) * (w (v 1) * w (v 1) * w (logDeriv2 D (v 0 / v 1))) :=
            mul_le_mul_left hk _
        _ = w 2 * (w (v 1) * (w (v 3) * w (v 1) * w (logDeriv2 D (v 0 / v 1)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_left _ _)) _) _
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hEqMax]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (logDeriv2 D (v 2 / v 3))) :=
            mul_le_mul_left hm1 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (logDeriv2 D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 3))) :=
            mul_le_mul_left hErr013 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 3)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_left _ _)) _) _
    · rw [map_mul, map_mul, map_mul, hEqMax]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (logDeriv2 D (v 2 / v 3))) :=
            mul_le_mul_left hErr12 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (logDeriv2 D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul, hEqMax]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 2))) :=
            mul_le_mul_left hErr012 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 2)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_right _ _)) _) _
  set R := max (max (w (v 3) * w (v 1) * w (logDeriv2 D (v 0 / v 1)))
      (w (v 3) ^ 2 * w (logDeriv2 D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 2)))) with hR
  have hSig : w (v 1) * w symbolSum ≤ R := by
    have e : w (2 * v 1 ^ 2 * symbolSum) = w (v 1) * w symbolSum * (w 2 * w (v 1)) := by
      rw [map_mul, map_mul, map_pow, sq]; ac_rfl
    have hG' : w (v 1) * w symbolSum * (w 2 * w (v 1)) ≤ R * (w 2 * w (v 1)) := by
      rw [← e]; exact hG.trans (le_of_eq (by ac_rfl))
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero hTwoPos4 ha))).1 hG'
  by_cases hRLt2 : R < w (v 1) * (w (scaledPairSumHalfSymbol D δ v) * w (v 3) ^ 2)
  · have hlt : w symbolSum < w (scaledPairSumHalfSymbol D δ v * v 3 ^ 2) := by
      rw [map_mul, map_pow]
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd (lt_of_le_of_lt ((mul_le_mul_right hc' _).trans hSig) hRLt2) (lt_irrefl _)
    have heq := Valuation.map_eq_of_sub_lt w (x := -(scaledPairSumHalfSymbol D δ v * v 3 ^ 2))
      (y := scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2)
      (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hlt)
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, hEqMax] at heq
    have hSymbolSwap : w (scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 2 3)) = w (scaledPairSumHalfSymbol D δ v) :=
      mul_right_cancel₀ (pow_ne_zero 2 hc) heq
    unfold localValuationBound
    rw [hJScaled, hjs, hSymbolSwap, hSwapEq3, hnn', hDegreeSwap, hMaxSwap2, e0, e1]
  · rw [not_lt] at hRLt2
    have hW : w (v 1) * w (v 3) ^ 2 * w (scaledPairSumHalfSymbol D δ v) ≤ R := by
      calc _ = w (v 1) * (w (scaledPairSumHalfSymbol D δ v) * w (v 3) ^ 2) := by ac_rfl
        _ ≤ R := hRLt2
    have hW' : w (v 1) * w (v 3) ^ 2 * w (scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 2 3)) ≤ R := by
      have h := Valuation.map_sub w symbolSum (scaledPairSumHalfSymbol D δ v * v 3 ^ 2)
      have e : symbolSum - scaledPairSumHalfSymbol D δ v * v 3 ^ 2 = scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 := by
        rw [hSBasic]; ring
      rw [e] at h
      simp only [map_mul, map_pow] at h
      rw [hEqMax] at h
      rcases le_max_iff.1 h with h | h
      · calc _ = w (v 1) * (w (scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * w symbolSum := mul_le_mul_right h _
          _ ≤ R := hSig
      · calc _ = w (v 1) * (w (scaledPairSumHalfSymbol D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * (w (scaledPairSumHalfSymbol D δ v) * w (v 3) ^ 2) := mul_le_mul_right h _
          _ ≤ R := hRLt2
    have hPairEq12 : w (v 1) * w (v 1) * w (logDeriv2 D (v 0 / v 1)) ^ 7 / supCoordValuation w v ^ 2 ≤ pairValuationMax D w v := by
      unfold pairValuationMax; rw [hpp, hpp, hw01]; exact le_max_left _ _
    have hPairSwap2 : w (v 3) * w (v 3) * w (logDeriv2 D (v 2 / v 3)) ^ 7 / supCoordValuation w v ^ 2 ≤ pairValuationMax D w v := by
      unfold pairValuationMax; rw [hpp, hpp, hw01, hEqMax]; exact le_max_right _ _
    have hCrossPairLe : w (v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 2)) ^ 7 / supCoordValuation w v ^ 2 ≤ pairValuationSup D w v :=
      calc _ = pp D w v 1 2 := by rw [hpp, hEqMax]
        _ ≤ pairValuationSup D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (2 : Fin 4)))
    have hPairOneThreeLe : w (v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 3)) ^ 7 / supCoordValuation w v ^ 2 ≤ pairValuationSup D w v :=
      calc _ = pp D w v 1 3 := by rw [hpp]
        _ ≤ pairValuationSup D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
    have hrel := cross_deriv_identity_of_sum_zero D v hs hNonzero
    have hr1 : w (v 1) * w (logDeriv2 D (v 0 / v 1)) ≤
        max (w (v 3) * w (logDeriv2 D (v 2 / v 3))) (w (v 0 + v 1) * w (logDeriv2 D (v 1 / v 3))) := by
      have h : w (v 0 * logDeriv2 D (v 0 / v 1)) ≤ max (w (v 2 * logDeriv2 D (v 2 / v 3)))
          (w ((v 0 + v 1) * logDeriv2 D (v 1 / v 3))) := by
        rw [show v 0 * logDeriv2 D (v 0 / v 1) = -(v 2 * logDeriv2 D (v 2 / v 3) +
          (v 0 + v 1) * logDeriv2 D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, hEqMax] at h; exact h
    have hCrossMax : w (v 3) * w (logDeriv2 D (v 2 / v 3)) ≤
        max (w (v 1) * w (logDeriv2 D (v 0 / v 1))) (w (v 0 + v 1) * w (logDeriv2 D (v 1 / v 3))) := by
      have h : w (v 2 * logDeriv2 D (v 2 / v 3)) ≤ max (w (v 0 * logDeriv2 D (v 0 / v 1)))
          (w ((v 0 + v 1) * logDeriv2 D (v 1 / v 3))) := by
        rw [show v 2 * logDeriv2 D (v 2 / v 3) = -(v 0 * logDeriv2 D (v 0 / v 1) +
          (v 0 + v 1) * logDeriv2 D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, hEqMax] at h; exact h
    have hb := weighted_cross_pair_power_bound (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (supCoordValuation w v) _ _ _ _ _
      (pairValuationSup D w v) (pairValuationMax D w v) ha hc hnA hPairEq12 hPairSwap2 hCrossPairLe hPairOneThreeLe hr1 hCrossMax hW
    have hb' := weighted_cross_pair_power_bound (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (supCoordValuation w v) _ _ _ _ _
      (pairValuationSup D w v) (pairValuationMax D w v) ha hc hnA hPairEq12 hPairSwap2 hCrossPairLe hPairOneThreeLe hr1 hCrossMax hW'
    have hs1 : pairMaxRatio w v ≤ 1 := by
      rw [hDegreeEq19, div_le_iff₀ (zero_lt_iff.2 hLt36), one_mul, hnA]; exact min_le_max
    have hτ : w (v 0 + v 1) / supCoordValuation w v ≤ pairMaxRatio w v := by
      rw [hDegreeEq19, div_le_div_iff₀ (zero_lt_iff.2 hLt36) (zero_lt_iff.2 hLt36)]
      exact mul_le_mul_left (le_min hValEq69.le hNThird.le) _
    have hs0 : pairMaxRatio w v ≠ 0 := by
      rw [hDegreeEq19]; refine div_ne_zero ?_ hLt36
      rcases min_choice (w (v 1)) (w (v 3)) with h | h <;> rw [h] <;> assumption
    have hab := mixed_power_bound_of_max_index (pairValuationSup D w v) (pairValuationMax D w v) (pairMaxRatio w v) (w (v 0 + v 1) / supCoordValuation w v)
      (symbolOrMinorSize D w δ v) hn'.le hs1 hτ hs0 (by rw [hjs, hDegreeEq19]; exact hb)
    have hab' := mixed_power_bound_of_max_index (pairValuationSup D w v) (pairValuationMax D w v) (pairMaxRatio w v) (w (v 0 + v 1) / supCoordValuation w v)
      (symbolOrMinorSize D w δ (v ∘ Equiv.swap 2 3)) hn'.le hs1 hτ hs0 (by rw [hJScaled, hDegreeEq19]; exact hb')
    unfold localValuationBound
    rw [hSwapEq3, hnn', hDegreeSwap, hMaxSwap2, e0, e1, max_eq_left hab, max_eq_left hab']

theorem block_vector_ratio_deriv_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = D x / x - D y / y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem valuation_weighted_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x * y * logDeriv2 D (x / y) ^ 7) = w (y * x * logDeriv2 D (y / x) ^ 7) := by
  rw [block_vector_ratio_deriv_formula D x y hx hy, block_vector_ratio_deriv_formula D y x hy hx]
  have h : (D y / y - D x / x) ^ 7 = -((D x / x - D y / y) ^ 7) := by ring
  rw [h, mul_neg, Valuation.map_neg, mul_comm y x]

theorem valuation_cross_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (W : Γ) (hW : W ≠ 0) (hwALe : w a ≤ W) (hwBLe : w b ≤ W)
    (hwCLe : w c ≤ W) (hdLe9 : w d ≤ W) (hab : W ≤ w (a + b)) :
    w (a * c * logDeriv2 D (a / c) ^ 7) ≤ w (a * b * logDeriv2 D (a / b) ^ 7) ∨
      w (a * c * logDeriv2 D (a / c) ^ 7) ≤ w (c * d * logDeriv2 D (c / d) ^ 7) := by
  have hIdentity19 : (a + b) * logDeriv2 D (a / c) = b * logDeriv2 D (a / b) + d * logDeriv2 D (c / d) := by
    rw [block_vector_ratio_deriv_formula D a c ha hc, block_vector_ratio_deriv_formula D a b ha hb, block_vector_ratio_deriv_formula D c d hc hd]
    have h0 : D a + D b + D c + D d = 0 := by rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    have hA : a * (D a / a) = D a := mul_div_cancel₀ _ ha
    have hB : b * (D b / b) = D b := mul_div_cancel₀ _ hb
    have hC : c * (D c / c) = D c := mul_div_cancel₀ _ hc
    have hD : d * (D d / d) = D d := mul_div_cancel₀ _ hd
    linear_combination hA + hB + hC + hD + h0 - (D c / c) * hs
  have hWitness : w (a + b) * w (logDeriv2 D (a / c)) ≤
      max (w b * w (logDeriv2 D (a / b))) (w d * w (logDeriv2 D (c / d))) := by
    rw [← map_mul, hIdentity19, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hWPowNe : W ^ 7 ≠ 0 := pow_ne_zero _ hW
  have cancel : ∀ x y : Γ, x * W ^ 7 ≤ y * W ^ 7 → x ≤ y := fun x y h => by
    calc x = x * W ^ 7 * (W ^ 7)⁻¹ := (mul_inv_cancel_right₀ hWPowNe x).symm
      _ ≤ y * W ^ 7 * (W ^ 7)⁻¹ := mul_le_mul_left h _
      _ = y := mul_inv_cancel_right₀ hWPowNe y
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp (le_trans (mul_le_mul_left hab _) hWitness) with h1 | h1
  · left
    apply cancel
    calc w a * w c * w (logDeriv2 D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (logDeriv2 D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w b * w (logDeriv2 D (a / b))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w a * w b * w (logDeriv2 D (a / b)) ^ 7 * (w c * w b ^ 6) := by
          rw [mul_pow, pow_succ (w b) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w b * w (logDeriv2 D (a / b)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' hwCLe (pow_le_pow_left' hwBLe 6)
  · right
    apply cancel
    calc w a * w c * w (logDeriv2 D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (logDeriv2 D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w d * w (logDeriv2 D (c / d))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w c * w d * w (logDeriv2 D (c / d)) ^ 7 * (w a * w d ^ 6) := by
          rw [mul_pow, pow_succ (w d) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w c * w d * w (logDeriv2 D (c / d)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' hwALe (pow_le_pow_left' hdLe9 6)

theorem cross_deriv_bound_of_pairing_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (hn : pairValuationMax D w v < pairValuationSup D w v) :
    w (v 0 + v 1) < supCoordValuation w v := by
  by_contra hControl4
  rw [not_lt] at hControl4
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hWitness.eq
  have hi : ∀ i, w (v i) ≤ supCoordValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hW : supCoordValuation w v ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hWitness.ne 0))) (hi 0)).ne'
  have hsq : 0 < supCoordValuation w v ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hW)
  have hSupLeSum10 : supCoordValuation w v ≤ w (v 1 + v 0) := by rwa [add_comm]
  have hSupLeSum23 : supCoordValuation w v ≤ w (v 2 + v 3) := by
    rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have hSupLeSum32 : supCoordValuation w v ≤ w (v 3 + v 2) := by rwa [add_comm]
  have hsym : ∀ i j, pp D w v i j = pp D w v j i := fun i j => by
    unfold pp
    rw [valuation_weighted_log_deriv D w (v i) (v j) (hWitness.ne i) (hWitness.ne j)]
  have hValEq69 : pp D w v 0 1 ≤ pairValuationMax D w v := le_max_left _ _
  have h23 : pp D w v 2 3 ≤ pairValuationMax D w v := le_max_right _ _
  have hValEq61 : pp D w v 1 0 ≤ pairValuationMax D w v := by rw [hsym]; exact hValEq69
  have h32 : pp D w v 3 2 ≤ pairValuationMax D w v := by rw [hsym]; exact h23
  have hSupLeSumGen : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → supCoordValuation w v ≤ w (v a + v b) →
      pp D w v a b ≤ pairValuationMax D w v → pp D w v c d ≤ pairValuationMax D w v → pp D w v a c ≤ pairValuationMax D w v := by
    intro a b c d hs hab hb hd
    rcases valuation_cross_deriv_bound D w (v a) (v b) (v c) (v d) (hWitness.ne a) (hWitness.ne b) (hWitness.ne c) (hWitness.ne d)
      hs (supCoordValuation w v) hW (hi a) (hi b) (hi c) (hi d) hab with h | h
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hb
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hd
  have hdiag : ∀ i, pp D w v i i ≤ pairValuationMax D w v := fun i => by
    simp [pp, logDeriv2, div_self (hWitness.ne i)]
  have hAll14 : ∀ c ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), pp D w v c.1 c.2 ≤ pairValuationMax D w v := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact hValEq69
    · exact hSupLeSumGen 0 1 2 3 (by linear_combination h4) hControl4 hValEq69 h23
    · exact hSupLeSumGen 0 1 3 2 (by linear_combination h4) hControl4 hValEq69 h32
    · exact hValEq61
    · exact hdiag 1
    · exact hSupLeSumGen 1 0 2 3 (by linear_combination h4) hSupLeSum10 hValEq61 h23
    · exact hSupLeSumGen 1 0 3 2 (by linear_combination h4) hSupLeSum10 hValEq61 h32
    · exact hSupLeSumGen 2 3 0 1 (by linear_combination h4) hSupLeSum23 h23 hValEq69
    · exact hSupLeSumGen 2 3 1 0 (by linear_combination h4) hSupLeSum23 h23 hValEq61
    · exact hdiag 2
    · exact h23
    · exact hSupLeSumGen 3 2 0 1 (by linear_combination h4) hSupLeSum32 h32 hValEq69
    · exact hSupLeSumGen 3 2 1 0 (by linear_combination h4) hSupLeSum32 h32 hValEq61
    · exact h32
    · exact hdiag 3
  exact absurd (Finset.sup_le hAll14) (not_le.mpr hn)

theorem radius_bound_of_cross_deriv {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : LocalSymbolBounds) (hWitness : NondegenerateSolution D v)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hn : pairValuationMax D w v < pairValuationSup D w v)
    (hN : ¬ LocalConfiguration D w v) : localValuationBound D w δ (swapPairs3 v) = localValuationBound D w δ v := by
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hWitness.eq
  have hi : ∀ i, w (v i) ≤ supCoordValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hReduce := cross_deriv_bound_of_pairing_gap D w v hWitness hn
  have hBox0 : swapPairs3 v 0 = v 2 := rfl
  have hSwapOne : swapPairs3 v 1 = v 3 := rfl
  have hSwapTwo : swapPairs3 v 2 = v 0 := rfl
  have hSwapThree : swapPairs3 v 3 = v 1 := rfl
  have hBoxInvol : swapPairs3 (swapPairs3 v) = v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨σ, hBoxPerm⟩ : ∃ σ : Equiv.Perm (Fin 4), swapPairs3 v = v ∘ σ := by
    refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> simp [swapPairs3, Equiv.swap_apply_def]
  have hnA : supCoordValuation w (swapPairs3 v) = supCoordValuation w v := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        fin_cases i
        · exact hi 2
        · exact hi 3
        · exact hi 0
        · exact hi 1
    · exact Finset.sup_le fun i _ => by
        have h : ∀ j, w (swapPairs3 v j) ≤ supCoordValuation w (swapPairs3 v) := fun j =>
          Finset.le_sup (f := fun j => w (swapPairs3 v j)) (Finset.mem_univ j)
        fin_cases i
        · exact h 2
        · exact h 3
        · exact h 0
        · exact h 1
  have hpp : ∀ i j, pp D w (swapPairs3 v) i j = pp D w v (σ i) (σ j) := fun i j => by
    unfold pp
    rw [hnA, hBoxPerm]
    rfl
  have hep : pairValuationSup D w (swapPairs3 v) = pairValuationSup D w v := by
    unfold pairValuationSup
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [hpp]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (swapPairs3 v) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [hpp] using h
  have hnn : pairValuationMax D w (swapPairs3 v) = pairValuationMax D w v := by
    simp only [pairValuationMax, pp, hnA, hBox0, hSwapOne, hSwapTwo, hSwapThree]
    exact max_comm _ _
  have hDegreeEq19 : pairMaxRatio w (swapPairs3 v) = pairMaxRatio w v := by
    simp only [pairMaxRatio, hnA, hBox0, hSwapOne, hSwapTwo, hSwapThree]
    rw [min_comm]
  have hs : w (swapPairs3 v 0 + swapPairs3 v 1) = w (v 0 + v 1) := by
    rw [hBox0, hSwapOne, show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have hControlled9 : ¬ LocalConfiguration D w (swapPairs3 v) := by
    rintro ⟨-, h1, h2⟩
    rw [hs, hSwapOne] at h1
    rw [hs, hSwapThree] at h2
    exact hN ⟨hn, h2, h1⟩
  have hValCases : w (v 1) ≤ w (v 0 + v 1) ∨ w (v 3) ≤ w (v 0 + v 1) := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (v i))
  have hm' : supCoordValuation w v = w (v m) := hm
  have hjs : symbolOrMinorSize D w δ (swapPairs3 v) = symbolOrMinorSize D w δ v := by
    unfold symbolOrMinorSize
    simp only [hN, hControlled9, hBox0, hnA, ↓reduceIte]
    rcases hValCases with h | h
    · have h0 : w (v 0) < supCoordValuation w v := by
        refine lt_of_le_of_lt ?_ hReduce
        have e := w.map_sub (v 0 + v 1) (v 1)
        rw [add_sub_cancel_right] at e
        exact le_trans e (max_le le_rfl h)
      have h2 : w (v 2) = supCoordValuation w v := by
        by_contra hNonzero
        have hV2LtSup : w (v 2) < supCoordValuation w v := lt_of_le_of_ne (hi 2) hNonzero
        fin_cases m
        · exact absurd hm' (ne_of_gt h0)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h hReduce))
        · exact absurd hm' (ne_of_gt hV2LtSup)
        · have h23 : w (v 2 + v 3) = w (v 3) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le hV2LtSup (le_of_eq hm'))
          rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg] at h23
          exact absurd (h23.trans hm'.symm) (ne_of_lt hReduce)
      simp only [h2, ne_of_lt h0, ↓reduceIte]
    · have h2 : w (v 2) < supCoordValuation w v := by
        refine lt_of_le_of_lt ?_ hReduce
        rw [show v 2 = -(v 0 + v 1) - v 3 by linear_combination h4]
        refine le_trans (w.map_sub _ _) (max_le ?_ h)
        rw [Valuation.map_neg]
      have h0 : w (v 0) = supCoordValuation w v := by
        by_contra hNonzero
        have hV0LtSup : w (v 0) < supCoordValuation w v := lt_of_le_of_ne (hi 0) hNonzero
        fin_cases m
        · exact absurd hm' (ne_of_gt hV0LtSup)
        · have hValEq69 : w (v 0 + v 1) = w (v 1) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le hV0LtSup (le_of_eq hm'))
          exact absurd (hValEq69.trans hm'.symm) (ne_of_lt hReduce)
        · exact absurd hm' (ne_of_gt h2)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h hReduce))
      simp only [ne_of_lt h2, h0, hBoxInvol, ↓reduceIte]
  simp only [localValuationBound, hep, hnn, hnA, hDegreeEq19, hs, hjs]

theorem mixed_power_max_of_strict_gaps (nn pairSupValue b sc x : Γ) (h1 : nn < pairSupValue) (h2 : b < sc) (h3 : sc ≤ 1)
    (hx : x ≤ max nn (b ^ 7 * pairSupValue / sc ^ 6)) :
    max ((sc * pairSupValue) ^ 6 * x ^ 8) (x ^ 14) ≤
      max ((pairSupValue * nn) ^ 7) ((b ^ 7 * pairSupValue ^ 2 / sc ^ 5) ^ 7) := by
  have hDegreeEq19 : sc ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h2)
  have hbs : b / sc ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hDegreeEq19), one_mul]; exact h2.le
  rcases le_max_iff.mp hx with hx | hx
  · have hNonzero : nn ≤ pairSupValue := h1.le
    refine max_le (le_max_of_le_left ?_) (le_max_of_le_left ?_)
    · calc (sc * pairSupValue) ^ 6 * x ^ 8 ≤ (1 * pairSupValue) ^ 6 * nn ^ 8 := by gcongr
        _ = pairSupValue ^ 6 * nn ^ 7 * nn := by rw [one_mul, mul_assoc, ←     pow_succ]
        _ ≤ pairSupValue ^ 6 * nn ^ 7 * pairSupValue := by gcongr
        _ = (pairSupValue * nn) ^ 7 := by
          rw [mul_pow, pow_succ pairSupValue 6]; simp only [mul_assoc, mul_comm]
    · calc x ^ 14 ≤ nn ^ 14 := by gcongr
        _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
        _ ≤ pairSupValue ^ 7 * nn ^ 7 := by gcongr
        _ = (pairSupValue * nn) ^ 7 := by rw [mul_pow]
  · refine max_le (le_max_of_le_right ?_) (le_max_of_le_right ?_)
    · calc (sc * pairSupValue) ^ 6 * x ^ 8 ≤ (sc * pairSupValue) ^ 6 * (b ^ 7 * pairSupValue / sc ^ 6) ^ 8 := by gcongr
        _ = (b ^ 7 * pairSupValue ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 7 := by field_simp
        _ ≤ (b ^ 7 * pairSupValue ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 7
        _ = _ := mul_one _
    · calc x ^ 14 ≤ (b ^ 7 * pairSupValue / sc ^ 6) ^ 14 := by gcongr
        _ = (b ^ 7 * pairSupValue ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 49 := by field_simp
        _ ≤ (b ^ 7 * pairSupValue ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 49
        _ = _ := mul_one _

theorem symbol_expansion_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * logDeriv2 D h - δ h / h * logDeriv2 D g := by
  unfold symbol logDeriv2
  field_simp

theorem block_vector_ratio_eq_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem block_vector_neg2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem delta_product_normalized_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem valuation_div_two_le_one {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])

theorem delta_unit_bounds_of_correction {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (δ q : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have hDeltaZero2 : δ 0 = 0 := by
    have := hap.mul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hQZero : q 0 = 0 := by
    have := hfr.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  refine ⟨h1, ?_⟩
  have ha := hfr.add 1 (-1)
  rw [add_neg_cancel, hDeltaZero2, hQZero] at ha
  set Y := (0 - δ 1 - δ (-1)) / 2 with hY
  have hQOneLe : w (q 1) ≤ 1 := by simpa using hfr.bound 1
  have hqm : w (q (-1)) ≤ 1 := by simpa using hfr.bound (-1)
  have hTwoPos4 : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rw [map_one, max_self, one_add_one_eq_two] at this
    exact this
  have hr : w (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) ≤ 1 := by
    refine ha.trans ?_
    simp only [map_one, Valuation.map_neg, max_self, one_pow, mul_one]
    exact hTwoPos4
  have hYSqLe : w (Y ^ 2) ≤ 1 := by
    have e : Y ^ 2 = (0 - q 1 - q (-1) - 1 * -1) - (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) := by ring
    rw [e]
    refine Valuation.map_sub_le w ?_ hr
    refine Valuation.map_sub_le w ?_ (by simp)
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (by simp) hQOneLe) hqm
  have hYLe : w Y ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow' hc (two_ne_zero)
    rw [← map_pow] at this
    exact absurd hYSqLe (not_le.mpr this)
  have hs : w (δ 1 + δ (-1)) ≤ w 2 := by
    have e : δ 1 + δ (-1) = -(2 * Y) := by rw [hY]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_right' hYLe
  have e : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w hs h1

theorem rank_index_bound_of_path {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (h1 : w (δ 1) ≤ w 2) (hm1 : w (δ (-1)) ≤ w 2)
    (v : Fin 4 → F) (hNonzero : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0) (hs : v 2 + v 3 = -(v 0 + v 1)) :
    w ((scaledPairSumHalfSymbol D δ v - scaledPairSumHalfSymbol D δ (swapPairs3 v)) * (v 1 * v 3)) ≤
      max (w ((v 0 + v 1) * logDeriv2 D ((v 0 + v 1) / v 3))) (w ((v 0 + v 1) * logDeriv2 D (v 1 / v 3))) := by
  have h0 := hNonzero 0
  have hLtN2 := hNonzero 1
  have h3 := hNonzero 3
  have hX : v 1 / v 3 ≠ 0 := div_ne_zero hLtN2 h3
  have hh : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hb h3
  have hg1 : v 3 / v 1 ≠ 0 := div_ne_zero h3 hLtN2
  have hNegRatioNeZero : -((v 0 + v 1) / v 3) ≠ 0 := neg_ne_zero.mpr hh
  have hg2 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hLtN2
  have e1 := delta_product_normalized_error_le w δ hap _ _ hX hg1
  have e2 := delta_product_normalized_error_le w δ hap _ _ hNegRatioNeZero hg1
  have hFourthCase2 := delta_product_normalized_error_le w δ hap (-1) _ (by norm_num) hh
  have hCancel9 : v 1 / v 3 * (v 3 / v 1) = 1 := by field_simp
  have hCancelB3 : -((v 0 + v 1) / v 3) * (v 3 / v 1) = -(v 0 + v 1) / v 1 := by field_simp
  have hFieldIdent : -1 * ((v 0 + v 1) / v 3) = -((v 0 + v 1) / v 3) := by ring
  rw [hCancel9] at e1
  rw [hCancelB3] at e2
  rw [hFieldIdent] at hFourthCase2
  obtain ⟨diffTerm, hDiffEq13, e1⟩ : ∃ x, x = δ 1 / 1 - δ (v 1 / v 3) / (v 1 / v 3) -
      δ (v 3 / v 1) / (v 3 / v 1) ∧ w x ≤ w 2 := ⟨_, rfl, e1⟩
  obtain ⟨E2, hHalfLe5, e2⟩ : ∃ x, x = δ (-(v 0 + v 1) / v 1) / (-(v 0 + v 1) / v 1) -
      δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) - δ (v 3 / v 1) / (v 3 / v 1) ∧
      w x ≤ w 2 := ⟨_, rfl, e2⟩
  obtain ⟨errB3, hErrDef2, hFourthCase2⟩ : ∃ x, x = δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) -
      δ (-1) / (-1) - δ ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) ∧ w x ≤ w 2 := ⟨_, rfl, hFourthCase2⟩
  have ja : scaledPairSumHalfSymbol D δ (swapPairs3 v) =
      (v 2 + v 3) * halfSymbol D δ (v 3 / v 1) ((v 2 + v 3) / v 1) / (v 3 * v 1) := rfl
  have key : (scaledPairSumHalfSymbol D δ v - scaledPairSumHalfSymbol D δ (swapPairs3 v)) * (v 1 * v 3) =
      (v 0 + v 1) * logDeriv2 D ((v 0 + v 1) / v 3) * ((δ 1 / 1 - diffTerm) / 2) +
      (v 0 + v 1) * logDeriv2 D (v 1 / v 3) * ((E2 + errB3 + δ (-1) / (-1)) / 2) := by
    rw [ja, hs]
    unfold scaledPairSumHalfSymbol halfSymbol
    rw [symbol_expansion_of_nonzero D δ _ _ hX hh, symbol_expansion_of_nonzero D δ _ _ hg1 hg2, hDiffEq13, hHalfLe5, hErrDef2,
      block_vector_ratio_eq_sub D (v 1) (v 3) hLtN2 h3, block_vector_ratio_eq_sub D (v 0 + v 1) (v 3) hb h3,
      block_vector_ratio_eq_sub D (v 3) (v 1) h3 hLtN2,
      block_vector_ratio_eq_sub D (-(v 0 + v 1)) (v 1) (neg_ne_zero.mpr hb) hLtN2, block_vector_neg2]
    field_simp
    ring
  have ha : w ((δ 1 / 1 - diffTerm) / 2) ≤ 1 := by
    rw [div_one]
    exact valuation_div_two_le_one w _ (Valuation.map_sub_le w h1 e1)
  have hb' : w ((E2 + errB3 + δ (-1) / (-1)) / 2) ≤ 1 := by
    refine valuation_div_two_le_one w _ ?_
    rw [div_neg, div_one, ← sub_eq_add_neg]
    exact Valuation.map_sub_le w (le_trans (Valuation.map_add w _ _) (max_le e2 hFourthCase2)) hm1
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' ha).trans (le_max_left _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hb').trans (le_max_right _ _)

theorem mixed_power_bound_of_pair_scales (m1 valLast A sc j firstPart2 secondPart nn pairSupValue b : Γ) (hm1 : m1 ≠ 0) (hNe86 : valLast ≠ 0)
    (hA : A = max m1 valLast) (hDegreeEq19 : sc = min m1 valLast / A)
    (hj : j * (m1 * valLast) ≤ max firstPart2 secondPart) (hFirstPowLe : firstPart2 ^ 7 ≤ nn * (sc ^ 5 * A ^ 7))
    (hSecondPowLe : secondPart ^ 7 ≤ b ^ 7 * pairSupValue / sc ^ 6 * (sc ^ 5 * A ^ 7)) :
    (m1 * valLast) ^ 2 * j ^ 7 * A ^ 3 ≤ max nn (b ^ 7 * pairSupValue / sc ^ 6) := by
  have hANeZero6 : A ≠ 0 := by rw [hA]; rcases le_total m1 valLast with h | h <;> simp [h, hm1, hNe86]
  have hMinNeZero : min m1 valLast ≠ 0 := by rcases le_total m1 valLast with h | h <;> simp [h, hm1, hNe86]
  have hDegreeNeZero3 : sc ≠ 0 := by rw [hDegreeEq19]; exact div_ne_zero hMinNeZero hANeZero6
  have hm : m1 * valLast = sc * A ^ 2 := by
    rw [hDegreeEq19, ← min_mul_max m1 valLast, ← hA]; field_simp
  have hc : sc ^ 5 * A ^ 7 ≠ 0 := mul_ne_zero (pow_ne_zero _ hDegreeNeZero3) (pow_ne_zero _ hANeZero6)
  have e : (m1 * valLast) ^ 2 * j ^ 7 * A ^ 3 = (j * (m1 * valLast)) ^ 7 / (sc ^ 5 * A ^ 7) := by
    rw [hm]; field_simp
  rw [e, div_le_iff₀ (zero_lt_iff.mpr hc)]
  rcases le_max_iff.mp hj with h | h
  · calc (j * (m1 * valLast)) ^ 7 ≤ firstPart2 ^ 7 := by gcongr
      _ ≤ nn * (sc ^ 5 * A ^ 7) := hFirstPowLe
      _ ≤ _ := by gcongr; exact le_max_left _          _
  · calc (j * (m1 * valLast)) ^ 7 ≤ secondPart ^ 7 := by gcongr
      _ ≤ b ^ 7 * pairSupValue / sc ^ 6 * (sc ^ 5 * A ^     7) := hSecondPowLe
      _ ≤ _ := by gcongr; exact le_max_right           _ _

theorem scaled_pow_seven_of_square_bound (m A o nn : Γ) (hANeZero6 : A ≠ 0) (hp : m * m * o ^ 7 / A ^ 2 ≤ nn) :
    (m * o) ^ 7 ≤ nn * ((m / A) ^ 5 * A ^ 7) := by
  calc (m * o) ^ 7 = m * m * o ^ 7 / A ^ 2 * ((m / A) ^ 5 * A ^ 7) := by field_simp
    _ ≤ _ := by gcongr

theorem scaled_pow_seven_of_product_bound (m1 valLast A sc o be pairSupValue : Γ) (hANeZero6 : A ≠ 0) (hDegreeNeZero3 : sc ≠ 0)
    (hm : m1 * valLast = sc * A ^ 2) (hp : m1 * valLast * o ^ 7 / A ^ 2 ≤ pairSupValue) :
    (be * o) ^ 7 ≤ (be / A) ^ 7 * pairSupValue / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
  calc (be * o) ^ 7 = (be / A) ^ 7 * (m1 * valLast * o ^ 7 / A ^ 2) / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
        rw [hm]; field_simp
    _ ≤ _ := by gcongr; exact zero_le


theorem log_deriv_pair_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hNonzero : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) :
    (v 0 + v 1) * logDeriv2 D ((v 0 + v 1) / v 3) = -(v 2 * logDeriv2 D (v 2 / v 3)) ∧
    (v 0 + v 1) * logDeriv2 D ((v 0 + v 1) / v 3) =
      v 0 * logDeriv2 D (v 0 / v 1) + (v 0 + v 1) * logDeriv2 D (v 1 / v 3) := by
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  rw [block_vector_ratio_eq_sub D (v 0 + v 1) (v 3) hb h3, block_vector_ratio_eq_sub D (v 2) (v 3) h2 h3,
    block_vector_ratio_eq_sub D (v 0) (v 1) h0 h1, block_vector_ratio_eq_sub D (v 1) (v 3) h1 h3]
  unfold logDeriv2
  rw [map_add]
  constructor
  · field_simp
    linear_combination v 3 * hD - D (v 3) * hsum
  · field_simp
    ring

theorem radius_comparison_of_pair_sum {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : LocalSymbolBounds) (hWitness : NondegenerateSolution D v)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hfr : QuadraticCorrectionBounds w δ q) (hn : pairValuationMax D w v < pairValuationSup D w v)
    (hN : LocalConfiguration D w v) : localValuationBound D w δ (swapPairs3 v) = localValuationBound D w δ v := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ1, hSmall9⟩ := delta_unit_bounds_of_correction w δ q hap hfr
  obtain ⟨heq, hNonzero, hoff, -⟩ := hWitness
  have hN' := hN
  obtain ⟨hnn, hb1, hBoundLe20⟩ := hN
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using heq
  have hs : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hsum
  have hbe : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hw0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rwa [add_sub_cancel_right] at this
  have hTwoPos4 : w (v 2) = w (v 3) := by
    have h' : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
    have := Valuation.map_sub_eq_of_lt_right w h'
    rwa [← hs, add_sub_cancel_right] at this
  have hm1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNonzero 1)
  have hNe86 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNonzero 3)
  have hnA : supCoordValuation w v = max (w (v 1)) (w (v 3)) := by
    unfold supCoordValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, hTwoPos4]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have hMaxPairSwap : supCoordValuation w (swapPairs3 v) = supCoordValuation w v := by
    rw [hnA]
    unfold supCoordValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [swapPairs3, hw0, hTwoPos4]
    · exact max_le (Finset.le_sup (f := fun i => w (swapPairs3 v i)) (Finset.mem_univ 3))
        (Finset.le_sup (f := fun i => w (swapPairs3 v i)) (Finset.mem_univ 1))
  have hANeZero6 : supCoordValuation w v ≠ 0 := by
    rw [hnA]; rcases le_total (w (v 1)) (w (v 3)) with h | h <;> simp [h, hm1, hNe86]
  have hσ : swapPairs3 v = v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
    funext i
    fin_cases i <;> simp [swapPairs3, Equiv.swap_apply_def]
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w (swapPairs3 v) = ArithmeticCore.DiophantineExamples.pairValuationSup D w v := by
    rw [hσ]; exact (submaximal_pairing_comp_perm D w v _).1
  have hPairSupBox : ArithmeticCore.DiophantineExamples.pairValuationMax D w (swapPairs3 v) = ArithmeticCore.DiophantineExamples.pairValuationMax D w v := by
    have e : ArithmeticCore.DiophantineExamples.pairValuationMax D w (swapPairs3 v) = max (pp D w v 2 3) (pp D w v 0 1) := by
      unfold ArithmeticCore.DiophantineExamples.pairValuationMax pp
      rw [hMaxPairSwap]
      rfl
    rw [e, max_comm]
    rfl
  have hDegreeEq19 : pairMaxRatio w v = min (w (v 1)) (w (v 3)) / supCoordValuation w v := by
    unfold pairMaxRatio
    rw [hw0, hTwoPos4, max_self, max_self]
  have hRatioPairSwap : pairMaxRatio w (swapPairs3 v) = pairMaxRatio w v := by
    unfold pairMaxRatio
    rw [hMaxPairSwap]
    show min (max (w (v 2)) (w (v 3))) (max (w (v 0)) (w (v 1))) / supCoordValuation w v = _
    rw [min_comm]
  have hSumPairSwap : w (swapPairs3 v 0 + swapPairs3 v 1) = w (v 0 + v 1) := by
    show w (v 2 + v 3) = _
    rw [hs, Valuation.map_neg]
  have hControlled9 : LocalConfiguration D w (swapPairs3 v) := by
    refine ⟨by rw [hPairSupBox, hep]; exact hnn, ?_, ?_⟩
    · show w (v 2 + v 3) < w (v 3)
      rw [hs, Valuation.map_neg]; exact hBoundLe20
    · show w (v 2 + v 3) < w (v 1)
      rw [hs, Valuation.map_neg]; exact hb1
  have hProdEq54 : ∏ i, swapPairs3 v i = ∏ i, v i := by
    simp only [Fin.prod_univ_four]
    show v 2 * v 3 * v 0 * v 1 = _
    ring
  have hJEq6 : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ v = w ((∏ i, v i) * scaledPairSumHalfSymbol D δ v ^ 7) * supCoordValuation w v ^ 3 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_pos hN']
  have hPairSwapEq : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (swapPairs3 v) =
      w ((∏ i, v i) * scaledPairSumHalfSymbol D δ (swapPairs3 v) ^ 7) * supCoordValuation w v ^ 3 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_pos hControlled9, hProdEq54, hMaxPairSwap]
  have hwP : w (∏ i, v i) = (w (v 1) * w (v 3)) ^ 2 := by
    simp only [Fin.prod_univ_four, map_mul]
    rw [hw0, hTwoPos4, mul_pow, sq, sq]
    simp only [mul_comm, mul_left_comm]
  have hPairOneThreeLe : pp D w v 1 3 ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  have hPairSwap2 : pp D w v 2 3 ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w v := le_max_right _ _
  have hPairEq12 : pp D w v 0 1 ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w v := le_max_left _ _
  have hPp13Eq : pp D w v 1 3 = w (v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 3)) ^ 7 / supCoordValuation w v ^ 2 := by
    simp only [pp, map_mul, map_pow]
  have hPp23Eq : pp D w v 2 3 = w (v 3) * w (v 3) * w (logDeriv2 D (v 2 / v 3)) ^ 7 / supCoordValuation w v ^ 2 := by
    simp only [pp, map_mul, map_pow, hTwoPos4]
  have hPp01Eq : pp D w v 0 1 = w (v 1) * w (v 1) * w (logDeriv2 D (v 0 / v 1)) ^ 7 / supCoordValuation w v ^ 2 := by
    simp only [pp, map_mul, map_pow, hw0]
  rw [hPp13Eq] at hPairOneThreeLe
  rw [hPp23Eq] at hPairSwap2
  rw [hPp01Eq] at hPairEq12
  unfold ArithmeticCore.DiophantineExamples.localValuationBound
  rw [hPairSwapEq, hJEq6, hep, hPairSupBox, hRatioPairSwap, hSumPairSwap, hMaxPairSwap]
  by_cases hIndexJ : w (scaledPairSumHalfSymbol D δ (swapPairs3 v)) = w (scaledPairSumHalfSymbol D δ v)
  · rw [map_mul, map_mul, map_pow, map_pow, hIndexJ]
  set J := scaledPairSumHalfSymbol D δ v with hJDef2
  set J' := scaledPairSumHalfSymbol D δ (swapPairs3 v) with hJPrimeDef
  have hJDiffLe : w J ≤ w (J - J') ∧ w J' ≤ w (J - J') := by
    rcases lt_or_gt_of_ne hIndexJ with h | h
    · rw [Valuation.map_sub_eq_of_lt_left w h]; exact ⟨le_rfl, h.le⟩
    · rw [Valuation.map_sub_eq_of_lt_right w h]; exact ⟨h.le, le_rfl⟩
  have hd := rank_index_bound_of_path D w δ hap hδ1 hSmall9 v hNonzero hbe hs
  rw [← hJDef2, ← hJPrimeDef, map_mul, map_mul] at hd
  obtain ⟨hBlockFirst, hBlockSecond⟩ := log_deriv_pair_sum_identity D v hNonzero hbe hsum
  set A := supCoordValuation w v with hADef
  set m1 := w (v 1) with hmOneDef
  set valLast := w (v 3) with hmThreeDef
  set minRatio := pairMaxRatio w v with hMinRatioDef
  set b := w (v 0 + v 1) / A with hbDef
  set scaledBound := ArithmeticCore.DiophantineExamples.pairValuationSup D w v with hScaledQDef
  set pairSup := ArithmeticCore.DiophantineExamples.pairValuationMax D w v with hPairSupDef
  have hDegreeNeZero3 : minRatio ≠ 0 := by
    rw [hDegreeEq19]
    refine div_ne_zero ?_ hANeZero6
    rcases le_total m1 valLast with h | h <;> simp [h, hm1, hNe86]
  have hm : m1 * valLast = minRatio * A ^ 2 := by
    rw [hDegreeEq19, hnA, ← min_mul_max m1 valLast]; field_simp
  have hbLtMinRatio : b < minRatio := by
    rw [hDegreeEq19]
    exact div_lt_div_of_pos_right (lt_min hb1 hBoundLe20) (zero_lt_iff.mpr hANeZero6)
  have hDegreeLeOne2 : minRatio ≤ 1 := by
    rw [hDegreeEq19, div_le_iff₀ (zero_lt_iff.mpr hANeZero6), one_mul, hnA]
    exact min_le_max
  have hSecondPowLe : w ((v 0 + v 1) * logDeriv2 D (v 1 / v 3)) ^ 7 ≤
      b ^ 7 * scaledBound / minRatio ^ 6 * (minRatio ^ 5 * A ^ 7) := by
    rw [map_mul]
    exact scaled_pow_seven_of_product_bound m1 valLast A minRatio _ _ scaledBound hANeZero6 hDegreeNeZero3 hm hPairOneThreeLe
  obtain ⟨firstPart2, hFirstPowLe, hCanonBound⟩ : ∃ firstPart2 : Γ, firstPart2 ^ 7 ≤ pairSup * (minRatio ^ 5 * A ^ 7) ∧
      w ((v 0 + v 1) * logDeriv2 D ((v 0 + v 1) / v 3)) ≤ max firstPart2 (w ((v 0 + v 1) * logDeriv2 D (v 1 / v 3))) := by
    rcases le_total valLast m1 with h | h
    · refine ⟨w (v 2 * logDeriv2 D (v 2 / v 3)), ?_, ?_⟩
      · have hDegreeSwap : minRatio = valLast / A := by rw [hDegreeEq19, hnA, min_eq_right h]
        rw [map_mul, hTwoPos4, hDegreeSwap]
        exact scaled_pow_seven_of_square_bound valLast A _ pairSup           hANeZero6 hPairSwap2
      · rw [hBlockFirst, Valuation.map_neg]; exact le_max_left _ _
    · refine ⟨w (v 0 * logDeriv2 D (v 0 / v 1)), ?_, ?_⟩
      · have hDegreeSwap : minRatio = m1 / A := by rw [hDegreeEq19, hnA, min_eq_left h]
        rw [map_mul, hw0, hDegreeSwap]
        exact scaled_pow_seven_of_square_bound m1 A _ pairSup           hANeZero6 hPairEq12
      · rw [hBlockSecond]; exact Valuation.map_add w _ _
  have hJBound : ∀ j : Γ, j ≤ w (J - J') →
      (m1 * valLast) ^ 2 * j ^ 7 * A ^ 3 ≤ max pairSup (b ^ 7 * scaledBound / minRatio ^ 6) := by
    intro j hj
    refine mixed_power_bound_of_pair_scales m1 valLast A minRatio j firstPart2 _ pairSup scaledBound b hm1 hNe86 hnA hDegreeEq19 ?_ hFirstPowLe hSecondPowLe
    calc j * (m1 * valLast) ≤ w (J - J') * (m1 * valLast) := by gcongr
      _ ≤ max (w ((v 0 + v 1) * logDeriv2 D ((v 0 + v 1) / v 3)))
          (w ((v 0 + v 1) * logDeriv2 D (v 1 / v 3))) := by exact  hd
      _ ≤ _ := max_le hCanonBound (le_max_right _ _)
  have habs := fun x hx => mixed_power_max_of_strict_gaps pairSup scaledBound b minRatio x hnn hbLtMinRatio hDegreeLeOne2 hx
  rw [map_mul, map_mul, map_pow, map_pow, hwP]
  rw [max_eq_left (habs _ (hJBound _ hJDiffLe.2)), max_eq_left (habs _ (hJBound _ hJDiffLe.1))]

end RadiusComparison

theorem radius_properties_of_local_estimates : RadiusPropertiesReduction := by
  unfold RadiusPropertiesReduction RadiusProperties Val ForallNondegenerateSolutions
  intro hA K F _ _ _ _ _ D u hu w δ q hw hap hfr
  have hB : ∀ v : Fin 4 → F, NondegenerateSolution D v → ∀ i j : Fin 3, pairValuationMax D w (permutePairing i v) < pairValuationSup D w v →
      pairValuationMax D w (permutePairing j v) < pairValuationSup D w v → i = j := fun v hWitness => RadiusComparison.pairing_sup_ne_zero D w v hWitness
  have hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pairValuationSup D w (v ∘ τ) = pairValuationSup D w v ∧
      (HasSubmaximalPairing D w (v ∘ τ) ↔ HasSubmaximalPairing D w v) ∧ (NondegenerateSolution D v → NondegenerateSolution D (v ∘ τ)) :=
    fun v τ => RadiusComparison.submaximal_pairing_comp_perm D w v τ
  have hgen : ∀ v : Fin 4 → F, NondegenerateSolution D v → pairValuationMax D w v < pairValuationSup D w v →
      localValuationBound D w δ (v ∘ Equiv.swap 0 1) = localValuationBound D w δ v ∧ localValuationBound D w δ (v ∘ Equiv.swap 2 3) = localValuationBound D w δ v ∧
      localValuationBound D w δ (swapPairs3 v) = localValuationBound D w δ v := by
    intro v hWitness hn
    by_cases hN : LocalConfiguration D w v
    · exact ⟨RadiusComparison.radius_comparison_of_equal_pairs D w δ q v hA hWitness hw hap hfr hn hN,
        RadiusComparison.radius_bound_of_quotient_error D w δ q v hA hWitness hw hap hfr hn hN,
        RadiusComparison.radius_comparison_of_pair_sum D w δ q v hA hWitness hw hap hfr hn hN⟩
    · exact ⟨RadiusComparison.radius_comparison_of_pair_swap D w δ q v hA hWitness hw hap hfr hn hN,
        RadiusComparison.radius_bound_of_determinant_error D w δ q v hA hWitness hw hap hfr hn hN,
        RadiusComparison.radius_bound_of_cross_deriv D w δ q v hA hWitness hw hap hfr hn hN⟩
  have hA' := RadiusComparison.radius_ne_zero_of_matched D w δ u hu (hB u hu)
  refine ⟨hA'.1, fun σ => ?_, hA'.2⟩
  by_cases hz : HasSubmaximalPairing D w u
  · exact RadiusComparison.radius_properties_of_pairing_bounds D w δ u hB hgen hC hu σ hz ((hC u σ).2.1.mpr hz)
  · exact RadiusComparison.rank_sup_perm_invariant D w δ u (RadiusComparison.rank_index_product_error_le D w δ hw hap) hu σ (hC u σ).1 hz
      (fun h => hz ((hC u σ).2.1.mp h))

end ArithmeticCore.DiophantineExamples
