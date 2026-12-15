/- Reading edition
Derives the algebraic-integer Galois statement from a birational degree bound by
extracting bounded integer bases for square matrix spaces and choosing explicit exponents.
-/

import P.MixedShimura.S.SymmetricPairingLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.SymmetricPairingLemmas
open Matrix MixedShimura2 MixedShimura2.MixedArithmeticBounds Siegel2
open MixedShimura2.Special2 (depth4)

theorem galois_bound_of_matrix_bounds (hA : MixedShimura2.MixedArithmeticBounds.RationalRelationApproximation) : MixedShimura2.MixedArithmeticBounds.hTwoLeC := by
  intro g r
  obtain ⟨hFinLeft, hFinRight⟩ := hA (Fin r) (Fin r)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (SymplecticIndex g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * hFinLeft) * hFinLeft + k₁ * hFinLeft := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have hOneLeXOne : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : MixedShimura2.IsPowerProductForm g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = integralSymplecticBracket B B') ∨
      ∃ i j, a = skewMatrixUnit i j}
  have hEntriesLeXOne : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have hJEntriesLeOne : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := abs_J_le_one
      have h1 := abs_matrix_mul_apply_le2 (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (abs_matrix_mul_apply_le2 B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) hJEntriesLeOne) hB i j
      have h2 := abs_matrix_mul_apply_le2 (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (abs_matrix_mul_apply_le2 Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) hJEntriesLeOne) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, integralSymplecticBracket, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact abs_antisymmElem_le i' j' i j (by exact_mod_cast hOneLeXOne)
  obtain ⟨-, -, W, -, -, -, hWBound, hW, -, -⟩ := hFinRight X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨hEntriesLeXOne a ha, 1, 0, one_pos, hOneLeXOne, by simp⟩
  have hWMemImpliesCondition : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → IsSymmetricTraceAnnihilator χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (skewMatrixUnit i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_antisymmElem_mul] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : MixedShimura2.IsPowerProductForm g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : MixedShimura2.IsPowerProductForm g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * scaledBoxBudget w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← intAntisymmPairing_cast, trace_symm_mul_eq_sum_entries_mul _ hsym]
      have h := hχ' (integralSymplecticBracket B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => trace_pairing_zero_on_span _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, hChiSpec⟩ := weightedColumnBlocks W hWBound
  have hChiSymm : ∀ l, (χ l).IsSymm := fun l => (hWMemImpliesCondition _ (hχ l).1).1
  have hXOnePowLe : (X₁ + 2) ^ hFinLeft ≤ (X + 2) ^ (k₁ * hFinLeft) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ hFinLeft
    rw [hX₁, hk₁]; exact twice_square_product_le_shifted_pow m₀ X
  refine ⟨χ, fun l => ⟨hWMemImpliesCondition _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ hFinLeft ≤ (X + 2) ^ c :=
      hXOnePowLe.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ hFinLeft : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn hNLeY hs hXY hsY hSystemCondition
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ hFinLeft := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have hOneLeXTwo : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have hYLeXTwo : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = skewMatrixUnit i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := abs_sum_smul_le b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact abs_antisymmElem_le i' j' i j (by exact_mod_cast hOneLeXTwo)
  have hDenominatorExists : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, hEntry8, hSmulEq10⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have hELeY : e ≤ Y := by exact_mod_cast hEntry8
        calc e * n ≤ Y * Y := Nat.mul_le_mul hELeY hNLeY
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun hSmulEq10 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [sum_linear, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [trace_symm_mul_eq_sum_entries_mul _ (hChiSymm l)]
        ring
    · exact ⟨1, 0, one_pos, hOneLeXTwo, by rw [sum_antisymmElem_mul, isSymm_apply_symm hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, hLBound, hL, hSolutionRelation, hK⟩ := hFinRight X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast hYLeXTwo)) (fun A hA => ⟨hS A hA, hDenominatorExists A hA⟩)
  have hXTwoPowLe : (X₂ + 2) ^ hFinLeft ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have hNOneLePow : N₁ ≤ (Y + 2) ^ (k₁ * hFinLeft) := by
      rw [hN₁]; exact hXOnePowLe.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * hFinLeft) := by
      rw [pow_add, hX₂]
      exact (mixed_quadratic_le_shifted_pow_mul (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl hNOneLePow)
    calc (X₂ + 2) ^ hFinLeft ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * hFinLeft)) ^ hFinLeft := Nat.pow_le_pow_left h1 hFinLeft
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * hFinLeft) * hFinLeft) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have hQCastNeZero : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hZSymm : ∀ i j, z j i = z i j := by
    intro i j
    have h := hSolutionRelation (skewMatrixUnit i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (sum_antisymmElem_mul (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [isSymm_apply_symm hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' hQCastNeZero] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans hXTwoPowLe, fun i j => (hzb i j).trans (by exact_mod_cast hXTwoPowLe),
    row_span_bound_mono2 hLBound hXTwoPowLe, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [hqFixed, Matrix.smul_apply, Matrix.map_apply, hZSymm i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (skewMatrixUnit i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_antisymmElem_mul] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [sum_linear]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← trace_symm_mul_eq_sum_entries_mul _ (hChiSymm l), (hWMemImpliesCondition _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [sum_antisymmElem_mul, isSymm_apply_symm (symplectic_bracket_is_symm w w') i j, sub_self]
  · have hSumEntryEq : ∀ i j, (s + local_rules (realMatrix (hqFixed q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [local_rules, realMatrix, hqFixed, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [hSumEntryEq]
    exact hSolutionRelation a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← intAntisymmPairing_cast, trace_symm_mul_eq_sum_entries_mul _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [sum_antisymmElem_mul]; simp only [Matrix.map_apply]; rw [isSymm_apply_symm hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hChiSpec hW')
    obtain ⟨N, hN, m, hm⟩ := exists_common_positive_denominator t
    have hCombinationEntryEq : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have hCastCombinationEntryEq : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hCombinationEntryEq i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => trace_symm_mul_eq_sum_entries_mul _ (hChiSymm l) s
      simp only [e1]
      rw [← sum_linear m χ s, ← hβ, trace_symm_mul_eq_sum_entries_mul _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hCastCombinationEntryEq ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := hSystemCondition m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, hEntry8, hSmulEq10⟩ := hx
          rw [← sum_linear x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, hEntry8, hSmulEq10⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← sum_linear m χ S'] at hz
    simp only [hCastCombinationEntryEq ℚ] at hz
    rw [trace_symm_mul_eq_sum_entries_mul _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
