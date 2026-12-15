/- Reading edition
Uses monotonicity of iterated admissible growth functions to chain stage descents,
concluding that large-height points of tangent systems with dense prime support lie in an
exceptional set.
-/

import P.Arithmetic.P.PointBoundStageStatements

noncomputable section
namespace ArithmeticCore.PointBounds2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PeriodBounds
open MvPolynomial StatementData Height ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)
open ArithmeticCore.UniformExplicitBoundsForm (FieldInequalityAt IsTangentVectorAt height2)
variable {F : Type} [Field F]

namespace HeightGapRelationFromReduction

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional2 e t)
    (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨P, hP, ⟨hdeg, hsum⟩, hRealization⟩ := h
  exact ⟨P, hP, ⟨hdeg.trans he, hsum.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hRealization⟩

theorem one_le_height2 [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 1 ≤ height2 c₀ := by
  have : 0 ≤ ∑ k, ht (c₀ k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  simp only [height2]
  linarith

theorem add_two_le_of_admissible {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by positivity) _) (hG.2 b)

theorem iterate_mono_of_admissible_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  refine (monotone_nat_of_le_succ (f := fun n => G^[n] g) fun n => ?_) h
  have := add_two_le_of_admissible hG (G^[n] g)
  simp only [Function.iterate_succ_apply']
  omega

end HeightGapRelationFromReduction

open HeightGapRelationFromReduction in
theorem iterated_descent_exceptional : HeightGapRelationFromReduction := by
  intro transferCost init controlledRatioField a G hGrowth2 step hiso F _ _ σ _ _ r K k δ l y g ρ x v hr hk hK hρ hy hl ha hx
    hWitness hH hTrace4
  set H := ∑ i, ht (x i)
  set M := G^[3 * K + 3] g
  set η := logDegreeDiscScale M F
  have hEta2 : 1 ≤ η := ((transferCost F).2 M).1
  have hKLeL : K + 1 ≤ l := by
    have h1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 100 * k := by omega
    have h3 : 1 ≤ y + K + 1 := by omega
    calc K + 1 ≤ (K + 1) ^ 2 := h1
      _ = 1 * (K + 1) ^ 2 * 1 := by ring
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := by gcongr
      _ ≤ l := hl
  have hla : l + 1 < a := lt_of_lt_of_le (Nat.lt_two_pow_self) ha
  have haK : card σ + r ≤ a := by omega
  have hcard : card σ < K := by omega
  have hMLower4 : 10 ≤ M := by
    have h1 := add_two_le_of_admissible hGrowth2 g
    have h2 : G^[1] g ≤ M := iterate_mono_of_admissible_growth hGrowth2 g (by omega)
    simp only [Function.iterate_one] at h2
    have hAuxBound : 2 ^ 3 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨B, Q, hB0, hCardLeM, hwAux7⟩ := controlledRatioField M K hMLower4
  have hMBound : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hBPos : ∀ j ≤ K, 0 < B j := fun j hj => hMBound.trans (hCardLeM j hj)
  have hBZeroBound : B 0 * (1 + η) ≤ H := (mul_le_mul_of_nonneg_right hB0 (by linarith)).trans (by exact_mod_cast hH)
  have hHNonneg : 0 ≤ H := (mul_pos (hBPos 0 (Nat.zero_le _)) (by linarith)).le.trans hBZeroBound
  have hnone : ∀ j ≤ K, ∀ (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) A, 𝓛.Size2 (G^[3 * j] g) →
      FieldInequalityAt 𝓛 c₀ x (Matrix.of v) A → 𝓛.s = 0 →
      height2 c₀ ≤ H / B j → False := by
    intro j hj 𝓛 c₀ A hS hA hs hHeight
    have h1 := hiso F σ r _ 𝓛 c₀ x _ A haK hS hA hs
    have hGLe : (G (G^[3 * j] g) : ℝ) ≤ M := by
      have : G (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_succ_apply' G]
        exact iterate_mono_of_admissible_growth hGrowth2 g (by omega)
      exact_mod_cast this
    have hEqv := hBPos j hj
    have h2 : height2 c₀ * B j ≤ H := (le_div_iff₀ hEqv).1 hHeight
    have h3 := one_le_height2 c₀
    have h4 : (M : ℝ) * height2 c₀ < B j * height2 c₀ := mul_lt_mul_of_pos_right (hCardLeM j hj) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hGLe (by linarith : (0 : ℝ) ≤ height2 c₀)]
  have hMainBound : ∀ j ≤ card σ, Exceptional2 (2 ^ M) (x ∘ .inl) ∨ ∃ (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F)
      (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Size2 (G^[3 * j] g) ∧ FieldInequalityAt 𝓛 c₀ x (Matrix.of v) A ∧
      𝓛.s + j ≤ card σ ∧ (∀ i, 𝓛.ρ i = rename .inr (ρ i)) ∧ height2 c₀ + η ≤ H / B j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨𝓛, c₀, A, hS, hA, hs, hh, hRhoBound2⟩ := init F σ r g ρ x v (fun i => (hρ i).2) hx hWitness
      refine Or.inr ⟨𝓛, c₀, A, by simpa using hS, hA, by omega, hRhoBound2, ?_⟩
      rw [hh, le_div_iff₀ (hBPos 0 (Nat.zero_le _)), mul_comm]
      exact hBZeroBound
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hE | ⟨𝓛, c₀, A, hS, hA, hs, hRhoBound2, hHeight⟩
      · exact Or.inl hE
      have hjRange : j < K := by omega
      rcases Nat.eq_zero_or_pos 𝓛.s with hs0 | hs0
      · exact (hnone j hjRange.le 𝓛 c₀ A hS hA hs0 (by linarith)).elim
      have hGLePow : G (G (G^[3 * j] g)) ≤ M := by
        have e : G^[3 * j + 1 + 1] g = G (G (G^[3 * j] g)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [← e]
        exact iterate_mono_of_admissible_growth hGrowth2 g (by omega)
      have hGOne : G (G^[3 * j] g) ≤ M := le_trans (by have := add_two_le_of_admissible hGrowth2 (G (G^[3 * j] g)); omega) hGLePow
      have hGCube : G^[3] (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_add_apply]
        exact iterate_mono_of_admissible_growth hGrowth2 g (by omega)
      have hLower := one_le_height2 c₀
      have hEqv := hBPos j hjRange.le
      have hQ : (0 : ℝ) < (Q j : ℝ) + 1 := by positivity
      have hbase : ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (height2 c₀ + η) ≤ H := by
        calc ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (height2 c₀ + η)
            ≤ ((Q j : ℝ) + 2) ^ M * (1 + 2 ^ M) * (height2 c₀ + η) := by
              gcongr
              · linarith [(Nat.cast_nonneg (Q j) : (0 : ℝ) ≤ Q j)]
              · norm_num
          _ ≤ B j * (height2 c₀ + η) := mul_le_mul_of_nonneg_right (hwAux7 j hjRange).1 (by linarith)
          _ ≤ H := by rw [mul_comm]; exact (le_div_iff₀ hEqv).1 hHeight
      rcases step F σ r K k δ l y (G^[3 * j] g) (Q j) 𝓛 c₀ x (Matrix.of v) A H η hr hs0
          hk hK (fun i => ⟨ρ i, hRhoBound2 i, (hρ i).1⟩) hy hl ha hS hA rfl hTrace4 (((transferCost F).2 _).2.2 _ hGLePow) hbase with
        hE | ⟨extendedSystem, c', A', hS', hA', hs', hSystemBound2, hCase⟩
      · exact Or.inl (exceptional_mono hE (Nat.pow_le_pow_right (by norm_num) hGOne))
      refine Or.inr ⟨extendedSystem, c', A', ?_, hA', by omega, fun i => hSystemBound2 i _ (hRhoBound2 i), ?_⟩
      · rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply]
        exact hS'
      have hN : ((G^[3] (G^[3 * j] g) : ℕ) : ℝ) ≤ M := by exact_mod_cast hGCube
      have hAbsBound : (2 : ℝ) ^ G (G^[3 * j] g) * (height2 c₀ + η) ≤ 2 ^ M * (H / B j) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two hGOne) hHeight (by linarith) (by positivity)
      have hmax : max ((2 : ℝ) ^ G (G^[3 * j] g) * (height2 c₀ + η)) (H / ((Q j : ℝ) + 1)) ≤
          2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1) :=
        max_le (le_add_of_le_of_nonneg hAbsBound (div_nonneg hHNonneg hQ.le))
          (le_add_of_nonneg_left (by positivity))
      have hMaxNe : 0 ≤ max ((2 : ℝ) ^ G (G^[3 * j] g) * (height2 c₀ + η)) (H / ((Q j : ℝ) + 1)) :=
        le_max_of_le_right (div_nonneg hHNonneg hQ.le)
      calc height2 c' + η ≤ height2 c₀ + η + (G^[3] (G^[3 * j] g) : ℕ) *
            max (2 ^ G (G^[3 * j] g) * (height2 c₀ + η)) (H / ((Q j : ℝ) + 1)) := by linarith
        _ ≤ H / B j + (M : ℝ) * (2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1)) :=
          add_le_add hHeight (mul_le_mul hN hmax hMaxNe hMBound.le)
        _ = H * ((1 + M * 2 ^ M) / B j + M / ((Q j : ℝ) + 1)) := by ring
        _ ≤ H * (1 / B (j + 1)) := mul_le_mul_of_nonneg_left (hwAux7 j hjRange).2 hHNonneg
        _ = H / B (j + 1) := by ring
  rcases hMainBound (card σ) le_rfl with hE | ⟨𝓛, c₀, A, hS, hA, hs, -, hHeight⟩
  · exact hE
  · exact (hnone (card σ) hcard.le 𝓛 c₀ A hS hA (by omega) (by linarith)).elim

end ArithmeticCore.PointBounds2
