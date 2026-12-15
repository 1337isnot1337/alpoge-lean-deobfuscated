/- Reading edition
Proves convexity of the boundedness conditions and constructs finite chains retaining
independent short vectors with explicit comparison bounds between consecutive forms.
-/

import P.AdditionalResults.E.EquivariantLatticeContraction
import P.AdditionalResults.L.LatticeCoordinatesAndShortBases

namespace IntegralMatrixReduction

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem value_linear_combination2 (a b : ℝ) (x : κ → ℝ) :
    quadForm2 (a • P + b • Q) x = a * quadForm2 P x + b * quadForm2 Q x := by
  simp only [quadForm2, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

omit [DecidableEq κ] in
private theorem value_nonneg_of_pos_def (h : P.PosDef) (x : κ → ℝ) : 0 ≤ quadForm2 P x := by
  simpa [quadForm2] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq κ] in
theorem AdmissibleForm.convex_combination (hP : AdmissibleForm A adj t P) (hQ : AdmissibleForm A adj t Q) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    AdmissibleForm A adj t ((1 - ε) • P + ε • Q) where
  posDef := (hP.posDef.smul (sub_pos.2 h₁)).add (hQ.posDef.smul h₀)
  separated m hm := by
    rw [value_linear_combination2]
    nlinarith [hP.separated m hm, hQ.separated m hm]
  adjoint a := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      hP.adjoint, hQ.adjoint]
  bounded a x := by
    rw [value_linear_combination2, value_linear_combination2]
    nlinarith [hP.bounded a x, hQ.bounded a x]

theorem exists_admissible_path (ht : Fintype.card κ ≤ t) (hρ : shortVectorValueBound t ≤ ρ) (hP : AdmissibleForm A adj t P)
    (hQ : AdmissibleForm A adj t Q) (p : HasShortBasis ρ P) (q : HasShortBasis ρ Q) : ∃ (n : ℕ) (F : ℕ → Matrix κ κ ℝ), F 0 = P ∧ F n = Q ∧
      (∀ i ≤ n, AdmissibleForm A adj t (F i) ∧ HasShortBasis ρ (F i)) ∧
        ∀ i < n, ImportedBelow (2 + formComparisonBound t (2 * t * ρ)) (F (i + 1)) (F i) := by
  obtain ⟨y, y₀, hy⟩ := id q
  let Φ : Matrix κ κ ℝ → ℝ := fun F => ∑ i, quadForm2 F ((↑) ∘ y i)
  have single : ∀ F : Matrix κ κ ℝ, F.PosDef → ∀ i, quadForm2 F ((↑) ∘ y i) ≤ Φ F := fun F h i =>
    Finset.single_le_sum (f := fun i => quadForm2 F ((↑) ∘ y i)) (fun _ _ => value_nonneg_of_pos_def h _) (Finset.mem_univ i)
  have ρ₁ : 1 ≤ ρ := (Nat.one_le_pow _ _ (by omega)).trans hρ
  have hPhiQLe : Φ Q ≤ t * ρ := (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i).trans (by
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) (Nat.cast_nonneg _))
  have below : ∀ (c : ℕ) F, AdmissibleForm A adj t F → (∀ i, quadForm2 Q ((↑) ∘ y i) ≤ c) → Φ F ≤ c →
      ImportedBelow (formComparisonBound t c) Q F := fun c F h k le =>
    form_le_of_common_short_rows ht hQ.posDef h.posDef h.separated y₀ k fun i => (single F h.posDef i).trans le
  obtain ⟨c, hc⟩ := exists_nat_ge (max (Φ P) (Φ Q))
  rw [max_le_iff] at hc
  obtain ⟨ε, ε₀, ε₁, small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * formComparisonBound t c ≤ 1 := by
    have : (0 : ℝ) ≤ formComparisonBound t c := Nat.cast_nonneg _
    refine ⟨1 / (formComparisonBound t c + 2), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (Φ P / ε)
  rw [div_le_iff₀ ε₀] at hk
  replace hc := hc.symm
  obtain ⟨hcLeft, hcRight⟩ := hc
  induction k generalizing P with
  | zero | succ k ih => ?_
  all_goals
    by_cases controlled_approx_of_same_point : Φ P ≤ (2 * t * ρ : ℕ)
    · refine ⟨1, fun i => i.casesOn P fun _ => Q, rfl, rfl, ?_, ?_⟩
      · rintro (_ | i) -
        exacts [⟨hP, p⟩, ⟨hQ, q⟩]
      · rintro (_ | i) hi
        · refine fun x => (below _ P hP (fun i => ((single Q hQ.posDef i).trans hPhiQLe).trans ?_) controlled_approx_of_same_point x).trans ?_
          · exact_mod_cast (by nlinarith : t * ρ ≤ 2 * t * ρ)
          · exact mul_le_mul_of_nonneg_right (by simp) (value_nonneg_of_pos_def hP.posDef x)
        · omega
  · exact absurd (hk.trans (by simp; positivity)) controlled_approx_of_same_point
  obtain ⟨G, hG, g, le⟩ := (hP.convex_combination hQ ε₀ ε₁).exists_smaller_form_with_short_vectors ht
  simp only [ImportedBelow, one_mul, value_linear_combination2] at le
  have hConvexBound : Φ G ≤ (1 - ε) * Φ P + ε * Φ Q := by
    simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le _
  have one : (1 : ℝ) ≤ t * ρ := by
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 ht)
      exact absurd (by simp [Φ]) controlled_approx_of_same_point
    · exact_mod_cast Nat.mul_pos pos ρ₁
  push_cast at controlled_approx_of_same_point hk
  rw [not_le] at controlled_approx_of_same_point
  have hRhoG : HasShortBasis ρ G := g.imp fun x k => ⟨k.1, fun i => (k.2 i).trans (Nat.cast_le.2 hρ)⟩
  obtain ⟨n, F, rfl, last, all, step⟩ := ih hG hRhoG (by nlinarith) (by nlinarith)
  refine ⟨n + 1, fun i => i.casesOn P F, rfl, last, ?_, ?_⟩
  · rintro (_ | i) hi
    exacts [⟨hP, p⟩, all i (by omega)]
  · rintro (_ | i) hi
    · intro x
      have h₁ := below c P hP (fun i => (single Q hQ.posDef i).trans hcLeft) hcRight x
      have h₂ := value_nonneg_of_pos_def hP.posDef x
      have h₃ : (0 : ℝ) ≤ formComparisonBound t (2 * t * ρ) := Nat.cast_nonneg _
      have h₄ : ε * quadForm2 Q x ≤ quadForm2 P x := by nlinarith
      change quadForm2 (F 0) x ≤ _ * quadForm2 P x
      nlinarith [le x]
    · exact step i (by omega)

end IntegralMatrixReduction
