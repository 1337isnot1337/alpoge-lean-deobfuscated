/- Reading edition
Uses small-height elements separating field embeddings to descend families of projective
coordinates to a common field with bounded discriminant and controlled heights.
-/

import P.Periods.E.ExplicitThetaHeightAndPeriodTransfers
import P.AdditionalResults.H.HeightsEmbeddingsAndMinimalPolynomials
import P.AdditionalResults.N.NumberFieldHeightInvarianceAndBounds

namespace PeriodLatticeRealization

open NumberField Height Module

open scoped IntermediateField

private theorem exists_integral_separating_embeddings {F : Type} [Field F] [NumberField F] {B : ℝ} (hB : 0 ≤ B) (φ₀ : F →ₐ[ℚ] ℂ)
    (s : Finset (F →ₐ[ℚ] ℂ))
    (h : ∀ ψ ∈ s, ∃ t : F, IsIntegral ℤ t ∧ (∀ φ : F →+* ℂ, ‖φ t‖ ≤ B) ∧ φ₀ t ≠ ψ t) :
    ∃ a : F, IsIntegral ℤ a ∧ (∀ φ : F →+* ℂ, ‖φ a‖ ≤ s.card ^ 2 * B) ∧ ∀ ψ ∈ s, φ₀ a ≠ ψ a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isIntegral_zero, by simp, by simp⟩
  | insert pivot4 s new ih =>
    obtain ⟨a, ia, hIndicatorEq4, hIndicatorNe⟩ := ih fun ψ hψ => h ψ (Finset.mem_insert_of_mem hψ)
    obtain ⟨t, it, htSpec, st⟩ := h pivot4 (Finset.mem_insert_self _ _)
    obtain ⟨m, hm, good⟩ : ∃ m ∈ Finset.range (s.card + 2), ∀ ψ ∈ insert pivot4 s, φ₀ (a + m * t) ≠ ψ (a + m * t) := by
      by_contra! badLocus
      have : Nonempty (F →ₐ[ℚ] ℂ) := ⟨φ₀⟩
      choose! f hf eq using badLocus
      obtain ⟨m, hm, m', hm', ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range (s.card + 2)) (t := insert pivot4 s) (by rw [Finset.card_insert_of_notMem new, Finset.card_range]; omega) hf
      have e₁ := eq m hm
      have e₂ := eq m' hm'
      rw [← e] at e₂
      simp only [map_add, map_mul, map_natCast] at e₁ e₂
      have e₃ : φ₀ t = f m t := by
        refine mul_left_cancel₀ (sub_ne_zero.2 (Nat.cast_injective (R := ℂ).ne ne)) ?_
        linear_combination e₁ - e₂
      rcases Finset.mem_insert.1 (hf m hm) with k | k
      · exact st (k ▸ e₃)
      · exact hIndicatorNe _ k (by linear_combination e₁ - m * e₃)
    refine ⟨a + m * t, ia.add ((isIntegral_natCast m).mul it), fun φ => ?_, good⟩
    have hm' : (m : ℝ) ≤ s.card + 1 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [map_add, map_mul, map_natCast, Finset.card_insert_of_notMem new]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    push_cast
    nlinarith [hIndicatorEq4 φ, mul_le_mul hm' (htSpec φ) (norm_nonneg _) (by positivity), mul_nonneg s.card.cast_nonneg hB]

private theorem log_discr_bound_of_small_separators (d : ℕ) : ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (μ : ℝ),
    finrank ℚ F ≤ d → 0 ≤ μ → (∀ φ ψ : F →ₐ[ℚ] ℂ, φ ≠ ψ → ∃ t, logHeight₁ t ≤ μ ∧ φ t ≠ ψ t) →
      Real.log |(discr F : ℝ)| ≤ c * (μ + 1) := by
  classical
  refine ⟨(d + 1 + ((d ^ 2 + 1 + 2 + 2) * d + (d + 1) + (d ^ 2 + 1 + 2) * d)) * d * d, fun F _ _ μ hd hμ h => ?_⟩
  obtain ⟨φ₀⟩ : Nonempty (F →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  set H : ℕ := ⌈Real.exp μ⌉₊ with hH
  have hH₁ : 1 ≤ H := Nat.ceil_pos.2 (Real.exp_pos μ)
  obtain ⟨a, ia, hIndicatorEq4, hIndicatorNe⟩ := exists_integral_separating_embeddings (B := H ^ 2) (by positivity) φ₀ (Finset.univ.erase φ₀) fun ψ hψ => by
    obtain ⟨t, ht, st⟩ := h φ₀ ψ (Finset.ne_of_mem_erase hψ).symm
    have hHeightLe : mulHeight₁ t ≤ H := ((Real.log_le_iff_le_exp (mulHeight₁_pos t)).1 ht).trans (Nat.le_ceil _)
    obtain ⟨m, m₀, hm, it⟩ := exists_nat_le_mulHeight₁ t
    refine ⟨m * t, it, fun φ => ?_, ?_⟩
    · rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
      exact mul_le_mul (hm.trans hHeightLe) ((norm_embedding_le_mul_height4 φ t).trans hHeightLe) (norm_nonneg _) (by positivity)
    · simpa [m₀] using st
  have ga : ℚ⟮a⟯ = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ => IsAlgClosed.splits _) a φ₀).2
    fun ψ e => by_contra fun ne => hIndicatorNe ψ (Finset.mem_erase.2 ⟨Ne.symm ne, Finset.mem_univ _⟩) e
  have card : (Finset.univ.erase φ₀).card ≤ d :=
    Finset.card_erase_le.trans ((AlgHom.card ℚ F ℂ).trans_le hd)
  have key := Computable2.IntegralityLemmas.discr_le_of_bounded_generator (B := (d ^ 2 + 1) * H ^ 2) ia ga hd (Nat.pos_of_ne_zero (by positivity)) fun φ => by
    refine (hIndicatorEq4 φ).trans ?_
    push_cast
    gcongr
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast card) 2).trans (le_add_of_nonneg_right zero_le_one)
  set E : ℝ := Real.exp (μ + 1) with hE
  have nat : ∀ k : ℕ, (k : ℝ) ≤ E ^ k := fun k => by
    rw [hE, ← Real.exp_nat_mul]
    nlinarith [Real.add_one_le_exp (k * (μ + 1)), mul_nonneg k.cast_nonneg hμ]
  have hHLe : (H : ℝ) ≤ E := by
    have h1 := (Nat.ceil_lt_add_one (Real.exp_pos μ).le).le
    have h2 := Real.one_le_exp hμ
    have h3 := Real.add_one_le_exp 1
    rw [hE, Real.exp_add]
    nlinarith
  have hB : (((d ^ 2 + 1) * H ^ 2 : ℕ) : ℝ) ≤ E ^ (d ^ 2 + 1 + 2) := by
    rw [Nat.cast_mul, pow_add E, Nat.cast_pow]
    exact mul_le_mul (nat _) (by gcongr) (by positivity) (by positivity)
  have pos : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  rw [Real.log_le_iff_le_exp pos, Real.exp_nat_mul, ← hE, ← Int.cast_abs, ← Nat.cast_natAbs]
  refine (Nat.cast_le.2 key).trans ?_
  generalize (d ^ 2 + 1) * H ^ 2 = B at hB
  generalize d ^ 2 + 1 + 2 = b at hB
  have h2 : (2 : ℝ) ≤ E ^ 2 := by exact_mod_cast nat 2
  have h3 : (d + 1 : ℝ) ≤ E ^ (d + 1) := by exact_mod_cast nat (d + 1)
  push_cast
  calc _ ≤ ((E ^ (d + 1) * ((E ^ b * E ^ 2) ^ d * E ^ (d + 1) * (E ^ b) ^ d)) ^ d) ^ d := by gcongr
    _ = _ := by simp only [← pow_add, ← pow_mul]

theorem exists_projective_descent_discr_bound (d : ℕ) : ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (α ι : Type) [Fintype ι]
    (y : α → ι → L) (μ : ℝ), finrank ℚ L ≤ d → 0 ≤ μ → (∀ j, logHeight (y j) ≤ μ) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (f : F →+* L) (x : α → ι → F), finrank ℚ F ≤ d ∧
      Real.log |(discr F : ℝ)| ≤ c * (μ + 1) ∧ ∀ j, (∃ κ : L, κ ≠ 0 ∧ y j = κ • (f ∘ x j)) ∧
        logHeight (x j) ≤ logHeight (y j) ∧ logHeight (y j) ≤ d * logHeight (x j) := by
  obtain ⟨c, hc⟩ := log_discr_bound_of_small_separators d
  refine ⟨c, fun L _ _ α ι _ y μ hd hμ hy => ?_⟩
  let S : Set L := {z | ∃ j b b', z = y j b / y j b'}
  let F := IntermediateField.adjoin ℚ S
  have hF : finrank ℚ F ≤ finrank ℚ L := F.toSubmodule.finrank_le
  have hOneLeDeg : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hF' : (finrank ℚ F : ℝ) ≤ finrank ℚ L := by exact_mod_cast hF
  have hd' : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hd
  have compare : ∀ A a : ℝ, 0 ≤ A → 0 ≤ a → A / finrank ℚ L = a / finrank ℚ F → a ≤ A ∧ A ≤ d * a :=
    fun A a hA ha h => by
      rw [div_eq_div_iff (by linarith) (by linarith)] at h
      constructor
      · refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < finrank ℚ L by linarith)
        rw [← h]
        exact mul_le_mul_of_nonneg_left hF' hA
      · nlinarith [mul_le_mul_of_nonneg_left hd' ha]
  have hκ : ∀ j, ∃ κ : L, κ ≠ 0 ∧ ∀ b, y j b / κ ∈ S := fun j => by
    by_cases h : ∃ b, y j b ≠ 0
    · obtain ⟨b', hb⟩ := h
      exact ⟨_, hb, fun b => ⟨j, b, b', rfl⟩⟩
    · push Not at h
      exact ⟨1, one_ne_zero, fun b => ⟨j, b, b, by simp [h]⟩⟩
  choose κ hKappaNe6 hκ using hκ
  refine ⟨F, inferInstance, inferInstance, algebraMap F L,
    fun j b => ⟨y j b / κ j, IntermediateField.subset_adjoin ℚ S (hκ j b)⟩, hF.trans hd,
    hc F μ (hF.trans hd) hμ fun φ ψ ne => ?_, fun j => ?_⟩
  · by_contra! h
    refine ne (IntermediateField.algHom_ext_of_eq_adjoin ℚ rfl fun z hz => h _ ?_)
    refine (compare _ _ (zero_le_logHeight₁ _) (zero_le_logHeight₁ _) (Computable2.NormBound2.logHeight_one_div_finrank_map (algebraMap F L) _)).1.trans ?_
    obtain ⟨j, b, b', rfl⟩ := hz
    exact (Real.log_le_log (mulHeight₁_pos _) (mul_height_ratio_le (y j) b b')).trans (hy j)
  · have e : y j = κ j • (algebraMap F L ∘ fun b =>
        (⟨y j b / κ j, IntermediateField.subset_adjoin ℚ S (hκ j b)⟩ : F)) :=
      funext fun b => (mul_div_cancel₀ _ (hKappaNe6 j)).symm
    refine ⟨⟨κ j, hKappaNe6 j, e⟩, compare _ _ (logHeight_nonneg _) (logHeight_nonneg _) ?_⟩
    rw [← Computable2.NormBound2.logHeight_div_finrank_map (algebraMap F L)]
    conv_lhs => rw [e, logHeight_smul_eq_logHeight _ (hKappaNe6 j)]
    rfl

end PeriodLatticeRealization
