/- Reading edition
Bounds a weighted sum of base and fibre logarithmic heights by the form height and an
explicit error proportional to the number field degree.
-/

import P.AdditionalResults.E.ExplicitVectorFormFourierSystemBounds
import P.AdditionalResults.A.AdaptedGeneratorsFromExponentialDecay
import P.AdditionalResults.D.DominatedCoordinateHeightComparison

namespace HeightConstants

open Height Module

variable {σ α β γ δ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype S] {k m : ℕ}
  (X : BihomogeneousSystem σ α β δ S k m) {χ : γ → α} {e n : ℕ} {r t : ℝ}

theorem BihomogeneousSystem.logHeight_le_of_integral_bounded {A : ℕ} (hA : X.Sized2 A) (hχ : X.HasBaseDecay χ t) (hl : X.HasExponentialLowerBound r) (he : e * r < t)
    (hn : Fintype.card γ + n = k * e) : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : α → L)
      (x : β → L) (w : δ → L) s, ∀ ξ ∈ X.domain, ∀ a b c : ℂ, X.base s ξ = a • (i ∘ y) → X.fibre s ξ = b • (i ∘ x) →
        X.form s ξ = c • (i ∘ w) → (∀ c, X.base s ξ (χ c) ≠ 0) →
          n * logHeight y + m * e * logHeight x ≤
            e * logHeight w + logHeightComparisonConstant (combinedSystemBound A k m e) * finrank ℚ L := by
  obtain ⟨Y, hd, hr, hWitness⟩ := X.exists_system_of_product_data hA hn
  intro L _ _ i y x w s ξ hξ a b c ha hb hc h₀
  have hB : (A + 1) * ((A + 1) * (A + 1)) ≤ combinedSystemBound A k m e :=
    calc (A + 1) * ((A + 1) * (A + 1)) = (A + 1) ^ 3 := by ring
      _ ≤ (48 ^ (A + 1) * (A + 1)) ^ 3 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by positivity)) 3
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)
  obtain ⟨-, cα, cβ, hDeltaAux9, -⟩ := hA.card
  have c₂ : Fintype.card (α × β) ≤ (A + 1) * (A + 1) := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) (by omega)
  have c₃ : Fintype.card (δ × α × β) ≤ (A + 1) * ((A + 1) * (A + 1)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) c₂
  obtain ⟨y₀, x₀⟩ : X.base s ξ ≠ 0 ∧ X.fibre s ξ ≠ 0 := by
    obtain ⟨s', combined, hXi, c', d', c₀, d₀, e₁, e₂, -⟩ := X.reduce s ξ hξ
    obtain ⟨⟨a', h₁⟩, b', h₂⟩ := X.lower s' combined hXi
    rw [e₁, e₂]
    refine ⟨smul_ne_zero c₀ fun z => ?_, smul_ne_zero d₀ fun z => ?_⟩
    · norm_num [z] at h₁
    · norm_num [z] at h₂
  rw [ha] at y₀
  rw [hb] at x₀
  have hy : y ≠ 0 := fun z => right_ne_zero_of_smul y₀ (by ext; simp [z])
  have hx : x ≠ 0 := fun z => right_ne_zero_of_smul x₀ (by ext; simp [z])
  have key := coordinate_log_height_comparison σ _ S _ _ _ Y (Prod.map .inr id) (fun u => (.inl true, u)) (c₃.trans hB)
    ((c₂.trans (Nat.le_mul_of_pos_left _ A.succ_pos)).trans hB)
    (X.form_block_is_adapted_generator hl hr hWitness) (X.form_block_dominates_selected_product hχ hl he hd hr hWitness) L i
    (fun u => (y ^ (n + 1)) u.1 * (x ^ (m * e + 1)) u.2) (fun o => (w ^ e) o.1 * (y o.2.1 * x o.2.2)) (Y.value s ξ)
    ⟨s, ξ, hd ▸ hξ, 1, one_ne_zero, (one_smul _ _).symm⟩
    (fourierMonomial X.denominator ξ ^ (m * e + 1) * (∏ c, X.base s ξ (χ c)) * a ^ (n + 1) * b ^ (m * e + 1))
    (fourierMonomial X.denominator ξ ^ (m * e + 1) * a * b * c ^ e)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
      (Finset.prod_ne_zero_iff.2 fun c _ => h₀ c)) (pow_ne_zero _ (left_ne_zero_of_smul y₀)))
      (pow_ne_zero _ (left_ne_zero_of_smul x₀)))
    (by
      funext u
      simp only [hWitness, BihomogeneousSystem.abelian_unit_and_product_data, Function.comp_apply, Sum.elim_inl, Bool.cond_true, Pi.smul_apply,
        smul_eq_mul]
      generalize ∏ c, X.base s ξ (χ c) = P
      simp only [ha, hb, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, map_mul, map_pow]
      ring)
    (by
      funext u
      simp only [hWitness, BihomogeneousSystem.abelian_unit_and_product_data, ha, hb, hc, Function.comp_apply, Prod.map_fst, Prod.map_snd, id,
        Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, map_mul, map_pow]
      ring)
  have up : logHeight (fun o : δ × α × β => (w ^ e) o.1 * (y o.2.1 * x o.2.2)) ≤
      e * logHeight w + (logHeight y + logHeight x) := by
    rcases eq_or_ne (w ^ e) 0 with z | z
    · rw [z, show (fun o : δ × α × β => (0 : δ → L) o.1 * (y o.2.1 * x o.2.2)) = 0 from funext fun _ => zero_mul _,
        logHeight_zero]
      positivity
    · have yx : (fun u : α × β => y u.1 * x u.2) ≠ 0 := by
        obtain ⟨a, ha⟩ := Function.ne_iff.1 hy
        obtain ⟨b, hb⟩ := Function.ne_iff.1 hx
        exact Function.ne_iff.2 ⟨(a, b), mul_ne_zero ha hb⟩
      rw [← logHeight_pow, ← logHeight_fun_mul_eq hy hx, ← logHeight_fun_mul_eq z yx]
  have pow : ∀ {ι : Type} {z : ι → L} (l : ℕ), z ≠ 0 → z ^ l ≠ 0 := fun l h => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    exact Function.ne_iff.2 ⟨a, pow_ne_zero l ha⟩
  rw [logHeight_fun_mul_eq (pow _ hy) (pow _ hx), logHeight_pow, logHeight_pow] at key
  push_cast at key
  linarith

end HeightConstants
