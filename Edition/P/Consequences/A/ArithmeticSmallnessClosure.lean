/- Reading edition
Establishes arithmetic smallness from boundary and discriminant bounds and proves closure
under domination, addition, nonnegative scaling, finite sums and disjunction.
-/

module
public import P.Consequences.G.GenericFramesAndHeightReductions
public import P.Consequences.L.LiftIterateAndBoundaryCount

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module

namespace importedLogForms
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {K : Type} [Field K] [Algebra k K] {ξ : Fin (r + 1) → K}
  {Q Q' Q₁ Q₂ : ∀ (F : Type) [Field F] [NumberField F], ArithmeticCore.V.RationalPoint2 K F → ℝ → Prop}

theorem one_le_one_add_log_abs_discr2 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

theorem Small2.of_le2 (A : ℝ) (𝒢 : Finset K)
    (h : ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ z : ArithmeticCore.V.RationalPoint2 K F,
      (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
        t ≤ A * ω.boundaryCount2 (fun l => z.val (ξ l)) + C * (1 + Real.log |(discr F : ℝ)|)) :
    ω.Small2 ξ Q := by
  refine ⟨A, fun ε hε => ⟨𝒢, fun d => ?_⟩⟩
  obtain ⟨C, hC⟩ := h d
  refine ⟨C, fun F _ _ hd z hz hk t ht => ?_⟩
  have e := hC F hd z hz hk t ht
  have := mul_nonneg hε.le (logHeight_nonneg (fun l => z.val (ξ l)))
  linarith

theorem Small2.mono (h : ω.Small2 ξ Q) (germ2 : Finset K) (A₀ : ℝ)
    (hQ : ∀ d : ℕ, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ z : ArithmeticCore.V.RationalPoint2 K F,
      (∀ g ∈ germ2, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q' F z t →
        ∃ t', Q F z t' ∧
          t ≤ t' + A₀ * ω.boundaryCount2 (fun l => z.val (ξ l)) + c * (1 + Real.log |(discr F : ℝ)|)) :
    ω.Small2 ξ Q' := by
  classical
  obtain ⟨A, hA⟩ := h
  refine ⟨A + A₀, fun ε hε => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := hA ε hε
  refine ⟨𝒢 ∪ germ2, fun d => ?_⟩
  obtain ⟨C, hC⟩ := h𝒢 d
  obtain ⟨c, hc⟩ := hQ d
  refine ⟨C + c, fun F _ _ hd z hz hk t ht => ?_⟩
  obtain ⟨t', ht', hle⟩ := hc F hd z (fun g hg => hz g (Finset.mem_union_right _ hg)) hk t ht
  have e := hC F hd z (fun g hg => hz g (Finset.mem_union_left _ hg)) hk t' ht'
  linarith [add_mul A A₀ (ω.boundaryCount2 fun l => z.val (ξ l)), add_mul C c (1 + Real.log |(discr F : ℝ)|)]

theorem Small2.small_of_dominated (h : ω.Small2 ξ Q)
    (hQ : ∀ (F : Type) [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 K F) (t : ℝ), Q' F z t → ∃ t', Q F z t' ∧ t ≤ t') :
    ω.Small2 ξ Q' :=
  h.mono ∅ 0 fun _ => ⟨0, fun F _ _ _ z _ _ t ht =>
    let ⟨t', h₁, h₂⟩ := hQ F z t ht
    ⟨t', h₁, by simpa using h₂⟩⟩

theorem Small2.add (h₁ : ω.Small2 ξ Q₁) (h₂ : ω.Small2 ξ Q₂) :
    ω.Small2 ξ fun F _ _ z t => ∃ t₁ t₂, Q₁ F z t₁ ∧ Q₂ F z t₂ ∧ t ≤ t₁ + t₂ := by
  classical
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  refine ⟨A₁ + A₂, fun ε hε => ?_⟩
  obtain ⟨mappedFamily, hMappedMem⟩ := hA₁ (ε / 2) (half_pos hε)
  obtain ⟨secondFamily2, hSecondFamily2⟩ := hA₂ (ε / 2) (half_pos hε)
  refine ⟨mappedFamily ∪ secondFamily2, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hMappedMem d
  obtain ⟨C₂, hC₂⟩ := hSecondFamily2 d
  refine ⟨C₁ + C₂, fun F _ _ hd z hz hk t ⟨t₁, t₂, ht₁, ht₂, ht⟩ => ?_⟩
  have e₁ := hC₁ F hd z (fun g hg => hz g (Finset.mem_union_left _ hg)) hk t₁ ht₁
  have e₂ := hC₂ F hd z (fun g hg => hz g (Finset.mem_union_right _ hg)) hk t₂ ht₂
  have hε2 : ε / 2 * logHeight (fun l => z.val (ξ l)) + ε / 2 * logHeight (fun l => z.val (ξ l)) =
      ε * logHeight (fun l => z.val (ξ l)) := by ring
  linarith [add_mul A₁ A₂ (ω.boundaryCount2 fun l => z.val (ξ l)), add_mul C₁ C₂ (1 + Real.log |(discr F : ℝ)|)]

theorem Small2.mul (h : ω.Small2 ξ Q) {a : ℝ} (ha : 0 ≤ a) :
    ω.Small2 ξ fun F _ _ z t => ∃ t', Q F z t' ∧ t ≤ a * t' := by
  obtain ⟨A, hA⟩ := h
  refine ⟨a * A, fun ε hε => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := hA (ε / (a + 1)) (div_pos hε (by linarith))
  refine ⟨𝒢, fun d => ?_⟩
  obtain ⟨C, hC⟩ := h𝒢 d
  refine ⟨a * C, fun F _ _ hd z hz hk t ⟨t', ht', ht⟩ => ?_⟩
  have e := mul_le_mul_of_nonneg_left (hC F hd z hz hk t' ht') ha
  have hH := logHeight_nonneg (fun l => z.val (ξ l))
  have h₁ : a * (ε / (a + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ hH
  have h₃ : a * (ε / (a + 1) * logHeight (fun l => z.val (ξ l)) + A * ω.boundaryCount2 (fun l => z.val (ξ l)) +
      C * (1 + Real.log |(discr F : ℝ)|)) = a * (ε / (a + 1)) * logHeight (fun l => z.val (ξ l)) +
      a * A * ω.boundaryCount2 (fun l => z.val (ξ l)) + a * C * (1 + Real.log |(discr F : ℝ)|) := by ring
  linarith

theorem Small2.sum2 {α : Type} (s : Finset α)
    {P : α → ∀ (F : Type) [Field F] [NumberField F], ArithmeticCore.V.RationalPoint2 K F → ℝ → Prop}
    (h : ∀ i ∈ s, ω.Small2 ξ (P i)) :
    ω.Small2 ξ fun F _ _ z t => ∃ f : α → ℝ, (∀ i ∈ s, P i F z (f i)) ∧ t ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Small2.of_le2 0 ∅ fun _ => ⟨0, fun F _ _ _ z _ _ t ⟨f, _, ht⟩ => by simpa using ht⟩
  | insert a s ha ih =>
    refine ((h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).small_of_dominated ?_
    rintro F _ _ z t ⟨f, hf, ht⟩
    exact ⟨t, ⟨f a, ∑ i ∈ s, f i, hf a (Finset.mem_insert_self a s),
      ⟨f, fun i hi => hf i (Finset.mem_insert_of_mem hi), le_rfl⟩, by rwa [Finset.sum_insert ha] at ht⟩, le_rfl⟩

theorem Small2.small_or (h₁ : ω.Small2 ξ Q₁) (h₂ : ω.Small2 ξ Q₂) :
    ω.Small2 ξ fun F _ _ z t => Q₁ F z t ∨ Q₂ F z t := by
  classical
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  refine ⟨max A₁ A₂, fun ε hε => ?_⟩
  obtain ⟨mappedFamily, hMappedMem⟩ := hA₁ ε hε
  obtain ⟨secondFamily2, hSecondFamily2⟩ := hA₂ ε hε
  refine ⟨mappedFamily ∪ secondFamily2, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hMappedMem d
  obtain ⟨C₂, hC₂⟩ := hSecondFamily2 d
  refine ⟨max C₁ C₂, fun F _ _ hd z hz hk t ht => ?_⟩
  have hN := ω.boundaryCount_nonneg (fun l => z.val (ξ l))
  have hL : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [one_le_one_add_log_abs_discr2 F]
  have a₁ := mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) hN
  have a₂ := mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) hN
  have c₁ := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hL
  have c₂ := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hL
  rcases ht with ht | ht
  · linarith [hC₁ F hd z (fun g hg => hz g (Finset.mem_union_left _ hg)) hk t ht]
  · linarith [hC₂ F hd z (fun g hg => hz g (Finset.mem_union_right _ hg)) hk t ht]

end importedLogForms

end ArithmeticResults.LogCotangent2
