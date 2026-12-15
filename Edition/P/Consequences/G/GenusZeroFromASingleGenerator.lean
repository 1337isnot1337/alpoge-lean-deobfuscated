/- Reading edition
Embeds polynomials of degree at most n into a space of functions with bounded poles and
uses its eventual dimension formula to deduce genus zero.
-/

module
public import P.Consequences.P.PositiveGenusPointCountingFramework

public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting.QuotientClosure
open Module Polynomial IntermediateField ArithmeticResults.Curves2

variable {K : Type} [Field K] [Algebra ℚ K]

private def poleBoundSubmodule (s : K) (n : ℕ) : Submodule ℚ K where
  carrier := {f | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    (s ∈ O → f ∈ O) ∧ (s ∉ O → f / s ^ n ∈ O)}
  add_mem' {f g} hf hg O hO := ⟨fun h => add_mem ((hf O hO).1 h) ((hg O hO).1 h),
    fun h => by rw [add_div]; exact add_mem ((hf O hO).2 h) ((hg O hO).2 h)⟩
  zero_mem' O _ := ⟨fun _ => zero_mem O, fun _ => by rw [zero_div]; exact zero_mem O⟩
  smul_mem' c f hf O hO := by
    simp only [Algebra.smul_def, mul_div_assoc]
    exact ⟨fun h => mul_mem (hO c) ((hf O hO).1 h), fun h => mul_mem (hO c) ((hf O hO).2 h)⟩

private lemma mem_poleBoundSubmodule_iff (s f : K) (n : ℕ) : f ∈ poleBoundSubmodule s n ↔ ∀ O : ValuationSubring K,
    (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ (s ∉ O ∧ f / s ^ n ∈ O) := by
  refine ⟨fun hf O hO => ?_, fun hf O hO => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · by_cases hs : s ∈ O
    · exact Or.inl ((hf O hO).1 hs)
    · exact Or.inr ⟨hs, (hf O hO).2 hs⟩
  · exact (hf O hO).resolve_right fun h => h.1 hs
  · rcases hf O hO with h | h
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem h (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) n)
    · exact h.2

private lemma aeval_mem_pole_space (s : K) (n : ℕ) (p : ℚ[X]) (hp : p ∈ degreeLT ℚ (n + 1)) :
    aeval s p ∈ poleBoundSubmodule s n := by
  have hd : p.natDegree < n + 1 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [mem_degreeLT, degree_eq_natDegree hp0] at hp
      exact_mod_cast hp
  intro O hO
  rw [aeval_eq_sum_range' hd]
  refine ⟨fun hs => sum_mem fun i _ => ?_, fun hs => ?_⟩
  · rw [Algebra.smul_def]
    exact mul_mem (hO _) (pow_mem hs i)
  · have hs0 : s ≠ 0 := fun h => hs (h ▸ zero_mem O)
    rw [Finset.sum_div]
    refine sum_mem fun i hi => ?_
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Algebra.smul_def, mul_div_assoc, div_eq_mul_inv, mul_comm (s ^ i), ← inv_pow_sub₀ hs0 hi]
    exact mul_mem (hO _) (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) _)

private def poleSpaceEvaluation (s : K) (n : ℕ) : degreeLT ℚ (n + 1) →ₗ[ℚ] poleBoundSubmodule s n :=
  LinearMap.codRestrict (poleBoundSubmodule s n) ((aeval s).toLinearMap ∘ₗ (degreeLT ℚ (n + 1)).subtype)
    fun p => aeval_mem_pole_space s n p p.2

private lemma poleSpaceEvaluation_injective {s : K} (hs : Transcendental ℚ s) (n : ℕ) : Function.Injective (poleSpaceEvaluation s n) := by
  intro p q h
  apply Subtype.ext
  exact transcendental_iff_injective.mp hs (congrArg Subtype.val h)

private lemma finrank_degreeLT_succ (n : ℕ) : finrank ℚ (degreeLT ℚ (n + 1)) = n + 1 := by
  rw [(degreeLTEquiv ℚ (n + 1)).finrank_eq, finrank_fin_fun]

private lemma transcendental_of_simple_generator {s : K} (hK : IsCurveFunctionField ℚ K) (hs : ℚ⟮s⟯ = ⊤) :
    Transcendental ℚ s := by
  obtain ⟨⟨t, ht, -⟩, hClosed4⟩ := hK
  intro halg
  obtain ⟨c, hc⟩ := hClosed4 s halg
  have hbot : ℚ⟮s⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have htop : t ∈ (⊥ : IntermediateField ℚ K) := hbot ▸ hs ▸ mem_top
  obtain ⟨d, rfl⟩ := mem_bot.mp htop
  exact ht (isAlgebraic_algebraMap d)

theorem genus_zero_of_pole_dimension_formula (pairing_curve_input : PoleSpaceDimensionFormula) : SimpleGeneratorImpliesGenusZero := by
  intro K _ _ s hK hs
  have hStepError := transcendental_of_simple_generator hK hs
  obtain ⟨n₀, hn₀⟩ := pairing_curve_input ℚ K hK s hStepError
  set n := max n₀ (genus2 ℚ K) with hn
  have key := hn₀ n (le_max_left _ _) (poleBoundSubmodule s n) fun f => mem_poleBoundSubmodule_iff s f n
  rw [finrank_eq_one_iff_eq_top.mpr hs, mul_one] at key
  have hg : genus2 ℚ K ≤ n := le_max_right _ _
  have hpos : 0 < finrank ℚ (poleBoundSubmodule s n) := by omega
  have : FiniteDimensional ℚ (poleBoundSubmodule s n) := Module.finite_of_finrank_pos hpos
  have hle := LinearMap.finrank_le_finrank_of_injective (poleSpaceEvaluation_injective hStepError n)
  rw [finrank_degreeLT_succ] at hle
  omega

end ArithmeticResults.IntegralPointCounting.QuotientClosure
