/- Reading edition
Shows nonconstant lists scale to multiples of their heights and monomial evaluations of
linear functionals grow at most linearly, then assembles the regular functions input from
its hypotheses.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem exists_squarefree_list_nsmul {Ω K F : Type} [Field Ω] [Field K] [Field F] [Algebra Ω F] [Algebra F K] {l : List F}
    (h : AllNonconstant Ω l) (m : ℕ) : ∃ z : List F, AllNonconstant Ω z ∧ listPoleDivisor K z = (m : ℚ) • listPoleDivisor K l ∧ z.length = m * l.length := by
  induction m with
  | zero => exact ⟨[], by simp [AllNonconstant], by simp [listPoleDivisor_nil], by simp⟩
  | succ m ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    refine ⟨z ++ l, fun u hu => (List.mem_append.mp hu).elim (h1 u) (h u), ?_, by rw [List.length_append, h3]; ring⟩
    rw [listPoleDivisor_append, h2]; push_cast; module

theorem exists_abs_mono_le_mul_total_degree {K σ : Type} [Field K] [Fintype σ] (f : RationalDivisor K →ₗ[ℚ] ℝ) (M : σ → RationalDivisor K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ α : σ →₀ ℕ, |f (mono M α)| ≤ c * (∑ i, α i : ℕ) := by
  refine ⟨∑ i, |f (M i)|, by positivity, fun α => ?_⟩
  rw [mono, map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, Rat.smul_def, abs_mul, mul_comm, Rat.cast_natCast, Nat.abs_cast]
  gcongr
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem saturated_family_of_intersection_inputs : NonzeroSectionReduction := by
  intro ⟨hC, hA⟩ exists_local_map hDom hLift hValid hTranslate hTop hOriginBound L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc hσ X
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, hHSpec, hH, -, hd⟩ := hLift L Ω K t x ht hx B hB W σ o G e M hc o M hc X
  obtain ⟨S₀, hW⟩ := hValid Ω F σ _ fun i => ⟨(hH i).2.1, (hd i).1⟩
  have n0 := (hW hσ.some).1
  obtain ⟨l₀, R, hRSpec7, nR, hRSpec⟩ := hDom L Ω K t x ht hx F y hy S₀ n0
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ hW
  obtain ⟨D, hD⟩ : ∃ D, D = finsetDivisor K S₀ - listPoleDivisor K l₀ := ⟨_, rfl⟩
  obtain ⟨c, c0, hc'⟩ := exists_abs_mono_le_mul_total_degree (B D) fun i => M i + X
  have d1 := one_le_finrank_adjoin hC hx hy
  refine ⟨2 * genus2 Ω F + |B (eval2 K t) D| + (2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length)),
    fun m I hI h1 h2 => ?_⟩
  obtain ⟨z, hzMeas, hzEq, hzAe⟩ := exists_squarefree_list_nsmul (K := K) hHSpec m
  have hMonoShift : ∀ α : I, mono M α + ((m : ℚ) • X + D) = mono (fun i => M i + X) α + D := fun α => by
    rw [mono_add_const, (hI α α.2).1, add_assoc]
  have hSumEq : (m : ℚ) • X + D + listPoleDivisor K (l₀ ++ z) = finsetDivisor K S₀ + (m : ℚ) • (X + listPoleDivisor K l) := by
    rw [listPoleDivisor_append, hzEq, hD]; module
  obtain ⟨ν, U, hNuSpec, -, hUSpec⟩ := hOriginBound L Ω K t x ht hx B hB F y hy _ I _ _
    (hTranslate L Ω K t x ht hx F W σ o G e M hc m I).1 (l₀ ++ z) ((m : ℚ) • X + D) _ trivial
    (fun u hu => (List.mem_append.mp hu).elim (hRSpec7 u) (hzMeas u)) (fun α => by
      rw [hMonoShift]
      refine ⟨(IsPrincipalDifference.mono (fun i => ((towerSubmodules_valClosure (hH i).2.1).sub2 (towerSubmodules_listPoleDivisor l)).congr fun V hV => ?_) _).add
        (hD ▸ (towerSubmodules_valClosure n0).sub2 (towerSubmodules_listPoleDivisor l₀)), ?_⟩
      · rw [budget_sub, (hH i).2.2 V hV, ← budget_sub]; congr 1; abel
      · have a1 := h1 α α.2
        have a2 := neg_abs_le (B (eval2 K t) D)
        have a3 : 0 ≤ 2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length) := by positivity
        have hNonneg62 : (0 : ℝ) ≤ genus2 Ω F := by positivity
        rw [scaledIntersection, map_add]
        nlinarith) (by rw [hSumEq]; exact hT m I hI)
  have hOneLeCard : (1 : ℝ) ≤ I.card := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · simp at h2
    · exact_mod_cast h.card_pos
  have hSumBound : ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) - (2 * c * m + |B D D|) * I.card ≤
      ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) := by
    have : (2 * c * m + |B D D|) * I.card = ∑ _α : I, (2 * c * m + |B D D|) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_coe_sort I, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have a1 := (abs_le.mp (hc' α)).1
    rw [(hI α α.2).1] at a1
    rw [hMonoShift]
    generalize mono (fun i => M i + X) α = N at a1 ⊢
    simp only [map_add, LinearMap.add_apply, hB.symm N D]
    linarith [neg_abs_le (B D D)]
  obtain ⟨φ, h0, hφ⟩ := exists_local_map L Ω K t x ht hx _ _ ν U hNuSpec (by
    refine lt_of_lt_of_le ?_ hUSpec
    simp only [scaledIntersection]
    rw [← Finset.sum_div, ← Finset.mul_sum, List.length_append, hzAe]
    push_cast
    generalize ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) = Q at hSumBound ⊢
    have m0 : (0 : ℝ) ≤ m := by positivity
    have a0 : 0 ≤ (2 * genus2 Ω F + |B (eval2 K t) D|) * (m + 1) * I.card := by positivity
    have a1 : 0 ≤ (2 * c + |B D D| * m) * I.card := by positivity
    have a2 : 2 * (|C₁| + l₀.length + l.length) * (m + 1) * I.card < Q := by linarith
    have a3 : C₁ * (m + 1) * I.card ≤ |C₁| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    have hNonneg62 : ((l₀.length : ℝ) + l.length) * (m + 1) * 1 ≤ (l₀.length + l.length) * (m + 1) * I.card := by gcongr
    have hQNonneg : 0 ≤ Q := le_trans (by positivity) a2.le
    have hLenNonneg : (0 : ℝ) ≤ l₀.length * m + l.length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right d1 hQNonneg])
  obtain ⟨r, hr, hrNe⟩ := id nR
  refine ⟨algebraMap F K r • map (algebraMap F K) φ, smul_ne_zero (by simpa using hrNe)
    (fun h => h0 (map_injective _ (algebraMap F K).injective (by rw [h, map_zero]))), fun V hV => ?_⟩
  refine smul_mem_boundedSpan _ ?_ (hφ V hV).2
  rw [divisorValue_add, hD, budget_sub, hRSpec V hV, divisorValue_add, div_mul_cancel_left₀ (budget_ne_zero _ V), mul_left_comm]
  exact mul_le_of_le_one_right' (mul_inv_le_one_of_le₀ (valuation_le_budget_valClosure nR V hr) zero_le)

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
