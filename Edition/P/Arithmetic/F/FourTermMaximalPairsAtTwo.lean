/- Reading edition
Classifies maximal coordinate pairs when a pair sum has smaller valuation and derives
conditional seventh-power identities and logarithmic derivative comparisons when the
valuation of two is below one.
-/

import P.Arithmetic.D.DirectionalOrderBoundsAndRadiusAttainment

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_eq_of_add_lt2 {w : Valuation F Γ} {a b : F} (h : w (a + b) < w a) : w b = w a := by
  rw [← w.map_neg a] at h ⊢; exact w.map_eq_of_sub_lt (by rwa [sub_neg_eq_add, add_comm])

theorem NondegenerateSolution.sum_four_eq_zero {u : Fin 4 → F} (s : NondegenerateSolution D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using s.eq

theorem maximal_pairs_of_pair_sum_lt_sup {u : Fin 4 → F} (s : NondegenerateSolution D u) {w : Valuation F Γ} (h : w (u 0 + u 1) < maxCoordValuation w u) :
    (w (u 0) = maxCoordValuation w u ∧ w (u 1) = maxCoordValuation w u) ∨
      (w (u 0) < maxCoordValuation w u ∧ w (u 1) < maxCoordValuation w u ∧ w (u 2) = maxCoordValuation w u ∧ w (u 3) = maxCoordValuation w u) := by
  obtain ⟨n, hn⟩ := exists_coordinate_eq_sup2 w u
  have le := fun i => (valuation_eq_max_iff.1 hn i).trans_eq hn
  by_cases a : w (u 0) = maxCoordValuation w u
  · exact .inl ⟨a, (valuation_eq_of_add_lt2 (a ▸ h)).trans a⟩
  by_cases b : w (u 1) = maxCoordValuation w u
  · exact absurd ((valuation_eq_of_add_lt2 (by rwa [add_comm, b])).trans b) a
  rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination s.sum_four_eq_zero, w.map_neg] at h
  refine .inr ⟨(le 0).lt_of_ne a, (le 1).lt_of_ne b, ?_⟩
  fin_cases n
  · exact absurd hn a
  · exact absurd hn b
  · exact ⟨hn, (valuation_eq_of_add_lt2 (h.trans_eq hn.symm)).trans hn⟩
  · exact ⟨(valuation_eq_of_add_lt2 (by rw [add_comm]; exact h.trans_eq hn.symm)).trans hn, hn⟩

def FirstTwoBelowLast (w : Valuation F Γ) (v : Fin 4 → F) : Prop := w (v 0) < w (v 3) ∧ w (v 1) < w (v 3)
theorem FirstTwoBelowLast.last_two_eq_max {v : Fin 4 → F} (s : NondegenerateSolution D v) {w : Valuation F Γ} (h : FirstTwoBelowLast w v) :
    w (v 2) = w (v 3) ∧ w (v 3) = maxCoordValuation w v := by
  have e : w (v 2) = w (v 3) := valuation_eq_of_add_lt2 (by
    rw [show v 3 + v 2 = -(v 0 + v 1) by linear_combination s.sum_four_eq_zero, w.map_neg]; exact w.map_add_lt h.1 h.2)
  refine ⟨e, valuation_eq_max_iff.2 fun j => ?_⟩
  fin_cases j
  exacts [h.1.le, h.2.le, e.le, le_rfl]

theorem dyadic_pair_cases_of_two_indices [IsAlgClosed K] [CharZero K] (hA : LowPairAttainment) (hB : AttainmentTransfer) (hC : AdmissiblePairExclusion) (hD : CrossPairBounds) (hL : Loc)
    {v : Fin 4 → F} (s : NondegenerateSolution D v) {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (ap : IsApproximateDerivation2 2 w δ)
    (fr : QuadraticCorrectionBounds w δ q) (r : ∀ k, IsActiveIndex D w δ q v k ↔ k = 0 ∨ k = 1) :
    (FirstTwoBelowLast w v → (w (weightedLogDerivSeventhPower D v 0 1 3) * w (weightedLogDerivSeventhPower D v 1 3 3)) ^ 7 = pairingGrowth D w δ v ∧ w (weightedLogDerivSeventhPower D v 0 3 3) = w (weightedLogDerivSeventhPower D v 1 3 3)) ∧
    (¬ FirstTwoBelowLast w v → w (v 0) = maxCoordValuation w v ∧ w (v 1) = maxCoordValuation w v ∧
      (w (v 2) = maxCoordValuation w v → w (v 3) = maxCoordValuation w v → w (logDeriv2 D (v 0 / v 1)) < w (logDeriv2 D (v 0 / v 3)))) := by
  have hLResult := hL.2.1 K F D v s w δ q h2 ap fr
  refine ⟨fun o => ?_, fun o => ?_⟩
  · have hEq := (o.last_two_eq_max s).2
    have a := hA hL K F D v s w δ q h2 ap fr (hEq ▸ o.1) (hEq ▸ o.2) ((r 0).2 (.inl rfl))
    have b := hA hL K F D _ (s.comp_perm (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [max_valuation_comp_perm, ← hEq]; exact o.2)
      (by rw [max_valuation_comp_perm, ← hEq]; exact o.1) ((radius_attainment_perm_iff _ (hLResult.2.1 _) 0).2 ((r _).2 (by decide)))
    rw [pp_perm, pp_perm, hLResult.2.1, ← a] at b
    change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
    rw [pp_comm w s.ne 1 0] at b
    simp only [pp_eq_valuation_of_maximal_coord hEq] at a b
    exact ⟨a, mul_left_cancel₀ (fun z => hLResult.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩
  have kill : ∀ a b c d : Fin 4, (∃ τ : Equiv.Perm (Fin 4), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d) →
      max (pp D w v a b) (pp D w v c d) < pairValuationSup D w v → (w (v a) = maxCoordValuation w v → a = 0 ∨ a = 1 → b = 0 ∨ b = 1) ∧
        (w (v a) = maxCoordValuation w v ∨ w (v c) = maxCoordValuation w v ∧ w (v d) = maxCoordValuation w v) := by
    rintro a b c d ⟨τ, rfl, rfl, rfl, rfl⟩ z
    have z' : pairValuationMax D w (v ∘ τ) < pairValuationSup D w (v ∘ τ) := by rwa [derivative_bound_comp_perm, pairValuationMax, pp_perm, pp_perm]
    have p := maximal_pairs_of_pair_sum_lt_sup (s.comp_perm τ) (hD K F D _ (s.comp_perm τ) w z').1
    rw [max_valuation_comp_perm] at p
    exact ⟨fun n c => (r _).1 ((radius_attainment_perm_iff τ (hLResult.2.1 τ) 1).1 (hB hL K F D _ (s.comp_perm τ) w δ q h2 ap fr z'
      (by rwa [max_valuation_comp_perm]) ((radius_attainment_perm_iff τ (hLResult.2.1 τ) 0).2 ((r _).2 c)))), p.imp (·.1) (·.2.2)⟩
  by_cases z : HasSubmaximalPairing D w v
  swap
  · exact hC hL K F D v s w δ q h2 ap fr z ((r 0).2 (.inl rfl)) ((r 1).2 (.inr rfl)) (by rw [r]; decide)
      (by rw [r]; decide)
  obtain ⟨i, z⟩ := z
  rw [permutePairing, pairValuationMax, pp_perm, pp_perm] at z
  fin_cases i
  · obtain ⟨d1, d2⟩ := hD K F D v s w z
    rcases maximal_pairs_of_pair_sum_lt_sup s d1 with p | p
    · exact ⟨p.1, p.2, fun a b => d2 fun i => by fin_cases i; exacts [p.1, p.2, a, b]⟩
    · exact absurd ⟨p.2.2.2 ▸ p.1, p.2.2.2 ▸ p.2.1⟩ o
  · obtain ⟨hNotSmall4, hKillCase | hKillCase⟩ := kill 0 2 1 3 (by decide) z
    · exact absurd (hNotSmall4 hKillCase (.inl rfl)) (by decide)
    · exact absurd ((kill 1 3 0 2 (by decide) (by rw [max_comm]; exact z)).1 hKillCase.1 (.inr rfl)) (by decide)
  · obtain ⟨hNotSmall4, hKillCase | hKillCase⟩ := kill 0 3 2 1 (by decide) z
    · exact absurd (hNotSmall4 hKillCase (.inl rfl)) (by decide)
    · exact absurd ((kill 1 2 0 3 (by decide) (by rw [max_comm, pp_comm w s.ne 1 2]; exact z)).1 hKillCase.2 (.inr rfl))
        (by decide)

theorem DirectionalValuationSystem.direction_eq_base_on_constants3 (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with z | n
  · simp [z]
  exact eq_of_dim_eq_of_valuation_order_eq4 (by simpa using n) (by simpa using n) (S.size _ _) (by rw [S.const, S.real2])

theorem valuation_one_sub_mul_sixth_pow_bounds [CharZero K] (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {η e : F} (he : ∀ d, S.w d e = 1) (h1 : S.w d η < 1)
    (h2 : ¬ S.projectedUnitValuation η < 1) : S.projectedUnitValuation η = 1 ∧ S.w d (1 - η) = 1 ∧ S.w d η ^ 2 ≤ S.w d (1 - e * (1 - η) ^ 6) ∧
      S.w d (1 - e * (1 - η) ^ 6) ≤ 1 := by
  have p1 := (S.w d).map_one_sub_of_lt h1
  have e0 : S.projectedUnitValuation η = 1 := le_antisymm (by simpa using DirectionalValuationSystem.base_indicator_le_of_direction_le S d (h := 1) (by simpa using h1.le)) (not_lt.1 h2)
  refine ⟨e0, p1, ?_, (S.w d).map_sub_le (by simp) (by simp [he, p1])⟩
  obtain ⟨c, hc⟩ := S.regular e fun d => (he d).le
  have hSmallLt : ∀ g, S.projectedUnitValuation g < 1 → S.w d g < S.w d η ^ 2 := fun g hg => by
    rw [← map_pow]; exact DirectionalValuationSystem.direction_lt_of_base_lt9 S d (by simpa [e0] using hg)
  have s1 : S.w d η ^ 2 < 1 := pow_lt_one₀ zero_le' h1 (by norm_num)
  have c1 : S.w d (algebraMap K F c) = 1 := by
    rw [← he d]; exact (S.w d).map_eq_of_sub_lt (by rw [he, Valuation.map_sub_swap]; exact (hSmallLt _ hc).trans s1)
  have a2 : S.w d (η - 2) = S.w d η := (S.w d).map_eq_of_sub_lt (by
    simpa using DirectionalValuationSystem.direction_lt_of_base_lt9 S d (g := 2) (h := η) (e0 ▸ (two_small_all_dirs S).1))
  have hOneAddVal : S.w d (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)) = 1 := (S.w d).map_one_add_of_lt (by
    rw [map_mul, map_pow, p1, one_pow, one_mul]
    exact (S.w d).map_add_lt (by rw [map_mul, a2, ← sq]; exact s1) ((two_small_all_dirs S).2 d))
  set M := algebraMap K F c * (η * (η - 2) * (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)))
  have m : S.w d M = S.w d η ^ 2 := by simp only [M, map_mul, c1, a2, hOneAddVal, one_mul, mul_one]; rw [sq]
  have t : S.w d ((e - algebraMap K F c) * (1 - η) ^ 6) < S.w d η ^ 2 := by simpa [p1] using hSmallLt _ hc
  have eq : 1 - e * (1 - η) ^ 6 = algebraMap K F (1 - c) - M - (e - algebraMap K F c) * (1 - η) ^ 6 := by
    simp only [M, map_sub, map_one]; ring
  by_cases k : S.projectedUnitValuation (algebraMap K F (1 - c)) < 1
  · refine (m.symm.trans (((S.w d).map_neg M).symm.trans ((S.w d).map_eq_of_sub_lt ?_).symm)).le
    rw [Valuation.map_neg, m]
    convert (S.w d).map_sub_lt (hSmallLt _ k) t using 2
    rw [eq]; ring
  · have hNotSmall4 : 1 ≤ S.w d (algebraMap K F (1 - c)) := DirectionalValuationSystem.direction_eq_base_on_constants3 S d _ ▸ not_lt.1 k
    refine (s1.le.trans hNotSmall4).trans ((S.w d).map_eq_of_sub_lt ?_).ge
    refine lt_of_lt_of_le ?_ hNotSmall4
    rw [Valuation.map_sub_swap]
    convert (S.w d).map_add_lt (m ▸ s1) (t.trans s1) using 2
    rw [eq]; ring

end ArithmeticCore.DiophantineExamples
