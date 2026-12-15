/- Reading edition
Shows a closed step invariant persists under energy bounds, then combines many
intermediate estimates to assemble the leading-divisor quadratic bound.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem step_invariant_preserved : TopDegreeReduction := by
  intro hSpanCriterion L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hFiltration12 ρ e M H hExistsVector hM hH A
  have := hx.closed
  have key : ∀ n : ℕ, B H (c A) ≤ B H (c (A ⊔ Submodule.span K (e '' {j | j.1 < n}))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < ρ
      swap
      · have : {j : Fin ρ | j.1 < n + 1} = {j | j.1 < n} := by
          ext j; have := j.2; simp only [Set.mem_setOf_eq]; omega
        rwa [this]
      have e1 : {j : Fin ρ | j.1 < n + 1} = insert ⟨n, hn⟩ {j | j.1 < n} := by
        ext j; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
      rw [e1, Set.image_insert_eq, Submodule.span_insert, sup_comm (K ∙ _), ← sup_assoc]
      by_cases hw : e ⟨n, hn⟩ ∈ A ⊔ Submodule.span K (e '' {j | j.1 < n})
      · rwa [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)]
      obtain ⟨N, hN⟩ := (hSpanCriterion L Ω K t x ht hx W G _ _).1 hFiltration12.span hw
      have h1 := (hFiltration12.step _ _ _ hN).1.right hB H
      have h2 := hH (N - M ⟨n, hn⟩) (effective_iff_exists_valuation_le.mpr ⟨1, one_ne_zero, fun V hV => by
        obtain ⟨u, hu⟩ := exists_generalPosition (M ⟨n, hn⟩) V
        obtain ⟨w, hwMem20, hwNotMem3, hwSpec⟩ := hExistsVector V hV _ u hu
        rw [map_one, budget_sub, one_le_div₀ (pos2 _ V), ← generalPosition_iff_valuation_eq.mp hu]
        refine (hN.2 V hV u).mp ⟨w - u • e ⟨n, hn⟩, Submodule.mem_sup_right (e.mem_span_image.mpr fun j hj => ?_), by
          rw [add_sub_cancel]; exact mem_localLattice_iff_closure_one.mp hwMem20⟩
        have hj := Finsupp.mem_support_iff.mp hj
        rcases lt_trichotomy j ⟨n, hn⟩ with h | rfl | h
        · exact h
        · simp [hwSpec] at hj
        · simp [hwNotMem3 j h, h.ne'] at hj⟩)
      have h3 := hM ⟨n, hn⟩
      simp only [map_sub] at h1 h2 h3
      linarith
  have := key ρ
  rwa [show {j : Fin ρ | j.1 < ρ} = Set.univ by simp, Set.image_univ, e.span_eq, sup_top_eq] at this

theorem quadratic_bound_assembly : QuadraticBoundAssembly := by
  intro hLemma7 hExistsPair hLemma6 hLemma5 hSpanCriterion hIndexBounds hLemma2 hLemma4 hLemma hLemma3 exists_good_extension hExistsTriple hLemma8 hPos L Ω K _ _ _ _ _ t x ht hx B hB W _ _ ρ
    G e e' M M' D H hS hExistsVector hM hH hp hT
  have := hx.closed
  have := Module.Finite.of_basis e
  obtain ⟨f1, f2, -, hfLeft, hfRight⟩ := hExistsPair L Ω K t x ht hx B hB
  obtain ⟨⟨o, ho⟩, -⟩ := hLemma5 ρ
  obtain ⟨hLeft, hRight⟩ := hIndexBounds L Ω K t x ht hx W ρ G e o M ho
  obtain ⟨c, ch, hFiltration12⟩ := hLemma2 L Ω K t x ht hx B hB W G D (hRight (hLeft.mp hS))
  obtain ⟨s1, s2⟩ := hLemma L Ω K t x ht hx B hB W G D c ch hFiltration12 ρ o e M ho (hLeft.mp hS)
  rw [← s2, ← s1.right hB]
  refine hLemma7 K W (RationalDivisor K) ⟨B, eval2 K t, H, Vojta L Ω, c, ch⟩ ⟨inferInstance, hB.symm, f1, f2,
    hLemma6 L Ω K t x ht hx B hB, effective_zero, fun _ _ => effective_add, fun _ _ h => effective_qsmul_of_nonneg h, fun E h => ⟨hfRight E h, hH E h⟩,
    ⟨hp, (hH _ hfLeft).trans_eq (hB.symm _ _)⟩, hFiltration12.bot, fun A A' h hr => ?_,
    (hLemma3 L Ω K t x ht hx B hB W G D c ch hFiltration12).1, fun A A' h hs => ?_, fun Q X hQ h1 h2 => ?_,
    hLemma8 L Ω K t x ht hx B hB W G D c ch hFiltration12 hT, hPos L Ω K t x ht hx B hB W G D c ch hFiltration12 ρ e' M' H hExistsVector hM hH⟩
  · have r : finrank K A' = finrank K A + 1 := by
      have : (finrank K A' : ℝ) = finrank K A + 1 := by unfold rankDifference at hr; linarith
      exact_mod_cast this
    obtain ⟨w, hwMem20, hwNotMem3⟩ := SetLike.exists_of_lt (h.lt_of_ne fun e0 => by rw [e0] at r; omega)
    have lt : A < A ⊔ K ∙ w := left_lt_sup.mpr fun h => hwNotMem3 ((Submodule.span_singleton_le_iff_mem _ _).mp h)
    have eA : A ⊔ K ∙ w = A' := Submodule.eq_of_le_of_finrank_le
      (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr hwMem20)) (r ▸ Submodule.finrank_lt_finrank_of_lt lt)
    obtain ⟨N, hN⟩ := (hSpanCriterion L Ω K t x ht hx W G A w).1 hFiltration12.span hwNotMem3
    obtain ⟨a1, a2⟩ := hFiltration12.step _ _ _ hN
    rw [eA] at a1 a2
    exact a2.trans (a1.both hB a1).symm
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := hLemma4 L Ω K t x ht hx B hB W G D c ch hFiltration12 A A' h
    have r1 : ∀ C, rankDifference A (j C) = finrank K C := fun C => by rw [rankDifference, (a3 C).2.2]; push_cast; ring
    have r2 : rankDifference A A' = finrank K (Fin r → K) := by rw [← a2, r1, finrank_top]
    have := exists_good_extension L Ω K t x ht hx B hB _ G' D' _ _ a1 fun C => by
      have := hs (j C) (a3 C).1 (a3 C).2.1
      rw [r1, r2] at this
      simpa only [a2] using this
    rw [r2]
    simpa only [a2] using this
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := hLemma4 L Ω K t x ht hx B hB W G D c ch hFiltration12 ⊥ Q bot_le
    simp only [hFiltration12.bot.1, hFiltration12.bot.2, sub_zero, finrank_bot, zero_add] at a1 a3
    obtain ⟨m, m0, l, hTripleLeft, hTripleRight⟩ := hExistsTriple L Ω K t x ht hx B hB _ G' D' _ _ a1 X
      (by rw [← finrank_top, ← (a3 ⊤).2.2, a2, hQ]) h1 (by simpa only [a2] using h2)
    exact ⟨m, m0, fun i => j (l i), fun i => ⟨(a3 _).2.1, (a3 _).2.2.trans (hTripleLeft i)⟩, by simpa only [a2] using hTripleRight⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
