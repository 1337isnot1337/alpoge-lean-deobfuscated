/- Reading edition
Combines logic, code size, and definability hypotheses with an explicit datum and its
bound to prove the algebraic dependence statement for given polynomial relations.
-/

import P.Vojta.D.DefinabilityOfCoordinateEquality
noncomputable section
namespace ArithmeticCore.Vojta
open V.SchemeSetting2 SearchHeights2 Encodable EqualityDefinability

theorem algebraic_dependence_holds : AlgebraicDependenceStatement := by
  intro _T S L hGGrowth datum2 hDatum P _ V κ a R hκ hR
  obtain ⟨G, hGBound, hGGrowth⟩ := hGGrowth
  obtain ⟨W, hWSpec, hL⟩ := L
  obtain ⟨B, hRelDeg, hBMono, hB⟩ := hWSpec
  obtain ⟨c, hCSpec, hc⟩ := hR
  have hKappa := hκ.2
  have hRelBound := ShiftChainCondition.of_computable hRelDeg
  refine ⟨fun π => 2 * B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode diffCode)) + G (2 * encode diffCode) + 3))
    + Nat.card (κ π))), by fun_prop, fun π y v hy hYSpec => ?_⟩
  have := hκ.1 π
  obtain ⟨R', hd, hR'⟩ := hc π
  have hRIff : ∀ y' : V π → ℂ, R π y' ↔ R' (Sum.elim Empty.elim y') := fun y' =>
    hR' (PUnit.unit, y') (Sum.elim Empty.elim y') ⟨trivial, by rw [Sum.elim_comp_inr]⟩
  have hA : IsBoundedDiophantine (c π) fun z : Option (κ π) ⊕ V π → ℂ => R π (z ∘ Sum.inr) := by
    refine IsBoundedDiophantine.congr' (IsBoundedDiophantine.reindex2 hd (Sum.elim Empty.elim Sum.inr : Empty ⊕ V π → Option (κ π) ⊕ V π)) fun z => ?_
    rw [hRIff]
    have : (Sum.elim Empty.elim (z ∘ Sum.inr) : Empty ⊕ V π → ℂ) = z ∘ Sum.elim Empty.elim Sum.inr :=
      funext fun o => by rcases o with e | u; exact e.elim; rfl
    rw [this]
  have hDegBound : IsBoundedDiophantine (G (Nat.card (κ π) + G (2 * encode diffCode)))
      fun z : Option (κ π) ⊕ V π → ℂ => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)) :=
    hGGrowth.all _ (κ π) (fun k z => z (Sum.inr (a π k)) = z (Sum.inl (some k))) _ (by omega)
      fun k => IsBoundedDiophantine.mono' (definable_eq_coords S hGGrowth _ _) (by omega)
  have hV : IsBoundedDiophantine (G (2 * encode diffCode)) fun z : Option (κ π) ⊕ V π → ℂ => z (Sum.inr v) = z (Sum.inl none) :=
    definable_eq_coords S hGGrowth _ _
  let relations : Fin 3 → (Option (κ π) ⊕ V π → ℂ) → Prop := ![fun z => R π (z ∘ Sum.inr),
    fun z => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)), fun z => z (Sum.inr v) = z (Sum.inl none)]
  have h3 := hGGrowth.all _ (Fin 3) relations (c π + G (Nat.card (κ π) + G (2 * encode diffCode)) + G (2 * encode diffCode) + 3)
    (by simp) fun j => by
      fin_cases j
      · exact IsBoundedDiophantine.mono' hA (by omega)
      · exact IsBoundedDiophantine.mono' hDegBound (by omega)
      · exact IsBoundedDiophantine.mono' hV (by omega)
  have hQ := hGGrowth.ex (Option (κ π)) (V π) (fun z => ∀ j, relations j z) _ h3
  let enum : κ π ≃ Fin (Nat.card (κ π)) := Finite.equivFin (κ π)
  let e : Option (κ π) → ℕ := fun o => o.elim 0 fun k => (enum k : ℕ) + 1
  obtain ⟨E', hESpec, hO⟩ := hGGrowth.order (Option (κ π)) _ e (G (G (c π + G (Nat.card (κ π) + G (2 * encode diffCode)) + G (2 * encode diffCode) + 3)) + Nat.card (κ π))
    (IsBoundedDiophantine.mono' hQ (Nat.le_add_right _ (Nat.card (κ π))))
    fun o => by rcases o with _ | k <;> simp [e]; have := (enum k).2; omega
  let x' : ℕ → ℂ := fun k => if h : k < Nat.card (κ π) then y (a π (enum.symm ⟨k, h⟩)) else 0
  have hce : ∀ t, prepend t x' ∘ e = fun o => o.elim t (y ∘ a π) := fun t => funext fun o => by
    rcases o with _ | k
    · rfl
    · simp [e, x', prepend_succ2]
  have key : ∀ t, (∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t) ↔ HasAuxiliarySolution E' (prepend t x') := by
    intro t
    rw [← hO, hce]
    constructor
    · rintro ⟨y', h1, h2, h3⟩
      refine ⟨y', fun j => ?_⟩
      fin_cases j
      · exact h1
      · exact fun k => congrFun h2 k
      · exact h3
    · rintro ⟨y', h⟩
      exact ⟨y', h 0, funext fun k => h 1 k, h 2⟩
  obtain ⟨p, hp, hPEval, hPRoot⟩ := hL E' x'
  have hEncodeLe : encode p ≤ B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode diffCode)) + G (2 * encode diffCode) + 3))
      + Nat.card (κ π))) := hp.trans ((hB _ : W _ ≤ B _).trans (hBMono hESpec))
  obtain ⟨hfin, -⟩ := finite_roots_and_ncard_le_encode S p x' hPEval
  rcases hPRoot with h1 | h1
  · let v₀ : ℕ → Option (Option (κ π)) := prepend (some none) fun k =>
      if h : k < Nat.card (κ π) then some (some (enum.symm ⟨k, h⟩)) else none
    have hAevalEq : ∀ t : ℂ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))
        (SignedPolynomialCode.val (fun i => (v₀ i).elim 0 (MvPolynomial.X : Option (κ π) → MvPolynomial (Option (κ π)) ℤ)) p) =
          p.val (prepend t x') := by
      intro t
      rw [show ∀ q : MvPolynomial (Option (κ π)) ℤ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) q =
        (MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))).toRingHom q from fun _ => rfl, map_val3]
      congr 1
      funext i
      rcases i with _ | k
      · simp [v₀, prepend_zero2]
      · simp only [Function.comp, v₀, x', prepend_succ2]
        split_ifs <;> simp
    refine ⟨_, (S.polynomialSize3 _ p v₀).trans (by beta_reduce; omega), ?_, ?_⟩
    · rw [hAevalEq]
      exact h1 _ ((key _).1 ⟨y, hy, rfl, rfl⟩)
    · obtain ⟨t, ht⟩ := hPEval
      exact ⟨t, by rw [hAevalEq]; exact ht⟩
  · have hsub : {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}ᶜ ⊆ {t | p.val (prepend t x') = 0} :=
      fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using hYSpec.union (hfin.subset hsub).countable) not_countable_complex

end ArithmeticCore.Vojta
