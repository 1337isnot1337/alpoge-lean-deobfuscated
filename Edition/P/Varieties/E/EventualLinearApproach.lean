/- Reading edition
Derives from the logarithmic derivative decomposition that bounded linear approaches hold
for all sufficiently large bounds, given algebraically independent coordinates and
suitable valuative expansions.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open Filter SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E

theorem eventually_bounded_approach : CoreFoundations → LogDerivativeDecomposition → EventuallyBoundedApproach := by
  intro o ce ι K _ _ _ p m y τ π top hFormula hIndep h
  obtain ⟨q, c, z, Ξ, t, h1, h2, h3⟩ := ce ι K p m y τ π hFormula h
  obtain ⟨δ, e2⟩ := (o.latticeInput ℚ K).2.1 p τ hFormula
  have hValGeOne : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have hOneLeVal : ∀ (O : ValuationSubring K), ∀ x ∈ O, 1 ≤ O.valuation (invOrOne x) := fun O x a => by
    unfold invOrOne
    split_ifs with n
    · exact (map_one _).ge
    exact hValGeOne O _ (inv_ne_zero n) ((inv_inv x).symm ▸ a)
  have hOneLeValXi : ∀ (O : ValuationSubring K) h, (∀ i (I : Fin m → Fin p), one2 τ i * multilinearContract π (t h ∘ I) ∈ O) → (∀ u, Ξ h u ∈ O) → ∀ u, 1 ≤ O.valuation (combinedRowEntries τ π (Ξ h) (t h) u) := by
    rintro O h a b (⟨_ | i, I⟩ | u)
    exacts [hOneLeVal O _ (a 0 I), hOneLeVal O _ (a i.succ I), hOneLeVal O _ (b u)]
  have hEventually : ∀ᶠ k in atTop, IsDiagonalRestrictionData k y τ π z Ξ t := (o.diagonalRestriction Unit _ K c _ _ _ fun O v _ => (h3 O v).imp fun h r k _ => hOneLeValXi O h r.1 (fun u => (r.2 u).1) k).and
    (o.diagonalRestriction ι _ K c y _ _ fun O v w => (h3 O v).imp fun h r k => by
      rcases k with k | u
      · exact fun _ => hOneLeValXi O h r.1 (fun u => (r.2 u).1) k
      intro a
      show 1 ≤ O.valuation (guardByZero _ _)
      unfold guardByZero
      split_ifs with n
      · exact (map_one _).ge
      have e := ((r.2 _).2 w).resolve_right (hValGeOne O _ (fun e => n (by simp [e])) a).not_gt
      rcases u with u | u
      · exact e.ge
      · exact ((map_inv₀ _ _).trans ((congrArg _ e).trans inv_one)).ge)
  have hSized := fun t => (o.sized ι K y t).1 (top.ge IntermediateField.mem_top)
  have hSizedZ := fun l => ((o.sized _ K τ (z l)).2 (isAlgebraic_algebraMap (⟨z l, (h1 l).2⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).2 δ e2
  filter_upwards [hEventually, eventually_ge_atTop q, eventually_ge_atTop c, eventually_ge_atTop m, eventually_all.2 fun I => hSized (π I), eventually_all.2 fun a => hSized (τ a),
    eventually_all.2 fun l => (hSized (z l)).and (hSizedZ l), eventually_all.2 fun h => (eventually_all.2 fun u => hSized (Ξ h u)).and
      (eventually_all.2 fun a => eventually_all.2 fun b => hSized (t h a b))] with b a1 a2 a3 hMem135 hCond13 hNonzero50 a7 hPair10 E
  exact ⟨q, a2, c, a3, m, hMem135, z, fun l a => δ a (z l), Ξ, t, π, fun P _ w => (hFormula.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P w,
    hIndep, hCond13, fun a => ⟨hFormula.ne_zero a, hNonzero50 a⟩, fun l => ⟨(h1 l).1, a7 l⟩, fun h => ⟨(hPair10 h).1, fun a i => ⟨(hPair10 h).2 a i, (h2 h (δ i) a).symm.trans (e2 i a)⟩⟩, a1⟩

end ProjectiveVarieties2.C
