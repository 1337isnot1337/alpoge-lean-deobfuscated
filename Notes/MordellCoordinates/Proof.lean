import Statements.EffectiveMordellSharp

/-!
# From the two special Mordell bounds to finite sets

Both bounds use an absolute height. Northcott's theorem for our fixed
number field uses a height scaled by its degree. Clear that denominator
once, then apply the same argument to both curves.
-/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MordellCoordinates

open Polynomial EffectiveMordellSharp

variable (K : Type) [Field K] [NumberField K]

/-- A bounded absolute height gives only finitely many elements of K. -/
theorem finiteHeight (B : ℝ) :
    {x : K | AbcStatement.absoluteLogHeight x ≤ B}.Finite := by
  have pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  refine (NumberField.finite_setOfPred_logHeight₁_le K (B * Module.finrank ℚ K)).subset ?_
  intro x hx
  exact (div_le_iff₀ pos).mp hx

/-- On the chart where coordinate i is nonzero, the possible ratios form a finite set. -/
theorem finiteRatios (special : EffectiveMordellSharp.Special)
    {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) K}
    (smooth : Arithmetic.D.Smooth N G) (i j : Fin 3) :
    {r : K | ∃ P : Fin 3 → K, MvPolynomial.eval P G = 0 ∧ P i ≠ 0 ∧ P j / P i = r}.Finite := by
  have bound := special.1 N (Module.finrank ℚ K) hN K rfl G smooth
  -- Keep the large constant inside the bound. It is independent of P.
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ P : Fin 3 → K, MvPolynomial.eval P G = 0 → P i ≠ 0 →
      AbcStatement.absoluteLogHeight (P j / P i) ≤ B :=
    ⟨_, fun P hP hi => bound P hP i j hi⟩
  refine (finiteHeight K B).subset ?_
  rintro r ⟨P, hP, hi, rfl⟩
  exact hB P hP hi

/-- For an odd degree use the next even number. In both cases the half is at least three. -/
theorem degreeCondition {m : ℕ} (hm : 5 ≤ m) : Arithmetic.D.SuperellipticCondition 2 m := by
  refine ⟨le_rfl, (m + 1) / 2, ?_, ?_⟩ <;> omega

/-- The superelliptic bound controls x independently of the choice of y. -/
theorem finiteAbscissas (special : EffectiveMordellSharp.Special)
    (f : K[X]) (hf : Squarefree f) (degree : 5 ≤ f.natDegree) :
    {x : K | ∃ y : K, y ^ 2 = f.eval x}.Finite := by
  have bound := special.2 2 f.natDegree (Module.finrank ℚ K)
    (degreeCondition degree) K rfl f hf rfl
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ y x : K, y ^ 2 = f.eval x →
      AbcStatement.absoluteLogHeight x ≤ B := ⟨_, bound⟩
  refine (finiteHeight K B).subset ?_
  rintro x ⟨y, hy⟩
  exact hB y x hy

/-- Above any x in the image, fixing one y leaves at most the two choices y and −y. -/
theorem finitePoints (special : EffectiveMordellSharp.Special)
    (f : K[X]) (hf : Squarefree f) (degree : 5 ≤ f.natDegree) :
    {P : K × K | P.2 ^ 2 = f.eval P.1}.Finite := by
  refine Set.Finite.of_finite_fibers Prod.fst ?_ ?_
  · refine (finiteAbscissas K special f hf degree).subset ?_
    rintro _ ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨y, h⟩
  · rintro _ ⟨⟨x, y⟩, h, rfl⟩
    change y ^ 2 = f.eval x at h
    refine ((Set.finite_singleton (x, -y)).insert (x, y)).subset ?_
    rintro ⟨u, v⟩ ⟨hv, hu⟩
    change u = x at hu
    subst u
    change v ^ 2 = f.eval x at hv
    have hprod : (v - y) * (v + y) = 0 := by
      calc
        (v - y) * (v + y) = v ^ 2 - y ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr (hv.trans h.symm)
    rcases mul_eq_zero.mp hprod with hpos | hneg
    · simp [sub_eq_zero.mp hpos]
    · simp [eq_neg_of_add_eq_zero_left hneg]

end MordellCoordinates
