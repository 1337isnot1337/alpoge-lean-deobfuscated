import Statements.EffectiveRoth

/-!
# A finite box for the exceptional rational approximations

This is a consequence of the published Effective Roth statement. The argument
takes that statement as a hypothesis. Check.lean supplies the renamed proof.

The denominator need not be in lowest terms. A small approximation error
bounds the numerator once we have bounded the denominator.
-/

open EffectiveRoth.ExplicitBounds.RothTheorem

namespace RothExceptions

/-- The published lower bound on log y at the discrete exponent 2 + 1/(n+1). -/
noncomputable def logCutoff (f : Polynomial ℤ) (n : ℕ) : ℝ :=
  rothExplicitThreshold f.natDegree n *
    (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|))

/-- Pairs (x,y) with y positive that approximate α at exponent 2 + ε or better. -/
noncomputable def exceptions (α ε : ℝ) : Set (ℤ × ℤ) :=
  {p | 0 < p.2 ∧ |α - (p.1 : ℝ) / p.2| ≤ (p.2 : ℝ) ^ (-2 - ε)}

variable {f : Polynomial ℤ} {α ε : ℝ}

/-- Once 1/(n+1) ≤ ε, every exception lies strictly below the denominator cutoff. -/
theorem denominator_lt (roth : EffectiveRoth.Statement)
    (hf : 2 ≤ f.natDegree) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hα : Polynomial.aeval α f = 0) {n : ℕ} (hn : 1 / ((n : ℝ) + 1) ≤ ε)
    {x y : ℤ} (hy : 0 < y) (close : |α - (x : ℝ) / y| ≤ (y : ℝ) ^ (-2 - ε)) :
    (y : ℝ) < Real.exp (logCutoff f n) := by
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  by_contra! large
  have hlog := Real.log_le_log (Real.exp_pos _) large
  rw [Real.log_exp] at hlog
  have lower := roth n f hf hirr α hα x y hy hlog
  have upper := close.trans (Real.rpow_le_rpow_of_exponent_le hy1
    (show -2 - ε ≤ -2 - 1 / ((n : ℝ) + 1) by linarith))
  exact (not_lt_of_ge upper) lower

/-- A rational within distance one of α has numerator of size at most (|α|+1)y. -/
theorem numerator_le {x y : ℤ} (hy : 0 < y) (near : |α - (x : ℝ) / y| ≤ 1) :
    |(x : ℝ)| ≤ (|α| + 1) * y := by
  have pos : (0 : ℝ) < y := by exact_mod_cast hy
  have ratio : |(x : ℝ) / y| ≤ |α| + 1 := by
    calc
      _ = |α - (α - (x : ℝ) / y)| := by rw [sub_sub_cancel]
      _ ≤ |α| + |α - (x : ℝ) / y| := abs_sub _ _
      _ ≤ |α| + 1 := by gcongr
  rw [abs_div, abs_of_pos pos] at ratio
  exact (div_le_iff₀ pos).mp ratio

/-- The rounded numerator and denominator bounds, as one box of integer pairs. -/
noncomputable def box (f : Polynomial ℤ) (α : ℝ) (n : ℕ) : Set (ℤ × ℤ) :=
  let B := Real.exp (logCutoff f n)
  let M : ℤ := ⌈(|α| + 1) * B⌉
  Set.Icc (-M, (1 : ℤ)) (M, ⌈B⌉)

/-- Each admissible index n gives a box containing *all* the exceptions. -/
theorem exceptions_subset_box (roth : EffectiveRoth.Statement)
    (hf : 2 ≤ f.natDegree) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hα : Polynomial.aeval α f = 0) (hε : 0 < ε)
    {n : ℕ} (hn : 1 / ((n : ℝ) + 1) ≤ ε) :
    exceptions α ε ⊆ box f α n := by
  let B := Real.exp (logCutoff f n)
  let N : ℤ := ⌈B⌉
  let M : ℤ := ⌈(|α| + 1) * B⌉
  rintro ⟨x, y⟩ ⟨hy, close⟩
  change 0 < y at hy
  change |α - (x : ℝ) / y| ≤ (y : ℝ) ^ (-2 - ε) at close
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hB : (y : ℝ) < B := denominator_lt roth hf hirr hα hn hy close
  have hN : y ≤ N := by exact_mod_cast hB.le.trans (Int.le_ceil B)
  have near := close.trans (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith))
  have hM : |(x : ℝ)| ≤ M := calc
    _ ≤ (|α| + 1) * y := numerator_le hy near
    _ ≤ (|α| + 1) * B := by gcongr
    _ ≤ (M : ℝ) := Int.le_ceil _
  have hx : |x| ≤ M := by exact_mod_cast hM
  exact ⟨⟨(abs_le.mp hx).1, show (1 : ℤ) ≤ y by omega⟩, (abs_le.mp hx).2, hN⟩

/-- Choose one discrete exponent and use finiteness of an integer interval. -/
theorem finite_of_effective (roth : EffectiveRoth.Statement)
    (hf : 2 ≤ f.natDegree) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hα : Polynomial.aeval α f = 0) (hε : 0 < ε) :
    (exceptions α ε).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have finite : (box f α n).Finite := Set.finite_Icc _ _
  exact finite.subset (exceptions_subset_box roth hf hirr hα hε hn.le)

end RothExceptions
