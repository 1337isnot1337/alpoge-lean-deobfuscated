/- Reading edition
Uses a noncollinear rational triple to recover rational coordinates from rational
distances and transfers exceptional bounds to real points and the unit square.
-/

module
public import P.Consequences.C.ConjugateProductsAndFourPointDistances

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open ArithmeticCore.V.Vojta AuxiliaryLemmas

private theorem rational_of_nonsingular_system {x y : ℝ} {a b c d e f : ℚ} (hDetAux4 : a * d - b * c ≠ 0)
    (h₁ : (a : ℝ) * x + b * y = e) (h₂ : (c : ℝ) * x + d * y = f) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  have hdet' : (a : ℝ) * d - b * c ≠ 0 := by exact_mod_cast hDetAux4
  refine ⟨(e * d - b * f) / (a * d - b * c), (a * f - c * e) / (a * d - b * c), ?_, ?_⟩
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination d * h₁ - b * h₂
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination a * h₂ - c * h₁

private theorem rational_of_rational_distances {P : Fin 4 → ℚ × ℚ} {i j k : Fin 4}
    (hc : ((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0)
    {x y : ℝ} (h : ∀ l, ∃ t : ℚ, (x - (P l).1) ^ 2 + (y - (P l).2) ^ 2 = (t : ℝ) ^ 2) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  obtain ⟨invLambdaPow, hi⟩ := h i
  obtain ⟨hTagRight, hj⟩ := h j
  obtain ⟨hPowLe10, hk⟩ := h k
  refine rational_of_nonsingular_system (a := 2 * ((P j).1 - (P i).1)) (b := 2 * ((P j).2 - (P i).2))
    (c := 2 * ((P k).1 - (P i).1)) (d := 2 * ((P k).2 - (P i).2))
    (e := invLambdaPow ^ 2 - hTagRight ^ 2 + (P j).1 ^ 2 + (P j).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (f := invLambdaPow ^ 2 - hPowLe10 ^ 2 + (P k).1 ^ 2 + (P k).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (by contrapose! hc; linear_combination hc / 4) ?_ ?_
  · push_cast
    linear_combination hi - hj
  · push_cast
    linear_combination hi - hk

private theorem exceptional_rat_cast_real {e : ℕ} {x y : ℚ} (h : Exceptional2 e ![x, y]) :
    Exceptional2 e ![(x : ℝ), (y : ℝ)] := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have hWitness : ![(x : ℝ), (y : ℝ)] = algebraMap ℚ ℝ ∘ ![x, y] := by
    ext i; fin_cases i <;> simp
  rw [hWitness, MvPolynomial.aeval_algebraMap_apply, hz, map_zero]

private def unitSquareVertices : Fin 4 → ℚ × ℚ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem derive_real_and_square_exceptions : RealFourPointAndSquareReduction := by
  intro B hB
  have hR : RealFourPointExceptionalBound B := by
    intro g P hP ⟨i, j, k, hc⟩ hg x y h
    obtain ⟨x₀, y₀, rfl, rfl⟩ := rational_of_rational_distances hc h
    refine exceptional_rat_cast_real (hB g P hP hg x₀ y₀ fun l ↦ ?_)
    obtain ⟨t, ht⟩ := h l
    exact ⟨t, by exact_mod_cast ht⟩
  refine ⟨hR, fun x y h₀ h₁ h₂ h₃ ↦ hR 1 unitSquareVertices ?_ ⟨0, 1, 2, by simp [unitSquareVertices]⟩
    ?_ x y fun i ↦ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [unitSquareVertices]
  · intro i
    fin_cases i <;> simp [unitSquareVertices, RatHeightBound]
  · fin_cases i <;> simpa [unitSquareVertices]

end ArithmeticResults.HomogeneousMap
