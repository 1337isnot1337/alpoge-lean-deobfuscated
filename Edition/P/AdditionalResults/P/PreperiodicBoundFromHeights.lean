/- Reading edition
Combines canonical height existence and normalization with a degree dependent height bound
to obtain the preperiodic point bound for homogeneous maps of each degree.
-/

import P.AdditionalResults.P.ProjectiveLineGLAction
import P.AdditionalResults.P.PreperiodicPointCountConjecture

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem preperiodic_bound_of_height_bound : HomogeneousMapProperties → CanonicalHeightProperties → normalizedRepresentative → ∀ de, UniformSmallHeightPointBound de → preperiodicCountBound de := by
  intro m0 hBound2_2 hBase de h hde hDeArg
  obtain ⟨c, hc, h⟩ := h hde hDeArg
  obtain ⟨C, -, hBound2_2⟩ := hBound2_2 de hde
  refine ⟨c, hc, fun K _ _ f T hT => h K f T fun x hx => ?_⟩
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.act2^[n] (projCoords x) ≠ 0 ∧ hWitness f (f.act2^[n] (projCoords x)) = (de : ℝ) ^ n * hWitness f (projCoords x) := by
    intro n
    induction n with
    | zero => exact ⟨CoordinateFamily.projective_rep_ne_zero x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(hBound2_2 K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (hBound2_2 K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : hWitness f (projCoords x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [canonicalHeight_eq_limit, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (hBase de hde K f ∅).1)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

end TwoEmbeddingInterpolation.Resultant3
