/- Reading edition
Defines conjugation of a homogeneous degree-d map on K² by an invertible 2×2 matrix and
shows it stays homogeneous, nondegenerate, intertwines iterates, and preserves size,
budget and canonical heights.
-/

import P.AdditionalResults.H.HomogeneousMapsOfTheProjectiveLine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation
namespace M
open Polynomial TwoEmbeddingInterpolation.Resultant3 Filter Topology Height
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

theorem linearSubst_isHomogeneous_one (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    (matrixRowForm M i).IsHomogeneous 1 := by
  unfold matrixRowForm
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem bind_linearSubst_isHomogeneous (M : Matrix (Fin 2) (Fin 2) K) {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous de) : (MvPolynomial.bind₁ (matrixRowForm M) P).IsHomogeneous de := by
  have := hP.aeval (matrixRowForm M) (linearSubst_isHomogeneous_one M)
  rwa [one_mul] at this

theorem conjugateMap_isHomogeneous (u : GL (Fin 2) K) (f : HomogeneousMap2 K de) (i : Fin 2) :
    (conjugateMap2 u f.F f.G i).IsHomogeneous de :=
  ((bind_linearSubst_isHomogeneous _ f.homogeneousLeft).C_mul _).add ((bind_linearSubst_isHomogeneous _ f.homogeneousRight).C_mul _)

theorem aeval_bind_linearSubst {Ω : Type*} [CommRing Ω] [Algebra K Ω] (M : Matrix (Fin 2) (Fin 2) K)
    (P : MvPolynomial (Fin 2) K) (v : Fin 2 → Ω) :
    MvPolynomial.aeval v (MvPolynomial.bind₁ (matrixRowForm M) P) =
      MvPolynomial.aeval (((algebraMap K Ω).mapMatrix M).mulVec v) P := by
  have hw : (fun i => MvPolynomial.aeval v (matrixRowForm M i)) =
      ((algebraMap K Ω).mapMatrix M).mulVec v := by
    funext i
    simp [matrixRowForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [MvPolynomial.aeval_bind₁, hw]

theorem eval_bind_linearSubst (M : Matrix (Fin 2) (Fin 2) K) (P : MvPolynomial (Fin 2) K)
    (w : Fin 2 → K) :
    MvPolynomial.eval w (MvPolynomial.bind₁ (matrixRowForm M) P) = MvPolynomial.eval (M.mulVec w) P := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) w (matrixRowForm M i)) = M.mulVec w := by
    funext i
    simp [matrixRowForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change MvPolynomial.eval₂Hom (RingHom.id K) w (MvPolynomial.bind₁ (matrixRowForm M) P) =
    MvPolynomial.eval₂Hom (RingHom.id K) (M.mulVec w) P
  rw [MvPolynomial.eval₂Hom_bind₁, hw]

theorem eval_conjugateMap (u : GL (Fin 2) K) (f : HomogeneousMap2 K de) (w : Fin 2 → K) (i : Fin 2) :
    MvPolynomial.eval w (conjugateMap2 u f.F f.G i) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec
        (f.act2 (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) i := by
  simp [conjugateMap2, eval_bind_linearSubst, HomogeneousMap2.act2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem aeval_conjugateMap (u : GL (Fin 2) K) (f : HomogeneousMap2 K de) (v : Fin 2 → AlgebraicClosure K)
    (i : Fin 2) :
    MvPolynomial.aeval v (conjugateMap2 u f.F f.G i) =
      ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K)).mulVec
        ![MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.F,
          MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.G] i := by
  rw [conjugateMap2, map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    aeval_bind_linearSubst, aeval_bind_linearSubst]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mul_vec_ne_zero_of_left_inverse {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z ≠ 0 := by
  intro h0
  apply hz
  rw [← Matrix.one_mulVec z, ← h, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem mul_vec_nonzero {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z 0 ≠ 0 ∨ A.mulVec z 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  apply mul_vec_ne_zero_of_left_inverse A B h z hz
  funext i
  fin_cases i
  · simpa using hc.1
  · simpa using hc.2

theorem conjugateMap_no_common_zero (u : GL (Fin 2) K) (f : HomogeneousMap2 K de) (v : Fin 2 → AlgebraicClosure K)
    (hWitness : v ≠ 0) : MvPolynomial.aeval v (conjugateMap2 u f.F f.G 0) ≠ 0 ∨
      MvPolynomial.aeval v (conjugateMap2 u f.F f.G 1) ≠ 0 := by
  rw [aeval_conjugateMap, aeval_conjugateMap]
  apply mul_vec_nonzero _ ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) (by rw [← map_mul, Units.inv_mul, map_one])
  intro h0
  have hw := mul_vec_ne_zero_of_left_inverse ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K))
    (by rw [← map_mul, Units.mul_inv, map_one]) v hWitness
  rcases f.hTrivialZero _ hw with h | h
  · exact h (by simpa using congrFun h0 0)
  · exact h (by simpa using congrFun h0 1)

def conj (f : HomogeneousMap2 K de) (u : GL (Fin 2) K) : HomogeneousMap2 K de where
  F := conjugateMap2 u f.F f.G 0
  G := conjugateMap2 u f.F f.G 1
  homogeneousLeft := conjugateMap_isHomogeneous u f 0
  homogeneousRight := conjugateMap_isHomogeneous u f 1
  hTrivialZero v hWitness := conjugateMap_no_common_zero u f v hWitness

theorem conj_action_eq (f : HomogeneousMap2 K de) (u : GL (Fin 2) K) (w : Fin 2 → K) :
    (conj f u).act2 w = (u : Matrix (Fin 2) (Fin 2) K).mulVec
      (f.act2 (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) := by
  funext i
  fin_cases i
  · exact eval_conjugateMap u f w 0
  · exact eval_conjugateMap u f w 1

theorem conj_action_mulVec (f : HomogeneousMap2 K de) (u : GL (Fin 2) K) (v : Fin 2 → K) :
    (conj f u).act2 ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.act2 v) := by
  rw [conj_action_eq, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem conj_iterate_mulVec (f : HomogeneousMap2 K de) (u : GL (Fin 2) K) (v : Fin 2 → K) (n : ℕ) :
    (conj f u).act2^[n] ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.act2^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, conj_action_mulVec, ← Function.iterate_succ_apply' f.act2]

theorem conjugateMap_conj_eq_mul [Infinite K] (f : HomogeneousMap2 K de) (u u' : GL (Fin 2) K) :
    conjugateMap2 u' (conj f u).F (conj f u).G = conjugateMap2 (u' * u) f.F f.G := by
  funext i
  apply MvPolynomial.funext
  intro w
  rw [eval_conjugateMap u' (conj f u) w i, eval_conjugateMap (u' * u) f w i]
  simp only [conj_action_eq, Matrix.mulVec_mulVec, mul_inv_rev, Units.val_mul]

section NF
variable [NumberField K]

theorem size_conj_eq (f : HomogeneousMap2 K de) (u : GL (Fin 2) K) : size (conj f u) = size f := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hi : (⨅ w : GL (Fin 2) K, coeffLogHeight de (conjugateMap2 w (conj f u).F (conj f u).G)) =
      ⨅ w : GL (Fin 2) K, coeffLogHeight de (conjugateMap2 w f.F f.G) := by
    simp_rw [conjugateMap_conj_eq_mul]
    exact (Equiv.mulRight u).iInf_comp (g := fun w => coeffLogHeight de (conjugateMap2 w f.F f.G))
  unfold size
  rw [hi]

theorem budget_conj_eq (f : HomogeneousMap2 K de) (u : GL (Fin 2) K) :
    budget (conj f u) = Module.finrank ℚ K + coeffLogHeight de (conjugateMap2 u f.F f.G) := by
  have : (![(conj f u).F, (conj f u).G] : Fin 2 → MvPolynomial (Fin 2) K) = conjugateMap2 u f.F f.G := by
    funext i; fin_cases i <;> rfl
  unfold budget
  rw [this]

theorem logHeight_mulVec_le (A : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    logHeight (A.mulVec x) ≤ (totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
      logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) + logHeight x :=
  logHeight_linearMap_apply_le (fun p : Fin 2 × Fin 2 => A p.1 p.2) x

theorem logHeight_mulVec_bounded_diff (A B : Matrix (Fin 2) (Fin 2) K) (hBA : B * A = 1) :
    ∃ C : ℝ, ∀ x : Fin 2 → K, |logHeight (A.mulVec x) - logHeight x| ≤ C := by
  refine ⟨(totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
    logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) +
    logHeight (fun p : Fin 2 × Fin 2 => B p.1 p.2), fun x => ?_⟩
  have h1 := logHeight_mulVec_le A x
  have h2 := logHeight_mulVec_le B (A.mulVec x)
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h2
  have n1 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => A p.1 p.2)
  have hHeightNonneg := logHeight_nonneg (fun p : Fin 2 × Fin 2 => B p.1 p.2)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end NF

theorem conjugation_compat_of_canonical (hM3 : Resultant3.CanonicalHeightProperties) : Resultant3.ConjugationPreservesSizeAndHeight := by
  intro de hde K _ _ f u
  refine ⟨conj f u, budget_conj_eq f u, size_conj_eq f u, fun v => ⟨conj_action_mulVec f u v, fun hEq => ?_⟩⟩
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have ht := (hC K f v hEq).1
  obtain ⟨B, hB⟩ := logHeight_mulVec_bounded_diff (u : Matrix (Fin 2) (Fin 2) K)
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (Units.inv_mul u)
  have hOneLt : (1 : ℝ) < de := by
    have : 1 < de := by omega
    exact_mod_cast this
  have hTendsto : Tendsto (fun n : ℕ => (de : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hOneLt
  have h0 : Tendsto (fun n : ℕ =>
      logHeight ((u : Matrix (Fin 2) (Fin 2) K).mulVec (f.act2^[n] v)) / (de : ℝ) ^ n -
        logHeight (f.act2^[n] v) / (de : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).div_atTop hTendsto)
    have hp : (0 : ℝ) < (de : ℝ) ^ n := pow_pos (by linarith) n
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hB _) hp.le
  have h2 := ht.add h0
  rw [add_zero] at h2
  have h3 : Tendsto (fun n : ℕ => logHeight ((conj f u).act2^[n]
      ((u : Matrix (Fin 2) (Fin 2) K).mulVec v)) / (de : ℝ) ^ n) atTop (𝓝 (hWitness f v)) := by
    refine h2.congr (fun n => ?_)
    rw [conj_iterate_mulVec]
    ring
  exact h3.limUnder_eq

theorem conjugation_compat_of_assumptions : Resultant3.HomogeneousMapProperties → Resultant3.CanonicalHeightProperties → Resultant3.ConjugationPreservesSizeAndHeight := fun _ h => conjugation_compat_of_canonical h

end M
end TwoEmbeddingInterpolation
