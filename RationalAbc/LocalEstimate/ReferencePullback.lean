import RationalAbc.LocalEstimate.CongruencePath
import RationalAbc.FiniteRenaming

/-!
# The inverse motion at the zero query

Project 11, P.M40186:174–183 and P.M14673:93–101. The tuple used
for interpolation is exactly the frame precomposed with r. The
approximate agreement with the integer shear serves a different
purpose and would not give this identity.

Assume a corresponding global object y' on the original frame.
We use only its distance identity at uniform tests. Degree invariance
must also hold to pass the final lower bound from y' to y.
-/

noncomputable section
open scoped NNReal
namespace RationalAbcReading.Preliminary.Selection.IntegerFrame
open ResidueSampling
open LocalGeometry.PrimeCosts.Congruence

variable {A : ArithmeticData} {n k Q b C : ℕ} {J t : ℝ} {S : SizeWitness A n}
  {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → A.Ω → ℤ} {a : σ × Fin n → ℝ≥0}
  {α γ : σ} {y y' : A.Global}

/-- Reindex a coupling on Z to test the given comparison on Z ∘ r.
Moving from y to y' changes the budgets but keeps the bad prime set. -/
theorem CloseOn.at_original_frame (pre : Preconditions S b C J t Q)
    (h : fromArithmetic A = Coordinates.experiment)
    (r : Equiv.Perm A.Ω) (hr : Reindexes h r) (loc : ∀ i, A.localMap (Z i))
    (move : ∀ P ∈ S.primes, ∀ E : σ → A.Ω → ZMod ((P : ℕ) ^ n),
      A.uniform (fun ω i => E i ω) →
      A.distance P (A.reduce P y') (S.ζ P E a) =
        A.distance P (A.reduce P y) (S.ζ P (fun i => E i ∘ r) a))
    (close : CloseOn S (undo (fun i => Z i ∘ r) α γ 0) a y
      (k * (2 * ((S.lam : ℝ) / (Q : ℝ) ^ 60))) (98 * tolerance J) (2 * J ^ 6)) :
    CloseOn S Z a y' (k * ((S.lam : ℝ) / (Q : ℝ) ^ 50))
      (10 * tolerance J) ((Q : ℝ) ^ 10 * J ^ 6) := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have qp : 0 < (Q : ℝ) := by linarith
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have tol : 0 ≤ tolerance J := by unfold tolerance; positivity
  have error : 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 60) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 50 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have le : 2 * (Q : ℝ) ^ 50 ≤ (Q : ℝ) ^ 60 := by
      refine (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Q by linarith)
        (by positivity : 0 ≤ (Q : ℝ) ^ 50)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by linarith) (by decide)
    linarith only [mul_le_mul_of_nonneg_left le S.lam.coe_nonneg]
  have zero : undo (fun i => Z i ∘ r) α γ 0 = fun i => Z i ∘ r := by
    simp [undo, Function.comp_def]
  rw [zero] at close
  obtain ⟨bad, count, good⟩ := close
  refine ⟨bad, count.trans ?_, fun P hP outside E test => ?_⟩
  · have big : 2 ≤ (Q : ℝ) ^ 10 :=
      (show (2 : ℝ) ≤ Q by linarith).trans (le_self_pow₀ (by linarith) (by decide))
    exact mul_le_mul_of_nonneg_right big (by positivity)
  · have moved := @Reindexes.coupled (fromArithmetic A) h r σ _ _ ((P : ℕ) ^ n) _
      Z E (10 * tolerance J) hr loc test.1 test.2
    rw [move P hP E test.1]
    exact (good P hP outside (fun i => E i ∘ r)
      ⟨moved.1, moved.2.trans (by linarith only [tol])⟩).trans
        (mul_le_mul_of_nonneg_left error (Nat.cast_nonneg k))

end RationalAbcReading.Preliminary.Selection.IntegerFrame
