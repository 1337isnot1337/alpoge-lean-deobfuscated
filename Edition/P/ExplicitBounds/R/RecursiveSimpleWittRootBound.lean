/- Reading edition
Defines a monotone recursive weight bound and proves it controls a Witt root given bounds
on coefficients, its initial residue lift, and the inverse derivative residue lift.
-/

import P.ExplicitBounds.W.WittPolynomialCoefficientFormula
import P.ExplicitBounds.W.WittWeightArithmeticAndEvaluation

section

noncomputable section

namespace ArithBounds.WittChartReduction

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial ArithBounds.WittRootLifting

def simpleRootWeightBound (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * simpleRootWeightBound G c j

theorem simpleRootWeightBound_mono (G c : ℕ) : Monotone (simpleRootWeightBound G c) :=
  monotone_nat_of_le_succ fun j => by simp only [simpleRootWeightBound]; nlinarith

def simpleRootWeightBoundSpec (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, wittWeightAtMost p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    wittWeightAtMost p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    wittWeightAtMost p K n x c (WittVector.teichmuller p u) → wittWeightAtMost p K n x c' θ

theorem simpleRootWeightBound_spec (G c n : ℕ) : simpleRootWeightBoundSpec G c n (simpleRootWeightBound G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg hGEvalZero hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hc (j : ℕ) : (c : ℝ) ≤ simpleRootWeightBound G c j := by
    exact_mod_cast simpleRootWeightBound_mono G c (Nat.zero_le j)
  have hlt {i j : ℕ} (h : i < j) : (initialPart θ j).coeff i = θ.coeff i := by simp [initialPart, h]
  have hCoeffZero {i j : ℕ} (h : j ≤ i) : (initialPart θ j).coeff i = 0 := by
    simp [initialPart, Nat.not_lt.2 h]
  have key (j : ℕ) : wittWeightAtMost p K n x (simpleRootWeightBound G c j) (initialPart θ (j + 1)) := by
    induction j with
    | zero =>
      have h : initialPart θ 1 = WittVector.teichmuller p (θ.coeff 0) := by
        ext (_ | i) <;> simp [initialPart, WittVector.teichmuller_coeff_pos]
      rw [h]
      exact hθ
    | succ j ih =>
      intro l hl
      rcases lt_trichotomy l (j + 1) with hlj | rfl | hlj
      · have h := ih l hl
        rw [hlt hlj] at h
        rw [hlt (by omega)]
        exact monotone4 p K n x
          (by gcongr; exact_mod_cast simpleRootWeightBound_mono G c (Nat.le_succ j)) h
      · rw [hlt (by omega)]
        have hCoeffSucc := eval_coeff_eq_initial_add_derivative (j := j + 1) g θ (by omega)
        rw [hGEvalZero, WittVector.zero_coeff] at hCoeffSucc
        have hD : u ^ p ^ (j + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (j + 1) = 1 := by
          rw [← mul_pow, hu, one_pow]
        have hThetaCoeff : θ.coeff (j + 1) =
            -(u ^ p ^ (j + 1) * (g.eval (initialPart θ (j + 1))).coeff (j + 1)) := by
          linear_combination u ^ p ^ (j + 1) * hCoeffSucc.symm - θ.coeff (j + 1) * hD
        have hUPowMem := pow_mem2 (hu' 0 (by omega)) (p ^ (j + 1))
        rw [WittVector.teichmuller_coeff_zero] at hUPowMem
        have hEval := wittWeightAtMost.eval g (fun k => (hg k).mono (hc j)) ih hG (j + 1) hl
        rw [hThetaCoeff]
        refine Submodule.neg_mem _ (monotone4 p K n x ?_ (mul_mem3 hUPowMem hEval))
        calc _ = ((c + (G + 1) * simpleRootWeightBound G c j : ℕ) : ℝ) * (p : ℝ) ^ (j + 1 + 1) / p ^ n := by
              push_cast; ring
          _ ≤ _ := by gcongr; simp only [simpleRootWeightBound]; omega
      · rw [hCoeffZero (by omega)]
        exact Submodule.zero_mem _
  intro j hj
  simpa [hlt (Nat.lt_succ_of_lt hj)] using key n j hj

theorem simple_root_weight_bound : simpleRootWeightStatement2 :=
  fun G c n => ⟨simpleRootWeightBound G c n, simpleRootWeightBound_spec G c n⟩

end ArithBounds.WittChartReduction
