/- Reading edition
Proves that multiplying independent sections of positive degree m by powers from zero
through m of an element transcendental over the section ratio field preserves
independence.
-/

module
public import P.Arithmetic.D.DivisorSectionsAndTheirRatioField

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.BigByReduction
open ArithmeticCore.Complete2 ArithmeticCore.Complete2.Variety2 ArithmeticCore.V Module

variable {k : Type} [Field k] {V : Variety2 k}

variable (A : V.Divisor2)

theorem linear_independent_pow_mul_sections {m N : ℕ} (hm : 0 < m) (f : Fin N → V.K) (hf : LinearIndependent k f)
    (hs : ∀ a, A.PoleOrderAtMost m (f a)) {y : V.K} (hy : Transcendental (sectionRatioField A) y) :
    LinearIndependent k fun p : Fin (m + 1) × Fin N => y ^ (p.1 : ℕ) * f p.2 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact linearIndependent_empty_type
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set s : Fin (m + 1) → V.K := fun j => ∑ a, c (j, a) • f a with hsDef2
  have hSection : ∀ j, s j ∈ boundedPoleSubmodule A m := fun j =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hs a)
  have hsum : ∑ j : Fin (m + 1), y ^ (j : ℕ) * s j = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    simp only [hsDef2, Finset.mul_sum, mul_smul_comm]
  have hs0 : ∀ j, s j = 0 := by
    by_contra h
    obtain ⟨hInvJNonneg, hj0⟩ := not_forall.mp h
    have hAtZero3 : f ⟨0, hN⟩ ≠ 0 := hf.ne_zero _
    let r : Fin (m + 1) → sectionRatioField A := fun j =>
      ⟨s j / f ⟨0, hN⟩, div_mem_sectionRatioField A hm (hSection j) (hs _) hAtZero3⟩
    apply hy
    refine ⟨∑ j : Fin (m + 1), Polynomial.C (r j) * Polynomial.X ^ (j : ℕ), ?_, ?_⟩
    · intro hp
      have hc0 := congrArg (fun q => Polynomial.coeff q (hInvJNonneg : ℕ)) hp
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Polynomial.coeff_zero] at hc0
      have hc1 := congrArg (fun x : sectionRatioField A => (x : V.K)) hc0
      simp only [r, IntermediateField.coe_zero, div_eq_zero_iff, hAtZero3, or_false] at hc1
      exact hj0 hc1
    · simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        IntermediateField.algebraMap_apply, r]
      have hDivEq2 : ∑ j : Fin (m + 1), s j / f ⟨0, hN⟩ * y ^ (j : ℕ) =
          (∑ j : Fin (m + 1), y ^ (j : ℕ) * s j) / f ⟨0, hN⟩ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hDivEq2, hsum, zero_div]
  intro p
  exact Fintype.linearIndependent_iff.mp hf (fun a => c (p.1, a)) (hs0 p.1) p.2

end ArithmeticCore.Complete2.BigByReduction
