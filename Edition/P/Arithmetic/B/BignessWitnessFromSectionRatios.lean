/- Reading edition
Combines algebraically independent section ratios with a nonzero positive-degree section
to construct an explicit family of sections witnessing bigness.
-/

module
public import P.Arithmetic.D.DivisorSectionsAndTheirRatioField

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.BigByReduction
open ArithmeticCore.Complete2 ArithmeticCore.Complete2.Variety2 ArithmeticCore.V Module

variable {k : Type} [Field k] {V : Variety2 k}

variable (A : V.Divisor2)

private theorem is_section_finset_prod {ι : Type} (t : Finset ι) (m : ι → ℕ) (g : ι → V.K)
    (hg : ∀ j ∈ t, A.PoleOrderAtMost (m j) (g j)) : A.PoleOrderAtMost (∑ j ∈ t, m j) (∏ j ∈ t, g j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro x
    simpa using isRegularAt_algebraMap x (1 : k)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact is_section_mul A (hg a (Finset.mem_insert_self a t))
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem exists_big_by_of_indep_ratios (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K)
    (h : ∀ i, A.PoleOrderAtMost (m i) (s i) ∧ A.PoleOrderAtMost (m i) (s' i) ∧ s' i ≠ 0)
    (hind : AlgebraicIndependent k fun i => s i / s' i) {m₀ : ℕ} (hm₀ : 0 < m₀) {f₀ : V.K} (hf₀ : f₀ ≠ 0)
    (hs₀ : A.PoleOrderAtMost m₀ f₀) : ∃ m σ, A.IsBigBy2 m σ := by
  classical
  have hs' : ∀ j, s' j ≠ 0 := fun j => (h j).2.2
  have hProdNe : f₀ * ∏ j, s' j ≠ 0 := mul_ne_zero hf₀ (Finset.prod_ne_zero_iff.mpr fun j _ => hs' j)
  refine ⟨m₀ + ∑ j, m j, Fin.cases (f₀ * ∏ j, s' j) (fun i => s i / s' i * (f₀ * ∏ j, s' j)),
    ?_, ?_, ?_, ?_⟩
  · exact Nat.add_pos_left hm₀ _
  · simpa using hProdNe
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa using is_section_mul A hs₀ (is_section_finset_prod A Finset.univ m s' fun j _ => (h j).2.1)
    · have hi := Finset.mem_univ i
      have heq : s i / s' i * (f₀ * ∏ j, s' j) = f₀ * (s i * ∏ j ∈ Finset.univ.erase i, s' j) := by
        rw [← Finset.mul_prod_erase _ s' hi]
        field_simp [hs' i]
      have hSumSplit : m₀ + (m i + ∑ j ∈ Finset.univ.erase i, m j) = m₀ + ∑ j, m j := by
        rw [Finset.add_sum_erase _ m hi]
      simp only [Fin.cases_succ]
      rw [heq, ← hSumSplit]
      exact is_section_mul A hs₀ (is_section_mul A (h i).1
        (is_section_finset_prod A _ m s' fun j _ => (h j).2.1))
  · convert hind using 2 with l
    simp only [Fin.cases_succ, Fin.cases_zero]
    exact mul_div_cancel_right₀ _ hProdNe

end ArithmeticCore.Complete2.BigByReduction
