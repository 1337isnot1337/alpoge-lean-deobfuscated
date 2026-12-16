import P.Auxiliary.L.LagrangeCoefficientExtraction

/-!
# Testing equality with one coefficient

At each site we see only its own label. One site supplies the evaluation point,
and each other site supplies a polynomial testing its label against that point.
-/

noncomputable section

namespace EqualitySelector

open Finset Polynomial
open AuxiliaryTheory.TensorDegeneration
  (rationalNode lagrangeBasis eval_lagrange_basis_node natDegree_lagrange_basis_le)

-- Project 11 · P.M36926 · lines 11–14
/-- Store the weight a^i at exponent D−i, so a term of degree i takes it to degree D. -/
def evalKernel (D : ℕ) (a : ℚ) : ℚ[X] :=
  ∑ i ∈ range (D + 1), C (a ^ i) * X ^ (D - i)

theorem natDegree_evalKernel_le (D : ℕ) (a : ℚ) : (evalKernel D a).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le D i)

-- Project 11 · P.M36926 · lines 16–20 · adapted
/-- Pair each coefficient of R with its complementary exponent in the kernel. -/
theorem coeff_mul_evalKernel {D : ℕ} (a : ℚ) {R : ℚ[X]} (hR : R.natDegree ≤ D) :
    (R * evalKernel D a).coeff D = R.eval a := by
  calc
    _ = ∑ i ∈ range (D + 1), R.coeff i * a ^ i := by
      rw [evalKernel, mul_sum, finsetSum_coeff]
      refine sum_congr rfl fun i hi => ?_
      have hiD : i ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [← mul_assoc, coeff_mul_X_pow', ite_eq_left (Nat.sub_le D i),
        Nat.sub_sub_self hiD, coeff_mul_C]
    _ = R.eval a := (eval_eq_sum_range' (Nat.lt_succ_of_le hR) a).symm

variable {V : Type} [DecidableEq V] {M : ℕ}

-- Project 11 · P.M36926 · lines 22–24
/-- At the chosen site use the label as a rational node. Elsewhere take
the Lagrange polynomial which is one at that site's label and zero at the others. -/
def selector (D : ℕ) (s₀ s : V) (label : Fin M) : ℚ[X] :=
  if s = s₀ then evalKernel D (rationalNode label) else lagrangeBasis label

-- Project 11 · P.M36926 · lines 26–30 · adapted
theorem prod_selector {S : Finset V} {s₀ : V} (hs₀ : s₀ ∈ S) (D : ℕ) (j : V → Fin M) :
    ∏ s ∈ S, selector D s₀ s (j s) =
      (∏ s ∈ S.erase s₀, lagrangeBasis (j s)) * evalKernel D (rationalNode (j s₀)) := by
  have hrest : ∏ s ∈ S.erase s₀, selector D s₀ s (j s) =
      ∏ s ∈ S.erase s₀, lagrangeBasis (j s) :=
    prod_congr rfl fun s hs => ite_eq_right (ne_of_mem_erase hs)
  rw [← prod_erase_mul _ _ hs₀, hrest, selector, ite_eq_left rfl]

-- Project 11 · P.M36926 · lines 32–34 · adapted
omit [DecidableEq V] in
theorem natDegree_prod_basis_le (S : Finset V) (j : V → Fin M) :
    (∏ s ∈ S, lagrangeBasis (j s)).natDegree ≤ S.card * M := by
  calc
    _ ≤ ∑ s ∈ S, (lagrangeBasis (j s)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _s ∈ S, M := sum_le_sum fun _ _ => natDegree_lagrange_basis_le _
    _ = S.card * M := by simp

-- Project 11 · P.M36926 · lines 36–39
/-- The ordinary sites cost at most D degrees altogether, and the kernel costs D. -/
theorem natDegree_prod_selector_le {S : Finset V} {s₀ : V} (hs₀ : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, selector ((S.erase s₀).card * M) s₀ s (j s)).natDegree ≤
      2 * ((S.erase s₀).card * M) := by
  rw [prod_selector hs₀, two_mul]
  exact natDegree_mul_le.trans
    (add_le_add (natDegree_prod_basis_le _ j) (natDegree_evalKernel_le _ _))

-- Project 11 · P.M36926 · lines 41–52 · adapted
/-- The coefficient at D is the indicator that the labels agree everywhere on S. -/
theorem coeff_prod_selector {S : Finset V} {s₀ : V} (hs₀ : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, selector ((S.erase s₀).card * M) s₀ s (j s)).coeff ((S.erase s₀).card * M) =
      if ∀ u ∈ S, ∀ v ∈ S, j u = j v then 1 else 0 := by
  rw [prod_selector hs₀, coeff_mul_evalKernel _ (natDegree_prod_basis_le _ j), eval_prod]
  split_ifs with hagree
  · -- Every factor evaluates to one, even when the product is empty.
    refine Finset.prod_eq_one fun s hs => ?_
    rw [eval_lagrange_basis_node, ite_eq_left (hagree s (mem_of_mem_erase hs) s₀ hs₀)]
  · -- Find one site whose label differs from the chosen label.
    have hmismatch : ∃ s ∈ S, j s ≠ j s₀ := by
      by_contra! hall
      exact hagree fun u hu v hv => (hall u hu).trans (hall v hv).symm
    obtain ⟨s, hs, hne⟩ := hmismatch
    have hs' : s ∈ S.erase s₀ := mem_erase.mpr ⟨ne_of_apply_ne j hne, hs⟩
    exact Finset.prod_eq_zero hs' ((eval_lagrange_basis_node _ _).trans (ite_eq_right hne))

end EqualitySelector
