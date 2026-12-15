/- Reading edition
Derives a contradiction from an equality exponent hypothesis by first showing that the
multiplicity of a given element equals one and then exploiting weight constraints.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem weight_equality_contradiction : DerivedProductApproxStep := by
  intro hK k F _ _ _ b m ξ ρ δ i hρ hδ con hMem s hs hS
  have m1 : m ξ = 1 := by simpa using hMem {1} fun _ => 1
  have hXiNeZero : ξ ≠ 0 := fun h => by simp [h] at m1
  let D : ℕ → F →ₗ[k] F := fun j => (δ : F →ₗ[k] F) ^ j
  have hDSucc : ∀ j f, D (j + 1) f = δ (D j f) := fun j f => by simp only [D, pow_succ']; rfl
  have Dc : ∀ j f, m (D j f) ≤ m f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact hDSucc j f ▸ (con _).trans ih
  have hDPow : ∀ j (l : ℤ), D j (ξ ^ l) = (l : k) ^ j • ξ ^ l := fun j l => by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      rw [hDSucc, ih, δ.map_smul, δ.leibniz_zpow, hδ, smul_eq_mul, zpow_sub_one₀ hXiNeZero, inv_mul_cancel_right₀ hXiNeZero,
        ← Int.cast_smul_eq_zsmul k, smul_smul, pow_succ]
  let lc := fun j : ℕ => Finsupp.linearCombination k fun x : ℤ × ℤ => (x.2 : k) ^ j • ξ ^ x.1
  have p1 : ∀ n : ℕ, ρ ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  obtain ⟨γ, g1, g2⟩ := sums_induction_on (p := fun s => ∃ γ : ℤ × ℤ →₀ k,
      (∀ x, b (γ x) ≤ ρ ^ ((x.1 - x.2).natAbs + x.2.natAbs)) ∧ ∀ j, m (jetMap δ j s - lc j γ) ≤ ρ ^ i)
    (by
      rintro u ⟨α, a1, a2⟩ q ⟨β, hBetaBound, hNormLe⟩
      have le : ∀ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) → m (α.sum fun j e => e • ξ ^ j) ≤ 1 := fun α h =>
        (hMem _ _).trans_le (Finset.sup_le fun l _ => (h l).trans (p1 _))
      refine ⟨∑ a ∈ α.support, ∑ l ∈ β.support, Finsupp.single (a + l, l) (α a * β l), fun x => ?_, fun j => ?_⟩
      · simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
        refine b.map_sum_le fun a _ => b.map_sum_le fun l _ => ?_
        split_ifs with h
        · rw [← h, map_mul, pow_add, add_sub_cancel_right]
          exact mul_le_mul' (a1 a) (hBetaBound l)
        · simp
      · have e : lc j (∑ a ∈ α.support, ∑ l ∈ β.support, Finsupp.single (a + l, l) (α a * β l)) =
            (α.sum fun j e => e • ξ ^ j) * D j (β.sum fun j e => e • ξ ^ j) := by
          simp only [lc, map_sum, Finsupp.linearCombination_single, Finsupp.sum, map_smul, hDPow, Finset.sum_mul_sum,
            zpow_add₀ hXiNeZero, smul_smul, smul_mul_smul_comm, mul_assoc]
        have hQLeOne : m q ≤ 1 := by simpa using m.map_add_le (hNormLe.trans (p1 i)) (le β hBetaBound)
        have h1 := mul_le_mul' a2 ((Dc j q).trans hQLeOne)
        have h2 := mul_le_mul' (le α a1) ((Dc j _).trans hNormLe)
        rw [← map_mul] at h1 h2
        convert m.map_add_le (h1.trans (mul_one _).le) (h2.trans (one_mul _).le) using 2
        rw [e, map_sub, show jetMap δ j (u ⊗ₜ[k] q) = u * D j q from by simp [jetMap, D]]
        ring)
    ⟨0, by simp, by simp⟩
    (by
      rintro s t ⟨γ, g1, g2⟩ ⟨γ', hGammaBound, hGammaSpec⟩
      refine ⟨γ + γ', fun x => b.map_add_le (g1 x) (hGammaBound x), fun j => ?_⟩
      rw [map_add, map_add, add_sub_add_comm]
      exact m.map_add_le (g2 j) (hGammaSpec j))
    (by
      rintro s ⟨γ, g1, g2⟩
      exact ⟨-γ, fun x => by simpa using g1 x, fun j => by
        rw [map_neg, map_neg, neg_sub_neg, m.map_sub_swap]; exact g2 j⟩)
    hs
  have e : ∀ j, m (lc j γ) = (γ.support.image Prod.fst).sup fun N =>
      b (∑ l ∈ γ.support.image Prod.snd, (l : k) ^ j * γ (N, l)) := fun j => by
    rw [← hMem, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ Finset.subset_product _ (by simp),
      Finset.sum_product]
    simp only [Finset.sum_smul, smul_smul, mul_comm]
  have h1 : m (lc i γ) ≤ ρ ^ i := (e i).trans_le (Finset.sup_le fun N hN => hK k b ρ N i _ _ hρ (fun l => g1 (N, l))
    fun j hj => (Finset.le_sup (f := fun N => b (∑ l ∈ γ.support.image Prod.snd, (l : k) ^ j * γ (N, l))) hN).trans
      ((e j).ge.trans (by simpa [mem_jet_filtration_iff.1 hS j hj] using g2 j)))
  simpa using m.map_add_le (g2 i) h1

end ArithmeticCore.ValuedFunctionFields.riemannRoch
