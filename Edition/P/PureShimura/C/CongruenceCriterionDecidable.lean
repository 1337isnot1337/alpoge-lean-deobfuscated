/- Reading edition
Defines an integer congruence condition on a Cartan-type matrix via a scaled inverse and
sign vectors, and gives a list-based criterion reducing it to finitely checkable
computations.
-/

import P.PureShimura.M.MinusculeWeightsExceptionalRealization

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.R
open Matrix LieAlgebra LieModule Module CartanMatrix
attribute [-simp] zsmul_eq_mul

def SmallVectorGluingCondition {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (g d : ℤ) : Prop := ∃ (δ : ℤ) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
  δ ≠ 0 ∧ X * Y = δ • 1 ∧ ∀ m p, (∀ i, -1 ≤ m i ∧ m i ≤ 1) → (∀ i, -1 ≤ p i ∧ p i ≤ 1) → g * (Y *ᵥ m) ⬝ᵥ m = δ * (2 * d) →
    δ ∣ (Y *ᵥ m) ⬝ᵥ p → (∃ v, p = X *ᵥ v) ∨ ∃ t, 2 * (Y *ᵥ Pi.single 0 1) ⬝ᵥ p = δ * (2 * t + 1)
theorem gluingCondition_of_certificate {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} {g d : ℤ} (δ : ℤ) (S : List (Fin (n + 1))) (L : List (List ℤ))
    (h : (δ ≠ 0 ∧ X * of (fun i : Fin (n + 1) => listToVec (n + 1) (L.getD i [])) = δ • 1 ∧ ∀ i : Fin (n + 1), listToVec (n + 1) (L.getD i []) 0 = listToVec _ (L.getD 0 []) i) ∧
      ∀ x ∈ ResidueVector (n + 1), (g * listDot (List.ofFn fun i : Fin (n + 1) => listDot (L.getD i []) x) x = δ * (2 * d) →
        ∃ s ∈ S, ∀ i : Fin (n + 1), δ ∣ listDot (L.getD i []) x - listToVec _ (L.getD s []) i) ∧ ∀ s ∈ S, δ ∣ listDot (L.getD s []) x →
        (∀ i : Fin (n + 1), δ ∣ listDot (L.getD i []) x) ∨ 2 * δ ∣ 2 * listDot (L.getD 0 []) x - δ) : SmallVectorGluingCondition X g d := by
  refine ⟨δ, _, h.1.1, h.1.2.1, fun m p a b c e => ?_⟩
  have a := (h.2 _ (ofFn_mem_signVectors m a)).1
  have b := (h.2 _ (ofFn_mem_signVectors p b)).2
  simp only [listDot_eq_dotProduct, ofList_ofFn] at a b
  obtain ⟨s, u, v⟩ := a c
  refine (b s u ((dvd_sub_right e).1 (sub_dotProduct _ _ p ▸ Finset.dvd_sum fun i _ => (v i).mul_right _))).imp (fun q => ?_)
    fun ⟨t, q⟩ => ⟨t, by rw [mulVec_single_one, ← funext h.1.2.2] at *; exact (sub_eq_iff_eq_add.1 q).trans (by ring)⟩
  choose v q using q
  exact ⟨v, smul_right_injective _ h.1.1 (by
    rw [← mulVec_smul, ← show of (fun i : Fin (n + 1) => listToVec _ (L.getD i [])) *ᵥ p = δ • v from funext q, mulVec_mulVec, h.1.2.1,
      smul_mulVec, one_mulVec] : δ • p = δ • _)⟩

end PureShimura2.LT.R
