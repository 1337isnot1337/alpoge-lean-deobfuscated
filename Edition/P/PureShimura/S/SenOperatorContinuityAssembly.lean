/- Reading edition
Uses block upper-triangular matrices near the identity to show that the Sen operator
depends continuously on the representation, combining existence and naturality inputs.
-/

import P.PureShimura.P.PadicMatrixPowerExpansion
import P.PureShimura.G.GroupActionMatrixMapLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MainAssembly2.X
open Matrix Filter Topology
theorem fromBlocks_sub_one_bounded {A : Type} [NormedCommRing A] {κ : Type} [DecidableEq κ] {r : ℝ} (hRNonneg7 : 0 ≤ r) {X Y Z : Matrix κ κ A} (x : EntriesBoundedBy2 r (X - 1))
    (y : EntriesBoundedBy2 r Y) (z : EntriesBoundedBy2 r (Z - 1)) : EntriesBoundedBy2 r (fromBlocks X Y 0 Z - 1) := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  · exact x i j
  · simpa using y i j
  · simpa using hRNonneg7
  · exact z i j
theorem localPairing : BoundedRepresentativesImplication := by
  intro HE hScale p _ S ζ A c T κ _ _ ρ N hN Θ ε hc hm hS e
  have q0 := inv_prime_pos (p := p)
  obtain ⟨delta, ha, ha'⟩ := hc ((p : ℝ)⁻¹ ^ 20) (by positivity)
  obtain ⟨M, hM, hMSpec⟩ := (T.normal_of_mem N hN).2.2.1 delta ha
  obtain ⟨C, hC⟩ := HE p S ζ A c T M hM
  have m0 : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨d, d0, d1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := min 1 (ε / max C 1)) (by positivity)
  have hDNeZero : d ≠ 0 := norm_pos_iff.1 d0
  have d2 : ‖d‖ ≤ 1 := d1.le.trans (min_le_left _ _)
  refine ⟨‖d‖ * (p : ℝ)⁻¹ ^ 20, by positivity, fun ρ' hClose hc' hm' hS' h => ?_⟩
  have key : ∀ (g : S.G) (r : ℝ), 0 ≤ r → EntriesBoundedBy2 r (ρ g - 1) → EntriesBoundedBy2 (‖d‖ * r) (ρ' g - ρ g) →
      EntriesBoundedBy2 r (fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g) - 1) := fun g r hRNonneg7 a b => by
    refine fromBlocks_sub_one_bounded hRNonneg7 a (mono (entriesBounded_smul (norm_inv d).le b) (le_of_eq (by field_simp))) ?_
    simpa using add (mono b (mul_le_of_le_one_left hRNonneg7 d2)) a
  obtain ⟨constC, s2, hMaxBound⟩ := hC (κ ⊕ κ) (fun g => fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g)) (fun η hEta => by
      obtain ⟨N₁, h1, a1⟩ := hc (‖d‖ * η) (by positivity)
      obtain ⟨N₂, h2, a2⟩ := hc' (‖d‖ * η) (by positivity)
      obtain ⟨N₃, h3, hNSpec⟩ := (T.normal_of_mem N₁ h1).2.2.1 N₂ h2
      refine ⟨N₃, h3, fun g hg => key g η hEta.le (mono (a1 g (hNSpec hg).1) (mul_le_of_le_one_left hEta.le d2)) ?_⟩
      simpa using sub2 (a2 g (hNSpec hg).2) (a1 g (hNSpec hg).1))
    ⟨by simp [hm.1, hm'.1], fun g hg k hk => by
      simp only [fromBlocks_multiply, hm.2 g (hMSpec hg).1 k (hMSpec hk).1, hm'.2 g (hMSpec hg).1 k (hMSpec hk).1, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub, Matrix.sub_mul,
        sub_self, smul_zero, sub_add_sub_cancel']⟩
    fun g hg => key g _ (by positivity) (ha' g (hMSpec hg).2) (h g (hMSpec hg).1)
  have x := hScale p S ζ A c T κ ρ (κ ⊕ κ) _ (fromRows 1 0) Θ constC hS s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul]⟩
  have y := hScale p S ζ A c T κ ρ' (κ ⊕ κ) _ (fromRows 1 (d • 1)) hClose constC hS' s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul, smul_smul, hDNeZero]⟩
  intro i j
  have x' := congrFun (congrFun x (.inl i)) j
  have y' := congrFun (congrFun y (.inl i)) j
  simp [GaloisBanachAlgebraData.up, Matrix.mul_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] S.Λ)] at x' y'
  rw [Matrix.sub_apply, x', y', add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap', mul_comm]
  exact (mul_le_mul_of_nonneg_left ((hMaxBound _ _).trans (le_max_left C 1)) d0.le).trans
    ((le_div_iff₀ m0).1 (d1.le.trans (min_le_right _ _)))
end PureShimura2.MainAssembly2.X
