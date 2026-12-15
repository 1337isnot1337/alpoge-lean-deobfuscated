/- Reading edition
Expands wedges of differentials in a derivation dual basis, symmetrizes over permutations
in characteristic zero, and derives the expansion of pluriform powers as sums of
coordinate tensor products.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace pluriform_power_expansion

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem wedge_expand_in_basis {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K)
    (hD : ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)) :
    wedgeD2 L p τ = ∑ j : Fin p → Fin n, (∏ a, D (j a) (τ a)) • wedgeD2 L p (z ∘ j) := by
  classical
  have h := (exteriorPower.ιMulti K p (M := Ω[K⁄L])).toMultilinearMap.map_sum
    (fun a i => D i (τ a) • KaehlerDifferential.D L K (z i))
  have hτ : (fun a => KaehlerDifferential.D L K (τ a)) =
      fun a => ∑ i, D i (τ a) • KaehlerDifferential.D L K (z i) := funext fun a => hD (τ a)
  unfold wedgeD2
  rw [hτ]
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (exteriorPower.ιMulti K p (M := Ω[K⁄L])).map_smul_univ _ _

theorem wedge_expansion_perm_invariant {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K)
    (σ : Equiv.Perm (Fin p)) :
    ∑ j : Fin p → Fin n, (Equiv.Perm.sign σ • ∏ i, D (j (σ i)) (τ i)) • wedgeD2 L p (z ∘ j) =
      ∑ j : Fin p → Fin n, (∏ a, D (j a) (τ a)) • wedgeD2 L p (z ∘ j) := by
  classical
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl (Fin n)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : wedgeD2 L p (z ∘ (Equiv.arrowCongr σ (Equiv.refl (Fin n)) j)) =
      Equiv.Perm.sign σ.symm • wedgeD2 L p (z ∘ j) := by
    unfold wedgeD2
    exact (exteriorPower.ιMulti K p (M := Ω[K⁄L])).map_perm
      (fun i => KaehlerDifferential.D L K (z (j i))) σ.symm
  have hj : ∀ i, (Equiv.arrowCongr σ (Equiv.refl (Fin n)) j) (σ i) = j i := by
    intro i; simp [Equiv.arrowCongr_apply]
  simp only [hj]
  rw [hw, Equiv.Perm.sign_symm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem wedge_expand_symmetrized [CharZero K] {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K)
    (τ : Fin p → K)
    (hD : ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)) :
    wedgeD2 L p τ = ∑ j : Fin p → Fin n,
      (jacobianDet7 (D ∘ j) τ / (p.factorial : K)) • wedgeD2 L p (z ∘ j) := by
  classical
  have hp : (p.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)
  have key : ∑ j : Fin p → Fin n, jacobianDet7 (D ∘ j) τ • wedgeD2 L p (z ∘ j) =
      (p.factorial : K) • wedgeD2 L p τ := by
    simp only [jacobianDet7, Matrix.det_apply, Matrix.of_apply, Function.comp_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [wedge_expansion_perm_invariant, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← wedge_expand_in_basis D z τ hD]
    rw [← Nat.cast_smul_eq_nsmul K]
  calc wedgeD2 L p τ = (p.factorial : K)⁻¹ • ((p.factorial : K) • wedgeD2 L p τ) := by
        rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
    _ = _ := by
      rw [← key, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, div_eq_mul_inv, mul_comm]

end pluriform_power_expansion

theorem pluriform_power_expansion : PluriFormJacobianExpansion := by
  unfold PluriFormJacobianExpansion
  intro L K _ _ _ _ n p m D z τ f hD
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  classical
  unfold scaledWedgePower
  rw [pluriform_power_expansion.wedge_expand_symmetrized D z τ hD.2]
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => ⋀[K]^p (Ω[K⁄L]))).map_sum
    (fun (_ : Fin m) (j : Fin p → Fin n) =>
      (jacobianDet7 (D ∘ j) τ / (p.factorial : K)) • wedgeD2 L p (z ∘ j))
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_smul, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_div_assoc]

end ArithmeticCore.PluriformRegularity
