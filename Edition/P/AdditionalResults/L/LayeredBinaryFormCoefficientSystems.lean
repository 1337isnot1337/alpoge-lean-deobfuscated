/- Reading edition
Defines layered binary forms built from generator monomials with coefficient families,
proves homogeneity and compatibility with ring maps, and shows cross-proportional families
are scalar multiples of conics.
-/

import P.AdditionalResults.C.ConicParametrizationAndMinorSelection

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.T
open SupplementaryConditions.K
open ArithmeticBackground (Qbar)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (CoordSpace K N)}

theorem exists_scalar_of_cross_relations {σ : K →+* Qbar} (C : ParametrizedPlaneCurve σ m) {G : Fin 3 → ProjPolynomial Qbar 1} (h : ∀ i, (G i).IsHomogeneous m)
    (c : ∀ i j, map σ (C.ι i) * G j = map σ (C.ι j) * G i) : ∃ t : Qbar, ∀ i, G i = MvPolynomial.C t * map σ (C.ι i) := by
  obtain ⟨n, q, hn, hq⟩ := ArithmeticBackground.exists_homogeneous_power_identity _ m (fun i => (C.hom.1 i).map σ) fun y a => C.hTrivialZero y fun i =>
    (eval_map _ _ _).symm.trans (a i)
  have a : ∀ i j, MvPolynomial.X i ^ (n + m) * G j = (∑ l, q i l * G l) * map σ (C.ι j) := fun i j => by
    rw [← hq, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := exists_coordinate_form_ne_zero C 0 0
  obtain ⟨t, ht⟩ := (HomogeneousSelfMap.scale2 Qbar 1 (n + m)).exists_eq_C_mul_of_proportional (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (hn i l).mul (h l)) fun i l => mul_right_cancel₀
      (show map σ (C.ι j) ≠ 0 by simpa using hj) (by rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (n + m) (X_ne_zero 0)) (by
    rw [a, ht, ← mul_assoc, mul_comm _ (MvPolynomial.C t)]; rfl)⟩
theorem map_combinedGeneratorSystem (s : K →+* L) (μ) : map s (combinedGeneratorSystem K N m μ) = combinedGeneratorSystem L N m μ := by unfold combinedGeneratorSystem; split_ifs <;> simp
abbrev LayeredIndex (m : ℕ) : Type := Fin 3 × (Fin 2 → Fin (m + 1))
def combinedForm (c : LayeredIndex m → L) (i : Fin 3) : ProjPolynomial L 1 := ∑ μ, c (i, μ) • combinedGeneratorSystem L 1 m μ
theorem layeredForm_isHomogeneous (c : LayeredIndex m → L) (i) : (combinedForm c i).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun μ _ => (homogeneousSubmodule _ L m).smul_mem _ (monomial_isHomogeneous μ)
theorem map_layeredForm (s : K →+* L) (c : LayeredIndex m → K) (i) : map s (combinedForm c i) = combinedForm (s ∘ c) i := by
  simp [combinedForm, smul_eq_C_mul, map_combinedGeneratorSystem]

end SupplementaryConditions.T
