/- Reading edition
Bounds theta-related cardinalities and parameters by the 99th iterate of a growth
function, then combines them to prove the uniformity reduction for gradient determinants
and harmonic products.
-/

import P.AbelianHeights.H.HarmonicProductFourierBounds
import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.UniformityReduction

open MvPolynomial Matrix ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.VectorFiltrationSystem PeriodLatticeRealization HeightConstants Transcendence.K ArithmeticCore.V.Vojta
open scoped Nat

variable {g M s D : ℕ}

section OrderedLevels
variable {G : ℕ → ℕ} {b : ℕ}

private theorem add_le' (h : Good G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  h.val_add_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem mul_le' (h : Good G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  h.val_prod_le_add (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem pow_le_iterate (h : Good G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  h.twice_pow_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem genus_bounds_le_iterate_99 (h : Good G) (hg : g ≤ b) (hM : M ≤ b) :
    (M ^ g * M ^ g) ^ g ≤ G^[99] b ∧ thetaDeterminantSizeBound g ≤ G^[99] b ∧
      g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have hMPos10 : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.thousand_le_iterate b)
  have hσ := (card_sym2_le_sq g).trans (mul_le' h hg0 hg0)
  have hMg := pow_le_iterate h hMPos10 hg0
  have hK := mul_le' h (hc 4 (by norm_num)) (h.factorial_le_growth (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := pow_le_iterate h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have ha := pow_le_iterate h (mul_le' h hMg hMg) hg0
  have hb : thetaDeterminantSizeBound g ≤ _ := add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num))
    (mul_le' h (hc 2 (by norm_num)) hg0)) hσ)) (h.factorial_le_growth hg0)
  have hd := mul_le' h (h.factorial_le_growth hg0) (pow_le_iterate h (mul_le' h hMPos10 h12) hg0)
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

theorem stage_bounds_le_iterate_99 (h : Good G) (hg : g ≤ b) (hM : M ≤ b) (hs : s ≤ b) (hD : D ≤ b) :
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D ≤ G^[99] b ∧
      s * (thetaDerivativeSizeBound g D + Fintype.card (Sym2 (Fin g))) ≤ G^[99] b ∧
      ((g + 1) ^ D * ((g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
        (2 ^ D * ((M * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2))) ^ s ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have hMPos10 : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hs0 : s ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hs
  have hD0 : D ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hD
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.thousand_le_iterate b)
  have hσ := (card_sym2_le_sq g).trans (mul_le' h hg0 hg0)
  have hMg := pow_le_iterate h hMPos10 hg0
  have hMulBound := mul_le' h hMg hMg
  have hK := mul_le' h (hc 4 (by norm_num)) (h.factorial_le_growth (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := pow_le_iterate h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have hGLeIter : thetaDeterminantSizeBound g ≤ G^[7] b := by
    exact add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num)) (mul_le' h (hc 2 (by norm_num)) hg0))
      hσ)) (h.factorial_le_growth hg0)
  have hg1 := add_le' h hg0 (hc 1 (by norm_num))
  have hProdBound := mul_le' h (h.factorial_le_growth hg0) (pow_le_iterate h (mul_le' h hMPos10 h12) hg0)
  have ha := mul_le' h (pow_le_iterate h (mul_le' h hMulBound hMulBound) hs0) (pow_le_iterate h (mul_le' h (mul_le' h hs0
    (pow_le_iterate h hMulBound hg0)) hg0) hD0)
  have hf : thetaDerivativeSizeBound g D ≤ _ := add_le' h (add_le' h (add_le' h (mul_le' h hD0 (add_le' h hGLeIter hσ))
      (add_le' h (add_le' h (mul_le' h (hc 2 (by norm_num)) (add_le' h hD0 (mul_le' h (hc 2 (by norm_num)) hg0))) hσ)
        (h.two_pow_le_growth hD0))) hσ) (pow_le_iterate h hg1 hD0)
  have hb := mul_le' h hs0 (add_le' h hf hσ)
  have hd := pow_le_iterate h (mul_le' h (pow_le_iterate h hg1 hD0) (mul_le' h (pow_le_iterate h hProdBound hD0)
      (mul_le' h (h.two_pow_le_growth hD0) (pow_le_iterate h (mul_le' h (pow_le_iterate h (add_le' h (mul_le' h hMPos10 hD0)
        (hc 1 (by norm_num))) hD0) h12) (hc 2 (by norm_num)))))) hs0
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

end OrderedLevels

theorem card_even_char_tuples_le : Fintype.card (Fin g → EvenChar g M) ≤ (M ^ g * M ^ g) ^ g := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left ((Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])) g

theorem card_stage_config_le : Fintype.card ((Fin s → ThetaCharacteristic g M × ThetaCharacteristic g M) ×
    (Fin D → Fin s × (Fin g → EvenChar g M) × Fin g)) ≤
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D := by
  have hE : Nat.card (EvenChar g M) ≤ M ^ g * M ^ g := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])
  rw [← Nat.card_eq_fintype_card]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [show s * (M ^ g * M ^ g) ^ g * g = s * ((M ^ g * M ^ g) ^ g * g) by ring]
  gcongr

theorem pow_mul_gradientDet_eq_det (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → EvenChar g M) :
    (M : ℂ) ^ g * gradientDet M τ E = (of fun i k => (M : ℂ) * thetaGradient2 τ (E i) k).det := by
  have e : (of fun i k => (M : ℂ) * thetaGradient2 τ (E i) k) = (M : ℂ) • of fun i k => thetaGradient2 τ (E i) k := by
    ext i k
    rfl
  rw [e, det_smul, Fintype.card_fin]
  rfl

theorem gradientDet_approx_uniform {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    ScaledFourierBounds M (gradientDet (g := g) M) (M ^ g) (G' (g + M)) := by
  obtain ⟨h1, h2, h3⟩ := genus_bounds_le_iterate_99 hG.1 (b := g + M) (Nat.le_add_right g M) (Nat.le_add_left M g)
  refine ⟨pow_pos hM g, ?_, fun E => ?_, fun Ω _ hPos22 E => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (card_even_char_tuples_le.trans (h1.trans (hG.2 _)))
  · have h := HasBoundedFourierExpansion.det (H := {ξ | CellAssignment (periodMatrixOfCoords M ξ)}) (A := 1 + 2 * g)
      (F := fun ξ => of fun i k => (M : ℂ) * thetaGradient2 (periodMatrixOfCoords M ξ) (E i) k) fun i k => gradient_bounded_fourier (E i) k
    rw [Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ _ => ?_
    rw [Nat.cast_pow, pow_mul_gradientDet_eq_det]
  · rw [Nat.cast_pow, pow_mul_gradientDet_eq_det]
    refine (norm_det_le_factorial_mul_pow5 _ fun i k => norm_gradient_le (K := 4 * (g + 1)!) (by positivity) hPos22 _ _).trans ?_
    exact_mod_cast h3.trans (hG.2 _)

theorem harmonicProduct_approx_uniform (hH : HarmonicPairingExpansion) {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    ScaledFourierBounds M (fun τ => harmonicProduct (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D))
      (G' (g + M + s + D)) := by
  obtain ⟨h1, h2, h3⟩ := stage_bounds_le_iterate_99 hG.1 (g := g) (M := M) (s := s) (D := D) (b := g + M + s + D) (by omega) (by omega) (by omega) (by omega)
  refine ⟨pow_pos hM _, ?_, fun q => ?_, fun Ω hOmegaSpec hPos22 q => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (card_stage_config_le.trans (h1.trans (hG.2 _)))
  · have h := HasBoundedFourierExpansion.abelianProd (H := {ξ | CellAssignment (periodMatrixOfCoords M ξ)}) (s := Finset.univ) fun j _ => slotFactor_bounded_fourier q j
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ hξ => ?_
    rw [Nat.cast_pow, scaled_harmonicProduct_eq_prod hH hξ]
  · rw [Nat.cast_pow, scaled_harmonicProduct_eq_prod hH hOmegaSpec, norm_prod]
    calc ∏ j, ‖slotFactor q j Ω‖ ≤ ∏ _j : Fin s, ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
          (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2)) := by
          gcongr with j
          exact norm_slotFactor_le hM (by positivity) (by exact_mod_cast hPos22) q j
      _ ≤ _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h3.trans (hG.2 _)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.UniformityReduction

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.UniformityReduction

theorem uniformity_reduction : UniformityReduction := fun hH _ _ hG _ _ hM =>
  ⟨gradientDet_approx_uniform hG hM, fun _ _ => harmonicProduct_approx_uniform hH hG hM⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
