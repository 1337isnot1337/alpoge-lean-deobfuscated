/- Reading edition
Let D be M times all factor values. Choose q avoiding D, encode the equations with powers of
q, then choose p avoiding qD. Vanishing at the lifted point descends to the original point.
-/

import P.ExplicitBounds.V.VanishingFromLoweredSystem
import P.PolynomialCriteria.E.ExplicitPrimeSelectionAndRadicalBounds

noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory ArithmeticCore ArithmeticCore.E MvPolynomial

private theorem lifted_card_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a)
    (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (LiftedVar ι φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card (LiftedEqIdx κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ sizeBound k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have hKMulKLePow : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have hKLeSquare : k ≤ k * k := Nat.le_mul_self k
  have hScaledCardLe : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [sizeBound, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem prime_selection_of_coordinate_vanishing (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ)
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k)
    (hF : coordinateVanishingCriterion (LiftedVar ι φ s) (LiftedEqIdx κ φ s) φ n s (sizeBound k) J₀ Q) :
    PrimeSelectionVanishing ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1) := by
  intro J z ρ u g τ γ M hBound hz hρ hu hM hLeJ
  obtain ⟨-, -, -, -, -, hkLtSizeBound, hk⟩ := card_le_sizeBound hι hκ hφ hn hnk hs
  have hC : ConstantTuple2.arithmeticHypotheses s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans hBound
  have hJPos : 0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have hHeightThreshold : (J₀ : ℝ) ≤ fourK k * J := by
    have h : (1 : ℝ) ≤ fourK k := by unfold fourK; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans hBound).trans (le_mul_of_one_le_left hJPos.le h)
  obtain ⟨hτ', hLiftedFactorBounds, hProductNonzero, hProductHeight⟩ := target_exponents_valid hι hκ hφ hn hnk hs hJPos hC hM hLeJ
  obtain ⟨q, hq, hqAvoidsProduct, hqUpper, selectPrimeForLiftedData⟩ := hF (fourK k * J) (factorVar s)
    (fun j f => eval z (u j f)) g (targetExponent n k τ u) (shiftedGamma k γ) (productValue s z u M)
    hHeightThreshold hτ' hLiftedFactorBounds hProductNonzero hProductHeight
  obtain ⟨p, hp, hpAvoidsQProduct, hkp, vanishesOnAllRepresentatives⟩ := selectPrimeForLiftedData (numeratorValue n k q J z u)
    (exponentValue n k q J τ z u) (loweredSystem n k τ ρ u)
    (fun l => coordinate_height_estimates hι hκ hφ hn hnk hs hJ' le_rfl hC hq hqUpper l)
    (fun i => loweredSystem_valid hι hκ hφ hn hnk hs hJ' le_rfl hC hq hqUpper i)
    (fun j hj f => numerator_at_factorVar z u hj f)
  refine ⟨p, hp, fun hd => hpAvoidsQProduct (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    hkLtSizeBound.trans hkp, ?_⟩
  exact vanishing_of_lowered hι hκ hφ hn hnk hs hJPos hC p (fun h => hpAvoidsQProduct (dvd_mul_of_dvd_left h _))
    vanishesOnAllRepresentatives

theorem transfer_to_prime_selection : AbcCriteria.PrimeSelectionOfNullVanishing := by
  intro B hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', hLiftedCardLeSize⟩ := lifted_card_bounds (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    card_le_sizeBound (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  have h : B ((4 * s + 2) * a) s n (sizeBound k) + 1 ≤
      (10 ^ 4 * k ^ 8 * (B ((4 * s + 2) * a) s n (sizeBound k) + 1)) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  exact (prime_selection_of_coordinate_vanishing ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
    (hF _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) hLiftedCardLeSize hn hn' hs')).mono
    (max_le ((Nat.le_succ _).trans h) le_rfl) h

end ArithBounds.WeightedHomogenization
