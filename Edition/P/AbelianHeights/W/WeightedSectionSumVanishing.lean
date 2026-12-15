/- Reading edition
Uses character orthogonality over finite groups and phase identities for theta terms to
show weighted section sums vanish whenever all harmonic pairings of the polynomial vanish.
-/

import P.AbelianHeights.T.ThetaSectionSumDefinitions
import P.AbelianHeights.H.HarmonicPairingSeriesExpansion

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.HarmonicSeparation
open MvPolynomial Complex HarmonicPairingExpansion

variable {g M : ℕ}

private def finiteFourierCharacter (N : ℕ) (l : Fin g → ℤ) (b : Fin g → Fin N) : ℂ :=
  exp (2 * Real.pi * I * (∑ j, (l j : ℂ) * ((b j : ℕ) : ℂ)) / N)

private theorem sum_exp_eq_ite_dvd2 {N : ℕ} (hN : N ≠ 0) (l : ℤ) :
    ∑ b : Fin N, exp (2 * Real.pi * I * ((l : ℂ) * ((b : ℕ) : ℂ)) / N) =
      if (N : ℤ) ∣ l then (N : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := exp (2 * Real.pi * I / N) with hZetaAux10
  have h1 : ∀ b : ℕ, exp (2 * Real.pi * I * ((l : ℂ) * b) / N) = (ζ ^ l) ^ b := fun b => by
    rw [hZetaAux10, ← exp_int_mul, ← exp_nat_mul]; congr 1; ring
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range fun b => (ζ ^ l) ^ b]
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd l).2 h]
  · have h2 : (ζ ^ l) ^ N = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one,
        _root_.one_zpow]
    rw [geom_sum_eq (mt (hζ.zpow_eq_one_iff_dvd l).1 h), h2, sub_self, zero_div]

private theorem sum_fourier_character_eq_ite_dvd {N : ℕ} (hN : N ≠ 0) (l : Fin g → ℤ) :
    ∑ b, finiteFourierCharacter N l b = if ∀ j, (N : ℤ) ∣ l j then (N : ℂ) ^ g else 0 := by
  have h : ∀ b : Fin g → Fin N, finiteFourierCharacter N l b =
      ∏ j, exp (2 * Real.pi * I * ((l j : ℂ) * ((b j : ℕ) : ℂ)) / N) := fun b => by
    rw [finiteFourierCharacter, ← Complex.exp_sum, Finset.mul_sum, Finset.sum_div]
  simp only [h]
  rw [← Fintype.prod_sum fun j (b : Fin N) => exp (2 * Real.pi * I * ((l j : ℂ) * ((b : ℕ) : ℂ)) / N)]
  simp only [sum_exp_eq_ite_dvd2 hN]
  split_ifs with h'
  · simp [h']
  · obtain ⟨j, hj⟩ := not_forall.1 h'
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

private def inverseCharacteristicPhase (M : ℕ) (a b : Fin g → Fin M) : ℂ :=
  exp (-(2 * Real.pi * I * ∑ j, ((a j : ℕ) : ℂ) / M * (((b j : ℕ) : ℂ) / M)))

private theorem phase_mul_thetaTerm_shift (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) (a b : Fin g → Fin M) :
    inverseCharacteristicPhase M a b * thetaExpTerm τ (fun j => ((b j : ℕ) : ℂ) / M) (fun j => n j + ((a j : ℕ) : ℝ) / M) =
      thetaExpTerm τ 0 (fun j => n j + ((a j : ℕ) : ℝ) / M) * finiteFourierCharacter M n b := by
  have hs : (fun j => (((n j : ℝ) + ((a j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ (fun j => ((b j : ℕ) : ℂ) / M) =
      ∑ j, ((a j : ℕ) : ℂ) / M * (((b j : ℕ) : ℂ) / M) + (∑ j, (n j : ℂ) * ((b j : ℕ) : ℂ)) / M := by
    simp only [dotProduct]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [inverseCharacteristicPhase, finiteFourierCharacter, thetaExpTerm, dotProduct_zero, mul_zero, add_zero, ← exp_add]
  congr 1
  rw [hs]
  ring

private def weightedThetaPairTerm (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) (a a' : Fin g → Fin M)
    (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  polyAtComplexPoint P (fun j => n.1 j + ((a j : ℕ) : ℝ) / M) (fun j => n.2 j + ((a' j : ℕ) : ℝ) / M) *
    thetaExpTerm τ 0 (fun j => n.1 j + ((a j : ℕ) : ℝ) / M) * thetaExpTerm τ 0 (fun j => n.2 j + ((a' j : ℕ) : ℝ) / M)

private theorem phase_mul_harmonicTerm_eq (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ)
    (a a' b b' : Fin g → Fin M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    inverseCharacteristicPhase M a b * inverseCharacteristicPhase M a' b' * harmonicTerm τ ((a, b), (a', b')) P n =
      weightedThetaPairTerm M τ P a a' n * (finiteFourierCharacter M n.1 b * finiteFourierCharacter M n.2 b') := by
  have h1 := phase_mul_thetaTerm_shift τ n.1 a b
  have h2 := phase_mul_thetaTerm_shift τ n.2 a' b'
  simp only [harmonicTerm, weightedThetaPairTerm, polyAtComplexPoint]
  rw [show ∀ w w' F t t' : ℂ, w * w' * (F * t * t') = F * (w * t) * (w' * t') from
    fun _ _ _ _ _ => by ring, h1, h2]
  ring

theorem weightedSectionSum_vanishes_holds : WeightedSumVanishes := by
  intro g M τ P hM hτ hP a a'
  have hMNeZero : M ≠ 0 := hM.ne'
  have hS : ∀ b b' : Fin g → Fin M,
      Summable fun n => inverseCharacteristicPhase M a b * inverseCharacteristicPhase M a' b' * harmonicTerm τ ((a, b), (a', b')) P n :=
    fun b b' => (summable_harmonicTerm hτ _ P).mul_left _
  have h0 : ∑' n, ∑ b, ∑ b', inverseCharacteristicPhase M a b * inverseCharacteristicPhase M a' b' * harmonicTerm τ ((a, b), (a', b')) P n = 0 := by
    rw [Summable.tsum_finsetSum fun b _ => summable_sum fun b' _ => hS b b']
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Summable.tsum_finsetSum fun b' _ => hS b b']
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [tsum_mul_left, ← harmonicPairing_eq_tsum, hP, mul_zero]
  set F : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun n => weightedThetaPairTerm M τ P a a' n *
    ((if ∀ j, (M : ℤ) ∣ n.1 j then (M : ℂ) ^ g else 0) * (if ∀ j, (M : ℤ) ∣ n.2 j then (M : ℂ) ^ g else 0))
    with hF
  have h1 : ∀ n, ∑ b, ∑ b', inverseCharacteristicPhase M a b * inverseCharacteristicPhase M a' b' * harmonicTerm τ ((a, b), (a', b')) P n = F n :=
    fun n => by
      simp only [phase_mul_harmonicTerm_eq, hF]
      rw [← sum_fourier_character_eq_ite_dvd hMNeZero n.1, ← sum_fourier_character_eq_ite_dvd hMNeZero n.2, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  let i : (Fin g → ℤ) × (Fin g → ℤ) → (Fin g → ℤ) × (Fin g → ℤ) :=
    fun k => (fun j => (M : ℤ) * k.1 j, fun j => (M : ℤ) * k.2 j)
  have hi : Function.Injective i := fun k k' h => by
    have hMCastNeZero : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hMNeZero
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    exact Prod.ext (funext fun j => mul_left_cancel₀ hMCastNeZero (congrFun e1 j))
      (funext fun j => mul_left_cancel₀ hMCastNeZero (congrFun e2 j))
  have hsupp : Function.support F ⊆ Set.range i := by
    intro n hn
    have hn' := Function.mem_support.1 hn
    have d1 : ∀ j, (M : ℤ) ∣ n.1 j := by
      by_contra h
      exact hn' (by simp only [hF, if_neg h, zero_mul, mul_zero])
    have d2 : ∀ j, (M : ℤ) ∣ n.2 j := by
      by_contra h
      exact hn' (by simp only [hF, if_neg h, mul_zero])
    choose k hk using d1
    choose k' hk' using d2
    exact ⟨(k, k'), Prod.ext (funext fun j => (hk j).symm) (funext fun j => (hk' j).symm)⟩
  have hu : ∀ (k : Fin g → ℤ) (c : Fin g → Fin M),
      (fun j => ((((M : ℤ) * k j : ℤ) : ℝ) + ((c j : ℕ) : ℝ) / M)) = fun j => ((c j : ℕ) : ℝ) / M + M * k j :=
    fun k c => funext fun j => by push_cast; ring
  have h2 : ∀ k, F (i k) = weightedSectionTerm M τ (polyAtComplexPoint P) (fun j => ((a j : ℕ) : ℝ) / M)
      (fun j => ((a' j : ℕ) : ℝ) / M) k * ((M : ℂ) ^ g * (M : ℂ) ^ g) := fun k => by
    have p1 : ∀ j, (M : ℤ) ∣ (i k).1 j := fun j => dvd_mul_right _ _
    have p2 : ∀ j, (M : ℤ) ∣ (i k).2 j := fun j => dvd_mul_right _ _
    simp only [hF, if_pos p1, if_pos p2]
    simp only [i, weightedThetaPairTerm, weightedSectionTerm, hu k.1 a, hu k.2 a']
  have key : weightedThetaSeries3 M τ (polyAtComplexPoint P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) *
      ((M : ℂ) ^ g * (M : ℂ) ^ g) = 0 := by
    rw [weightedThetaSeries3, ← tsum_mul_right, ← tsum_congr h2, hi.tsum_eq hsupp, ← tsum_congr h1, h0]
  have hC : (M : ℂ) ^ g * (M : ℂ) ^ g ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hMNeZero)) (pow_ne_zero _ (Nat.cast_ne_zero.2 hMNeZero))
  exact (mul_eq_zero.1 key).resolve_right hC

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.HarmonicSeparation
