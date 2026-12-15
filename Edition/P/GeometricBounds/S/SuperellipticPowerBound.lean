/- Reading edition
Derives uniform superelliptic point bounds for all exponents from a base bound, scaling
the constant by (d+1)^(1/m) and using monotonicity in the constant.
-/

import P.GeometricBounds.R.RadicalSizeMahlerEstimates
import P.GeometricBounds.B.BinaryFormRootDistanceProduct
import P.GeometricBounds.B.BinaryFormShiftNormalization
import P.GeometricBounds.G.GaloisDifferenceHeightBound
import P.GeometricBounds.I.IntegerPointEstimateReduction
import P.GeometricBounds.C.ComplexRootDistanceBound
import P.GeometricBounds.R.RootSeparationViaNonarchPlaces
import P.GeometricBounds.M.MonicSeparationReduction
import P.GeometricBounds.R.RationalApproximationLowerBound
import P.GeometricBounds.B.BinaryFormRadicalReduction
import P.GeometricBounds.U.UniformAbcToThueBound
import P.GeometricBounds.H.HomogenizedRootTransform
import P.GeometricBounds.N.NonarchimedeanRootBounds
import P.GeometricBounds.D.DiscriminantRootFormula
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.GeometricBounds.D.DifferentIdealDiscriminantBound
import P.GeometricBounds.G.GoodReductionFromMonicIntegrality
import P.GeometricBounds.U.UnramifiedFromSeparatedIntegralRoots
import P.GeometricBounds.R.RootHeightBoundFromValuations
import P.GeometricBounds.T.ThueToSuperellipticHeightBound
import P.AbelianHeights.R.RootDiscriminantBoundAssembly
import P.GeometricBounds.U.UniformArithmeticBoundReductions

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module Polynomial ArithmeticCore.V.Vojta
open ArithmeticModel

namespace derive_superelliptic_powers

theorem mono {d m : ℕ} {ε B B' : ℝ} (h : UniformSuperellipticPointBound d m ε B) (hBLe2 : B ≤ B') :
    UniformSuperellipticPointBound d m ε B' := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  refine (h G L hG hsq hL x z y H hxz hy hV hH).trans ?_
  have hLBound : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hHNonneg : 0 ≤ H := by rw [hH]; exact le_max_of_le_left (abs_nonneg _)
  have ha : 0 ≤ L ^ (2 * d - 3 + 1 / m : ℝ) := Real.rpow_nonneg hLBound _
  have hb : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg hHNonneg hLBound) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBLe2 ha) hb

theorem superelliptic_bound_of_base {d m : ℕ} {ε B : ℝ} (hd : 3 ≤ d) (hm : 0 < m) (hB : BinaryFormRadicalBoundWith d ε B) :
    UniformSuperellipticPointBound d m ε (max B 0 * ((d : ℝ) + 1) ^ (1 / m : ℝ)) := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  have hGNonneg : G ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨s0, hs0⟩ := MvPolynomial.ne_zero_iff.mp hGNonneg
  have hLBound2 : 1 ≤ L := by
    have h := hL s0
    have h' : (1 : ℝ) ≤ |(G.coeff s0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hs0
    linarith
  have hLBound : 0 ≤ L := by linarith
  have hLower2 : 0 < L := by linarith
  have hOneLeH : 1 ≤ H := by
    rw [hH]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := by
        rintro rfl
        subst hx
        exact not_isUnit_zero (isCoprime_zero_left.mp hxz)
      exact le_max_of_le_right (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz)
    · exact le_max_of_le_left (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hx)
  have hHNonneg : 0 ≤ H := by linarith
  have hPositive : 0 < H := by linarith
  have hV0 : MvPolynomial.eval ![x, z] G ≠ 0 := by rw [← hV]; exact pow_ne_zero m hy
  have hHeightBound35 := hB G L hG hsq hL x z H hxz hV0 hH
  have hMemRadical : radical3 (MvPolynomial.eval ![x, z] G) ≤ |(y : ℝ)| := by
    rw [← hV]; exact Curves2.thue_implies_superelliptic_bound.rad_pow_le_abs hy hm
  have hRadNonneg : 0 ≤ radical3 (MvPolynomial.eval ![x, z] G) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hMean : |(y : ℝ)| ^ m ≤ (d + 1) * L * H ^ d := by
    have h := Curves2.thue_implies_superelliptic_bound.abs_eval_binary_form_le hG hL x z
    rw [← hH, ← hV, Int.cast_pow, abs_pow] at h
    exact h
  have hyAux : |(y : ℝ)| ≤ (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) := by
    have hm0 : m ≠ 0 := hm.ne'
    calc |(y : ℝ)| = (|(y : ℝ)| ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (abs_nonneg _) hm0).symm
      _ ≤ (((d : ℝ) + 1) * L * H ^ d) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hMean (by positivity)
      _ = _ := by rw [one_div]
  have hK : (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) =
      ((d : ℝ) + 1) ^ (1 / m : ℝ) * L ^ (1 / m : ℝ) * H ^ ((d : ℝ) / m) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) hLBound) (pow_nonneg hHNonneg _),
      Real.mul_rpow (by positivity) hLBound, ← Real.rpow_natCast H d, ← Real.rpow_mul hHNonneg,
      mul_one_div]
  have hP : 0 ≤ L ^ (2 * d - 3) * (H * L) ^ ε :=
    mul_nonneg (pow_nonneg hLBound _) (Real.rpow_nonneg (mul_nonneg hHNonneg hLBound) _)
  have h1 : B * radical3 (MvPolynomial.eval ![x, z] G) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) :=
    mul_le_mul (le_max_left _ _) (hMemRadical.trans hyAux) hRadNonneg (le_max_right _ _)
  have hMainBound : H ^ (d - 2) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by
    calc H ^ (d - 2) ≤ B * radical3 (MvPolynomial.eval ![x, z] G) * L ^ (2 * d - 3) * (H * L) ^ ε :=
          hHeightBound35
      _ = B * radical3 (MvPolynomial.eval ![x, z] G) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP
  have hHLocal : H ^ (d - 2) = H ^ ((d : ℝ) - 2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ d)]
    norm_num
  have haAux2 : L ^ (2 * d - 3) = L ^ (2 * (d : ℝ) - 3) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ 2 * d)]
    push_cast
    ring_nf
  rw [hHLocal, haAux2, hK] at hMainBound
  rw [Real.rpow_sub hPositive, Real.rpow_add hLower2, div_le_iff₀ (Real.rpow_pos_of_pos hPositive _)]
  refine hMainBound.trans (le_of_eq ?_)
  ring

theorem le_iterate_growth6 {G : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Good G) : ∀ n b, b ≤ G^[n] b := by
  have hlt : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  intro n
  induction n with
  | zero => intro b; exact le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply]
    exact (hlt b).trans (ih (G b))

theorem growth_mul_succ_le_iterate_ninety_nine {G : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Good G) (g : ℕ) :
    G g * (g + 1) ≤ G^[99] g := by
  have hg : g + 1 ≤ G g := (Nat.succ_le_succ (Nat.le_succ g)).trans
    ((Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g))
  have h2 : G g * G g ≤ G (G g) := by
    calc G g * G g = G g ^ 2 := (sq _).symm
      _ ≤ (G g + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have hIterate2 : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  calc G g * (g + 1) ≤ G g * G g := Nat.mul_le_mul_left _ hg
    _ ≤ G (G g) := h2
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := le_iterate_growth6 hG 97 _
    _ = G^[99] g := hIterate2.symm

end derive_superelliptic_powers

theorem derive_superelliptic_powers : ThueBoundToSuperellipticPoints := by
  intro G G' hLift2 hW g d third_joint_of_generation_and_bounds hd m hm
  have key := derive_superelliptic_powers.superelliptic_bound_of_base hd hm (hW g d third_joint_of_generation_and_bounds hd)
  refine derive_superelliptic_powers.mono key ?_
  have hGNonneg : (0 : ℝ) ≤ (G g : ℝ) := Nat.cast_nonneg _
  have hBasicBound : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have hExp : (1 / m : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_one (by linarith)]
    exact this
  have hPowBound8 : ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ (d : ℝ) + 1 := by
    calc ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ ((d : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hBasicBound hExp
      _ = (d : ℝ) + 1 := Real.rpow_one _
  have hEstimate20 : G g * (d + 1) ≤ G' g :=
    (Nat.mul_le_mul_left _ (by omega)).trans
      ((derive_superelliptic_powers.growth_mul_succ_le_iterate_ninety_nine hLift2.1 g).trans (hLift2.2 g))
  have hNormProd : (G g : ℝ) * ((d : ℝ) + 1) ≤ (G' g : ℝ) := by exact_mod_cast hEstimate20
  rw [max_eq_left hGNonneg]
  exact (mul_le_mul_of_nonneg_left hPowBound8 hGNonneg).trans hNormProd

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
