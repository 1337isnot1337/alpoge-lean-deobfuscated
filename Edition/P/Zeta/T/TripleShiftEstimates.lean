/- Reading edition
Expands squared distance via norms and Gram pairing and proves power inequalities in T.
Splits nondegenerate triples into independent parts and bounds squared distances of triply
shifted lifts by T^(−3/4) error.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
import P.Zeta.B.BasicNormBounds
import P.ZeroEstimates.W.WeightPairingNormEstimates
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.DigitLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

namespace TripleShift

variable {w : ZeroEstimates.Setup2}

theorem dist_sq_eq_norm_sq_sub_inner (x y : w.A.M.F) : dist x y ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 - 2 * pairing2 x y := by
  unfold pairing2
  ring

theorem le_rpow_of_le_hundred_thousand (sc : InfiniteDepthScaling) (hT : isAdmissible2 sc) {r c : ℝ} (hr : 1 / 1000 ≤ r) (hc : c ≤ 10 ^ 5) :
    c ≤ sc.T ^ r := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hTenPowRoot : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    have e1 : ((10 : ℝ) ^ 5000) = ((10 : ℝ) ^ 5) ^ 1000 := by rw [← pow_mul]
    have e2 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e1, e2, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  calc c ≤ 10 ^ 5 := hc
    _ = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := hTenPowRoot.symm
    _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    _ ≤ sc.T ^ r := Real.rpow_le_rpow_of_exponent_le hOneLeT5 hr

theorem const_mul_pow_le_three_quarter (sc : InfiniteDepthScaling) (hT : isAdmissible2 sc) {c : ℝ} (hc : c ≤ 10 ^ 5) :
    c * sc.T ^ (-(999 / 1000 : ℝ)) ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have hsplit : sc.T ^ (-(3 / 4 : ℝ)) = sc.T ^ (-(999 / 1000 : ℝ)) * sc.T ^ (249 / 1000 : ℝ) := by
    rw [← Real.rpow_add hTPos4]
    norm_num
  rw [hsplit, mul_comm c]
  exact mul_le_mul_of_nonneg_left (le_rpow_of_le_hundred_thousand sc hT (by norm_num) hc) (Real.rpow_nonneg hTPos4.le _)

theorem e_mul_T_le_pow (sc : InfiniteDepthScaling) (hT : isAdmissible2 sc) : sc.e * sc.T ≤ sc.T ^ (-(999 / 1000 : ℝ)) := by
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  calc sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right hT.2.2 hTPos4.le
    _ = sc.T ^ (-19 : ℝ) := by
      rw [← Real.rpow_add_one hTPos4.ne']
      norm_num
    _ ≤ sc.T ^ (-(999 / 1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)

theorem pow_thousandth_div_T_eq (sc : InfiniteDepthScaling) (hT : isAdmissible2 sc) :
    sc.T ^ (1 / 1000 : ℝ) / sc.T = sc.T ^ (-(999 / 1000 : ℝ)) := by
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hTPos4]
  norm_num

theorem pow_thousandth_le_half_T (sc : InfiniteDepthScaling) (hT : isAdmissible2 sc) : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have h2 : (2 : ℝ) ≤ sc.T ^ (999 / 1000 : ℝ) := le_rpow_of_le_hundred_thousand sc hT (by norm_num) (by norm_num)
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add hTPos4]
    norm_num
  have hp : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos4.le _
  nlinarith

variable {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q']

theorem nondegenerate_and_indep_of_prod {W : SampleDomain → ZMod Q'} {B : SampleDomain → ZMod Q} {X : SampleDomain → ZMod q}
    (h : Uniform2 fun o => (W o, (B o, X o))) :
    Uniform2 W ∧ Uniform2 B ∧ Uniform2 X ∧ Uniform2 (fun o => (B o, X o)) ∧ Indep W (fun o => (B o, X o)) ∧
      Indep X B := by
  have hBX : Uniform2 (pair2 B X) := Uniform2.snd (E := W) (E' := pair2 B X) h
  exact ⟨Uniform2.toPaired (E := W) (E' := pair2 B X) h, Uniform2.toPaired hBX, Uniform2.snd hBX, hBX,
    Uniform2.linear_independent_of_cover (E := W) (E' := pair2 B X) h, (Uniform2.linear_independent_of_cover hBX).symm⟩

theorem nondegenerate_add_indep {W : SampleDomain → ZMod Q'} {B : SampleDomain → ZMod Q} {X : SampleDomain → ZMod q}
    (h : Uniform2 fun o => (W o, (B o, X o))) (k : ZMod Q × ZMod q → ZMod Q') :
    Uniform2 (fun o => W o + k (B o, X o)) ∧ Indep (fun o => W o + k (B o, X o)) B := by
  obtain ⟨hW, -, -, -, hi, -⟩ := nondegenerate_and_indep_of_prod h
  have hs := Indep.shearMatrix hW hi fun z => Equiv.addRight (k z)
  exact ⟨hs.1, hs.2.mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h⟩

end TripleShift

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem dist_sq_triple_shift_le (hALeG : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc) (ballData : w.VanishingWeights sc Q a) (hVanishG : w.VanishingWeights sc Q g)
    (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (hLogQLe7 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hWeights8 : w.VanishingWeights sc Q' a)
    {ζ : CellStableFamily w sc q a} (hζ : CellApproximationBounds ζ) {W : SampleDomain → ZMod Q'} {B : SampleDomain → ZMod Q} {X : SampleDomain → ZMod q}
    (hNondeg28 : Uniform2 fun o => (W o, (B o, X o))) :
    dist (hWeights8.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q'))) (hVanishG.Y B) ^ 2 ≤
      dist (ballData.Y (fun o => B o + ((X o).val : ZMod Q))) (hVanishG.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, hBX, -, hXB⟩ := TripleShift.nondegenerate_and_indep_of_prod hNondeg28
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, hFix14⟩ := TripleShift.nondegenerate_add_indep hNondeg28
    fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q') + (z.1.val : ZMod Q'))
  dsimp only at hV hFix14
  simp only [← add_assoc] at hV hFix14
  have hS : Uniform2 fun o => B o + ((X o).val : ZMod Q) :=
    (Indep.shearMatrix hB (Uniform2.linear_independent_of_cover hBX) fun x : ZMod q => Equiv.addRight ((x.val : ZMod Q))).1
  set V := fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') with hVDef
  set S := fun o => B o + ((X o).val : ZMod Q) with hSEq3
  set F := partitionValue w.A.toEquivariantModel B with hF
  have h0 : pairing2 (hWeights8.Y V) (hVanishG.Y B) = 0 :=
    gram_eq_zero_of_indep hFix14 (polar_of_mean_zero_of_dimensionProduct w.A.prod (hWeights8.mean V hV)) (hWeights8.fix V hV) (hVanishG.fix B hB)
  have hn1 := abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w hWeights8 hV)
  have hn2 := abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w ballData hS)
  have hLogQLeHalfT : Real.log Q ≤ sc.T / 2 := hLogQBound4.trans (TripleShift.pow_thousandth_le_half_T sc hT)
  have hTransformEqS : shift2 B (lift2 X) = S := by
    funext o
    simp [shift2, lift2, hSEq3]
  have hc := ζ.cell Q hQ hLogQLeHalfT ballData B X hBX
  rw [hTransformEqS] at hc
  have hYInFixedPolar : InFixedPolar (ζ.Y X) := polar_of_mean_zero_of_dimensionProduct w.A.prod (ζ.mean X hX)
  have hIndepXBProduct := (indep_product_formulas (Z := X) (Z' := B) hXB hYInFixedPolar (x' := 0) (fun p _ => by simp)
    (by rwa [box_zero]) (ζ.fix X hX) (stabilizer_fixed_closed_subcone X).1.zero (partitionElement_fixedByStabilizer hB.1) (hVanishG.fix B hB)).2.1
  rw [zero_box, inner_zero_right2, zero_add] at hIndepXBProduct
  have hsup := inner_box_left_of_compatible (hVanishG.Y B) (ballData.Y S) F
  have hlip := inner_sub_le_norm_mul_dist (hVanishG.Y B) (ballData.Y S ⊞₂ F) (ζ.Y X ⊞₂ F)
  have hg0 := normOf_nonneg (hVanishG.Y B)
  have hYBBound := DigitLift.norm_sq_lift_le hT hVanishG hB
  have hg : norm2 (hVanishG.Y B) ≤ 3 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := TripleShift.le_rpow_of_le_hundred_thousand sc hT le_rfl (by norm_num)
    nlinarith [sq_nonneg (norm2 (hVanishG.Y B) - 1)]
  have hd : norm2 (hVanishG.Y B) * dist (ballData.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by
    calc norm2 (hVanishG.Y B) * dist (ballData.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ norm2 (hVanishG.Y B) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_left hc hg0
      _ ≤ 3 * sc.T ^ (1 / 1000 : ℝ) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by ring
  have c1 := inner_comm (hVanishG.Y B) (ζ.Y X ⊞₂ F)
  have c2 := inner_comm (hVanishG.Y B) F
  have hYSYBComparison := inner_comm (ballData.Y S) (hVanishG.Y B)
  have he := TripleShift.e_mul_T_le_pow sc hT
  have hr := TripleShift.pow_thousandth_div_T_eq sc hT
  have hm := TripleShift.const_mul_pow_le_three_quarter sc hT (c := 206) (by norm_num)
  rw [TripleShift.dist_sq_eq_norm_sq_sub_inner, TripleShift.dist_sq_eq_norm_sq_sub_inner, h0]
  nlinarith

theorem dist_sq_lift_le_approximant (hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q') (hLogQLe7 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : isAdmissible2 sc) (hVanishG : w.VanishingWeights sc Q g) (hWeights8 : w.VanishingWeights sc Q' a) {ζ : CellStableFamily w sc q a}
    (hζ : CellApproximationBounds ζ) {W : SampleDomain → ZMod Q'} {B : SampleDomain → ZMod Q} {X : SampleDomain → ZMod q}
    (hNondeg28 : Uniform2 fun o => (W o, (B o, X o))) :
    dist (hWeights8.Y (fun o => W o + ((X o).val : ZMod Q'))) (hVanishG.Y B) ^ 2 ≤
      dist (ζ.Y X) (hVanishG.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, -, -, hXB⟩ := TripleShift.nondegenerate_and_indep_of_prod hNondeg28
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, hFix14⟩ := TripleShift.nondegenerate_add_indep hNondeg28 fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q'))
  dsimp only at hV hFix14
  set V := fun o => W o + ((X o).val : ZMod Q') with hVDef
  have h0 : pairing2 (hWeights8.Y V) (hVanishG.Y B) = 0 :=
    gram_eq_zero_of_indep hFix14 (polar_of_mean_zero_of_dimensionProduct w.A.prod (hWeights8.mean V hV)) (hWeights8.fix V hV) (hVanishG.fix B hB)
  have h1 : pairing2 (ζ.Y X) (hVanishG.Y B) = 0 :=
    gram_eq_zero_of_indep hXB (polar_of_mean_zero_of_dimensionProduct w.A.prod (ζ.mean X hX)) (ζ.fix X hX) (hVanishG.fix B hB)
  have hn1 := abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w hWeights8 hV)
  have hn2 := abs_le.mp (hζ.norm_sq_eq_weighted_step_sum X hX)
  have hOneLeTRoot : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := TripleShift.le_rpow_of_le_hundred_thousand sc hT le_rfl (by norm_num)
  have hinv : 1 / sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / sc.T := div_le_div_of_nonneg_right hOneLeTRoot hTPos4.le
  have he := TripleShift.e_mul_T_le_pow sc hT
  have hr := TripleShift.pow_thousandth_div_T_eq sc hT
  have hm := TripleShift.const_mul_pow_le_three_quarter sc hT (c := 101) (by norm_num)
  rw [TripleShift.dist_sq_eq_norm_sq_sub_inner, TripleShift.dist_sq_eq_norm_sq_sub_inner, h0, h1]
  nlinarith

end ZetaTheory.PrimePowerApproximation.DigitLift
