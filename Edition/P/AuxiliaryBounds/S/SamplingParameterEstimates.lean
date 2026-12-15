/- Reading edition
Proves elementary bounds on error terms, square-root logarithmic radii and degree budgets
for sampling at six points. It then combines a pair-reduction identity with these
estimates to bound a cone distance by a divisor sum plus (6+δ)/l.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
public import P.AuxiliaryBounds.S.SampleShearConfiguration
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace SamplingBounds

theorem error_terms_le_tau {S p a b q₁ modBound : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (hDPos8 : 0 < modBound)
    (ha : a ≤ p / q₁) (hb : b ≤ p / modBound) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (hSecondDenomLower : 4 * p * S ^ 20 ≤ modBound)
    (hQLarge3 : modBound * S ^ 40 ≤ q₁) : a + b + 12 * modBound / q₁ ≤ tau2 S := by
  have hS1 : 1 ≤ S := by linarith
  set T : ℝ := S ^ 20 with hT
  have hFortyEightLeT : 48 ≤ T := by
    have : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
    linarith
  have hTPos : 0 < T := by linarith
  have hPowFortyEq : S ^ 40 = T * T := by rw [hT]; ring
  have hPowSixtyEq : S ^ 60 = T * T * T := by rw [hT]; ring
  have hQOnePos : 0 < q₁ := by
    have : 0 < modBound * S ^ 40 := by rw [hPowFortyEq]; positivity
    linarith
  have e1 : p / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ hQOnePos (by positivity)]
    rw [hPowSixtyEq] at hq₁
    nlinarith [mul_nonneg hp hTPos.le, mul_nonneg (mul_nonneg hp hTPos.le) hTPos.le]
  have e2 : p / modBound ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ hDPos8 (by positivity)]
    linarith
  have hRatioLeQuarterInvT : 12 * modBound / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ hQOnePos (by positivity)]
    rw [hPowFortyEq] at hQLarge3
    nlinarith [mul_nonneg hDPos8.le hTPos.le]
  have hScaleEqInvT : tau2 S = 1 / T := by
    unfold tau2
    rw [inv_pow, hT, one_div]
  rw [hScaleEqInvT]
  have hQuarterInvTEq : 1 / (4 * T) = 1 / 4 * (1 / T) := (one_div_mul_one_div 4 T).symm
  have hInvTPos : 0 < 1 / T := by positivity
  linarith

theorem sqrt_log_radius_bounds {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (hLogSLe : Real.log S ≤ L) :
    0 ≤ 20 * √L * √(1 + Real.log (√L * S)) + 2 ∧ 20 * √L * √(1 + Real.log (√L * S)) + 2 ≤ 41 * L := by
  have hLPos11 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr hLPos11
  have hOneLeSqrtL : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have hSqrtLLeL : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hLogSqrtLMulS : Real.log (√L * S) = Real.log √L + Real.log S := Real.log_mul hsL.ne' (by linarith)
  have hLogSqrtLLeL : Real.log √L ≤ L := (Real.log_le_sub_one_of_pos hsL).trans (by linarith)
  have h0 : 0 ≤ Real.log (√L * S) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hOneLeSqrtL hS)
  have hLogSumLeThreeL : 1 + Real.log (√L * S) ≤ 3 * L := by linarith
  have key : √L * √(1 + Real.log (√L * S)) ≤ 2 * L := by
    rw [← Real.sqrt_mul hLPos11.le]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨by positivity, ?_⟩
  have e : 20 * √L * √(1 + Real.log (√L * S)) = 20 * (√L * √(1 + Real.log (√L * S))) := by ring
  rw [e]
  linarith

theorem weighted_sum_le_pow_succ {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (hLogLe38 : Real.log l ≤ L)
    (hSizePos2 : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have hlPos2 : 0 < l := by linarith
  have hLPos11 : 0 < L := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hlPos2.le), inv_mul_le_iff₀ hlPos2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set T : ℝ := l * R + 3 with hT
  have hThreeLeT : 3 ≤ T := by have : 0 ≤ l * R := mul_nonneg hlPos2.le hSizePos2; linarith
  have hTUpper : T ≤ 42 * (l * L) := by
    have h1 : l * R ≤ l * (41 * L) := mul_le_mul_of_nonneg_left hR hlPos2.le
    have h2 : 4 ≤ l * L := by nlinarith
    linarith
  have hPowElevenLower : (1512 : ℝ) ≤ L ^ 11 := by
    have : (2 : ℝ) ^ 11 ≤ L ^ 11 := pow_le_pow_left₀ (by norm_num) hL 11
    norm_num at this ⊢; linarith
  have hLogLLeL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hLPos11).trans (by linarith)
  have hScaledTLePowMul : 2 * 6 * (3 * T) ≤ L ^ 11 * l * L := by
    have h1 : 2 * 6 * (3 * T) ≤ 1512 * (l * L) := by linarith
    have h2 : 1512 * (l * L) ≤ L ^ 11 * (l * L) := mul_le_mul_of_nonneg_right hPowElevenLower (by positivity)
    linarith
  have hLogScaledTUpper : Real.log (2 * 6 * (3 * T)) ≤ 13 * L := by
    have h1 := Real.log_le_log (by positivity) hScaledTLePowMul
    rw [Real.log_mul (by positivity) hLPos11.ne', Real.log_mul (by positivity) hlPos2.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have hLogScaledTNonneg : 0 ≤ Real.log (2 * 6 * (3 * T)) := Real.log_nonneg (by linarith)
  have hsq : (3 * T) ^ 2 ≤ (126 * (l * L)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hX : 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T)) ≤ 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by
    have := mul_le_mul hsq hLogScaledTUpper hLogScaledTNonneg (by positivity)
    nlinarith
  set M : ℝ := L ^ c₀ with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith)
  have hK : (2 : ℝ) ^ 37 ≤ L ^ 37 := pow_le_pow_left₀ (by norm_num) hL 37
  have hC : 8 ≤ L ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    norm_num at this; linarith
  have hsplit : L ^ (c₀ + 40) = M * L ^ 37 * L ^ 3 := by rw [hM, ← pow_add, ← pow_add]
  have hCubeEq : L * L * L = L ^ 3 := by ring
  have key : 3 * M + 825552000 * L ^ 3 ≤ M * L ^ 37 * L ^ 3 := by
    have h1 : M * L ^ 3 * 2 ^ 37 ≤ M * L ^ 3 * L ^ 37 :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h2 : M ≤ M * L ^ 3 := by nlinarith
    have h3 : L ^ 3 ≤ M * L ^ 3 := by nlinarith
    nlinarith
  have hScaleAux24 : 0 ≤ l * l := by positivity
  calc (3 : ℝ) * (l * (l * M)) + 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T))
      ≤ 3 * (l * (l * M)) + 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by linarith
    _ = (l * l) * (3 * M + 825552000 * L ^ 3) := by rw [← hCubeEq]; ring
    _ ≤ (l * l) * (M * L ^ 37 * L ^ 3) := mul_le_mul_of_nonneg_left key hScaleAux24
    _ = l * (l * L ^ (c₀ + 40)) := by rw [hsplit]; ring

theorem scaled_radius_le_pow_seven {S L l R : ℝ} (hS : 100 ≤ S) (hLLeS2 : L ≤ S) (hl : 1 ≤ l) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3) + 2 * ((3 : ℕ) : ℝ)) ≤ S ^ 7 := by
  have hlPos2 : 0 < l := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hlPos2.le), inv_mul_le_iff₀ hlPos2]
  push_cast
  have hPowSixLower : 138 ≤ S ^ 6 := by
    have : (100 : ℝ) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by norm_num) hS 6
    norm_num at this; linarith
  have hMulSLePowSeven : 138 * S ≤ S ^ 7 := by
    have : S ^ 7 = S ^ 6 * S := by ring
    rw [this]; nlinarith
  have h1 : l * R ≤ l * (41 * S) := mul_le_mul_of_nonneg_left (by linarith) hlPos2.le
  have h2 : l * (138 * S) ≤ l * S ^ 7 := mul_le_mul_of_nonneg_left hMulSLePowSeven hlPos2.le
  nlinarith

open Classical in
theorem cone_pair_reduction_bound (w : Setup2) {P : Nat.Primes} (hSevenLeP3 : 7 ≤ (P : ℕ)) {l : ℝ} (hScaleAux24 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (hUMeasurable : Measurable U) (hUnitNondegenerate : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (hFLeThree : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (hPairBound14 : ∀ e₁ e₂ : SampleDomain → ZMod (P : ℕ), Uniform2 (pair2 e₁ e₂) →
      hDataZ (P : ℕ) (fun i => ((interpolationNodes i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.digitCone P U fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : SampleDomain → ZMod ((P : ℕ) ^ 1)} (hE : Uniform2 (pair2 E₆ E')) {y : Fin 3 → w.A.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.A.restrictValue P (y v)) (w.coneSum2 P 1 (fun (_ : Unit) => singleLayerProfile U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - interpolationNodes v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {fieldElem : w.A.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (algClosureZMod P), Function.Injective nd →
      (∀ v, evalFirstRow (ShearApproximation2.shearMatrix5 (interpolationNodes v)) (LocalModels.point2 (nd v)) = 0) → ∀ s : OnePoint (algClosureZMod P), s ∉ Set.range nd →
      (LocalModels.point2 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : algClosureZMod P) = (LocalModels.point2 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : algClosureZMod P) →
      ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F,
        dist (w.A.restrictValue P fieldElem) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.A.restrictValue P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).mean2|) :
    dist (w.A.restrictValue P (l⁻¹.toNNReal • fieldElem))
        (w.coneSum2 P 1 (Sum.elim (fun (_ : Unit) => singleLayerProfile f) (fun (_ : Unit) => singleLayerProfile g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlPos2 : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have hSlotEq : ∀ x : ZMod ((P : ℕ) ^ 1), slotCompression (P : ℕ) 0 x = χ x := by
    intro x
    rw [slot_compression_zero_eq_cast2 (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : SampleDomain → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : SampleDomain → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have hPairNondeg : Uniform2 (pair2 e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (uniform_fibers_equiv g)
  have hSlotShift : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      slotCompression (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [hSlotEq]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have hSlotSix : ∀ ω, slotCompression (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [hSlotEq]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, slotCompression (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [hSlotEq]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have hShiftNondeg : ∀ c : ZMod ((P : ℕ) ^ 1), Uniform2 fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := ShearApproximation2.nondegenerate_add_mul2 hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, interpolationNodes v ≤ 6 := by
    intro v; fin_cases v <;> simp [interpolationNodes]
  have hTripleCond : ∀ v : Fin 3, w.coneSum2 P 1 (fun (_ : Unit) => singleLayerProfile U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - interpolationNodes v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.digitCone P U (fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [Setup2.multiSum_unit, Setup2.cone_singleLayer_eq_weightedSupport w hSevenLeP3 hUMeasurable ⟨1, hUnitNondegenerate⟩ (hShiftNondeg _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact hSlotShift _ (hn3 v) ω
  have hFLeThree2 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast hFLeThree μ
  have hGLeThree : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.coneSum2 P 1 (Sum.elim (fun (_ : Unit) => singleLayerProfile f) (fun (_ : Unit) => singleLayerProfile g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [Setup2.multiSum_sum_unit_unit]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Setup2.cone_singleLayer_eq_weightedSupport w hSevenLeP3 hfm ⟨3, hFLeThree2⟩ (Uniform2.of_pair_left hE),
      Setup2.cone_singleLayer_eq_weightedSupport w hSevenLeP3 hgm ⟨3, hGLeThree⟩ (hShiftNondeg 4)]
    have hCompSix : (slotCompression (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext hSlotSix
    have hCompTwo : (slotCompression (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [hCompSix, hCompTwo]
  set nd : Fin 3 → OnePoint (algClosureZMod P) := fun v => ((((interpolationNodes v : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) with hnd
  set scaledSupports : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.digitCone P U fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω with hCover18
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (injective_cast_interpolation_nodes hSevenLeP3)
  set z : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun x => scaledSupports (Function.invFun nd x) with hzDef
  have hZEq : ∀ v, z (nd v) = scaledSupports v := by
    intro v
    show scaledSupports (Function.invFun nd (nd v)) = scaledSupports v
    rw [Function.leftInverse_invFun hinj v]
  have hGradedEvalZero : ∀ v, evalFirstRow (ShearApproximation2.shearMatrix5 (interpolationNodes v)) (LocalModels.point2 (nd v)) = 0 := by
    intro v
    simp [evalFirstRow, ShearApproximation2.shearMatrix5, LocalModels.point2, hnd]
  have hSixNotMem : (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) ∉ Set.range nd := by
    rintro ⟨v, hEq2⟩
    have h1 : (((interpolationNodes v : ℕ) : ℤ) : algClosureZMod P) = ((6 : ℤ) : algClosureZMod P) := OnePoint.coe_injective hEq2
    have h3 : (((6 - ((interpolationNodes v : ℕ) : ℤ)) : ℤ) : algClosureZMod P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (algClosureZMod P) (P : ℕ)] at h3
    have hDegLeThree : interpolationNodes v ≤ 3 := by fin_cases v <;> simp [interpolationNodes]
    have hpos : (0 : ℤ) < 6 - ((interpolationNodes v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast hSevenLeP3
    omega
  have hSixEval : (LocalModels.point2 (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : algClosureZMod P) =
      (LocalModels.point2 (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : algClosureZMod P) := by
    simp [LocalModels.point2]
  have hApplied := hF nd hinj hGradedEvalZero _ hSixNotMem hSixEval z
  have hinf : supportFiberLimit (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      l.toNNReal • (w.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, ShearApproximation2.interpolation_sample_eq P scaledSupports z hZEq]
    exact hPairBound14 e₁ e₂ hPairNondeg
  rw [hinf] at hApplied
  have hsum : ∑ v, dist (w.A.restrictValue P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hZEq]
    simp only [hCover18]
    rw [← hTripleCond v, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, Real.coe_toNNReal _ hlPos2.le]
    exact mul_le_mul_of_nonneg_left (hy v) hlPos2.le
  have hSumZero : ∑ v, (z (nd v)).mean2 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hZEq]
    simp only [hCover18]
    rw [← hTripleCond v, Filtration2.degree_smul,
      w.cone_sum_first_moment_zero P hSevenLeP3 (fun _ => isDecreasingProfile_singleLayer hUMeasurable ⟨1, hUnitNondegenerate⟩) (ShearApproximation2.nondegenerate_const_index (hShiftNondeg _)), mul_zero]
  rw [hSumZero, abs_zero, add_zero] at hApplied
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr hlPos2.le), inv_mul_cancel₀ hlPos2.ne', Real.toNNReal_one]
  have hSupportSumEq : w.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, hSupportSumEq, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ hlPos2.le]
  have key : dist (w.A.restrictValue P fieldElem) (l.toNNReal • (w.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have hTwoMulThree : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.A.restrictValue P fieldElem) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hlPos2.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end SamplingBounds

end ZeroEstimates
