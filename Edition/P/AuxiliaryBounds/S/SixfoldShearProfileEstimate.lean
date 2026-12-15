/- Reading edition
Bounds an evaluated pair profile built from sheared combinations of residue maps by summed
defects plus (6 + δ)/l, under measurability and boundedness hypotheses on the profiles.
-/

module
public import P.AuxiliaryBounds.S.SamplingParameterEstimates
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.H.HeightBoundsForProjectiveJets

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SamplingBounds

open Classical in
theorem cone_pair_reduction_bound (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (hSevenLeP3 : 7 ≤ (P : ℕ)) {l : ℝ} (hScaleAux24 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (hUMeasurable : Measurable U) (hUnitNondegenerate : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (hFLeThree : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (hPairBound14 : ∀ e₁ e₂ : SampleDomain → ZMod (P : ℕ), Uniform2 (pair2 e₁ e₂) →
      hDataZ (P : ℕ) (fun i => ((interpolationNodes i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.toBase5.digitCone P U fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.toBase5.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.toBase5.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : SampleDomain → ZMod ((P : ℕ) ^ 1)} (hE : Uniform2 (pair2 E₆ E')) {y : Fin 3 → w.W.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.reduce2 P (y v)) (w.toBase5.coneSum2 P 1 (fun (_ : Unit) => singleLayerProfile U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - interpolationNodes v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {fieldElem : w.W.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (algClosureZMod P), Function.Injective nd →
      (∀ v, firstRowForm (w.ι P hP) ((ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L)) (LocalModels.point2 (nd v)) = 0) →
      ∀ s : OnePoint (algClosureZMod P), s ∉ Set.range nd →
      (LocalModels.point2 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : algClosureZMod P) = (LocalModels.point2 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : algClosureZMod P) →
      ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F,
        dist (w.reduce2 P fieldElem) (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.reduce2 P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).mean2|) :
    dist (w.reduce2 P (l⁻¹.toNNReal • fieldElem))
        (w.toBase5.coneSum2 P 1 (Sum.elim (fun (_ : Unit) => singleLayerProfile f) (fun (_ : Unit) => singleLayerProfile g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hLPos : 0 < l := by linarith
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
  have hAllV : ∀ v : Fin 3, w.toBase5.coneSum2 P 1 (fun (_ : Unit) => singleLayerProfile U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - interpolationNodes v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.toBase5.digitCone P U (fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [ZeroEstimates.Setup2.multiSum_unit, ZeroEstimates.Setup2.cone_singleLayer_eq_weightedSupport w.toBase5 hSevenLeP3 hUMeasurable ⟨1, hUnitNondegenerate⟩ (hShiftNondeg _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact hSlotShift _ (hn3 v) ω
  have hFLeThree2 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast hFLeThree μ
  have hGLeThree : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.toBase5.coneSum2 P 1 (Sum.elim (fun (_ : Unit) => singleLayerProfile f) (fun (_ : Unit) => singleLayerProfile g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.toBase5.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.toBase5.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [ZeroEstimates.Setup2.multiSum_sum_unit_unit]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [ZeroEstimates.Setup2.cone_singleLayer_eq_weightedSupport w.toBase5 hSevenLeP3 hfm ⟨3, hFLeThree2⟩ (Uniform2.of_pair_left hE),
      ZeroEstimates.Setup2.cone_singleLayer_eq_weightedSupport w.toBase5 hSevenLeP3 hgm ⟨3, hGLeThree⟩ (hShiftNondeg 4)]
    have hCompSix : (slotCompression (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext hSlotSix
    have hCompTwo : (slotCompression (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [hCompSix, hCompTwo]
  set nd : Fin 3 → OnePoint (algClosureZMod P) := fun v => ((((interpolationNodes v : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) with hnd
  set sampleTerms : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.toBase5.digitCone P U fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω with hCover18
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (injective_cast_interpolation_nodes hSevenLeP3)
  set z : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun x => sampleTerms (Function.invFun nd x) with hzDef
  have hZEq : ∀ v, z (nd v) = sampleTerms v := by
    intro v
    show sampleTerms (Function.invFun nd (nd v)) = sampleTerms v
    rw [Function.leftInverse_invFun hinj v]
  have hEvalZero : ∀ v, firstRowForm (w.ι P hP) ((ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L)) (LocalModels.point2 (nd v)) = 0 := by
    intro v
    simp [firstRowForm, ShearApproximation2.shearMatrix5, LocalModels.point2, hnd, Matrix.map_apply]
  have hSixNotMem : (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) ∉ Set.range nd := by
    rintro ⟨v, hEq⟩
    have h1 : (((interpolationNodes v : ℕ) : ℤ) : algClosureZMod P) = ((6 : ℤ) : algClosureZMod P) := OnePoint.coe_injective hEq
    have h3 : (((6 - ((interpolationNodes v : ℕ) : ℤ)) : ℤ) : algClosureZMod P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (algClosureZMod P) (P : ℕ)] at h3
    have hDegLeThree : interpolationNodes v ≤ 3 := by fin_cases v <;> simp [interpolationNodes]
    have hpos : (0 : ℤ) < 6 - ((interpolationNodes v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP' : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast hSevenLeP3
    omega
  have hSixEval : (LocalModels.point2 (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : algClosureZMod P) =
      (LocalModels.point2 (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : algClosureZMod P) := by
    simp [LocalModels.point2]
  have hApplied := hF nd hinj hEvalZero _ hSixNotMem hSixEval z
  have hinf : supportFiberLimit (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      l.toNNReal • (w.toBase5.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.toBase5.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, ShearApproximation2.interpolation_sample_eq P sampleTerms z hZEq]
    exact hPairBound14 e₁ e₂ hPairNondeg
  rw [hinf] at hApplied
  have hsum : ∑ v, dist (w.reduce2 P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hZEq]
    simp only [hCover18]
    rw [← hAllV v, w.prime_reduction_smul]
    erw [MetricCone.dist_smul_smul]
    rw [Real.coe_toNNReal _ hLPos.le]
    exact mul_le_mul_of_nonneg_left (hy v) hLPos.le
  have hSumZero : ∑ v, (z (nd v)).mean2 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hZEq]
    simp only [hCover18]
    rw [← hAllV v]
    erw [Filtration2.degree_smul]
    erw [w.toBase5.cone_sum_first_moment_zero P hSevenLeP3 (fun _ => isDecreasingProfile_singleLayer hUMeasurable ⟨1, hUnitNondegenerate⟩) (ShearApproximation2.nondegenerate_const_index (hShiftNondeg _)), mul_zero]
  rw [hSumZero, abs_zero, add_zero] at hApplied
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr hLPos.le), inv_mul_cancel₀ hLPos.ne', Real.toNNReal_one]
  have hCombineEq : w.toBase5.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.toBase5.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.toBase5.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.toBase5.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, hCombineEq, w.prime_reduction_smul]
  erw [MetricCone.dist_smul_smul]
  rw [Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ hLPos.le]
  have key : dist (w.reduce2 P fieldElem) (l.toNNReal • (w.toBase5.digitCone P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.toBase5.digitCone P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have hTwoMulThree : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.reduce2 P fieldElem) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hLPos.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end SamplingBounds

end ZeroEstimates.Field.Quantitative2
