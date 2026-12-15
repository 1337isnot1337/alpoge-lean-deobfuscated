/- Reading edition
Bounds the distance from a point to the rescaled centered generic fiber at a Galois
conjugate unit by three times the errors plus a term 2·B·T/k plus ten.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
import P.AuxiliaryBounds.F.FibreInterpolationRowShearDistance
import P.AuxiliaryBounds.G.GaloisCoordinateShiftRealization
public import P.AuxiliaryBounds.H.HeightBoundsForProjectiveJets
import P.AuxiliaryBounds.I.IntegerShearsAndParameterBounds
import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
import P.AuxiliaryBounds.F.FiniteBasicFlowsAndHeight
import P.AuxiliaryBounds.G.GaloisInvariantHouse
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.Auxiliary.C.ColumnSpanFiltration
import P.AuxiliaryBounds.T.ThreePointChartDataAtSix

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem dist_avg_section_le (w : Setup2 L) {ω : PrimeWeights2} {n : ℕ} {T scale12 supportUpper τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (component2 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsDecreasingProfile n (b i)) (hOneLeScale9 : 1 ≤ scale12)
    (hLowerBound17 : ∀ i m μ, (b i m μ : ℝ) ≤ scale12) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), component2) m μ ≤ b (none, component2) m μ ∧
      b (none, component2) (m + 1) μ ≤ b (some (.inr j), component2) m μ) {k : ℕ} (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≠ 0 → μ ≤ scale12 ∧
      2 * μ / k ≤ (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ∧
      (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ component2 → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.Support2 ω) (hHeightLeT : w.supportedSet ≤ T)
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), w.conjugatesNearResidues P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (hLogBound28 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (u : 𝓞 L) (hu : ∀ v, component2 • u ≠ ((cN v : ℤ) : 𝓞 L)) (hLogHouseLe5 : Real.log (1 + NumberField.house (u : L)) ≤ T)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective (fun v => (cN v : ZMod P)) ∧
      ∀ v, w.primePowerReduction P 1 (component2 • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)))
    (D : LocalModels.Data2 w.W.M k) (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.isFiniteBasic (D.z v)) (hD : ∀ v, w.negativeDegreeIntegral (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n τ E V → dist (w.reduce2 P (D.z v)) (w.toBase5.coneSum2 P n b
        (rowShear2 E (none, component2) (some (.inr j), component2) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : SampleDomain → 𝓞 L} {τ₀ τ' density2 : ℝ} (hVLeft : Loc V₀)
    (hVZeroErrorLe : prob (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.W.M.F} (hx₀ : x.mean2 = 0) (hxA : w.PathApproximation x R B e)
    (hx : ω.ForMostGoodPrimes density2 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) →
      dist (w.reduce2 P x) (w.toBase5.coneSum2 P n b E') ≤ e)
    (hε : density2 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (hCardTauLe : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (((component2 • u : 𝓞 L) : L), 1)).center2) x ≤ 3 * (e₁ + e) + 2 * scale12 * T / k + 10 := by
  classical
  have hkPos : 0 < k := by omega
  have hkRealPos : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hKGeOne : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.height_nonneg30 (hfin ⟨0, hkPos⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hRNonneg : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hkPos⟩)
  have hTNonneg : 0 ≤ T := by linarith only [hT]
  set a : 𝓞 L := component2 • u with ha
  set mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => upperShear2 ((cN v : ℤ) : 𝓞 L) with hzSpec3
  have hMappedLiftEntries : ∀ v, mappedLift v 0 0 = 1 ∧ mappedLift v 0 1 = -((cN v : ℤ) : 𝓞 L) ∧ mappedLift v 1 0 = 0 ∧ mappedLift v 1 1 = 1 :=
    fun v => GaloisCoordinateShifts.integer_shear_entries (cN v)
  set maxRadius : ℕ := Finset.univ.sup D.R with hZeroOrOneLe
  have hRadiusLeMax : ∀ v, D.R v ≤ maxRadius := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => ((((cN v : ℤ) : 𝓞 L) : L) : OnePoint L) with hnd
  have hCastCNInjective : Function.Injective fun v => (((cN v : ℤ) : 𝓞 L) : L) := by
    intro v v' h
    apply hc
    have h' : ((cN v : ℤ) : L) = ((cN v' : ℤ) : L) := by simpa using h
    exact_mod_cast h'
  have hNdInjective : Function.Injective nd := fun v v' h => hCastCNInjective (OnePoint.coe_injective h)
  set nodeValues : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with hLiftDef3
  have hNodeValuesEq : ∀ v, nodeValues (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [hLiftDef3, dif_pos hex]
    rw [hNdInjective hex.choose_spec]
  have hEvalAtA : D.supportFiltration.eval2 (((a : 𝓞 L) : L), 1) = vectorJet nd nodeValues maxRadius (((a : 𝓞 L) : L) : OnePoint L) := by
    unfold vectorJet
    rw [truncatedSupportFiber_eq_filtration D (Finset.univ.image nd) nodeValues maxRadius nd (by simp) (fun v => by
      simp [LocalModels.Data2.ratio_scalar_descends, hg, toF, upperShear2, hnd, LocalModels.point2]) (fun v => (hNodeValuesEq v).symm) hRadiusLeMax]
    rfl
  have hDetOne : ∀ v, (mappedLift v).det = 1 := by
    intro v
    rw [Matrix.det_fin_two, (hMappedLiftEntries v).1, (hMappedLiftEntries v).2.1, (hMappedLiftEntries v).2.2.1, (hMappedLiftEntries v).2.2.2]
    ring
  have hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0 := by
    intro v v' hNe18 h
    rw [(hMappedLiftEntries v).1, (hMappedLiftEntries v').2.1, (hMappedLiftEntries v).2.1, (hMappedLiftEntries v').1] at h
    apply hNe18
    apply hCastCNInjective
    have h2 : ((cN v : ℤ) : 𝓞 L) = ((cN v' : ℤ) : 𝓞 L) := by linear_combination h
    simp only [h2]
  set Hc : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with hHEstimate
  set houseBound : ℕ := ⌈NumberField.house ((a : 𝓞 L) : L)⌉₊ + 1 with hMatrixH
  set Hn : ℕ := Hc * houseBound with hHnDef
  have hOneLeHc : 1 ≤ Hc := by omega
  have hOneLeHouseBound : 1 ≤ houseBound := by omega
  have hOneLeHn : 1 ≤ Hn := one_le_mul hOneLeHc hOneLeHouseBound
  have hHcLeHn : (Hc : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_right Hc hOneLeHouseBound
  have hHouseBoundLeHn : (houseBound : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_left houseBound hOneLeHc
  have hH : ∀ v i l, NumberField.house ((mappedLift v i l : 𝓞 L) : L) ≤ Hn := by
    intro v i l
    obtain ⟨x, hx, hxc⟩ := GaloisCoordinateShifts.exists_bounded_shear_entry (L := L) (cN v) i l
    change NumberField.house ((upperShear2 ((cN v : ℤ) : 𝓞 L) i l : 𝓞 L) : L) ≤ Hn
    rw [hx, GaloisCoordinateShifts.house_int_cast_eq_nat_abs]
    have h1 : x.natAbs ≤ Hc := hxc.trans (by
      rw [hHEstimate]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)) 1)
    exact le_trans (by exact_mod_cast h1) hHcLeHn
  have hHouseNonneg : 0 ≤ NumberField.house ((a : 𝓞 L) : L) := NumberField.house_nonneg _
  have hp₁ : NumberField.house ((a : 𝓞 L) : L) ≤ Hn := by
    refine le_trans ?_ hHouseBoundLeHn
    rw [hMatrixH]
    push_cast
    linarith [Nat.le_ceil (NumberField.house ((a : 𝓞 L) : L))]
  have hp₂ : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast hOneLeHn
  have hoff : ∀ v, mappedLift v 0 0 * a + mappedLift v 0 1 * 1 ≠ 0 := by
    intro v h
    rw [(hMappedLiftEntries v).1, (hMappedLiftEntries v).2.1] at h
    exact hu v (by linear_combination h)
  have hLiftVanishesAtNodes : ∀ v, firstRowForm (algebraMap (𝓞 L) L) (mappedLift v) (LocalModels.point2 (nd v)) = 0 := by
    intro v
    simp [firstRowForm, (hMappedLiftEntries v).1, (hMappedLiftEntries v).2.1, hnd, LocalModels.point2]
  have hNodeValuesFinite : ∀ v, w.isFiniteBasic (nodeValues (nd v)) := fun v => by rw [hNodeValuesEq]; exact hfin v
  have hNodeValuesIntegral : ∀ v, LocalModels.IsIntegerStep (nodeValues (nd v)) maxRadius := fun v => by rw [hNodeValuesEq]; exact (D.int v).mono (hRadiusLeMax v)
  obtain ⟨hFf, hFApplied, hFAux, reductionDefect, hActiveNonneg, hDefectBound, hKeyLemma⟩ := reduction_vectorJet_dist_sq_le w mappedLift hDetOne hap hOneLeHn hH (p := (a, 1))
    isCoprime_one_right hp₁ hp₂ hoff nd hLiftVanishesAtNodes nodeValues hNodeValuesFinite hNodeValuesIntegral (((a : 𝓞 L) : L) : OnePoint L) (by simp [LocalModels.point2])
  have hNodeEvaluation := height_jet_le_of_integral_slope w mappedLift hDetOne hap hOneLeHn hH a (fun v => by simpa using hoff v) nd hLiftVanishesAtNodes nodeValues hNodeValuesFinite
    hNodeValuesIntegral (((a : 𝓞 L) : L) : OnePoint L) (by simp [LocalModels.point2])
  set F := vectorJet nd nodeValues maxRadius (((a : 𝓞 L) : L) : OnePoint L) with hFEq5
  rw [hEvalAtA]
  have hMaxRadiusLeR : (maxRadius : ℝ) ≤ R := by
    obtain ⟨v, -, hSupEqRv⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hkPos⟩, Finset.mem_univ _⟩ D.R
    have e : (maxRadius : ℝ) = D.R v := by rw [hZeroOrOneLe, hSupEqRv]
    rw [e]
    exact hR v
  have hLogHcLeT : Real.log Hc ≤ T := GaloisCoordinateShifts.log_sup_nat_abs_add_one_le hkPos cN hLogBound28
  have hHouseAEqHouseU : NumberField.house ((a : 𝓞 L) : L) = NumberField.house (u : L) := TransferCost.house_galois_smul_integer_eq component2 u
  have hLogHouseBoundLe : Real.log houseBound ≤ T + 1 := GaloisCoordinateShifts.log_ceil_add_one_le hHouseNonneg (by rw [hHouseAEqHouseU]; exact hLogHouseLe5)
  have hHcPos : (0 : ℝ) < Hc := by exact_mod_cast hOneLeHc
  have hHouseBoundPos : (0 : ℝ) < houseBound := by exact_mod_cast hOneLeHouseBound
  have hLogHnLe : Real.log Hn ≤ 2 * T + 1 := by
    have e : (Hn : ℝ) = Hc * houseBound := by rw [hHnDef]; push_cast; ring
    rw [e, Real.log_mul hHcPos.ne' hHouseBoundPos.ne']
    linarith only [hLogHcLeT, hLogHouseBoundLe]
  have hOneLeHnReal : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn
  have hHnPos : (0 : ℝ) < Hn := by linarith only [hOneLeHnReal]
  obtain ⟨scale, hScaleDef⟩ : ∃ scale : ℝ, scale = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  have hScalePowLeLambda : scale ^ 10 ≤ ω.Λ := by rw [hScaleDef]; exact hΛ
  have hDegreeZeroOrOneLe : (maxRadius : ℝ) = 0 ∨ 1 ≤ (maxRadius : ℝ) := by
    rcases Nat.eq_zero_or_pos maxRadius with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have hOneLeOptionCard : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  obtain ⟨hOneLeScale, hALe, hAUpper, hBUpper, hParamLeScale, hRS, hCardDLeScale, hL, hLNonneg, hL2, hLAux⟩ :=
    GaloisCoordinateShifts.parameter_log_bounds (by exact_mod_cast hk) hDegreeZeroOrOneLe hMaxRadiusLeR hB0 hT hHeightLeT hCardDNonneg hOneLeOptionCard hcard hOneLeHnReal hLogHnLe hHouseNonneg hp₁ hScaleDef
  have hScalePos : 0 < scale := by linarith only [hOneLeScale]
  have hSumHeightsLe : ∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) ≤ k * B := by
    calc ∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [hNodeValuesEq]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDegreeNonneg : (0 : ℝ) ≤ maxRadius := Nat.cast_nonneg _
  have hKDegreeNonneg : (0 : ℝ) ≤ k * maxRadius := mul_nonneg hkRealPos.le hDegreeNonneg
  have hScaleLeFourthPow : scale ≤ scale ^ 4 := le_self_pow₀ (by linarith only [hOneLeScale]) (by norm_num)
  have hDF : w.negativeDegreeIntegral F ≤ 2 * scale ^ 4 := by
    have h := GaloisCoordinateShifts.mul_sq_mul_le_pow_four hParamLeScale hKDegreeNonneg hALe hLAux hL2
    linarith only [hNodeEvaluation, hSumHeightsLe, h, hAUpper, hScaleLeFourthPow]
  have hm : mass2 (w.W.M.Sub Unit) = 1 := ExtHeight.mass_eq_one _
  have hFirstMomentBound : |F.mean2| ≤ k * maxRadius := (hFApplied.norm_le_of_boundedBy hm).2
  have hHeightFNonneg : 0 ≤ w.negativeDegreeIntegral F := w.height_nonneg30 hFf
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have hKappaCast : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have hKappaLeOne : (κ : ℝ) ≤ 1 := by rw [hKappaCast]; exact inv_le_one_of_one_le₀ hKGeOne
  have hScaledCenteredRat : w.IsRat (κ • F.center2) (2 * maxRadius) (2 * scale ^ 4) := by
    refine ((Ext.IsRat.center2 hFf hFApplied).smul κ).mono ?_ ?_
    · rw [hKappaCast, inv_mul_le_iff₀ hkRealPos]
      linarith only [hFirstMomentBound]
    · have := mul_le_mul_of_nonneg_right hKappaLeOne hHeightFNonneg
      linarith only [this, hDF]
  have hScaledCenteredApprox : w.PathApproximation (κ • F.center2) (2 * maxRadius) (2 * scale ^ 4) 0 := ⟨_, hScaledCenteredRat, (dist_self _).le⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (8 * scale) := ⟨_, rfl⟩
  have hKPos : 0 < K := by rw [hK]; positivity
  have hSK : scale * K = 1 / 8 := by rw [hK]; field_simp
  obtain ⟨defectBudget, hDefectBudgetDef⟩ : ∃ defectBudget : ℝ, defectBudget = 2 * scale * (scale + scale ^ 4) := ⟨_, rfl⟩
  have hWeightedDefectSumLe : ∀ T' : Finset (Place2 L), ∑ q ∈ T', reductionDefect q * w.logPrimeWeight q ≤ defectBudget := by
    intro T'
    refine (hDefectBound T').trans ?_
    have h1 := GaloisCoordinateShifts.mul_sq_mul_le_pow_four hParamLeScale hKDegreeNonneg hALe hLNonneg hL
    have h2 : ∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) + w.supportedSet * ((k : ℝ) * maxRadius) ^ 2 * Real.log (2 * Hn * k * maxRadius) ≤
        scale + scale ^ 4 := by linarith only [h1, hSumHeightsLe, hAUpper]
    have h3 : 2 * (k : ℝ) * maxRadius ≤ 2 * scale := by linarith only [hALe]
    rw [hDefectBudgetDef]
    calc 2 * (k : ℝ) * maxRadius * (∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) + w.supportedSet * ((k : ℝ) * maxRadius) ^ 2 * Real.log (2 * Hn * k * maxRadius))
        ≤ 2 * (k : ℝ) * maxRadius * (scale + scale ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * scale * (scale + scale ^ 4) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hPowLeSixthPow : ∀ i : ℕ, i ≤ 6 → scale ^ i ≤ scale ^ 6 := fun i hi => pow_le_pow_right₀ (by linarith only [hOneLeScale]) hi
  have hDefectEstimate := w.forMostGoodPrimes_lt_of_sum_bound hω reductionDefect hActiveNonneg hWeightedDefectSumLe hKPos
  have hMostDefectLtK : ω.ForMostGoodPrimes (1 / 8) fun P => ∀ hP : P ∈ w.SubFamily, reductionDefect (w.primePoint P hP) < K := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) hDefectEstimate ?_ (fun P _ h => h)
    rw [hK]
    refine GaloisCoordinateShifts.lower_tail_factor_le_two_div_pow hOneLeScale hScalePowLeLambda ?_
    have h1 : (Fintype.card w.D : ℝ) * defectBudget ≤ scale * defectBudget := mul_le_mul_of_nonneg_right hCardDLeScale (by rw [hDefectBudgetDef]; positivity)
    have e : scale * (2 * scale * (scale + scale ^ 4)) = 2 * scale ^ 3 + 2 * scale ^ 6 := by ring
    rw [hDefectBudgetDef] at h1 ⊢
    linarith only [h1, e, hPowLeSixthPow 3 (by norm_num), pow_nonneg hScalePos.le 6]
  have hMostUniv := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), w.conjugatesNearResidues P n τ E V →
      dist (w.reduce2 P (D.z v)) (w.toBase5.coneSum2 P n b (rowShear2 E (none, component2) (some (.inr j), component2)
        (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => hCover18 v)
  have hMostConj := PrimeWeights2.ForMostGoodPrimes.conj2 (ω := ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := ω) hx hMostUniv) hMostPrimes3) hMostDefectLtK
  have hIndexCardLeT : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hg : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      first
        | exact IsGalois.card_aut_eq_finrank ℚ L
        | (rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L)
    rw [Fintype.card_prod, hg, ← w.card_index_eq_finrank2]
    push_cast
    linarith only [hcard]
  have hMostCombined : ω.ForMostGoodPrimes (density2 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.reduce2 P x) (w.reduce2 P (κ • F.center2)) ≤ e₁ + e + 2 * scale12 * T / k + 1 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) hMostConj le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, hSurj⟩, hGenCond⟩, hMP⟩
    have hPInSubFamily : P ∈ w.SubFamily := hω hP
    have h7 := ω.primeGe P hP
    obtain ⟨E, hE⟩ := hExistsApproximation P hP
    obtain ⟨E', hNewE, hNewEAux⟩ := GaloisCoordinateShifts.exists_residue_family_for_shift w P hPInSubFamily h7 j component2 b hb heq V E hE u hVZeroErrorLe hτ' hτ
    obtain ⟨s, hsn, hsK⟩ := GaloisCoordinateShifts.exists_int_cast_eq_reduction_and_embedding w hPInSubFamily n a
    have hReducedCNInjective : Function.Injective fun v => ((cN v : ℤ) : algClosureZMod P) := by
      intro v v' h
      apply hGenCond.1
      apply (algebraMap (ZMod P) (algClosureZMod P)).injective
      simpa [map_intCast] using h
    set newNodes : Fin k → OnePoint (algClosureZMod P) := fun v => (((cN v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) with hNodup
    have hNewNodesInjective : Function.Injective newNodes := fun v v' h => hReducedCNInjective (OnePoint.coe_injective h)
    set z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
      fun t => if h : ∃ v, newNodes v = t then w.reduce2 P (D.z h.choose) else 0 with hzPrimeDef
    have hNewNodeValues : ∀ v, z' (newNodes v) = w.reduce2 P (D.z v) := by
      intro v
      have hex : ∃ v', newNodes v' = newNodes v := ⟨v, rfl⟩
      simp only [hzPrimeDef, dif_pos hex]
      rw [hNewNodesInjective hex.choose_spec]
    have hz' : ∀ v, z' (newNodes v) = w.restrictValue (w.primePoint P hPInSubFamily) (nodeValues (nd v)) := by
      intro v
      rw [hNewNodeValues, hNodeValuesEq, w.prime_reduction_eq_reduce_filtration hPInSubFamily]
    have hPairwiseDetNeZero : Pairwise fun v v' => (w.primePoint P hPInSubFamily).1.ι (mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0) ≠ 0 := by
      intro v v' hNe18 h
      have e : mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 = ((cN v - cN v' : ℤ) : 𝓞 L) := by
        rw [(hMappedLiftEntries v).1, (hMappedLiftEntries v').2.1, (hMappedLiftEntries v).2.1, (hMappedLiftEntries v').1]
        push_cast
        ring
      rw [e, map_intCast] at h
      apply hNe18
      apply hReducedCNInjective
      have h' : ((cN v : ℤ) : algClosureZMod P) - ((cN v' : ℤ) : algClosureZMod P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h'
    have hLiftEvalNeZero : ∀ v, (w.primePoint P hPInSubFamily).1.ι (mappedLift v 0 0 * (a, (1 : 𝓞 L)).1 + mappedLift v 0 1 * (a, (1 : 𝓞 L)).2) ≠ 0 := by
      intro v h
      have e : mappedLift v 0 0 * (a, (1 : 𝓞 L)).1 + mappedLift v 0 1 * (a, (1 : 𝓞 L)).2 = a - ((cN v : ℤ) : 𝓞 L) := by
        rw [(hMappedLiftEntries v).1, (hMappedLiftEntries v).2.1]
        ring
      rw [e] at h
      have h0 : w.primePowerReduction P 1 (a - ((cN v : ℤ) : 𝓞 L)) = 0 := (w.iota_eq_zero_iff_gatherAt hPInSubFamily _).1 h
      rw [map_sub, w.gatherAt_intCast hPInSubFamily] at h0
      exact hGenCond.2 v (sub_eq_zero.1 h0)
    have hLiftVanishesAtNewNodes : ∀ v, firstRowForm (w.primePoint P hPInSubFamily).1.ι (mappedLift v) (LocalModels.point2 (newNodes v)) = 0 := by
      intro v
      exact GaloisCoordinateShifts.shear_image_of_int_point_eq_zero _ (cN v)
    have hs' : (LocalModels.point2 ((((s : ℤ) : algClosureZMod P)) : OnePoint (algClosureZMod P))).1 * w.ι P hPInSubFamily (a, (1 : 𝓞 L)).2 =
        (LocalModels.point2 ((((s : ℤ) : algClosureZMod P)) : OnePoint (algClosureZMod P))).2 * w.ι P hPInSubFamily (a, (1 : 𝓞 L)).1 := by
      change ((s : ℤ) : algClosureZMod P) * w.ι P hPInSubFamily 1 = 1 * w.ι P hPInSubFamily a
      rw [map_one, mul_one, one_mul]
      exact hsK
    have hKeyApplied := hKeyLemma (w.primePoint P hPInSubFamily) hPairwiseDetNeZero hLiftEvalNeZero newNodes hLiftVanishesAtNewNodes z' hz' _ hs'
    have hint' : ∀ t ∈ Finset.univ.image newNodes, LocalModels.IsIntegerStep (z' t) maxRadius := by
      intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      rw [hNewNodeValues]
      exact w.isIntegerStep_reduceAt hPInSubFamily ((D.int v).mono (hRadiusLeMax v))
    have hfz : vectorJet newNodes z' maxRadius ((((s : ℤ) : algClosureZMod P)) : OnePoint (algClosureZMod P)) =
        hDataZ (P : ℕ) cN (fun v => w.reduce2 P (D.z v)) s := by
      unfold vectorJet
      rw [← supportFiberLimit_eq_truncated (P : ℕ) _ z' _ hint']
      unfold hDataZ
      rfl
    have hInterpDistSqLe : dist (w.reduce2 P F) (hDataZ (P : ℕ) cN (fun v => w.reduce2 P (D.z v)) s) ^ 2 ≤
        4 * k * maxRadius * reductionDefect (w.primePoint P hPInSubFamily) := by
      rw [w.prime_reduction_eq_reduce_filtration hPInSubFamily, ← hfz]
      exact hKeyApplied
    have hxs : dist (w.reduce2 P x) (w.toBase5.coneSum2 P n b (rowShear2 E (none, component2) (some (.inr j), component2)
        ((s : ℤ) : ZMod ((P : ℕ) ^ n)))) ≤ e := by
      rw [hsn, ← hNewEAux]
      exact hxP E' hNewE
    have hpr := dist_fibreInterp_rowShear_le w P hPInSubFamily h7 hT (hn P hP) j component2 hIndexCardLeT b hb hOneLeScale9 hLowerBound17
      (fun i m μ h => ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (hPrimeCondition3 P hP)⟩) hint hk hEval13
      E (by convert hE.1) cN hGenCond.1 (fun v => D.z v) (fun v => hSurj v (Finset.mem_univ v) E hE) s x hxs
    have hInterpDistLeOne : dist (w.reduce2 P F) (hDataZ (P : ℕ) cN (fun v => w.reduce2 P (D.z v)) s) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * maxRadius * reductionDefect (w.primePoint P hPInSubFamily) ≤ 1 / 2 := by
        have h1 := mul_le_mul hALe (hMP hPInSubFamily).le (hActiveNonneg _) hScalePos.le
        have e2 : 4 * (k : ℝ) * maxRadius * reductionDefect (w.primePoint P hPInSubFamily) = 4 * ((k : ℝ) * maxRadius * reductionDefect (w.primePoint P hPInSubFamily)) := by ring
        linarith only [h1, hSK, e2]
      exact GaloisCoordinateShifts.le_one_of_sq_le_half hInterpDistSqLe h4 dist_nonneg
    have hScaledDistLe : dist (w.reduce2 P F) (w.reduce2 P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * scale12 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add hInterpDistLeOne hpr)
    have hUnitMass : mass2 ((w.A.res P).M.Sub Unit) = 1 := by simpa using lattice_unitDim_pi (ρ := Unit) (w.A.res P).mass
    have hScaledCenteredEq : ((k : ℝ≥0) • x).center2 = (k : ℝ≥0) • x := by
      unfold Filtration2.center2
      rw [Filtration2.degree_smul, hx₀, mul_zero, neg_zero, Filtration2.translate_zero]
    have hc1 : dist (w.reduce2 P ((k : ℝ≥0) • x)) (w.reduce2 P F).center2 ≤ 1 + (k * e₁ + 2 * scale12 * T + k * e) := by
      rw [← hScaledCenteredEq, w.reduceAt_centered]
      exact (Filtration2.dist_truncation_le hUnitMass _ _).trans (by rw [dist_comm]; exact hScaledDistLe)
    have hxk : w.reduce2 P x = κ • w.reduce2 P ((k : ℝ≥0) • x) := by
      rw [w.prime_reduction_smul, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast hkPos.ne'), one_smul]
    rw [w.prime_reduction_smul, w.reduceAt_centered, hxk, MetricCone.dist_smul_smul, hKappaCast]
    have hkInvLeOne : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hKGeOne
    calc (k : ℝ)⁻¹ * dist (w.reduce2 P ((k : ℝ≥0) • x)) (w.reduce2 P F).center2
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * scale12 * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * scale12 * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * scale12 * T / k + 1 := by linarith only [hkInvLeOne]
  have hBudgetNonneg : 0 ≤ density2 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hMostPrimes3
  have hEpsSumLeHalf : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, hBudgetNonneg, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [hEpsSumLeHalf, hε0, hkRealPos]
    obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists (ω := ω) (hCover18 ⟨0, hkPos⟩) hlt
    obtain ⟨E, hE⟩ := hExistsApproximation P hP
    exact dist_nonneg.trans (hQ E hE)
  have hRatioLeEighth : (Fintype.card w.D : ℝ) * (B + 2 * scale ^ 4 + w.supportedSet * scale * (2 * scale / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    rw [hK]
    refine GaloisCoordinateShifts.lower_tail_factor_le_two_div_pow hOneLeScale hScalePowLeLambda ?_
    have e : w.supportedSet * scale * (2 * scale / (1 / 4)) = w.supportedSet * (8 * scale ^ 2) := by field_simp; ring
    have hParamMulLeScaleMul : w.supportedSet * (8 * scale ^ 2) ≤ scale * (8 * scale ^ 2) := mul_le_mul_of_nonneg_right hParamLeScale (by positivity)
    have hNumeratorBound : B + 2 * scale ^ 4 + w.supportedSet * scale * (2 * scale / (1 / 4)) ≤ 11 * scale ^ 4 := by
      have hSMulEightSSqEq : scale * (8 * scale ^ 2) = 8 * scale ^ 3 := by ring
      have hCubeLeFourthPow : scale ^ 3 ≤ scale ^ 4 := pow_le_pow_right₀ (by linarith only [hOneLeScale]) (by norm_num)
      linarith only [e, hParamMulLeScaleMul, hSMulEightSSqEq, hCubeLeFourthPow, hBUpper, hScaleLeFourthPow]
    have h1 := mul_le_mul_of_nonneg_left hNumeratorBound hCardDNonneg
    have h2 : (Fintype.card w.D : ℝ) * (11 * scale ^ 4) ≤ scale * (11 * scale ^ 4) :=
      mul_le_mul_of_nonneg_right hCardDLeScale (by positivity)
    have hScaleMulFourthPow : scale * (11 * scale ^ 4) = 11 * scale ^ 5 := by ring
    linarith only [h1, h2, hScaleMulFourthPow, hPowLeSixthPow 5 (by norm_num), pow_nonneg hScalePos.le 6]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : density2 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 2 * scale ^ 4 + w.supportedSet * scale * (2 * scale / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [hRatioLeEighth, hEpsSumLeHalf, hε]
  have hfin := w.dist_le_of_reductions_close (S := scale) (K := K) (δ := 1 / 4) hxA hScaledCenteredApprox (by norm_num)
    (by linarith only [hRS, hRNonneg]) (by linarith only [hRS, hMaxRadiusLeR]) hKPos ω hω hMostCombined hε'
  have hSqrtScaleKEqOne : Real.sqrt (8 * scale * K) = 1 := by
    have e : 8 * scale * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [hSqrtScaleKEqOne] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end ZeroEstimates.Field.Quantitative2
