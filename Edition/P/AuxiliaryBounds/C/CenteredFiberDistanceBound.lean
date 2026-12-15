/- Reading edition
Bounds the distance between the k⁻¹-scaled centered generic fibre at (1,0) and a target
point by 3(e1+e) + 2BT/k + 10, under weight, support and Λ size hypotheses.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
import P.AuxiliaryBounds.F.FibreInterpolationTransferBounds
import P.AuxiliaryBounds.H.HeightBoundsForProjectiveJets
import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.AuxiliaryBounds.T.ThreePointChartDataAtSix
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.C.ColumnSpanFiltration
public import P.AuxiliaryBounds.Q.QuantitativeShearAndScaleEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem dist_scaled_centered_le (w : Setup2 L) {ω : PrimeWeights2} {n : ℕ} {T scale12 muUpper τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (component2 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsDecreasingProfile n (b i)) (hOneLeB5 : 1 ≤ scale12)
    (hLowerBound17 : ∀ i m μ, (b i m μ : ℝ) ≤ scale12) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < muUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, muUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), component2) m μ ≤ b (none, component2) m μ ∧
      b (none, component2) (m + 1) μ ≤ b (some (.inr j), component2) m μ) {k : ℕ} (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≠ 0 → μ ≤ scale12 ∧
      2 * μ / k ≤ (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ∧
      (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ component2 → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.Support2 ω) (hHeightLeT : w.supportedSet ≤ T)
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), w.conjugatesNearResidues P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (hLogBound28 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective (fun v => (cN v : ZMod P)))
    (D : LocalModels.Data2 w.W.M k) (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.isFiniteBasic (D.z v)) (hD : ∀ v, w.negativeDegreeIntegral (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n τ E V → dist (w.reduce2 P (D.z v)) (w.toBase5.coneSum2 P n b
        (rowShear2 E (none, component2) (some (.inr j), component2) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {density2 : ℝ} {x : w.W.M.F} (hx₀ : x.mean2 = 0) (hxA : w.PathApproximation x R B e)
    (hx : ω.ForMostGoodPrimes density2 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n τ E' V →
      dist (w.reduce2 P x) (w.toBase5.coneSum2 P n (b ∘ Equiv.swap (none, component2) (some (.inr j), component2)) E') ≤ e)
    (hε : density2 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (hCardTauLe : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (1, 0)).center2) x ≤ 3 * (e₁ + e) + 2 * scale12 * T / k + 10 := by
  classical
  have hLiftedLambdaBound : PLift ((((k : ℝ) + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) := ⟨hΛ⟩
  clear hΛ
  have hkPos : 0 < k := by omega
  have hkRealPos : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hKGeOne : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.height_nonneg30 (hfin ⟨0, hkPos⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hRNonneg : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hkPos⟩)
  have hTNonneg : 0 ≤ T := by linarith only [hT]
  have hOneLeOptionCard : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    rw [Fintype.card_option]; push_cast; linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (σ₀ ⊕ σ₁))]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hcard, hOneLeOptionCard, hD1]
  have hOneLeParam : 1 ≤ w.supportedSet := hD1.trans w.card_index_le_scale
  have hIndexCardLeT : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hG : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
      rw [w.card_index_eq_finrank2]
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod]
    push_cast
    rw [hG]
    linarith only [hcard]
  set coeffMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => upperShear2 (((cN v : ℤ)) : 𝓞 L) with hLiftDef7
  set maxRadius : ℕ := Finset.univ.sup D.R with hMaxDef4
  have hRadiusLeMax : ∀ v, D.R v ≤ maxRadius := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => (((cN v : ℤ) : L) : OnePoint L) with hnd
  have hNodeInjective : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set nodeValues : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with hLiftDef3
  have hNodeValuesEq : ∀ v, nodeValues (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [hLiftDef3, dif_pos hex]
    rw [hNodeInjective hex.choose_spec]
  have hDetOne : ∀ v, (coeffMatrices v).det = 1 := by
    intro v
    simp [hLiftDef7, upperShear2, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0 ≠ 0 := by
    intro v v' hVEq
    simp only [hLiftDef7]
    rw [shear_first_rows_det_eq_sub]
    intro h
    apply hVEq
    apply hc
    have h' : ((cN v - cN v' : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by simpa using h
    have := Int.cast_injective h'
    omega
  set Hn : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with hOneLeHn4
  have hOneLeHn : 1 ≤ Hn := by omega
  have hAbsCNAddOneLeHn : ∀ v, |((cN v : ℤ) : ℝ)| + 1 ≤ Hn := by
    intro v
    have hle : (cN v).natAbs ≤ Finset.univ.sup (fun v => (cN v).natAbs) :=
      Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)
    rw [hOneLeHn4]
    push_cast
    rw [← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
    have : ((cN v).natAbs : ℝ) ≤ (Finset.univ.sup (fun v => (cN v).natAbs) : ℕ) := by exact_mod_cast hle
    linarith
  have hH : ∀ v i i', NumberField.house ((coeffMatrices v i i' : 𝓞 L) : L) ≤ Hn := fun v i i' =>
    (house_shear_entry_le2 (cN v) i i').trans (hAbsCNAddOneLeHn v)
  have hOneLeHnReal : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHn
  have hp₁ : NumberField.house (((1 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact hOneLeHnReal
  have hp₂ : NumberField.house (((0 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hoff : ∀ v, coeffMatrices v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + coeffMatrices v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2 ≠ 0 := by
    intro v
    simp [hLiftDef7, upperShear2]
  have hLiftVanishesAtNodes : ∀ v, firstRowForm (algebraMap (𝓞 L) L) (coeffMatrices v) (LocalModels.point2 (nd v)) = 0 := by
    intro v
    simp [firstRowForm, hLiftDef7, upperShear2, hnd, LocalModels.point2]
  have hNodeValuesFinite : ∀ v, w.isFiniteBasic (nodeValues (nd v)) := fun v => by rw [hNodeValuesEq]; exact hfin v
  have hNodeValuesIntegral : ∀ v, LocalModels.IsIntegerStep (nodeValues (nd v)) maxRadius := fun v => by rw [hNodeValuesEq]; exact (D.int v).mono (hRadiusLeMax v)
  obtain ⟨hFf, hFApplied, hFAux, reductionDefect, hActiveNonneg, hDefectBound, hKeyLemma⟩ := reduction_vectorJet_dist_sq_le w coeffMatrices hDetOne hap hOneLeHn hH (p := (1, 0))
    isCoprime_one_left hp₁ hp₂ hoff nd hLiftVanishesAtNodes nodeValues hNodeValuesFinite hNodeValuesIntegral OnePoint.infty (by simp [LocalModels.point2])
  have hCoprimePairSpec := vectorJet_degree_le w coeffMatrices hDetOne hap hOneLeHn hH (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left
    (by simpa using hoff) nd hLiftVanishesAtNodes nodeValues hNodeValuesFinite hNodeValuesIntegral OnePoint.infty (by simp [LocalModels.point2])
  set F := vectorJet nd nodeValues maxRadius OnePoint.infty with hFEq5
  have hGenericFiberEqF : D.supportFiltration.eval2 (1, 0) = F := by
    rw [hFEq5]
    unfold vectorJet
    rw [truncatedSupportFiber_eq_filtration D (Finset.univ.image nd) nodeValues maxRadius nd (by simp)
      (fun v => by rw [expansion_eval_eq_homogeneous D (algebraMap (𝓞 L) L) (coeffMatrices := coeffMatrices) (fun v => hg v) v]; exact hLiftVanishesAtNodes v)
      (fun v => (hNodeValuesEq v).symm) hRadiusLeMax]
    rfl
  rw [hGenericFiberEqF]
  have hMaxRadiusLeR : (maxRadius : ℝ) ≤ R := by
    obtain ⟨v, -, hWitness⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hkPos⟩, Finset.mem_univ _⟩ D.R
    have e : (maxRadius : ℝ) = D.R v := by rw [hMaxDef4, hWitness]
    rw [e]
    exact hR v
  have hLogHnLeT : Real.log Hn ≤ T := by
    obtain ⟨v, -, hWitness⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hkPos⟩, Finset.mem_univ _⟩ (fun v => (cN v).natAbs)
    have e : (Hn : ℝ) = 1 + |(cN v : ℝ)| := by
      rw [hOneLeHn4, hWitness]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact hLogBound28 v
  set scale : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with hSAux6
  have hLiftedPowLeLambda : PLift (scale ^ 10 ≤ ω.Λ) := hLiftedLambdaBound
  have hMaxRadiusNonneg : (0 : ℝ) ≤ maxRadius := Nat.cast_nonneg _
  obtain ⟨hThreeHundredLeScale, hLinearSumLeScale, hBS, hkMulLeScale, hScaleAux⟩ : 300 ≤ scale ∧ (k : ℝ) + T + R + B + 1 ≤ scale ∧ (k : ℝ) * B ≤ scale ∧
      (k : ℝ) * maxRadius ≤ scale ∧ 2 * R + 1 ≤ scale := auxiliary_scale_bounds (by exact_mod_cast hk) hRNonneg hB0 hT hMaxRadiusLeR
  clear_value scale
  clear hSAux6
  have hScalePos : 0 < scale := lt_of_lt_of_le (by norm_num) hThreeHundredLeScale
  have hS1 : (1 : ℝ) ≤ scale := by linarith only [hThreeHundredLeScale]
  have hTS : T ≤ scale := by linarith only [hLinearSumLeScale, hKGeOne, hRNonneg, hB0]
  have hParamLeScale : w.supportedSet ≤ scale := hHeightLeT.trans hTS
  have hCardDLeScale : (Fintype.card w.D : ℝ) ≤ scale := hCardDLeT.trans hTS
  have hSumHeightsLe : ∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) ≤ k * B := by
    calc ∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [hNodeValuesEq]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hHnPos : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos hOneLeHnReal
  obtain ⟨hL, hL2⟩ := log_product_scale_bounds hHnPos hkRealPos hScalePos hLogHnLeT hMaxRadiusLeR hLinearSumLeScale hB0 hkMulLeScale hKGeOne hRNonneg
  have hHeightOneZeroEqZero : ht ((1, 0) : ℤ × ℤ) = 0 := by simp [ht]
  have hsq : ((k : ℝ) * maxRadius) ^ 2 ≤ scale ^ 2 := pow_le_pow_left₀ (mul_nonneg hkRealPos.le hMaxRadiusNonneg) hkMulLeScale 2
  have hScaleLeFourthPow : scale ≤ scale ^ 4 := le_self_pow₀ hS1 (by norm_num)
  have hDF : w.negativeDegreeIntegral F ≤ 4 * scale ^ 4 := by
    have h1 : w.supportedSet * ((k : ℝ) * maxRadius) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * maxRadius + 1)) + ht ((1, 0) : ℤ × ℤ)) ≤
        scale * scale ^ 2 * (2 * scale) := by
      rw [hHeightOneZeroEqZero, add_zero]
      have hLogHeightProductNonneg : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * maxRadius + 1)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [hOneLeHnReal])
          (by linarith only [mul_nonneg hkRealPos.le hMaxRadiusNonneg]))
      have ha : w.supportedSet * ((k : ℝ) * maxRadius) ^ 2 ≤ scale * scale ^ 2 :=
        mul_le_mul hParamLeScale hsq (sq_nonneg _) hScalePos.le
      exact mul_le_mul ha hL2 hLogHeightProductNonneg (by positivity)
    have e : scale * scale ^ 2 * (2 * scale) = 2 * scale ^ 4 := by ring
    have h4 : 0 ≤ scale ^ 4 := by positivity
    have hF' := hCoprimePairSpec
    linarith only [hF', hSumHeightsLe, hBS, h1, e, hScaleLeFourthPow, h4]
  have hUnitSubMassEqOne : mass2 (w.W.M.Sub Unit) = 1 := by
    rw [FiniteRankModel.lattice_unitDim_eq]
    exact w.W.mass
  have hAbsFirstMomentLe : |F.mean2| ≤ k * maxRadius := (hFApplied.norm_le_of_boundedBy hUnitSubMassEqOne).2
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have hKappaCast : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have hSmulIsRat : w.IsRat (κ • F.center2) (2 * maxRadius) (4 * scale ^ 4) := by
    have h := (Ext.IsRat.center2 hFf hFApplied).smul κ
    refine h.mono ?_ ?_
    · rw [hKappaCast, inv_mul_le_iff₀ hkRealPos]
      linarith only [hAbsFirstMomentLe]
    · rw [hKappaCast]
      have hFValueNonneg : 0 ≤ w.negativeDegreeIntegral F := w.height_nonneg30 hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hKGeOne) hFValueNonneg
      linarith only [this, hDF]
  have hApproxZero : w.PathApproximation (κ • F.center2) (2 * maxRadius) (4 * scale ^ 4) 0 := ⟨_, hSmulIsRat, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * scale) with hK
  have hKPos : 0 < K := by positivity
  have hDefectTail := w.forMostGoodPrimes_lt_of_sum_bound hω reductionDefect hActiveNonneg hDefectBound hKPos
  have hMostDefectLtK : ω.ForMostGoodPrimes (1 / 8) fun P => ∀ hP : P ∈ w.SubFamily, reductionDefect (w.primePoint P hP) < K := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) hDefectTail ?_ (fun P _ h => h)
    refine scaled_ratio_le_one_eighth hThreeHundredLeScale hLiftedPowLeLambda.down ?_
    have hs0 : 0 ≤ ∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) := Finset.sum_nonneg fun v _ => w.height_nonneg30 (hNodeValuesFinite v)
    have hLogTermNonneg : 0 ≤ w.supportedSet * ((k : ℝ) * maxRadius) ^ 2 * Real.log (2 * Hn * k * maxRadius) := by
      rcases Nat.eq_zero_or_pos maxRadius with h0 | hpos
      · rw [h0]; simp
      · have hOneLeBase : (1 : ℝ) ≤ maxRadius := by exact_mod_cast hpos
        refine mul_nonneg (mul_nonneg (by       linarith only [hOneLeParam]) (sq_nonneg _)) (Real.log_nonneg ?_)
        exact one_le_mul_of_one_le_of_one_le    (one_le_mul_of_one_le_of_one_le
          (by linarith only [hOneLeHnReal]) hKGeOne) hOneLeBase
    have hX : 2 * (k : ℝ) * maxRadius * (∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) + w.supportedSet * ((k : ℝ) * maxRadius) ^ 2 *
        Real.log (2 * Hn * k * maxRadius)) ≤ 2 * scale * (scale + scale ^ 4) :=
      quadratic_product_le_scale_bound hParamLeScale hsq hScalePos hOneLeParam hL hSumHeightsLe hBS hkMulLeScale hs0 hLogTermNonneg
    have hSCubeLeSixth : scale ^ 3 ≤ scale ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have hSumTermNonneg : 0 ≤ 2 * (k : ℝ) * maxRadius * (∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) + w.supportedSet * ((k : ℝ) * maxRadius) ^ 2 *
        Real.log (2 * Hn * k * maxRadius)) := by
      have := hDefectBound ∅
      rw [Finset.sum_empty] at this
      exact this
    calc (Fintype.card w.D : ℝ) * (2 * (k : ℝ) * maxRadius * (∑ v, w.negativeDegreeIntegral (nodeValues (nd v)) + w.supportedSet * ((k : ℝ) * maxRadius) ^ 2 *
          Real.log (2 * Hn * k * maxRadius))) ≤ scale * (2 * scale * (scale + scale ^ 4)) :=
          mul_le_mul hCardDLeScale hX hSumTermNonneg hScalePos.le
      _ = 2 * scale ^ 3 + 2 * scale ^ 6 := by ring
      _ ≤ 20000 * scale ^ 6 := by linarith only [hSCubeLeSixth, pow_nonneg hScalePos.le 6]
  have hMostUniv := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), w.conjugatesNearResidues P n τ E V →
      dist (w.reduce2 P (D.z v)) (w.toBase5.coneSum2 P n b
        (rowShear2 E (none, component2) (some (.inr j), component2) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => hCover18 v)
  have hMostConj := PrimeWeights2.ForMostGoodPrimes.conj2 (ω := ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := ω) hx hMostUniv) hMostPrimes3) hMostDefectLtK
  have hMostCombined : ω.ForMostGoodPrimes (density2 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.reduce2 P x) (w.reduce2 P (κ • F.center2)) ≤ e₁ + e + 2 * scale12 * T / k + 1 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) hMostConj le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, hSurj⟩, hGenCond⟩, hMP⟩
    have hPInSubFamily : P ∈ w.SubFamily := hω hP
    have h7 := ω.primeGe P hP
    obtain ⟨E, hE⟩ := hExistsApproximation P hP
    have hbSupportBounds : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun i m μ h =>
      ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (hPrimeCondition3 P hP)⟩
    have hDistZ : ∀ v, dist (w.reduce2 P (D.z v)) (w.toBase5.coneSum2 P n b
        (rowShear2 E (none, component2) (some (.inr j), component2) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
      fun v => hSurj v (Finset.mem_univ v) E hE
    have hDistSwap : dist (w.reduce2 P x) (w.toBase5.coneSum2 P n (b ∘ Equiv.swap (none, component2) (some (.inr j), component2)) E) ≤ e :=
      hxP E hE
    have hNondegTranspose : Uniform2 fun o i => E i o := by convert hE.1
    have hpr := FibreTransfer.decomposed_fibre_distance_bound w P hPInSubFamily h7 hT (hn P hP) j component2 hIndexCardLeT b hb hOneLeB5 hLowerBound17
      hbSupportBounds hint hk hEval13 E hNondegTranspose cN hGenCond D.z hDistZ x hDistSwap
    have hMapIntCast : ∀ a : ℤ, w.ι P hPInSubFamily (a : 𝓞 L) = (a : algClosureZMod P) := fun a => map_intCast _ a
    have hReducedCNInjective : Function.Injective fun v => ((cN v : ℤ) : algClosureZMod P) := by
      intro a a' h
      apply hGenCond
      apply (algebraMap (ZMod P) (algClosureZMod P)).injective
      simpa [map_intCast] using h
    set newNodes : Fin k → OnePoint (algClosureZMod P) := fun v => (((cN v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) with hNodup
    have hReducedNodesInjective : Function.Injective newNodes := fun a a' h => hReducedCNInjective (OnePoint.coe_injective h)
    set z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, (((cN v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) = s then w.reduce2 P (D.z h.choose) else 0
      with hzPrimeDef
    have hNewNodeValues : ∀ v, z' (newNodes v) = w.reduce2 P (D.z v) := by
      intro v
      have hex : ∃ v', (((cN v' : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) = newNodes v := ⟨v, rfl⟩
      simp only [hzPrimeDef, dif_pos hex]
      rw [hReducedNodesInjective hex.choose_spec]
    have hz' : ∀ v, z' (newNodes v) = w.restrictValue (w.primePoint P hPInSubFamily) (nodeValues (nd v)) := by
      intro v
      rw [hNewNodeValues, hNodeValuesEq, w.prime_reduction_eq_reduce_filtration hPInSubFamily]
    have hPairwiseDetNeZero : Pairwise fun v v' => (w.primePoint P hPInSubFamily).1.ι (coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0) ≠ 0 := by
      intro v v' hVEq
      show w.ι P hPInSubFamily (coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0) ≠ 0
      simp only [hLiftDef7]
      rw [shear_first_rows_det_eq_sub, hMapIntCast]
      intro h
      apply hVEq
      apply hReducedCNInjective
      have h2 : ((cN v : ℤ) : algClosureZMod P) - ((cN v' : ℤ) : algClosureZMod P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h2
    have hLiftIota : ∀ v, (w.primePoint P hPInSubFamily).1.ι (coeffMatrices v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 +
        coeffMatrices v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0 := by
      intro v
      show w.ι P hPInSubFamily (coeffMatrices v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + coeffMatrices v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0
      simp [hLiftDef7, upperShear2]
    have hLiftVanishesAtNewNodes : ∀ v, firstRowForm (w.primePoint P hPInSubFamily).1.ι (coeffMatrices v) (LocalModels.point2 (newNodes v)) = 0 := by
      intro v
      have e0 : coeffMatrices v 0 0 = 1 := by simp [hLiftDef7, upperShear2]
      have e1 : coeffMatrices v 0 1 = -((cN v : ℤ) : 𝓞 L) := by simp [hLiftDef7, upperShear2]
      show w.ι P hPInSubFamily (coeffMatrices v 0 0) * ((cN v : ℤ) : algClosureZMod P) + w.ι P hPInSubFamily (coeffMatrices v 0 1) * 1 = 0
      rw [e0, e1, map_one, map_neg, hMapIntCast]
      ring
    have hDistSqLe : dist (w.restrictValue (w.primePoint P hPInSubFamily) F) (vectorJet newNodes z' maxRadius OnePoint.infty) ^ 2 ≤
        4 * k * maxRadius * reductionDefect (w.primePoint P hPInSubFamily) :=
      hKeyLemma (w.primePoint P hPInSubFamily) hPairwiseDetNeZero hLiftIota newNodes hLiftVanishesAtNewNodes z' hz' OnePoint.infty
        (by show (LocalModels.point2 (OnePoint.infty : OnePoint (algClosureZMod P))).1 * w.ι P hPInSubFamily 0 =
          (LocalModels.point2 (OnePoint.infty : OnePoint (algClosureZMod P))).2 * w.ι P hPInSubFamily 1; simp [LocalModels.point2])
    have hint' : ∀ s ∈ Finset.univ.image newNodes, LocalModels.IsIntegerStep (z' s) maxRadius := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hNewNodeValues]
      exact w.isIntegerStep_reduceAt hPInSubFamily ((D.int v).mono (hRadiusLeMax v))
    have hfz : vectorJet newNodes z' maxRadius OnePoint.infty = supportFiberLimit (P : ℕ) (Finset.univ.image newNodes) z' OnePoint.infty := by
      unfold vectorJet
      rw [← supportFiberLimit_eq_truncated (P : ℕ) _ z' _ hint']
    have hDistLeOne : dist (w.reduce2 P F) (supportFiberLimit (P : ℕ) (Finset.univ.image newNodes) z' OnePoint.infty) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * maxRadius * reductionDefect (w.primePoint P hPInSubFamily) ≤ 1 / 2 := by
        have h1 := mul_le_mul hkMulLeScale (hMP hPInSubFamily).le (hActiveNonneg (w.primePoint P hPInSubFamily)) hScalePos.le
        have e : scale * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * maxRadius * reductionDefect (w.primePoint P hPInSubFamily) = 4 * ((k : ℝ) * maxRadius * reductionDefect (w.primePoint P hPInSubFamily)) := by ring
        linarith only [h1, e, e2]
      have hDistBound := le_one_of_sq_le_half2 hDistSqLe h4 dist_nonneg
      rw [w.prime_reduction_eq_reduce_filtration hPInSubFamily, ← hfz]
      exact hDistBound
    have hScaledDistLe : dist (w.reduce2 P F) (w.reduce2 P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * scale12 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add hDistLeOne hpr)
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
  have hAddOneMulEps : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
  have hEpsSumLeHalf : (k : ℝ) * ε + ε ≤ 1 / 2 := by linarith only [hε, hBudgetNonneg, hAddOneMulEps]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [hEpsSumLeHalf, hε0, hkRealPos]
    obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists (ω := ω) (hCover18 ⟨0, hkPos⟩) hlt
    obtain ⟨E, hE⟩ := hExistsApproximation P hP
    exact dist_nonneg.trans (hQ E hE)
  have hSK : scale * K = 1 / 8 := by rw [hK]; field_simp
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hRatioLeEighth : (Fintype.card w.D : ℝ) * (B + 4 * scale ^ 4 + w.supportedSet * scale * (2 * scale / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 :=
    scaled_polynomial_error_le_one_eighth hK hThreeHundredLeScale hLiftedPowLeLambda.down hParamLeScale hLinearSumLeScale hKGeOne hRNonneg hTNonneg hS1 hScaleLeFourthPow hCardDNonneg hCardDLeScale hScalePos
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : density2 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 4 * scale ^ 4 + w.supportedSet * scale * (2 * scale / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [hRatioLeEighth, hε, hAddOneMulEps]
  have hGoodBound := w.dist_le_of_reductions_close (S := scale) (K := K) (δ := 1 / 4) hxA hApproxZero (by norm_num)
    (by linarith only [hScaleAux, hRNonneg]) (by linarith only [hScaleAux, hMaxRadiusLeR, hRNonneg]) hKPos ω hω hMostCombined hε'
  have hSqrtScaleKEqOne : Real.sqrt (8 * scale * K) = 1 := by
    have e : 8 * scale * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [hSqrtScaleKEqOne] at hGoodBound
  rw [dist_comm]
  linarith only [hGoodBound, he₁, he0]

end ZeroEstimates.Field.Quantitative2
