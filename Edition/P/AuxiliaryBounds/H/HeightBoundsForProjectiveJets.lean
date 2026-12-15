/- Reading edition
Defines the first-row linear form of an integral 2×2 matrix and bounds heights of
interpolated jets at a point by the input heights plus a logarithmic term in matrix and
point sizes.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import P.AuxiliaryBounds.I.IntegerMatrixPencilExpansion
public import P.AuxiliaryBounds.I.IntegralMatrixGradedFiberConstruction
import P.ZeroEstimates.R.ReductionOfIntegerStepsAndJets
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def firstRowForm {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (x : K × K) : K :=
  f (g 0 0) * x.1 + f (g 0 1) * x.2

theorem expansion_eval_eq_homogeneous {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k) (f : 𝓞 L →+* K)
    {coeffMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hg : ∀ v, D.g v = (coeffMatrices v).map f) (v : Fin k) (x : K × K) :
    D.ratio_scalar_descends v x = firstRowForm f (coeffMatrices v) x := by
  simp [LocalModels.Data2.ratio_scalar_descends, firstRowForm, hg]

def integerExpansionData (w : Setup2 L) {k : ℕ} (coeffMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hDetOne5 : ∀ v, (coeffMatrices v).det = 1)
    (hap : Pairwise fun v v' => coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (hfin : ∀ v, w.isFiniteBasic (y v)) (Hn : ℕ) (hOneLeHn4 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((coeffMatrices v i j : 𝓞 L) : L) ≤ Hn) : w.ExpansionData k :=
  { gradedDataOfIntegralMatrices w coeffMatrices hDetOne5 hap y R hy with
    coeffMatrices := coeffMatrices
    cast := fun _ => rfl
    one := hDetOne5
    fin := hfin
    H := Hn
    one_le := hOneLeHn4
    bound := hH }

theorem integer_expansion_size_eq (w : Setup2 L) {k : ℕ} (coeffMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hDetOne5 : ∀ v, (coeffMatrices v).det = 1)
    (hap : Pairwise fun v v' => coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) : ((gradedDataOfIntegralMatrices w coeffMatrices hDetOne5 hap y R hy).degree2 : ℝ) = k * R := by
  simp [LocalModels.Data2.degree2, gradedDataOfIntegralMatrices]

theorem vectorJet_eq_genericFiber (w : Setup2 L) {k : ℕ} {coeffMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hDetOne5 : ∀ v, (coeffMatrices v).det = 1)
    (hap : Pairwise fun v v' => coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, coeffMatrices v 0 0 * p.1 + coeffMatrices v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, firstRowForm (algebraMap (𝓞 L) L) (coeffMatrices v) (LocalModels.point2 (nd v)) = 0) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, LocalModels.IsIntegerStep (z (nd v)) R) {s : OnePoint L} (hs : (LocalModels.point2 s).1 * (p.2 : L) = (LocalModels.point2 s).2 * (p.1 : L)) :
    vectorJet nd z R s = (gradedDataOfIntegralMatrices w coeffMatrices hDetOne5 hap (fun v => z (nd v)) R hz).eval2 ((p.1 : L), (p.2 : L)) := by
  classical
  unfold vectorJet
  exact truncatedSupportFiber_eq_genericFiber w hDetOne5 hap hp hoff hnd (fun u => by simp) z hz hs

theorem reduction_vectorJet_dist_sq_le (w : Setup2 L) {k : ℕ} (coeffMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hDetOne5 : ∀ v, (coeffMatrices v).det = 1)
    (hap : Pairwise fun v v' => coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0 ≠ 0) {Hn : ℕ} (hOneLeHn4 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((coeffMatrices v i j : 𝓞 L) : L) ≤ Hn) {p : 𝓞 L × 𝓞 L} (hp : IsCoprime p.1 p.2)
    (hp₁ : NumberField.house (p.1 : L) ≤ Hn) (hp₂ : NumberField.house (p.2 : L) ≤ Hn)
    (hoff : ∀ v, coeffMatrices v 0 0 * p.1 + coeffMatrices v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, firstRowForm (algebraMap (𝓞 L) L) (coeffMatrices v) (LocalModels.point2 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.isFiniteBasic (z (nd v))) (hz : ∀ v, LocalModels.IsIntegerStep (z (nd v)) R)
    (s : OnePoint L) (hs : (LocalModels.point2 s).1 * (p.2 : L) = (LocalModels.point2 s).2 * (p.1 : L)) :
    w.isFiniteBasic (vectorJet nd z R s) ∧ IsBoundedBy (vectorJet nd z R s) (k * R) ∧
      (vectorJet nd z R s).mean2 = ∑ v, (z (nd v)).mean2 ∧
      ∃ reductionDefect : Place2 L → ℝ, (∀ q, 0 ≤ reductionDefect q) ∧
        (∀ T : Finset (Place2 L), ∑ q ∈ T, reductionDefect q * w.logPrimeWeight q ≤
          2 * k * R * (∑ v, w.negativeDegreeIntegral (z (nd v)) + w.supportedSet * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ q : Place2 L,
          (Pairwise fun v v' => q.1.ι (coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0) ≠ 0) →
          (∀ v, q.1.ι (coeffMatrices v 0 0 * p.1 + coeffMatrices v 0 1 * p.2) ≠ 0) →
          ∀ nodeEmbedding : Fin k → OnePoint (algClosureZMod q.1.P), (∀ v, firstRowForm q.1.ι (coeffMatrices v) (LocalModels.point2 (nodeEmbedding v)) = 0) →
          ∀ z' : OnePoint (algClosureZMod q.1.P) → (w.A.res q.1.P).M.F, (∀ v, z' (nodeEmbedding v) = w.restrictValue q (z (nd v))) →
          ∀ s' : OnePoint (algClosureZMod q.1.P), (LocalModels.point2 s').1 * q.1.ι p.2 = (LocalModels.point2 s').2 * q.1.ι p.1 →
            dist (w.restrictValue q (vectorJet nd z R s)) (vectorJet nodeEmbedding z' R s') ^ 2 ≤ 4 * k * R * reductionDefect q := by
  classical
  set D := gradedDataOfIntegralMatrices w coeffMatrices hDetOne5 hap (fun v => z (nd v)) R hz with hD
  set E := integerExpansionData w coeffMatrices hDetOne5 hap (fun v => z (nd v)) R hz hfin Hn hOneLeHn4 hH with hE
  have hF := vectorJet_eq_genericFiber w hDetOne5 hap hp hoff hnd z hz hs
  have e1 : (E.degree2 : ℝ) = k * R := integer_expansion_size_eq w coeffMatrices hDetOne5 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have hExpEqPow2 : (∑ v, w.negativeDegreeIntegral (E.z v)) = ∑ v, w.negativeDegreeIntegral (z (nd v)) := rfl
  have hAdapted12 : D.IsAdapted ((p.1 : L), (p.2 : L)) := isAdapted_of_coprime_off_rows w hDetOne5 hap hp hoff _ R hz
  have hGenericFiberEq : vectorJet nd z R s = D.supportFiltration.eval2 (LocalModels.point2 s) := by
    unfold vectorJet
    exact truncatedSupportFiber_eq_filtration D _ z R nd (fun u => by simp)
      (fun v => by rw [expansion_eval_eq_homogeneous D (algebraMap (𝓞 L) L) (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  have hp0 : p ≠ 0 := fun h0 => by
    have h1 : p.1 = 0 := congrArg Prod.fst h0
    have h2 : p.2 = 0 := congrArg Prod.snd h0
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hN : w.isFiniteBasic (D.supportFiltration.eval2 ((p.1 : L), (p.2 : L))) := (w.reduction8.node E p Hn hp0 hOneLeHn4 hp₁ hp₂).1
    rwa [LocalModels.Data2.supportFiltration_eval_of_adapted D hAdapted12] at hN
  · rw [hGenericFiberEq, ← e1]
    exact bounded_of_integerStep2 (LocalModels.Data2.supportFiltration_eval_boundedBy D (pointToModel_ne_zero3 s))
  · rw [hGenericFiberEq]
    exact LocalModels.Data2.supportFiltration_degree_eq_sum D (pointToModel_ne_zero3 s)
  · obtain ⟨reductionDefect, h0, hS, hReductionSpec⟩ := w.reduction8.goodReduction E
    refine ⟨reductionDefect, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, hExpEqPow2]
      ring_nf
    · intro q hQCondition hReductionAux nodeEmbedding hNewNodes z' hz' s' hs'
      let E' : LocalModels.Data2 (w.A.res q.1.P).M k :=
        { g := fun v => (coeffMatrices v).map q.1.ι
          det := fun v => by
            rw [det_map_eq_one _ _ (hDetOne5 v)]
            exact one_ne_zero
          pairwise_first_rows_independent := fun v v' hvv' => map_cross_mul_ne_of_det_ne_zero _ (hQCondition hvv')
          z := fun v => w.restrictValue q (z (nd v))
          R := fun _ => R
          int := fun v => (w.res q).isIntegerStep_reduce (hz v) }
      have hEReducesToEPrime : E.IsReduction q E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
      have hp' : (q.1.ι p.1, q.1.ι p.2) ≠ 0 := by
        intro h0
        have hc := hp.map q.1.ι
        rw [show q.1.ι p.1 = 0 from congrArg Prod.fst h0, show q.1.ι p.2 = 0 from congrArg Prod.snd h0] at hc
        exact not_isCoprime_zero_zero hc
      have hMappedPairValid : E'.IsAdapted (q.1.ι p.1, q.1.ι p.2) := by
        refine ⟨hp', fun v => ?_⟩
        rw [expansion_eval_eq_homogeneous E' q.1.ι (fun _ => rfl)]
        have h1 := hReductionAux v
        rw [map_add, map_mul, map_mul] at h1
        exact h1
      have hb := (hReductionSpec q E' hEReducesToEPrime).2 p hMappedPairValid
      have hF' : vectorJet nodeEmbedding z' R s' = E'.eval2 (q.1.ι p.1, q.1.ι p.2) := by
        unfold vectorJet
        rw [truncatedSupportFiber_eq_filtration E' _ z' R nodeEmbedding (fun u => by simp)
          (fun v => by rw [expansion_eval_eq_homogeneous E' q.1.ι (fun _ => rfl)]; exact hNewNodes v)
          (fun v => (hz' v).symm) (fun v => le_rfl) s']
        exact fiber_eq_of_proportional E' (pointToModel_ne_zero3 s') hMappedPairValid hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.degree2 : ℝ) * reductionDefect q := hb
        _ = 4 * k * R * reductionDefect q := by rw [e1]; ring

theorem vectorJet_degree_le (w : Setup2 L) {k : ℕ} (coeffMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (hDetOne5 : ∀ v, (coeffMatrices v).det = 1)
    (hap : Pairwise fun v v' => coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0 ≠ 0) {Hn : ℕ} (hOneLeHn4 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((coeffMatrices v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, coeffMatrices v 0 0 * (p.1 : 𝓞 L) + coeffMatrices v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, firstRowForm (algebraMap (𝓞 L) L) (coeffMatrices v) (LocalModels.point2 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.isFiniteBasic (z (nd v))) (hz : ∀ v, LocalModels.IsIntegerStep (z (nd v)) R)
    (s : OnePoint L) (hs : (LocalModels.point2 s).1 * (p.2 : L) = (LocalModels.point2 s).2 * (p.1 : L)) :
    w.negativeDegreeIntegral (vectorJet nd z R s) ≤ ∑ v, w.negativeDegreeIntegral (z (nd v)) +
      w.supportedSet * ((k : ℝ) * R) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * R + 1)) + ht p) := by
  have hc1 : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := map_intCast (algebraMap (𝓞 L) L) p.1
  have hSndCastEq : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := map_intCast (algebraMap (𝓞 L) L) p.2
  set E := integerExpansionData w coeffMatrices hDetOne5 hap (fun v => z (nd v)) R hz hfin Hn hOneLeHn4 hH with hE
  have hF : vectorJet nd z R s = E.eval2 ((p.1 : L), (p.2 : L)) := by
    rw [vectorJet_eq_genericFiber (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w hDetOne5 hap hp.intCast hoff hnd z hz
      (by simpa [hc1, hSndCastEq] using hs)]
    simp only [hc1, hSndCastEq]
    rfl
  have hAdapted12 : E.IsAdapted ((p.1 : L), (p.2 : L)) := by
    have h := isAdapted_of_coprime_off_rows (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w hDetOne5 hap hp.intCast hoff (fun v => z (nd v)) R hz
    simp only [hc1, hSndCastEq] at h
    exact h
  have e1 : (E.degree2 : ℝ) = k * R := integer_expansion_size_eq w coeffMatrices hDetOne5 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have hExpEqPow2 : (∑ v, w.negativeDegreeIntegral (E.z v)) = ∑ v, w.negativeDegreeIntegral (z (nd v)) := rfl
  rw [hF]
  refine (((w.reduction8.hPositiveBound E).2 p hp hAdapted12).2).trans (le_of_eq ?_)
  rw [e1, e2, hExpEqPow2]

theorem height_jet_le_of_integral_slope (w : Setup2 L) {k : ℕ} (coeffMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (hDetOne5 : ∀ v, (coeffMatrices v).det = 1)
    (hap : Pairwise fun v v' => coeffMatrices v 0 0 * coeffMatrices v' 0 1 - coeffMatrices v 0 1 * coeffMatrices v' 0 0 ≠ 0) {Hn : ℕ} (hOneLeHn4 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((coeffMatrices v i j : 𝓞 L) : L) ≤ Hn) (u : 𝓞 L)
    (hoff : ∀ v, coeffMatrices v 0 0 * u + coeffMatrices v 0 1 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, firstRowForm (algebraMap (𝓞 L) L) (coeffMatrices v) (LocalModels.point2 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.isFiniteBasic (z (nd v))) (hz : ∀ v, LocalModels.IsIntegerStep (z (nd v)) R)
    (s : OnePoint L) (hs : (LocalModels.point2 s).1 = (LocalModels.point2 s).2 * (u : L)) :
    w.negativeDegreeIntegral (vectorJet nd z R s) ≤ ∑ v, w.negativeDegreeIntegral (z (nd v)) +
      w.supportedSet * ((k : ℝ) * R) ^ 2 * Real.log (2 * (Hn + NumberField.house (u : L)) * ((k : ℝ) * R + 1)) := by
  have h1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
  have hFirstRowNeZero : ∀ v, coeffMatrices v 0 0 * u + coeffMatrices v 0 1 * 1 ≠ 0 := fun v => by simpa using hoff v
  set E := integerExpansionData w coeffMatrices hDetOne5 hap (fun v => z (nd v)) R hz hfin Hn hOneLeHn4 hH with hE
  have hF : vectorJet nd z R s = E.eval2 ((u : L), 1) := by
    rw [vectorJet_eq_genericFiber (p := (u, 1)) w hDetOne5 hap isCoprime_one_right hFirstRowNeZero hnd z hz (by simpa [h1] using hs)]
    simp only [h1]
    rfl
  have hAdapted12 : E.IsAdapted ((u : L), 1) := by
    have h := isAdapted_of_coprime_off_rows (p := (u, 1)) w hDetOne5 hap isCoprime_one_right hFirstRowNeZero (fun v => z (nd v)) R hz
    simp only [h1] at h
    exact h
  have e1 : (E.degree2 : ℝ) = k * R := integer_expansion_size_eq w coeffMatrices hDetOne5 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have hExpEqPow2 : (∑ v, w.negativeDegreeIntegral (E.z v)) = ∑ v, w.negativeDegreeIntegral (z (nd v)) := rfl
  rw [hF]
  refine (((w.reduction8.hPositiveBound E).1 u hAdapted12).2).trans (le_of_eq ?_)
  rw [e1, e2, hExpEqPow2]

end ZeroEstimates.Field.Quantitative2
