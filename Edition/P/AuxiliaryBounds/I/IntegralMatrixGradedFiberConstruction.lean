/- Reading edition
Constructs graded data from determinant-one integral matrices with pairwise independent
first rows and identifies truncated support fibers at suitable coprime points.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.ZeroEstimates.P.ProportionalPairsAndIntegerMatrixData
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem det_map_eq_one {K : Type} [Field K] (f : 𝓞 L →+* K) (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) (h : t.det = 1) :
    (t.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]

theorem map_cross_mul_ne_of_det_ne_zero {K : Type} [Field K] (f : 𝓞 L →+* K) {t t' : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (h : f (t 0 0 * t' 0 1 - t 0 1 * t' 0 0) ≠ 0) : (t.map f) 0 0 * (t'.map f) 0 1 ≠ (t.map f) 0 1 * (t'.map f) 0 0 := by
  intro e
  apply h
  simp only [Matrix.map_apply] at e
  rw [map_sub, map_mul, map_mul, e, sub_self]

def gradedDataOfIntegralMatrices (w : Setup2 L) {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) : LocalModels.Data2 w.W.M k where
  g v := toF (mappedLift v)
  det v := by
    rw [det_map_eq_one _ _ (hDetOne5 v)]
    exact one_ne_zero
  pairwise_first_rows_independent v v' hvv' := map_cross_mul_ne_of_det_ne_zero _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).2 (hap hvv'))
  z := y
  R _ := R
  int := hy

theorem isAdapted_of_coprime_off_rows (w : Setup2 L) {k : ℕ} {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) : (gradedDataOfIntegralMatrices w mappedLift hDetOne5 hap y R hy).IsAdapted ((p.1 : L), (p.2 : L)) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : p.1 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.fst h0)
    have h2 : p.2 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.snd h0)
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  · show algebraMap (𝓞 L) L (mappedLift v 0 0) * (p.1 : L) + algebraMap (𝓞 L) L (mappedLift v 0 1) * (p.2 : L) ≠ 0
    have h := NumberField.RingOfIntegers.coe_ne_zero_iff.2 (hoff v)
    rwa [map_add, map_mul, map_mul] at h

theorem truncatedSupportFiber_eq_genericFiber (w : Setup2 L) {k : ℕ} {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, ((mappedLift v 0 0 : 𝓞 L) : L) * (LocalModels.point2 (nd v)).1 + ((mappedLift v 0 1 : 𝓞 L) : L) * (LocalModels.point2 (nd v)).2 = 0)
    {N : Finset (OnePoint L)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, LocalModels.IsIntegerStep (z (nd v)) R) {s : OnePoint L} (hs : (LocalModels.point2 s).1 * (p.2 : L) = (LocalModels.point2 s).2 * (p.1 : L)) :
    truncatedSupportFiber N z R s = (gradedDataOfIntegralMatrices w mappedLift hDetOne5 hap (fun v => z (nd v)) R hz).eval2 ((p.1 : L), (p.2 : L)) := by
  rw [truncatedSupportFiber_eq_filtration (gradedDataOfIntegralMatrices w mappedLift hDetOne5 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show algebraMap (𝓞 L) L (mappedLift v 0 0) * (LocalModels.point2 (nd v)).1 + algebraMap (𝓞 L) L (mappedLift v 0 1) * (LocalModels.point2 (nd v)).2 = 0
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact fiber_eq_of_proportional _ (pointToModel_ne_zero3 s) (isAdapted_of_coprime_off_rows w hDetOne5 hap hp hoff _ R hz) hs

end ZeroEstimates.Field.Quantitative2
