/- Reading edition
Builds expansion data from determinant-one integer matrices with pairwise distinct rows,
identifies vector jets with generic fibres on rational lines, and bounds reduction
distances and degrees by explicit logarithmic terms.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import P.ZeroEstimates.P.ProportionalPairsAndIntegerMatrixData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A}

def evalFirstRow {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) (x : K × K) : K :=
  (g 0 0 : K) * x.1 + (g 0 1 : K) * x.2

open Classical in
def vectorJet {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  truncatedSupportFiber (Finset.univ.image nd) z R s

theorem expansion_eval_eq_homogeneous {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k)
    {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hg : ∀ v, D.g v = intMatrixCast K (mappedLift v)) (v : Fin k) (x : K × K) :
    D.ratio_scalar_descends v x = evalFirstRow (mappedLift v) x := by
  simp [LocalModels.Data2.ratio_scalar_descends, evalFirstRow, hg, intMatrixCast_apply]

def integerExpansionData {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (hfin : ∀ v, A.isFiniteBasic (y v)) (Hn : ℕ) (hH : ∀ v, matrixHeight (mappedLift v) ≤ Hn) :
    ArithmeticModel.IntegralSupportData A k :=
  { gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy with mappedLift := mappedLift, cast := fun _ => rfl, one := hDetOne5, fin := hfin, H := Hn, bound := hH }

theorem integer_expansion_size_eq {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) : ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy).degree2 : ℝ) = k * R := by
  simp [LocalModels.Data2.degree2, gradedDataOfIntegralMatrices]

theorem vectorJet_eq_genericFiber {k : ℕ} {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, LocalModels.IsIntegerStep (z (nd v)) R) {s : OnePoint ℚ} (hs : (LocalModels.point2 s).1 * p.2 = (LocalModels.point2 s).2 * p.1) :
    vectorJet nd z R s = (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => z (nd v)) R hz).eval2 (intPairToRat p) := by
  classical
  unfold vectorJet
  exact truncatedSupportFiber_eq_genericFiber hDetOne5 hap hp hoff hnd (fun u => by simp) z hz hs

theorem reduction_vectorJet_dist_sq_le (hA : d.DegreeEstimates 2000) {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrixHeight (mappedLift v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.isFiniteBasic (z (nd v))) (hz : ∀ v, LocalModels.IsIntegerStep (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (LocalModels.point2 s).1 * p.2 = (LocalModels.point2 s).2 * p.1) :
    A.isFiniteBasic (vectorJet nd z R s) ∧ IsBoundedBy (vectorJet nd z R s) (k * R) ∧
      (vectorJet nd z R s).mean2 = ∑ v, (z (nd v)).mean2 ∧
      ∃ reductionDefect : Nat.Primes → ℝ, (∀ P, 0 ≤ reductionDefect P) ∧
        (∀ T : Finset Nat.Primes, ∑ P ∈ T, reductionDefect P * Real.log P ≤
          2 * k * R * (∑ v, d.D (z (nd v)) + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ P : Nat.Primes,
          (Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0) →
          (∀ v, ¬ ((P : ℕ) : ℤ) ∣ mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2) →
          ∀ nodeEmbedding : Fin k → OnePoint (algClosureZMod P), (∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nodeEmbedding v)) = 0) →
          ∀ z' : OnePoint (algClosureZMod P) → (A.res P).M.F, (∀ v, z' (nodeEmbedding v) = A.restrictValue P (z (nd v))) →
          ∀ s' : OnePoint (algClosureZMod P), (LocalModels.point2 s').1 * (p.2 : algClosureZMod P) = (LocalModels.point2 s').2 * (p.1 : algClosureZMod P) →
            dist (A.restrictValue P (vectorJet nd z R s)) (vectorJet nodeEmbedding z' R s') ^ 2 ≤ 4 * k * R * reductionDefect P := by
  classical
  set D := gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => z (nd v)) R hz with hD
  set E := integerExpansionData mappedLift hDetOne5 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := vectorJet_eq_genericFiber hDetOne5 hap hp hoff hnd z hz hs
  have e1 : (E.degree2 : ℝ) = k * R := integer_expansion_size_eq mappedLift hDetOne5 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have hExpEqPow2 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  have hGenericFiberEq : vectorJet nd z R s = D.supportFiltration.eval2 (LocalModels.point2 s) := by
    unfold vectorJet
    exact truncatedSupportFiber_eq_filtration D _ z R nd (fun u => by simp) (fun v => by rw [expansion_eval_eq_homogeneous D (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact ArithmeticModel.finite_basic_data_fiber D hfin (intPairToRat p)
  · rw [hGenericFiberEq, ← e1]
    exact bounded_of_integerStep2 (LocalModels.Data2.supportFiltration_eval_boundedBy D (pointToModel_ne_zero3 s))
  · rw [hGenericFiberEq]
    exact LocalModels.Data2.supportFiltration_degree_eq_sum D (pointToModel_ne_zero3 s)
  · obtain ⟨reductionDefect, h0, hS, hReduction⟩ := hA.goodReduction E
    refine ⟨reductionDefect, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, hExpEqPow2]
      ring_nf
    · intro P hP hPRows nodeEmbedding hNodesSpec z' hz' s' hs'
      obtain ⟨E', hEReduce⟩ := ArithmeticModel.IntegralSupportData.exists_reduction_of_distinct_rows_mod E P hP
      have hg' : ∀ v, E'.g v = intMatrixCast (algClosureZMod P) (mappedLift v) := hEReduce.1
      have hp' : ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) ≠ 0 := castPair_ne_zero (P : ℕ) P.2.ne_one hp
      have hAdapted : E'.IsAdapted ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) := by
        refine ⟨hp', fun v => ?_⟩
        rw [expansion_eval_eq_homogeneous E' hg']
        show (mappedLift v 0 0 : algClosureZMod P) * (p.1 : algClosureZMod P) + (mappedLift v 0 1 : algClosureZMod P) * (p.2 : algClosureZMod P) ≠ 0
        have h1 : ((mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 : ℤ) : algClosureZMod P) ≠ 0 := by
          rw [Ne, CharP.intCast_eq_zero_iff (algClosureZMod P) (P : ℕ)]
          exact hPRows v
        push_cast at h1
        exact h1
      have hb := (hReduction P E' hEReduce).2 p hAdapted
      have hF' : vectorJet nodeEmbedding z' R s' = E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) := by
        unfold vectorJet
        rw [truncatedSupportFiber_eq_filtration E' _ z' R nodeEmbedding (fun u => by simp) (fun v => by rw [expansion_eval_eq_homogeneous E' hg']; exact hNodesSpec v)
          (fun v => by rw [hEReduce.2.1 v, hz' v]; rfl) (fun v => by rw [hEReduce.2.2]; exact le_rfl) s']
        exact fiber_eq_of_proportional E' (pointToModel_ne_zero3 s') hAdapted hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.degree2 : ℝ) * reductionDefect P := hb
        _ = 4 * k * R * reductionDefect P := by rw [e1]; ring

theorem vectorJet_degree_le (hA : d.DegreeEstimates 2000) {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrixHeight (mappedLift v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, evalFirstRow (mappedLift v) (LocalModels.point2 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.isFiniteBasic (z (nd v))) (hz : ∀ v, LocalModels.IsIntegerStep (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (LocalModels.point2 s).1 * p.2 = (LocalModels.point2 s).2 * p.1) :
    d.D (vectorJet nd z R s) ≤ ∑ v, d.D (z (nd v)) + ((k : ℝ) * R) ^ 2 * ht p +
      2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) := by
  set E := integerExpansionData mappedLift hDetOne5 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := vectorJet_eq_genericFiber hDetOne5 hap hp hoff hnd z hz hs
  have e1 : (E.degree2 : ℝ) = k * R := integer_expansion_size_eq mappedLift hDetOne5 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have hExpEqPow2 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  rw [hF]
  refine (hA.evaluationDegree E p hp (isAdapted_of_coprime_off_rows hDetOne5 hap hp hoff _ R hz)).trans (le_of_eq ?_)
  rw [e1, e2, hExpEqPow2]
  ring_nf

end ZeroEstimates
