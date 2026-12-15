/- Reading edition
Constructs lattice data from unimodular integer matrices with pairwise independent first
rows, proving casts preserve determinants and that proportional pairs give the same fiber
of the filtration.
-/

module
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.S.SupportFiltrationTransformationsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {A : ArithmeticModel}

theorem exists_smul_of_cross_eq {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  by_cases h2 : y.2 = 0
  · have h1 : y.1 ≠ 0 := fun h1 => hy (Prod.ext h1 h2)
    have hx2 : x.2 = 0 := by
      have h' : x.2 * y.1 = 0 := by rw [← h, h2, mul_zero]
      exact (mul_eq_zero.1 h').resolve_right h1
    refine ⟨x.1 / y.1, fun hc => hx (Prod.ext ?_ hx2), Prod.ext ?_ ?_⟩
    · rcases div_eq_zero_iff.1 hc with h' | h'
      · exact h'
      · exact absurd h' h1
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [h2, mul_zero]
      exact hx2
  · refine ⟨x.2 / y.2, fun hc => hx ?_, Prod.ext ?_ ?_⟩
    · have hx2 : x.2 = 0 := by
        rcases div_eq_zero_iff.1 hc with h' | h'
        · exact h'
        · exact absurd h' h2
      have h' : x.1 * y.2 = 0 := by rw [h, hx2, zero_mul]
      exact Prod.ext ((mul_eq_zero.1 h').resolve_right h2) hx2
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h2]
      exact h
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ h2]

theorem pointToModel_ne_zero3 {K : Type} [Field K] (s : OnePoint K) : LocalModels.point2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [LocalModels.point2]
  | coe a => simp [LocalModels.point2]

theorem castPair_ne_zero {K : Type} [Field K] (P : ℕ) [CharP K P] (hP : P ≠ 1) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  have h1 : (p.1 : K) = 0 := congrArg Prod.fst h
  have h2 : (p.2 : K) = 0 := congrArg Prod.snd h
  rw [CharP.intCast_eq_zero_iff K P] at h1 h2
  obtain ⟨a, b, hab⟩ := hp
  have h3 : (P : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
  exact hP (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)

theorem intMatrixCast_apply {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (t : Matrix m n ℤ) (i : m) (j : n) :
    intMatrixCast K t i j = (t i j : K) := by
  simp [intMatrixCast]

theorem det_intMatrixCast_eq_one {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (h : t.det = 1) :
    (intMatrixCast K t).det = 1 := by
  have e : intMatrixCast K t = (Int.castRingHom K).mapMatrix t := by
    ext i j
    simp [intMatrixCast_apply]
  rw [e, ← RingHom.map_det, h, map_one]

def gradedDataOfIntegralMatrices {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) : LocalModels.Data2 A.M k where
  g v := intMatrixCast ℚ (mappedLift v)
  det v := by
    rw [det_intMatrixCast_eq_one _ (hDetOne5 v)]
    exact one_ne_zero
  pairwise_first_rows_independent v w hvw := by
    simp only [intMatrixCast_apply]
    exact_mod_cast sub_ne_zero.1 (hap hvw)
  z := y
  R _ := R
  int := hy

theorem translate_zero3 {L : Type*} [CompleteValuedLattice L] (x : Filtration2 L) : x.translate2 0 = x :=
  Filtration2.ext (funext fun a => by simp)

theorem bounded_of_integerStep2 {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z : M.F} {R : ℕ} (h : LocalModels.IsIntegerStep z R) :
    IsBoundedBy z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a]
  refine le_antisymm ?_ bot_le
  rw [← h.2.2]
  apply z.anti
  have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := h1
  exact_mod_cast h2

theorem fiber_eq_of_proportional {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.IsAdapted y) (h : x.1 * y.2 = x.2 * y.1) : D.supportFiltration.eval2 x = D.eval2 y := by
  obtain ⟨c, hc, rfl⟩ := exists_smul_of_cross_eq hx hy.1 h
  rw [LocalModels.support_genericFiber_reindex_translate D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [translate_zero3]) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, translate_zero3]
  exact LocalModels.Data2.supportFiltration_eval_of_adapted D hy
theorem isAdapted_of_coprime_off_rows {k : ℕ} {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) (R : ℕ) (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) :
    (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy).IsAdapted (intPairToRat p) := by
  refine ⟨castPair_ne_zero 0 zero_ne_one hp, fun v => ?_⟩
  show intMatrixCast ℚ (mappedLift v) 0 0 * (p.1 : ℚ) + intMatrixCast ℚ (mappedLift v) 0 1 * (p.2 : ℚ) ≠ 0
  rw [intMatrixCast_apply, intMatrixCast_apply]
  exact_mod_cast hoff v

theorem truncatedSupportFiber_eq_genericFiber {k : ℕ} {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, mappedLift v 0 0 * p.1 + mappedLift v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, (mappedLift v 0 0 : ℚ) * (LocalModels.point2 (nd v)).1 + (mappedLift v 0 1 : ℚ) * (LocalModels.point2 (nd v)).2 = 0)
    {N : Finset (OnePoint ℚ)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, LocalModels.IsIntegerStep (z (nd v)) R) {s : OnePoint ℚ} (hs : (LocalModels.point2 s).1 * p.2 = (LocalModels.point2 s).2 * p.1) :
    truncatedSupportFiber N z R s = (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => z (nd v)) R hz).eval2 (intPairToRat p) := by
  rw [truncatedSupportFiber_eq_filtration (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show intMatrixCast ℚ (mappedLift v) 0 0 * (LocalModels.point2 (nd v)).1 + intMatrixCast ℚ (mappedLift v) 0 1 * (LocalModels.point2 (nd v)).2 = 0
      rw [intMatrixCast_apply, intMatrixCast_apply]
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact fiber_eq_of_proportional _ (pointToModel_ne_zero3 s) (isAdapted_of_coprime_off_rows hDetOne5 hap hp hoff _ R hz) hs

end ZeroEstimates
