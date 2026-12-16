/- Reading edition
Uses common modular witnesses to compare filtration distances, norms, first moments, and
Gram values with coefficient formulas and proves closure under addition.
-/

import P.ExplicitBounds.F.FiltrationApproximationTransfer
import P.ExplicitBounds.T.TowerCombinationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

section ValuationMetric

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {S : PrimeFrameData d n} {σ : Type} [Fintype σ] [DecidableEq
    σ]

private theorem abs_first_moment_le_tower_error {P : Nat.Primes} (hP : P ∈ S.candidatePrimes)
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hU : Uniform2 fun ω α => E α ω) {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} (hd : dist (A.reduceFiltration P y) (S.primePowerCombination P E a) ≤ e) : |y.firstMoment| ≤ e := by
  have h := Filtration2.abs_firstMoment_sub_le_dist (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFiltration P y)
    (S.primePowerCombination P E a)
  rw [ArithmeticModel.degree_reduce, (S.primePowerCombinationLaws P hP).mean E a hU, sub_zero] at h
  exact h.trans hd

private theorem exists_common_tower_witness {Z : σ → IntRandomVariable} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' p m m' m'' : ℝ} (h : towerApproximation S Z a y e p m)
    (h' : towerApproximation S Z b y' e' p m') (hy : S.IsBoundedFiniteIntegerStep y) (hy' : S.IsBoundedFiniteIntegerStep y')
    (hF : primeBlockLiftExistence S Z p m'') (hlt : m + m' + m'' + S.degreeErrorBudget < S.candidatePrimes.card) :
    ∃ P ∈ S.candidatePrimes, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), (Uniform2 fun ω α => E α ω) ∧
      dist (A.reduceFiltration P y) (S.primePowerCombination P E a) ≤ e ∧ dist (A.reduceFiltration P y') (S.primePowerCombination P E b) ≤ e' ∧
      dist y y' ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') + S.stepApproximationError ∧
      pairing2 (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ pairing2 y y' + S.stepApproximationError ^ 2 / 2 := by
  have hM := all_but_few_and S _ _ _ _ (all_but_few_and S _ _ _ _ (all_but_few_and S _ _ _ _ h h') hF)
    (filtration_reduction_bounds S y y' hy hy')
  obtain ⟨P, hP, ⟨⟨h₁, h₂⟩, E, hE⟩, -, -, hd, hip⟩ := exists_of_all_but_few S _ _ hM (by linarith)
  exact ⟨P, hP, E, hE.1, h₁ E hE, h₂ E hE, hd, hip⟩

end ValuationMetric

def towerApproxAddition : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    towerApproximation S Z a y e p m → towerApproximation S Z b y' e' p m' → S.IsBoundedFiniteIntegerStep y → S.IsBoundedFiniteIntegerStep y' →
    towerApproximation S Z (a + b) (y ⊞₂ y') (e + e' + S.stepApproximationError) p (m + m' + S.degreeErrorBudget)

theorem tower_approx_add : towerApproxAddition := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := approx_box_sum S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hP2 E hE => ?_⟩
  change dist (A.reduceFiltration P (y ⊞₂ y')) (S.primePowerCombination P E (a + b)) ≤ _
  rw [(S.primePowerCombinationLaws P hP).add E a b hE.1]
  exact hT P hP hP2 E hE

def towerApproxDistanceGramBounds : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    towerApproximation S Z a y e p m → towerApproximation S Z b y' e' p m' → S.IsBoundedFiniteIntegerStep y → S.IsBoundedFiniteIntegerStep y' →
        primeBlockLiftExistence S Z p m'' →
    m + m' + m'' + S.degreeErrorBudget < S.candidatePrimes.card →
    |dist y y' - coefficientDistance S a b| ≤ e + e' + S.stepApproximationError ∧
      |pairing2 y y' - blockGramForm S (fun x => (a x : ℝ)) fun x =>
               (b x : ℝ)| ≤ e * coefficientDistance S b 0 + e' * norm2 y + S.stepApproximationError ^ 2 / 2

theorem tower_approx_dist_gram_bounds : towerApproxDistanceGramBounds := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, E, hU, d₁, d₂, hd, hip⟩ := exists_common_tower_witness h h' hy hy' hF hlt
  obtain ⟨hdist, -, hGram⟩ := tower_metric_identities S P E a b hP hU
  have hnb := (tower_metric_identities S P E b a hP hU).2.1
  have hlip : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (ArithmeticModel.lipschitz_reduce P).dist_le_mul y y'
  have hInnerLe := ArithmeticModel.inner_le_inner_reduce P y y'
  constructor
  · have q := dist_dist_dist_le (A.reduceFiltration P y) (A.reduceFiltration P y') (S.primePowerCombination P E a) (S.primePowerCombination P E b)
    rw [Real.dist_eq] at q
    replace q := abs_le.1 q
    rw [← hdist, abs_le]
    constructor <;> linarith [q.1, q.2]
  · have i₁ := abs_le.1 (abs_inner_sub_le_norm_mul_dist (A.reduceFiltration P y) (A.reduceFiltration P y') (S.primePowerCombination P E b))
    have i₂ := abs_le.1 (abs_inner_sub_le_norm_mul_dist (S.primePowerCombination P E b) (A.reduceFiltration P y) (S.primePowerCombination P E a))
    rw [inner_comm (S.primePowerCombination P E b), inner_comm (S.primePowerCombination P E b), hnb] at i₂
    rw [ArithmeticModel.norm_reduce] at i₁
    have m₁ : norm2 y * dist (A.reduceFiltration P y') (S.primePowerCombination P E b) ≤ e' * norm2 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₂ (normOf_nonneg _)
    have m₂ : coefficientDistance S b 0 * dist (A.reduceFiltration P y) (S.primePowerCombination P E a) ≤ e * coefficientDistance S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₁ (Real.sqrt_nonneg _)
    rw [← hGram, abs_le]
    generalize S.stepApproximationError ^ 2 / 2 = t at hip ⊢
    constructor <;> linarith [i₁.1, i₁.2, i₂.1, i₂.2]

def towerApproxNormMomentBounds : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    towerApproximation S Z a y e p m → primeBlockLiftExistence S Z p m'' → m + m'' < S.candidatePrimes.card →
    |norm2 y - coefficientDistance S a 0| ≤ e ∧ |norm2 y.centerByFirstMoment - coefficientDistance S a 0| ≤ e ∧ |y.firstMoment| ≤ e

theorem tower_approx_norm_moment_bounds : towerApproxNormMomentBounds := by
  intro A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := exists_of_all_but_few S _ _ (all_but_few_and S _ _ _ _ h hF) hlt
  have hd : dist (A.reduceFiltration P y) (S.primePowerCombination P E a) ≤ e := hT E hE
  have hn := (tower_metric_identities S P E a a hP hE.1).2.1
  have hm : (S.primePowerCombination P E a).firstMoment = 0 := (S.primePowerCombinationLaws P hP).mean E a hE.1
  have hyc : A.reduceFiltration P y.centerByFirstMoment = (A.reduceFiltration P y).centerByFirstMoment := by
    rw [show y.centerByFirstMoment = y.translate2 (-y.firstMoment) from rfl, ArithmeticModel.reduce_translate, ← ArithmeticModel.degree_reduce P y]
    rfl
  have hTowerEq : (S.primePowerCombination P E a).centerByFirstMoment = S.primePowerCombination P E a := by
    rw [show (S.primePowerCombination P E a).centerByFirstMoment = (S.primePowerCombination P E a).translate2 (-(S.primePowerCombination P E a).firstMoment) from rfl, hm,
        neg_zero]
    simp
  refine ⟨?_, ?_, abs_first_moment_le_tower_error hP hE.1 hd⟩
  · rw [← ArithmeticModel.norm_reduce P y, ← hn]
    exact (abs_dist_sub_le _ _ 0).trans hd
  · rw [← ArithmeticModel.norm_reduce P y.centerByFirstMoment, hyc, ← hn, ← hTowerEq]
    exact (abs_dist_sub_le _ _ 0).trans
      ((Filtration2.dist_centerByFirstMoment_le (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)

def towerApproxCenteredGramBound : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    towerApproximation S Z a y e p m → towerApproximation S Z b y' e' p m' → S.IsBoundedFiniteIntegerStep y → S.IsBoundedFiniteIntegerStep y' →
        primeBlockLiftExistence S Z p m'' →
    m + m' + m'' + S.degreeErrorBudget < S.candidatePrimes.card →
    |pairing2 y.centerByFirstMoment y'.centerByFirstMoment - blockGramForm S (fun x => (a x : ℝ)) fun x =>
             (b x : ℝ)| ≤ e * coefficientDistance S b 0 + e' * norm2 y + S.stepApproximationError ^ 2 / 2 + e * e'

theorem tower_approx_centered_gram_bound : towerApproxCenteredGramBound := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  have hip := abs_le.1 (tower_approx_dist_gram_bounds S Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt).2
  obtain ⟨P, hP, E, hU, d₁, d₂, -⟩ := exists_common_tower_witness h h' hy hy' hF hlt
  have hMomentBound := abs_first_moment_le_tower_error hP hU d₁
  have hAbsLe := abs_le.1 <| (abs_mul y.firstMoment y'.firstMoment).trans_le <|
    mul_le_mul hMomentBound (abs_first_moment_le_tower_error hP hU d₂) (abs_nonneg _) ((abs_nonneg _).trans hMomentBound)
  rw [Filtration2.inner_centerByFirstMoment (show AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 from A.mass), abs_le]
  generalize S.stepApproximationError ^ 2 / 2 = t at hip ⊢
  constructor <;> linarith [hip.1, hip.2, hAbsLe.1, hAbsLe.2]

end ArithBounds.TowerApproximation2
