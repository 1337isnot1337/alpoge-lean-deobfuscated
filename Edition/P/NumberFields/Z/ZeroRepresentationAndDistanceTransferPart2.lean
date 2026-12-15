/- Reading edition
Establishes nonnegativity of the logarithmic size cost and a zero representation for
admissible frames, then combines model and transfer hypotheses for representation
estimates.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable ModApprox)

namespace RepresentationDistanceTransfer

variable {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n)

theorem sizeLogCost_nonneg : 0 ≤ S.sizeLogCost := by
  have := S.additionLawsExistIff.nonneg
  unfold IntervalDimensionModel.sizeLogCost
  positivity

theorem zero_representation_of_frame {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.pairConsistencyIndicator}
    (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) {w : σ → 𝒜 → A.CoordPolynomial} (hw : IsFrameAtPrime P w) (p : ℝ) :
    S.IsFrameApproximationAtPrime P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hEvalZero : S.point2 w 0 P E = 0 := by
    have h := (S.cont P hP).spanningFamily.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have hAZero : A.restrictValue P 0 = 0 := by
    have h := A.reduce_smul P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [hEvalZero, hAZero, dist_self]

end RepresentationDistanceTransfer

open RepresentationDistanceTransfer in
theorem representation_distance_transfer : RepresentationDistanceReduction := by
  intro hMain hTRpow _ hAux A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hLast
  classical
  have hK := hMain S
  have hShiftNonneg : ∀ i, 0 ≤ D i + S.sizeLogCost := fun i =>
    add_nonneg ((A.D_nonneg (hy i).1).trans (hy i).2.2) (sizeLogCost_nonneg S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.sizeLogCost) ≤ S.Db := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hShiftNonneg i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.AdmissibleData (s.card * R) (∑ i ∈ s, (D i + S.sizeLogCost)) x ∧
      S.ForMostGoodPrimes (m + s.card * S.levelBounds3) fun P => (IsFrameAtPrime P w ∧ ∀ i, S.IsFrameApproximationAtPrime P Z w (a i) (y i) (e i) p) ∧
        S.IsFrameApproximationAtPrime P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.translateWitt)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨LocalExpansionData.isFiniteBasic.topPath, by simpa using LocalModels.IsIntegerStep.topPath, by simp [A.D_zero]⟩, ?_⟩
      refine hK.mono hLast (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using zero_representation_of_frame S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, hSub⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.depth5 :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have hXGood : S.ActiveKeysBounded x := ⟨fx, lx.mono hcard, hSub.trans (hsub s)⟩
      have hRLe : R ≤ S.depth5 :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have hYGood : S.ActiveKeysBounded (y j) := ⟨(hy j).1, (hy j).2.1.mono hRLe,
        (hy j).2.2.trans ((le_add_of_nonneg_right (sizeLogCost_nonneg S)).trans
          ((Finset.single_le_sum (fun i _ => hShiftNonneg i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨hFst, -, hThird⟩ := hTRpow S x (y j) hXGood hYGood
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx hThird) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (hAux S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.translateWitt (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end ArithmeticCore.NumberFields.SlopeEstimates
