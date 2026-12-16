/- Reading edition
Defines the line law and the swap, cancellation, limit and Teichmüller word inputs, proves
several of them, and combines all inputs to construct orbit lines from orbit points.
-/

import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly
import P.NumberFields.W.WittFrameCompletionAndFiltrationLimits

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : EquivariantGaussianEmbedding m Ω κ}

def lineLawHolds (O : WittOrbitPoints X) (v : WittCoordinates3 p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | compatibleAt 1 0 N} y ∧
    (y ⊞₂ X.ζ (cyclicSubmodule (basisVector 0) (m + 1 - j))) ⊞₂ X.ζ (spanSingleton (basisVector 0)) =
        O.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (spanSingleton (basisVector 0))

def IsSwapGenerator (g : LinearGroup p m) (i : ℕ) : Prop := ∀ l, g.1 (basisVector l) = basisVector (Equiv.swap 0 i l)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

def ZeroDistanceEq : Prop := ∀ (L : Type) [CompleteValuedLattice L] (x y : Filtration2 L), ControlledApprox x y 0 → x = y

def ShiftCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : EquivariantGaussianEmbedding m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | compatibleAt 1 0 N} x → X.Over {N | compatibleAt 1 0 N} y →
  ControlledApprox ((x ⊞₂ X.ζ (cyclicSubmodule (basisVector 0) k)) ⊞₂ X.ζ (spanSingleton (basisVector 0)))
      ((y ⊞₂ X.ζ (cyclicSubmodule (basisVector 0) k)) ⊞₂ X.ζ (spanSingleton (basisVector 0))) c → ControlledApprox x y c

def OverClosedUnderLimits : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : EquivariantGaussianEmbedding m Ω κ) (𝒩 : Set (Condition p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → HasGeometricApproximation p x y → X.Over 𝒩 y

def TeichmullerWordApprox : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittCoordinates3 p), w 0 = 0 →
  ∃ u : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ u, l.1 0 = 0) ∧ (teichmullerWordSum u).CompatibleOrder (m + 1) w

def OrbitPointCompatInvariance : Prop := FiltrationApproximationLaws → TeichmullerWordApprox → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (O : WittOrbitPoints X) (w w' : WittCoordinates3 p),
  w 0 = 0 → w' 0 = 0 → w.CompatibleOrder (m + 1) w' → O.pt w = O.pt w'

def OrbitLineBaseCase : Prop := FiltrationApproximationLaws → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : EquivariantGaussianEmbedding m Ω κ) (O : WittOrbitPoints X) (a : LevelVector p m) (j : ℕ),
  a 0 = 0 → IsPrimitive2 a → j ≤ m + 1 → lineLawHolds O (liftLevelVector a) j (X.ζ (cyclicSubmodule a j))

def LineLawGeneratorMove : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : EquivariantGaussianEmbedding m Ω κ) (O : WittOrbitPoints X) (g : LinearGroup p m) (v : WittCoordinates3 p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 → lineLawHolds O v j y →
      lineLawHolds O (liftedGeneratorAction g v) j (X.a g • y)

def LineLawTorusMove : Prop := FiltrationApproximationLaws → ShiftCancellation → OverClosedUnderLimits → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (O : WittOrbitPoints X) (a : ℕ) (t : (PrimeFieldClosure p)ˣ)
  (v : WittCoordinates3 p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → lineLawHolds O v j y →
  ∃ y', lineLawHolds O (v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) j y' ∧
    HasGeometricApproximation p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y) y'

def SwapFixesLineZeta : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : EquivariantGaussianEmbedding m Ω κ) (g : LinearGroup p m) (i : ℕ) (a : LevelVector p m) (j : ℕ),
  a 0 = 0 → a i = 0 → IsSwapGenerator g i → X.a g • X.ζ (cyclicSubmodule a j) = X.ζ (cyclicSubmodule a j)

def SwapCommutation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : LinearGroup p m) (i : ℕ), IsSwapGenerator s i →
    g.1 (basisVector 0) = basisVector 0 →
  g.1 (basisVector i) = basisVector i → modularAction g (hyp 1 0) = hyp 1 0 → modularAction g (hyp 1 i) = hyp 1 i → s * g = g * s

def SwapFixesTorusLimit : Prop := FiltrationApproximationLaws → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : EquivariantGaussianEmbedding m Ω κ) (s : LinearGroup p m) (i a : ℕ) (t : (PrimeFieldClosure p)ˣ) (y y' : Ω.F),
  IsSwapGenerator s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  HasGeometricApproximation p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y) y' → X.a s • y' = y'

def PrimitiveClosureCriterion : Prop := WittMatrixGenerationModPow → WittFrameCompletion →
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (WittCoordinates3 p)),
  (∀ a : LevelVector p m, IsPrimitive2 a → (∀ f ∈ F, a f = 0) → liftLevelVector a ∈ C) →
  (∀ v v' : WittCoordinates3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.CompatibleOrder (m + 1) v' →
      v' ∈ C) →
  (∀ (g : LinearGroup p m) (v : WittCoordinates3 p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (basisVector f) = basisVector f ∧ modularAction g (hyp 1 f) = hyp 1 f) → liftedGeneratorAction g v ∈ C) →
  (∀ (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (v : WittCoordinates3 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a) ∈ C) →
  ∀ v : WittCoordinates3 p, v.IsPrimitive3 → (∀ f ∈ F, v f = 0) → v ∈ C

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

def TeichmullerDigitsGiveWords : Prop := teichmullerExpansionModPow → TeichmullerWordApprox

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem smul_apply_eq_zero {v : WittCoordinates3 p} {l : ℕ} (c : ResidueClosureWittVectors p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem compatible_order_smul {v v' : WittCoordinates3 p} {n : ℕ} (c : ResidueClosureWittVectors p) (h : v.CompatibleOrder n v') :
    (c • v).CompatibleOrder n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem apply_supSupport_succ_eq_zero (v : WittCoordinates3 p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem orbitLines_of_orbitPoints (digits : teichmullerExpansionModPow) (zero : ZeroDistanceEq) (cancel : ShiftCancellation)
    (overClosed : OverClosedUnderLimits)
    (cmFieldPropertiesProof : TeichmullerDigitsGiveWords) (limitStep2 : OrbitPointCompatInvariance) (base : OrbitLineBaseCase) (move : LineLawGeneratorMove) (torAction : LineLawTorusMove)
    (swapFixesLine : SwapFixesLineZeta) (swapCommutation : SwapCommutation) (swapFixesLimit : SwapFixesTorusLimit) (closureCriterion : PrimitiveClosureCriterion) :
        OrbitLinesOfOrbitPoints := by
  intro lim hEvalSingle toPoint p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', lineLawHolds O v j y → lineLawHolds O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact ControlledApprox.refl2 _ le_rfl))
  let line : WittCoordinates3 p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (lineLawHolds O v j)
  have hLineEq : ∀ {v j y}, lineLawHolds O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (lineLawHolds O v j) ⟨y, hy⟩) hy
  have hLineCompat : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.CompatibleOrder (m + 1) v' →
      O.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) = O.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v') :=
          fun v v' j h0 hZero10 hc =>
    limitStep2 lim (cmFieldPropertiesProof digits) p m Ω κ X O _ _ (smul_apply_eq_zero _ h0) (smul_apply_eq_zero _ hZero10)
            (compatible_order_smul _ hc)
  let C : ℕ → Set (WittCoordinates3 p) := fun i =>
      {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, lineLawHolds O v j y ∧
    ∀ s : LinearGroup p m, IsSwapGenerator s i → X.a s • y = y}
  have hMemCOfZeros : ∀ i (v : WittCoordinates3 p), v.IsPrimitive3 → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have hZeroMemPair : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have hIMemPair : i ∈ ({0, i} : Finset ℕ) := by simp
    refine closureCriterion hEvalSingle toPoint p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (cyclicSubmodule a j), base lim p m Ω κ X O a j (hF 0 hZeroMemPair) ha hj,
        fun s hs => swapFixesLine p m Ω κ X s i a j (hF 0 hZeroMemPair) (hF i hIMemPair) hs⟩
    · intro v v' hWitness hInSet2 hVPrime hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := hWitness (hInSet2 0 hZeroMemPair) (hInSet2 i hIMemPair) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, hLineCompat v v' j (hInSet2 0 hZeroMemPair) (hVPrime 0 hZeroMemPair) hc]⟩, hs⟩
    · intro g v hWitness hInSet2 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := hWitness (hInSet2 0 hZeroMemPair) (hInSet2 i hIMemPair) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (hInSet2 0 hZeroMemPair) (hg 0 hZeroMemPair).1 (hg 0 hZeroMemPair).2 hy,
          fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, swapCommutation p m g s i hs' (hg 0 hZeroMemPair).1 (hg i hIMemPair).1 (hg 0 hZeroMemPair).2 (hg i hIMemPair).2,
          map_mul,
        mul_smul, hs s hs']
    · intro a t v hWitness hInSet2 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := hWitness (hInSet2 0 hZeroMemPair) (hInSet2 i hIMemPair) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ hZeroMemPair)
      have hai : a ≠ i := fun e => ha (e ▸ hIMemPair)
      obtain ⟨y', hy', ht⟩ := torAction lim cancel overClosed p m Ω κ X O a t v j y ha0 (hInSet2 0 hZeroMemPair) hj hy
      exact ⟨y', hy', fun s hs' => swapFixesLimit lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → lineLawHolds O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := hMemCOfZeros _ v hu h0 (apply_supSupport_succ_eq_zero v) h0 (apply_supSupport_succ_eq_zero v) j hj
    rw [hLineEq hy]
    exact hy
  refine ⟨{
    toWittOrbitPoints := O
    line := line
    congr := ?_
    int := ?_
    shiftBound4 := ?_
    unitScale2 := ?_
    swap := ?_
    hSmulSupported := ?_
    val_sup_add_val_inf2 := ?_ }⟩
  · intro v v' j h0 hZero10 hu hj hc
    have hg := good v j h0 hu hj
    exact (hLineEq (y := line v j) ⟨hg.1, by rw [hg.2, hLineCompat v v' j h0 hZero10 hc]⟩).symm
  · intro a j h0 ha hj
    exact hLineEq (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (hLineEq (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := torAction lim cancel overClosed p m Ω κ X O a t v j _ ha h0 hj
        (good v j h0 hu hj)
    rw [hLineEq hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := hMemCOfZeros i v hu h0 hi h0 hi j hj
    rw [hLineEq hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels

theorem zero_distance_eq : ZeroDistanceEq := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace ShiftCancellation

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : EquivariantGaussianEmbedding m Ω κ}

theorem compatibleAt_positivelyHomogeneous {N : Condition p m} (h : compatibleAt 1 0 N) : SplitsByLevel (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using CoordinateSplitting.homogeneous_single_of_split (N' := ⊥) le bot_le 1
  · have line : spanSingleton (basisVector 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ spanSingleton (basisVector 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line,
          (CoordinateSplitting.isCompl_basisLine_hyp (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact CoordinateSplitting.homogeneous_single_of_split inf_le_left le_rfl 1

theorem coordGradingZero_cancels_of_over {x : Ω.F} (hx : X.Over {N | compatibleAt 1 0 N} x) : (X.coordGrading 0).CancelsOnSteps x := by
  have eval_pairing_cancels := hx Ω (SubmoduleModel.Hom.id2 Ω.toSubmoduleModel) (FiniteRankModel.PreservesDim.id2 Ω) (X.coordGrading 0) fun N hN =>
    X.gradingOf_cancels_zeta hN.is_tame (compatibleAt_positivelyHomogeneous hN)
  have hIdApply : mapFilt (FiniteRankModel.PreservesDim.id2 Ω) x = x := Filtration2.ext rfl
  rwa [hIdApply] at eval_pairing_cancels

theorem coordGradingZero_cancels_basisLine (k : ℕ) : (X.coordGrading 0).CancelsOnSteps (X.ζ (cyclicSubmodule (basisVector 0) k)) := by
  have hBotAux := CoordinateSplitting.homogeneous_single_of_split (p := p) (m := m) (N := ⊥) bot_le
      (CoordinateSplitting.linePoint_le_span (basisVector 0) k) 1
  rw [bot_sup_eq] at hBotAux
  exact X.gradingOf_cancels_zeta (.inl (linePoint_fg _ _)) hBotAux

end ShiftCancellation

open ShiftCancellation in
theorem shift_cancellation : ShiftCancellation := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : Filtration2.IsOpposite (X.ζ (spanSingleton (basisVector 0))) (X.coordGrading 0).down2 := X.coordGrading_up 0 ▸ (X.coordGrading 0).up_down_opposite
  have hXCoordSpec := (X.coordGrading 0).up_down_opposite.compatible_box (coordGradingZero_cancels_of_over hx) (coordGradingZero_cancels_basisLine k)
  have hYCoordSpec := (X.coordGrading 0).up_down_opposite.compatible_box (coordGradingZero_cancels_of_over hy) (coordGradingZero_cancels_basisLine k)
  rw [X.coordGrading_up 0] at hXCoordSpec hYCoordSpec
  have controlled_approx_of_same_point := h.cancel_box_right hz hXCoordSpec hYCoordSpec
  have sup : (⊥ : Condition p m) ⊔ cyclicSubmodule (PrimeCoordinates.basisImage 1 0) k = cyclicSubmodule (basisVector 0) k := bot_sup_eq _
  rw [← sup] at controlled_approx_of_same_point
  have hBotResult := EquivariantGaussianEmbedding.controlled_approx_cancel_line (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy controlled_approx_of_same_point
  simpa [X.isGaussianEmbedding.bot, box_zero] using hBotResult

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

section

open Filter Topology
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem cellSplit_iInf (n : GradingRep M) {ι : Type} (S : ι → M.Sub Unit)
    (h : ∀ i, n.IsCellSplit (S i)) :
    n.IsCellSplit (⨅ i, S i) := by
  obtain ⟨C, -, -, eval_pairing_cancels⟩ := n.exists_cellDecomposition
  refine (eval_pairing_cancels _).1 (cellSplit_of_stab fun E _ => ?_)
  refine le_iInf fun i => (SubmoduleModel.Sub.map_end_mono _ (iInf_le S i)).trans ?_
  exact stab_funCalc ((eval_pairing_cancels (S i)).2 (h i)) _

private theorem step_eq_iInf_of_tendsto {L : Type} [CompleteValuedLattice L] (z : ℕ → Filtration2 L) (w : Filtration2 L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (controlled_approx_of_same_point : ∀ D, ControlledApprox (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (controlled_approx_of_same_point D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((controlled_approx_of_same_point D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem cancelsOnSteps_of_limit {p : ℕ} (hp : 1 < p) (n : GradingRep M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.CancelsOnSteps (z D)) (lim : HasGeometricApproximation p z w) : n.CancelsOnSteps w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, hD0⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp
        (tendsto_add_atTop_nat D₀))
  have controlled_approx_of_same_point : ∀ D, ControlledApprox (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (hD0 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [step_eq_iInf_of_tendsto (fun D => z (D + D₀)) w _ he controlled_approx_of_same_point a]
  exact cellSplit_iInf n _ fun D => hz (D + D₀) _

theorem over_closed_under_limits : OverClosedUnderLimits := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact cancelsOnSteps_of_limit (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (approx_mapFilt_iff h).2 hD⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector basisVector)

namespace TeichmullerDigitsGiveWords

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem teichmuller_word_sum_append (u v : List (LevelVector p m × PrimeFieldClosure p)) : teichmullerWordSum (u ++ v) = teichmullerWordSum u + teichmullerWordSum v := by
  simp [teichmullerWordSum, List.map_append, List.sum_append]

theorem teichmullerWordSum_flatMap {ι : Type} (L : List ι) (f : ι → List (LevelVector p m × PrimeFieldClosure p)) :
    teichmullerWordSum (L.flatMap f) = (L.map fun i => teichmullerWordSum (f i)).sum := by
  induction L with
  | nil => simp [teichmullerWordSum]
  | cons a L ih => simp [List.flatMap_cons, teichmuller_word_sum_append, ih]

theorem liftLevelVector_single_pPow (l c : ℕ) (hc : c < m + 1) :
    liftLevelVector (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : LevelVector p m) =
        Finsupp.single l ((p : ResidueClosureWittVectors p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold liftLevelVector
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def basisPrimePowerWord2 (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) : List (LevelVector p m × PrimeFieldClosure p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem teichmuller_word_sum_basis_prime_power2 (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) (hn : n ≤ m + 1) :
    teichmullerWordSum (basisPrimePowerWord2 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n,
          (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [basisPrimePowerWord2, teichmullerWordSum]
  | succ n ih =>
    have hlast := liftLevelVector_single_pPow (p := p) (m := m) l n (by omega)
    rw [basisPrimePowerWord2, List.range_succ, List.map_append, teichmuller_word_sum_append, ← basisPrimePowerWord2, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [teichmullerWordSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end TeichmullerDigitsGiveWords

open TeichmullerDigitsGiveWords in
theorem teichmuller_words_of_digits : TeichmullerDigitsGiveWords := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => basisPrimePowerWord2 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, basisPrimePowerWord2,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hLNeZero : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hLNeZero]
  · intro l
    rw [teichmullerWordSum_flatMap, Finset.sum_map_toList w.support fun i =>
        teichmullerWordSum (basisPrimePowerWord2 (m := m) i (t i) (m + 1))]
    simp only [teichmuller_word_sum_basis_prime_power2 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end
