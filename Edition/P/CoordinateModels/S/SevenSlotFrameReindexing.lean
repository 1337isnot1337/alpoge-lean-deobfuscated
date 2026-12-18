/- Reading edition
Builds sevenSlotEquiv on seven-slot Witt coordinates, shows reindexSevenSlotFrame
preserves Uniform2, and matches stageSubspace lattice evaluations to geometric
cells and constraints under P.A = s.A * σ, P.N = s.N * σ, and P.Δ = s.ε * P.N.
-/

module

public import P.CoordinateModels.G.GaussianGeometricPointFromFiltrations
public import P.CoordinateModels.A.AffineWeightedWittSystemData
public import P.CoordinateModels.L.LatticeExpressionsAndStageData

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : GrowthScaleModels.PrimePowerCombination W n} {κ : ℝ}

private def toSevenSlotCoord (n : ℕ) : SevenSlotIndex n → CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)
  | none => CoordinateModels.WittPolynomials.lastSlotCoordinate n
  | some q => CoordinateModels.WittPolynomials.firstSixCoordinate q

private theorem toSevenSlotCoord_val (β : SevenSlotIndex n) : (toSevenSlotCoord n β).1 = (β.slot, β.depth3) := by cases β <;> rfl

private theorem bijective_toSevenSlotCoord (n : ℕ) : Function.Bijective (toSevenSlotCoord n) := by
  constructor
  · intro β β' h
    have h' : (β.slot, β.depth3) = (β'.slot, β'.depth3) := by rw [← toSevenSlotCoord_val, ← toSevenSlotCoord_val, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [CoordinateModels.WittPolynomials.sevenSlotDepth] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [CoordinateModels.WittPolynomials.sevenSlotDepth, hl] using hj⟩), rfl⟩

theorem exists_sevenSlotCoord_equiv (n : ℕ) : ∃ e : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n) ≃ SevenSlotIndex n, ∀ β, (e β).slot = β.1.1 ∧ (e β).depth3 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bijective_toSevenSlotCoord n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (bijective_toSevenSlotCoord n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, toSevenSlotCoord_val]
  exact ⟨rfl, rfl⟩
def sevenSlotEquiv (n : ℕ) : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n) ≃ SevenSlotIndex n := (exists_sevenSlotCoord_equiv n).choose
theorem sevenSlotEquiv_slot (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) : (sevenSlotEquiv n β).slot = β.1.1 := ((exists_sevenSlotCoord_equiv n).choose_spec β).1
theorem sevenSlotEquiv_level (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) : (sevenSlotEquiv n β).depth3 = β.1.2 := ((exists_sevenSlotCoord_equiv n).choose_spec β).2
def reindexSevenSlotFrame (E : SevenSlotBranch n → SampleDomain → ZMod (p ^ n)) : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n) × Bool → SampleDomain → ZMod (p ^ n) :=
  fun q => E (sevenSlotEquiv n q.1, q.2)
private def pairedSevenSlotEquiv (n : ℕ) : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n) × Bool ≃ SevenSlotBranch n := (sevenSlotEquiv n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem nondegenerate_reindex {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → SampleDomain → ZMod (p ^ n)} (h : Uniform2 fun ω α => E α ω) : Uniform2 fun ω α => E (i α) ω :=
  h.comp (uniform_fibers_equiv (i.symm.arrowCongr (Equiv.refl _)))
theorem nondegenerate_reindexSevenSlotFrame {E : SevenSlotBranch n → SampleDomain → ZMod (p ^ n)} (h : Uniform2 fun ω α => E α ω) : Uniform2 fun ω α => reindexSevenSlotFrame E α ω :=
  nondegenerate_reindex (pairedSevenSlotEquiv n) h
theorem sevenSlot_level_lt (hn : 0 < n) (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) : coordLevel _ β < n := by
  refine β.2.trans_le ?_
  unfold CoordinateModels.WittPolynomials.sevenSlotDepth
  split_ifs
  exacts [hn, le_rfl]
theorem exists_coord_index_of_slot (hn : 0 < n) (l : Fin 7) : ∃ β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold CoordinateModels.WittPolynomials.sevenSlotDepth
  split_ifs
  exacts [one_pos, hn]
theorem sevenSlot_coords_nonempty (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (coordinatesOverSlots (CoordinateModels.WittPolynomials.sevenSlotDepth n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := exists_coord_index_of_slot hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem slot_count_eq_card (T : Finset (Fin 7)) : sevenSlotCoordinateCount n T = (coordinatesOverSlots (CoordinateModels.WittPolynomials.sevenSlotDepth n) T).card :=
  (Finset.card_equiv (sevenSlotEquiv n) fun β => by simp [coordinatesOverSlots, sevenSlotEquiv_slot]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : MeasureLattice Ω L) {F : B → Set Ω}

private theorem cell_finset_iInter (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellUniv
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.cellInter _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem cell_finset_iUnion (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.cellUnion _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem le_cell_forall_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_finset_iInter C hF]
  simp

private theorem cell_exists_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_finset_iUnion C hF]
  simp
end Finite

section WeightedCoordSums
variable (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (ω : SampleSpace (CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)))

private theorem single_comp_sevenSlotEquiv : (Pi.single (sevenSlotEquiv n β) 1 : SevenSlotIndex n → ℝ≥0) ∘ sevenSlotEquiv n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem weighted_sum_single_both : weightedGaussianCoordSum (Pi.single β 1) (Pi.single β 1) ω = coordSum ω β := by
  simp [weightedGaussianCoordSum, coordSum, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem weighted_sum_single_right : weightedGaussianCoordSum 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [weightedGaussianCoordSum, Pi.single_apply, apply_ite NNReal.toReal]

private theorem weighted_sum_zero_one : weightedGaussianCoordSum 0 1 ω = ∑ β, (ω β).2 := by
  simp [weightedGaussianCoordSum]
end WeightedCoordSums

variable {E : SevenSlotBranch n → SampleDomain → ZMod (p ^ n)} (d : GaussianFiltrationData ζ κ (coordLevel (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (reindexSevenSlotFrame E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem reindex_shift_eq_shearFrame (y : CoordinateFamily (ZMod (p ^ n))) (E : SevenSlotBranch n → SampleDomain → ZMod (p ^ n)) :
    pairedShear y E ∘ pairedSevenSlotEquiv n = shearFrame (fun β => ((y β.1.1).val : ℤ)) (reindexSevenSlotFrame E) := by
  funext ⟨β, b⟩
  cases b
  · simp [pairedSevenSlotEquiv, pairedShear, shearFrame, reindexSevenSlotFrame, sevenSlotEquiv_slot]
  · rfl
include d in
theorem frame_step_eq_geometric_step (x : StageDatum (CoordinateFamily (ZMod (p ^ n))) n) : stageSubspace ζ E σ x =
    d.toGeometricPoint.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ sevenSlotEquiv n) (x.t ∘ sevenSlotEquiv n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have hNondegFamily : Uniform2 fun ω α => pairedShear x.y E α ω := by
    have h := nondegenerate_reindex (pairedSevenSlotEquiv n).symm (d.nondegenerate_shearFrame fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← reindex_shift_eq_shearFrame, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (pairedShear x.y E) (pairedSevenSlotEquiv n).toEmbedding (wt x.s x.t) hNondegFamily
    fun q hq => absurd ((pairedSevenSlotEquiv n).surjective q.1) hq
  have weights : (fun q : (CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n) × Bool) × Fin n => wt x.s x.t (pairedSevenSlotEquiv n q.1, q.2)) =
      pairedLevelWeights n (coordLevel _) (x.s ∘ sevenSlotEquiv n) (x.t ∘ sevenSlotEquiv n) := by
    funext q
    simp [wt, pairedLevelWeights, pairedSevenSlotEquiv, sevenSlotEquiv_level]
  rw [Equiv.coe_toEmbedding, reindex_shift_eq_shearFrame, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem zero_shift_step_eq_cell (s t : SevenSlotIndex n → ℝ≥0) (c : ℝ) :
    stageSubspace ζ E σ ⟨0, s, t, c⟩ = d.toGeometricPoint.C.cell {ω | c * σ ≤ weightedGaussianCoordSum (s ∘ sevenSlotEquiv n) (t ∘ sevenSlotEquiv n) ω} := by
  rw [frame_step_eq_geometric_step d, ← d.toGeometricPoint.zero_eq_cell]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem volume_step_eq_coord_sum_cell (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (α : ℝ) :
    stageSubspace ζ E σ (InfiniteDepthScaling.singleSlotDatum n (sevenSlotEquiv n β) α) = d.toGeometricPoint.C.cell {ω | α * σ ≤ coordSum ω β} := by
  simp only [InfiniteDepthScaling.singleSlotDatum, zero_shift_step_eq_cell d, single_comp_sevenSlotEquiv, weighted_sum_single_both]
private theorem right_single_step_eq_nonneg_cell (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) :
    stageSubspace ζ E σ ⟨0, 0, Pi.single (sevenSlotEquiv n β) 1, 0⟩ = d.toGeometricPoint.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [zero_shift_step_eq_cell d, single_comp_sevenSlotEquiv, Pi.zero_comp, weighted_sum_single_right, zero_mul]
private theorem measurableSet_coord_sum_ge (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) (a : ℝ) : MeasurableSet {ω : SampleSpace _ | a ≤ coordSum ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_coordSum)
private theorem measurableSet_second_nonneg (β : CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) : MeasurableSet {ω : SampleSpace _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : InfiniteDepthScaling} {P : StripData} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem eval_M_eq_geometric_M : (s.M n).eval (stageSubspace ζ E σ) = d.toGeometricPoint.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := le_cell_forall_iff d.toGeometricPoint.C (S := S) fun β => (measurableSet_coord_sum_ge (n := n) β P.A).inter (measurableSet_second_nonneg β)
  simp only [d.toGeometricPoint.C.cellInter _ _ (measurableSet_coord_sum_ge _ _) (measurableSet_second_nonneg _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [InfiniteDepthScaling.M, LatticeExpression.le_infList_eval_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    LatticeExpression.eval_inf, LatticeExpression.eval_atom, le_inf_iff, (sevenSlotEquiv n).forall_congr_right.symm, volume_step_eq_coord_sum_cell d, right_single_step_eq_nonneg_cell d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (sevenSlotEquiv n).apply_symm_apply none, volume_step_eq_coord_sum_cell d]
  exact (h _).1
include hA hN hΔ
theorem eval_lower_eq_geometric_lower : (s.baseLatticeExpr n).eval (stageSubspace ζ E σ) = d.toGeometricPoint.exceptionalCell P := by
  have hMeasurableExistsBeta : MeasurableSet {ω : SampleSpace (CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) | ∃ β, P.A + P.Δ ≤ coordSum ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurableSet_coord_sum_ge β _
  have hMeasurableSumGeN : MeasurableSet {ω : SampleSpace (CoordinateModels.WittPolynomials.CoordIndex (CoordinateModels.WittPolynomials.sevenSlotDepth n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : stageSubspace ζ E σ (s.cut2 n 1 1) = d.toGeometricPoint.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [InfiniteDepthScaling.cut2, zero_shift_step_eq_cell d, ← weighted_sum_zero_one, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [InfiniteDepthScaling.baseLatticeExpr, LatticeExpression.eval_inf, eval_M_eq_geometric_M d hA, GeometricPoint2.exceptionalCell, StripData.exceptionalRegion, d.toGeometricPoint.C.cellInter _ _ P.measurableSet_lower_region (hMeasurableExistsBeta.union hMeasurableSumGeN),
    d.toGeometricPoint.C.cellUnion _ _ hMeasurableExistsBeta hMeasurableSumGeN]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_exists_le_iff d.toGeometricPoint.C fun β => measurableSet_coord_sum_ge (n := n) β (P.A + P.Δ)).symm)
  simp only [LatticeExpression.supList_eval_le_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, LatticeExpression.eval_atom,
    (sevenSlotEquiv n).forall_congr_right.symm, volume_step_eq_coord_sum_cell d, cut, scale]
theorem eval_shift_constraint (z : CoordinateFamily (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (stageSubspace ζ E σ) =
    d.toGeometricPoint.M P ⊓ d.toGeometricPoint.Y (fun β => ((z β.1.1).val : ℤ)) (finsetIndicator (coordinatesOverSlots _ T)) 0
      ((coordinatesOverSlots (CoordinateModels.WittPolynomials.sevenSlotDepth n) T).card * P.A - θ * P.N) ⊔ d.toGeometricPoint.exceptionalCell P := by
  have weight : (fun β : SevenSlotIndex n => if β.slot ∈ T then (1 : ℝ≥0) else 0) ∘ sevenSlotEquiv n = finsetIndicator (coordinatesOverSlots _ T) := by
    funext β
    simp [finsetIndicator, coordinatesOverSlots, sevenSlotEquiv_slot]
  have scale : (sevenSlotCoordinateCount n T * s.A - θ * s.N) * σ = (coordinatesOverSlots (CoordinateModels.WittPolynomials.sevenSlotDepth n) T).card * P.A - θ * P.N := by
    rw [slot_count_eq_card, hA, hN]; ring
  simp only [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, eval_M_eq_geometric_M d hA, eval_lower_eq_geometric_lower d hA hN hΔ, frame_step_eq_geometric_step d, InfiniteDepthScaling.slotSubsetDatum,
    weight, scale, Pi.zero_comp]
theorem eval_weight_constraint (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (stageSubspace ζ E σ) =
    d.toGeometricPoint.M P ⊓ d.toGeometricPoint.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.toGeometricPoint.exceptionalCell P := by
  have weight : (fun β : SevenSlotIndex n => ω β.slot) ∘ sevenSlotEquiv n = fun β => ω β.1.1 := funext fun β => congrArg ω (sevenSlotEquiv_slot β)
  simp only [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, eval_M_eq_geometric_M d hA, eval_lower_eq_geometric_lower d hA hN hΔ, InfiniteDepthScaling.cut2, zero_shift_step_eq_cell d,
    d.toGeometricPoint.zero_eq_cell, weight, Pi.zero_comp, hN, mul_assoc]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
