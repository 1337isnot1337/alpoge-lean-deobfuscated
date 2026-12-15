/- Reading edition
Constructs finite approximations of the unit disk containing four reference points and
derives opposite-side distance bounds and a quantitative alternative for tensor
valuations.
-/

module

public import P.Auxiliary.L.LogarithmicLowerBoundForFlatValuationsPart2
public import P.Auxiliary.F.FourPointViolationFlatnessPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace Liouville

theorem exists_fine_grid_net {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : CellSide → Λ) (π : EuclideanPlane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = referencePoint l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, hCentersMemBall, ht⟩ := (isCompact_closedBall (0 : EuclideanPlane) 1).elim_nhds_subcover
    (fun x => Metric.ball x κ) fun x _ => Metric.ball_mem_nhds x hκ
  let S := t ∪ univ.image referencePoint
  let e : CellSide → S := fun l => ⟨referencePoint l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  refine ⟨S, inferInstance, inferInstance, Subtype.val, e, fun p =>
    if h : ∃ c ∈ t, p ∈ Metric.ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ => rfl, fun p hp => ?_⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hp))
  have h : ∃ c ∈ t, p ∈ Metric.ball c κ := ⟨c, hc, hpc⟩
  simp only [h, ↓reduceDIte]
  exact ⟨(Metric.mem_ball.1 h.choose_spec.2).le, mem_closedBall_zero_iff.1 (hCentersMemBall _ h.choose_spec.1)⟩

theorem point_embedding_injective : Function.Injective referencePoint := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg (fun x : EuclideanPlane => (x 0, x 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> first | rfl | norm_num [referencePoint] at h'

theorem dist_sq_gadget_points (b c : Bool) : dist (referencePoint (0, b)) (referencePoint (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [referencePoint, Real.dist_eq]

variable {Λ : Type} {pos : Λ → EuclideanPlane} {e : CellSide → Λ}

def NotOppositePair (e : CellSide → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem notOppositePair_cross (he : ∀ l, pos (e l) = referencePoint l) (b c : Bool) :
    NotOppositePair e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have inj : Function.Injective e := fun l l' h => point_embedding_injective (by rw [← he l, ← he l', h])
  exact zero_ne_one (α := Fin 2) ((congrArg Prod.fst (inj (Prod.mk.inj h).1)).trans
    (congrArg Prod.fst (inj (Prod.mk.inj h).2)).symm)

theorem sum_opposite_dist_le (he : ∀ l, pos (e l) = referencePoint l) (f : TensorValuation Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, NotOppositePair e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ s ^ 2 * 128 := fun b c => by
    have := pow_le_pow_left₀ (f.d_nonneg _ _) (h _ _ (notOppositePair_cross he b c)) 2
    rwa [mul_pow, he, he, dist_sq_gadget_points] at this
  have hq := f.distance_bounds (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.d_comm (e (1, true)) (e (0, false)), f.d_comm (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  nlinarith [hs, side true true, side false true, side false false, side true false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem val_oppositeDelta_le (f : TensorValuation Λ) (e : CellSide → Λ) (Q : Type) [Fintype Q] [DecidableEq Q]
    [Nonempty Q] :
    f.val (mkLabeled (oppositeSideDelta Q) e) ≤
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have hOppositeSideDeltaNeZero : oppositeSideDelta Q ≠ 0 := fun h => by simpa [oppositeSideDelta] using congrFun h fun _ => Classical.ofNonempty
  refine (f.mono _ (edgeDiagonal (fun (i : Fin 2) b => (i, !b)) fun _ => Q) e
    (RatRestricts.sub' (fun _ q _ => q) fun z => by simp [oppositeSideDelta, edgeDiagonal]) hOppositeSideDeltaNeZero).trans_eq ?_
  rw [f.edgeDiagonal, sum_mul]
  rfl

theorem flat_near_gadget_trichotomy (F : Flat) {ι : Type} (l : ι → LabeledTensor EuclideanPlane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1)
    {δ κ : ℝ} (hκ : 0 < κ) (hScaleLe20 : ∀ i, 4 * (κ * (l i).logFormatSize) ≤ δ) :
    ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane) (e : CellSide → Λ) (π : EuclideanPlane → Λ),
      (∀ l, pos (e l) = referencePoint l) →
      (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : LabeledTensor EuclideanPlane) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.logFormatSize ≤ N →
        (∀ G : Flat, G.asympMonotoneAll → G.PositivelyHomogeneous → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : TensorValuation Λ, f.asympMonotoneAll → (∀ p q, NotOppositePair e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (mkLabeled (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤
            f.val (mkLabeled (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (mkLabeled x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hr⟩ := exists_gap_for_flat_approximation κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN hV f hf hd => ?_⟩
  by_contra! hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨G, hG, hGAux, hGSpec⟩ := hr Λ pos e he GrowthClass.allFunctions f hf hd h1.le
  have back : ∀ z : LabeledTensor EuclideanPlane, (∀ u, ‖z.y u‖ ≤ 1) → ∀ M, z.supportLogLe M →
      G.val z ≤ f.val (mkLabeled z.T (π ∘ z.y)) + 2 * κ * M := fun z hz M hM => by
    have h4 : G.val z ≤ G.val (mkLabeled z.T (pos ∘ π ∘ z.y)) + κ * M :=
      G.val_le_of_close (x := mkLabeled z.T (pos ∘ π ∘ z.y)) hM z.y hκ.le fun u => by
        rw [G.distEq, dist_comm]; exact (hπ _ (hz u)).1
    have h5 : G.val (mkLabeled z.T (pos ∘ π ∘ z.y)) ≤ f.val (mkLabeled z.T (π ∘ z.y)) + κ * M :=
      hGSpec (mkLabeled z.T (π ∘ z.y)) M hM fun u => (hπ _ (hz u)).2
    linarith
  have hvx := hV G hG hGAux fun i => by
    have hValGatherLe : F.val (mkLabeled (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).logFormatSize :=
      F.val_le_of_close (x := l i) (l i).bound_self _ hκ.le fun u => by
        rw [F.distEq]; exact (hπ _ (hl i u)).1
    linarith [back (l i) (hl i) _ (l i).bound_self, h2 i, hScaleLe20 i]
  obtain ⟨A, hA, hA'⟩ := x.bound_self
  linarith [back x hx N ⟨A, hA, hA'.trans hN⟩]

end Liouville

end AuxiliaryTheory
