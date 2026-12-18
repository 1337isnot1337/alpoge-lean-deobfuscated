/- Reading edition
Adjoins four reference points to a finite net of the unit disk. Their cross
distances squared are 128. An s-Lipschitz bound on nonopposite pairs bounds the
sum of opposite distances by 32s, a step toward the flat valuation trichotomy.
-/

module

public import P.Auxiliary.O.OppositeSideDeltaValuationLowerBound
public import P.Auxiliary.F.FourPointFlatApproximation

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace Liouville

theorem exists_unitBall_net {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : CellSide → Λ) (π : EuclideanPlane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = referencePoint l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, hTSubset, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : EuclideanPlane) 1) hκ
  set S : Finset EuclideanPlane := ht.toFinset ∪ univ.image referencePoint
  let e : CellSide → S := fun l => ⟨referencePoint l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have hExistsNearPoint : ∀ p : EuclideanPlane, ∃ q : S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q : EuclideanPlane)‖ ≤ 1 := fun p => by
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (hTSubset hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using hExistsNearPoint
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩

theorem point_embedding_injective : Function.Injective referencePoint := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p : EuclideanPlane => p 0) h
  have h1 := congrArg (fun p : EuclideanPlane => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [referencePoint]

theorem dist_sq_gadget_points (b c : Bool) : dist (referencePoint (0, b)) (referencePoint (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [referencePoint, Real.dist_eq] <;> norm_num

variable {Λ : Type} {pos : Λ → EuclideanPlane} {e : CellSide → Λ}

def NotOppositePair (e : CellSide → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem notOppositePair_cross (he : ∀ l, pos (e l) = referencePoint l) (b c : Bool) : NotOppositePair e (e (0, b)) (e (1, c)) := by
  have hinj : ∀ l l', e l = e l' → l = l' := fun l l' h => point_embedding_injective (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)

theorem sum_opposite_dist_le (he : ∀ l, pos (e l) = referencePoint l) (f : TensorValuation Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, NotOppositePair e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ 128 * s ^ 2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.d_nonneg ..) (h _ _ (notOppositePair_cross he b c)) 2
    rwa [mul_pow, he, he, dist_sq_gadget_points, mul_comm] at h1
  have hq := f.dist_four_point_sq_le (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.d_comm (e (1, true)) (e (0, false)), f.d_comm (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem val_oppositeDelta_le (f : TensorValuation Λ) (e : CellSide → Λ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (mkLabeled (oppositeSideDelta Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have h : RatRestricts (oppositeSideDelta Q) (edgeDiagonal (fun (i : Fin 2) b => ((i, !b) : CellSide)) fun _ => Q) :=
    RatRestricts.sub' (fun _ x _ => x) fun _ => by simp [oppositeSideDelta, edgeDiagonal]
  refine (f.val_le_of_ratRestricts h e).trans_eq ?_
  rw [f.edgeDiagonal, sum_mul]
  rfl

theorem flat_near_gadget_trichotomy (F : Flat) {ι : Type} (l : ι → LabeledTensor EuclideanPlane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ : ℝ}
    (hκ : 0 < κ) (hFourKappaSizeLe : ∀ i, 4 * (κ * (l i).logFormatSize) ≤ δ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane) (e : CellSide → Λ)
      (π : EuclideanPlane → Λ), (∀ l, pos (e l) = referencePoint l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : LabeledTensor EuclideanPlane) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.logFormatSize ≤ N →
        (∀ G : Flat, G.asympMonotoneAll → G.PositivelyHomogeneous → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : TensorValuation Λ, f.asympMonotoneAll → (∀ p q, NotOppositePair e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (mkLabeled (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤ f.val (mkLabeled (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (mkLabeled x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hGammaSpec⟩ := exists_gap_for_flat_approximation κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN hV f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := hGammaSpec Λ pos e he _ f hf hd h1.le
  have below : ∀ (z : LabeledTensor EuclideanPlane) (M : ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.logFormatSize ≤ M →
      G.val z ≤ f.val (mkLabeled z.T (π ∘ z.y)) + 2 * κ * M := fun z M hz hM => by
    have hn := z.bound_self.mono hM
    have a := hle (mkLabeled z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.val_le_of_close (x := mkLabeled z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.distEq, dist_comm]; exact (hπ _ (hz u)).1
    have c : G.val z ≤ f.val (mkLabeled z.T (π ∘ z.y)) + κ * M + κ * M := b.trans (add_le_add_left a _)
    linarith
  have hGLeFAddDelta : ∀ i, G.val (l i) ≤ F.val (l i) + δ := fun i => by
    have a : F.val (mkLabeled (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).logFormatSize :=
      F.val_le_of_close (l i).bound_self (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.distEq]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, hFourKappaSizeLe i]
  linarith [hV G hG hG' hGLeFAddDelta, below x N hx hN]

end Liouville

end AuxiliaryTheory
