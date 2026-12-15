/- Reading edition
Combines estimates for the shifted meet path and its least upper bound to produce a chain
whose squared distance to any chain obeys the weighted convexity inequality.
-/

module

public import P.Auxiliary.I.ImportedChainMetricSpace
import P.Auxiliary.R.RealAnalysisForTelescopingBounds
import P.Auxiliary.C.CompletenessOfChainSpace
import P.Auxiliary.S.ShiftedMeetEnvelopeEstimatesPart2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.EnvelopeBounds
open ImportedChain ShiftValuedLattice ValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

private theorem tendsto_dist_of_isLUB {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M)
    {J : ℕ → L} (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => dist2 (J n) M) atTop (𝓝 0) := by
  let T : Set L := {y | y ≤ M ∧ Tendsto (fun n => rel y (J n)) atTop (𝓝 0)}
  have hST : S ⊆ T := fun x hx => ⟨hM.1 hx, h x hx⟩
  have hsup : SupClosed T := fun y hy z hz => ⟨sup_le hy.1 hz.1,
    squeeze_zero (fun _ => rel_nonneg _ _) (fun _ => rel_sup_left_le2 _ _ _)
      (by simpa using hy.2.add hz.2)⟩
  obtain ⟨b, hb, hvb⟩ := exists_lub_directed hsup.directedOn (ne.mono hST)
    ⟨val M, by rintro _ ⟨y, hy, rfl⟩; exact val_mono hy.1⟩
  obtain rfl : b = M := hb.unique ⟨fun y hy => hy.1, fun z hz => hM.2 fun x hx => hz (hST hx)⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy', -⟩ := hvb.exists_between (sub_lt_self (val b) (half_pos hε))
  refine (Metric.tendsto_atTop.1 hy.2 _ (half_pos hε)).imp fun N hN n hn => ?_
  have h1 := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (rel_nonneg _ _), ValuedLattice.rel] at h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg (valDist_nonneg _ _), valDist_of_le (le n)]
  linarith [val_mono (inf_le_right : y ⊓ J n ≤ J n)]

variable (F G : ImportedChain L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem exists_isLUB4 : ∃ M : ImportedChain L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  set R := range fun s => (term F G τ s).pt
  have hSupUpper : F.pt ⊔ G.pt ∈ upperBounds R := by
    rintro _ ⟨s, rfl⟩
    simp only [term, pointwise_formula]
    rcases le_total 0 s with hs | hs
    · refine le_sup_of_le_right (inf_le_right.trans ?_)
      simpa [shift_zero2] using G.monotone_shift_pt (show -(1 - τ) * s ≤ 0 by nlinarith [hτ.2])
    · refine le_sup_of_le_left (inf_le_left.trans ?_)
      simpa [shift_zero2] using F.monotone_shift_pt (show τ * s ≤ 0 by nlinarith [hτ.1])
  have h0 : (term F G τ 0).pt ∈ R := ⟨0, rfl⟩
  obtain ⟨b, hb, -⟩ := exists_lub_directed (s := lowerBounds (upperBounds R))
    (SupClosed.directedOn fun y hy z hz u hu => sup_le (hy hu) (hz hu)) ⟨_, fun u hu => hu h0⟩
    ⟨val (F.pt ⊔ G.pt), by rintro _ ⟨y, hy, rfl⟩; exact val_mono (hy hSupUpper)⟩
  have hIsLUB : IsLUB R b :=
    ⟨fun x hx => hb.1 fun u hu => hu hx, fun u hu => hb.2 fun y hy => hy hu⟩
  have hlo : (F.inf2 G).pt ≤ b := by simpa [term, pointwise_formula, ShiftValuedLattice.shift_zero2] using hIsLUB.1 h0
  have hhi : b ≤ (F.sup2 G).pt := by simpa using hIsLUB.2 hSupUpper
  obtain ⟨f₁, f₂⟩ := ImportedChain.integrable_of_between_chain_pts hlo hhi
  refine ⟨⟨b, fun s hs => hIsLUB.2 ?_, f₁, f₂⟩, hIsLUB⟩
  rintro _ ⟨t, rfl⟩
  exact ((term F G τ t).chain s hs).trans ((ShiftValuedLattice.shift s).monotone (hIsLUB.1 ⟨t, rfl⟩))

private theorem dist_sq_envelope_le {M : ImportedChain L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt)
    (H : ImportedChain L) : dist H M ^ 2 ≤
      (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  choose a δ k hδ hDeltaLeEps ha hb hsum using fun n : ℕ =>
    exists_step_approx (a := -((n:ℝ) + 1)) (b := (n:ℝ) + 1) (ε := 1 / ((n:ℝ) + 1))
      (continuous_dist_sq_term F G H τ) (continuous_distancePotential F G H τ) (by linarith) hτ (by positivity)
  have hlim : Tendsto (fun n => dist2 (toBoundedStep F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_dist_of_isLUB (range_nonempty _) hM
      (fun n => to_bounded_step_le F G fun j _ => hM.1 ⟨_, rfl⟩) ?_
    rintro _ ⟨s, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => rel_nonneg _ _) ?_
      (by simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (rank L))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have e1 : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    obtain ⟨j, hj, hj'⟩ := exists_grid_point_dist_le (a := a n) (t := s) (k := k n) (hδ n)
      (by linarith [ha n, neg_abs_le s]) (by linarith [hb n, le_abs_self s])
    refine (rel_triangle _ (term F G τ (a n + j * δ n)).pt _).trans ?_
    rw [rel_eq_zero_of_le (term_le_bounded_step F G τ (a n) (δ n) hj), add_zero]
    exact (rel_term_le F G hτ _ _).trans
      (mul_le_mul_of_nonneg_right (hj'.trans (hDeltaLeEps n)) rank_nonneg2)
  have hc := ((tendsto_bound F G H τ).comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_forall_pos_le_add fun η hη => dist_sq_le_of_tendsto_pt hlim H ?_
  filter_upwards [hc.eventually (gt_mem_nhds (add_lt_add_right hη _))] with n hn
  exact ((dist_sq_bounded_step_le F G H hτ (a n) (hδ n).le (k n)).trans (hsum n)).trans hn.le

theorem exists_envelope_dist_sq_le : ∃ M : ImportedChain L,
    IsLUB (range fun s => ShiftValuedLattice.shift (τ * s) F.pt ⊓ ShiftValuedLattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  obtain ⟨M, hM⟩ := exists_isLUB4 F G hτ
  exact ⟨M, by simpa only [term, pointwise_formula] using hM, dist_sq_envelope_le F G hτ hM⟩

end AuxiliaryTheory.EnvelopeBounds
