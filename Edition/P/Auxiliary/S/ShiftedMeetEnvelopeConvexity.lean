/- Reading edition
Constructs the least upper bound of parametrized shifted meets and proves that it
satisfies the CAT(0) squared distance inequality against every comparison point.
-/

module

public import P.Auxiliary.I.ImportedChainMetricAndShiftIdentities
import P.Auxiliary.I.IntegralTailsAndShiftedGridBounds
import P.Auxiliary.S.ShiftLatticeMetricCompleteness
import P.Auxiliary.S.ShiftedMeetEnvelopeEstimates

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.ShiftedMeetEnvelope
open ImportedChain ShiftValuedLattice ValuedLattice
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

private theorem tendsto_dist_of_isLUB {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => dist2 (J n) M) atTop (𝓝 0) := by
  have hClosure3 : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => rel_nonneg ..) (fun _ => rel_sup_left_le2 ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', hMem4, val'⟩ := exists_lub_directed supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact val_mono (lub.1 hx)⟩
  obtain rfl := lub.unique hMem4
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (valDist_nonneg ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, controlled_approx_of_same_point, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(hClosure3 hx).eventually_lt_const (half_pos hε)] with n hn
  rw [valDist_of_le (le n)]
  linarith [val_sub_eq_rel_sub x (J n), rel_nonneg (J n) x]

variable (F G : ImportedChain L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem exists_envelope : ∃ M : ImportedChain L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.sup2 G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.monotone_shift_pt (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [shift_zero2] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.monotone_shift_pt (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [shift_zero2] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := exists_lub_directed (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.sup2 G).pt, by rintro _ ⟨x, hx, rfl⟩; exact val_mono (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := integrable_of_between_chain_pts (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((ShiftValuedLattice.shift r).monotone (lub.1 (mem_range_self s)))

private theorem dist_sq_envelope_le {M : ImportedChain L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : ImportedChain L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have hundred_le_lam : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos clippedFloor start stop sum using fun n : ℕ =>
    exists_submodule_ge_scaled_integral (continuous_dist_sq_term F G H τ) (continuous_distancePotential F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => dist2 (toBoundedStep F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_dist_of_isLUB (range_nonempty _) hM (fun n => bounded_step_le_exp F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => rel_nonneg ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [hundred_le_lam.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n eventually_low_gap_top one
    obtain ⟨j, hj, controlled_approx_of_same_point⟩ := exists_grid_point_dist_le (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (rel_anti_right _ (term_le_bounded_step F G τ _ _ hj)).trans ((rel_term_le F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (controlled_approx_of_same_point.trans (clippedFloor n)) rank_nonneg2
  have bound := ((tendsto_bound F G H τ).comp hundred_le_lam).add small
  refine le_of_forall_pos_le_add fun ε hε => dist_sq_le_of_tendsto_pt lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (dist_sq_bounded_step_le F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem exists_envelope_dist_sq_le : ∃ M : ImportedChain L,
    IsLUB (range fun s => ShiftValuedLattice.shift (τ * s) F.pt ⊓ ShiftValuedLattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (exists_envelope F G hτ).imp fun _ hM => ⟨hM, dist_sq_envelope_le F G hτ hM⟩

end AuxiliaryTheory.ShiftedMeetEnvelope
