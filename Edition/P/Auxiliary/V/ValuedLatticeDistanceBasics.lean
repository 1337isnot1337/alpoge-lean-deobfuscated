/- Reading edition
Collects basic facts about the value distance on valued lattices, including nonnegativity,
comparison with value differences, contraction under sup and inf, and modular inequalities
with meets.
-/

module

public import P.Auxiliary.V.ValuedLatticeMetricAndCompleteness

@[expose] public section

noncomputable section
namespace AuxiliaryTheory

namespace ValuedLattice
variable {L : Type*} [Lattice L] [ValuedLattice L]

theorem val_mono3 {a b : L} (h : a ≤ b) : val a ≤ val b := val_mono h

theorem dist_eq_val_sub_two_inf (a b : L) : dist2 a b = val a + val b - 2 * val (a ⊓ b) := by
  have := val_sup_add_val_inf2 a b
  unfold dist2
  linarith

theorem dist_nonneg2 (a b : L) : 0 ≤ dist2 a b := valDist_nonneg a b

theorem abs_val_sub_le_dist (a b : L) : |val a - val b| ≤ dist2 a b := abs_val_sub_le_valDist a b

theorem dist_sup_add_dist_inf_le (a b c : L) : dist2 (a ⊔ c) (b ⊔ c) + dist2 (a ⊓ c) (b ⊓ c) ≤ dist2 a b := by
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
  have m1 := val_sup_add_val_inf2 (a ⊔ b) c
  have hValInfSupIdentity := val_sup_add_val_inf2 (a ⊓ b) c
  have l1 := val_mono (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) :
    (a ⊓ b) ⊔ c ≤ (a ⊔ c) ⊓ (b ⊔ c))
  have hValSupInfLe := val_mono (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) :
    (a ⊓ c) ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c)
  unfold dist2
  rw [e1, e2]
  linarith

theorem dist_sup_inf_le_add (a b a' b' : L) :
    dist2 (a ⊔ a') (b ⊔ b') + dist2 (a ⊓ a') (b ⊓ b') ≤ dist2 a b + dist2 a' b' := by
  have h1 := dist_sup_add_dist_inf_le a b a'
  have h2 := dist_sup_add_dist_inf_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  have t1 := valDist_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have t2 := valDist_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_val_inf_sub_le_dist (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ dist2 a b := by
  rw [inf_comm u a, inf_comm u b]
  exact (abs_val_sub_le_valDist _ _).trans (valDist_inf_le a b u)

theorem val_inf_add_le_val_inf_sup (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := val_sup_add_val_inf2 (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  have l := val_mono (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) :
    (u ⊓ a) ⊔ (u ⊓ b) ≤ u ⊓ (a ⊔ b))
  linarith

theorem val_inf_sub_le_of_le (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := val_sup_add_val_inf2 (u ⊓ b) a
  have h2 : u ⊓ b ⊓ a = u ⊓ a := by rw [inf_assoc, inf_eq_right.mpr h]
  have h3 := val_mono (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)
  rw [h2] at h1
  linarith

end ValuedLattice

namespace CompleteValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem eq_bot_of_val_nonpos2 {a : L} (h : val a ≤ 0) : a = ⊥ := eq_bot_of_val_nonpos h

theorem eq_top_of_mass_le_val {a : L} (h : mass2 L ≤ val a) : a = ⊤ := eq_top_of_total_le h

end CompleteValuedLattice
end AuxiliaryTheory
