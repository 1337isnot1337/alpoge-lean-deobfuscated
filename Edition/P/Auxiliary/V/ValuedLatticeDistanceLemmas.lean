/- Reading edition
Derives basic facts for strictly monotone modular valuations on lattices, including
nonnegativity of the induced distance, contraction under joins and meets, inf comparisons,
and extremal characterizations of bottom and top.
-/

module

public import P.Auxiliary.V.ValuedModularLatticesAndCompleteness

@[expose] public section

noncomputable section
namespace AuxiliaryTheory

namespace ValuedLattice
variable {L : Type*} [Lattice L] [ValuedLattice L]

theorem val_mono3 {a b : L} (h : a ≤ b) : val a ≤ val b := ValuedLattice.strict.monotone h

theorem dist_eq_val_sub_two_inf (a b : L) : dist2 a b = val a + val b - 2 * val (a ⊓ b) := by
  have := ValuedLattice.val_sup_add_val_inf2 a b
  rw [dist2]; linarith

theorem dist_nonneg2 (a b : L) : 0 ≤ dist2 a b :=
  sub_nonneg.2 (val_mono3 (inf_le_left.trans le_sup_left))

theorem abs_val_sub_le_dist (a b : L) : |val a - val b| ≤ dist2 a b := by
  have h₁ := val_mono3 (inf_le_left : a ⊓ b ≤ a)
  have h₂ := val_mono3 (inf_le_right : a ⊓ b ≤ b)
  rw [dist_eq_val_sub_two_inf, abs_le]
  constructor <;> linarith

theorem dist_sup_add_dist_inf_le (a b c : L) : dist2 (a ⊔ c) (b ⊔ c) + dist2 (a ⊓ c) (b ⊓ c) ≤ dist2 a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    val_mono3 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    val_mono3 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := ValuedLattice.val_sup_add_val_inf2 (a ⊔ b) c
  have h₄ := ValuedLattice.val_sup_add_val_inf2 (a ⊓ b) c
  rw [dist2, dist2, dist2, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem dist_sup_inf_le_add (a b a' b' : L) :
    dist2 (a ⊔ a') (b ⊔ b') + dist2 (a ⊓ a') (b ⊓ b') ≤ dist2 a b + dist2 a' b' := by
  have h₁ := dist_sup_add_dist_inf_le a b a'
  have h₂ := dist_sup_add_dist_inf_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := valDist_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := valDist_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_val_inf_sub_le_dist (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ dist2 a b := by
  have h₁ := dist_sup_add_dist_inf_le a b u
  have h₂ := dist_nonneg2 (a ⊔ u) (b ⊔ u)
  have h₃ := abs_val_sub_le_dist (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem val_inf_add_le_val_inf_sup (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := ValuedLattice.val_sup_add_val_inf2 (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := val_mono3 le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem val_inf_sub_le_of_le (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := abs_val_inf_sub_le_dist u a b
  rw [valDist_of_le h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end ValuedLattice

namespace CompleteValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem eq_bot_of_val_nonpos2 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (ValuedLattice.eq_of_le_of_val_le bot_le (h.trans_eq CompleteValuedLattice.val_bot.symm)).symm

theorem eq_top_of_mass_le_val {a : L} (h : mass2 L ≤ val a) : a = ⊤ := ValuedLattice.eq_of_le_of_val_le le_top h

end CompleteValuedLattice
end AuxiliaryTheory
