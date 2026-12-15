import RationalAbc.RankSelection

/-!
# Rank distance and reduction modulo a prime

The difference between the ranks of a join and a meet controls
the change in rank. Joins and meets increase this error by at most
the sum of the errors of their two inputs. Reducing a global join
or meet contributes an extra defect charged to a finite prime sum.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

-- Project 11 · P.M01175 · lines 13–20, 25–26
-- Only monotonicity and the modular identity are used in this argument.
structure RankValuation {L : Type} [Lattice L] (r : L → ℝ) : Prop where
  mono : Monotone r
  modular : ∀ a b, r (a ⊔ b) + r (a ⊓ b) = r a + r b

def rankGap {L : Type} [Lattice L] (r : L → ℝ) (a b : L) : ℝ :=
  r (a ⊔ b) - r (a ⊓ b)

namespace RankValuation
variable {L : Type} [Lattice L] {r : L → ℝ} (v : RankValuation r)
include v

-- Project 11 · P.M49428 · lines 67–72, 81–82
theorem abs_sub (a b : L) : |r a - r b| ≤ rankGap r a b := by
  apply abs_le.mpr
  unfold rankGap
  constructor <;> linarith [v.mono (show a ⊓ b ≤ a from inf_le_left),
    v.mono (show a ⊓ b ≤ b from inf_le_right), v.mono (show a ≤ a ⊔ b from le_sup_left),
    v.mono (show b ≤ a ⊔ b from le_sup_right)]

theorem triangle (a b c : L) : rankGap r a c ≤ rankGap r a b + rankGap r b c := by
  have hu : r ((a ⊓ b) ⊔ (b ⊓ c)) ≤ r b := v.mono (sup_le inf_le_right inf_le_left)
  have hl : r ((a ⊓ b) ⊓ (b ⊓ c)) ≤ r (a ⊓ c) :=
    v.mono (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  unfold rankGap
  linarith [v.modular a b, v.modular b c, v.modular a c, v.modular (a ⊓ b) (b ⊓ c)]

private theorem sup_right (a b c : L) : rankGap r (a ⊔ c) (b ⊔ c) ≤ rankGap r a b := by
  have hu : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := by
    rw [sup_sup_sup_comm, sup_idem]
  have hl : r ((a ⊓ b) ⊔ c) ≤ r ((a ⊔ c) ⊓ (b ⊔ c)) :=
    v.mono (le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl))
  have hd : r ((a ⊓ b) ⊓ c) ≤ r ((a ⊔ b) ⊓ c) := v.mono (inf_le_inf inf_le_sup le_rfl)
  unfold rankGap
  rw [hu]
  linarith [v.modular (a ⊔ b) c, v.modular (a ⊓ b) c]

private theorem inf_right (a b c : L) : rankGap r (a ⊓ c) (b ⊓ c) ≤ rankGap r a b := by
  have hl : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := by
    rw [inf_inf_inf_comm, inf_idem]
  have hu : r ((a ⊓ c) ⊔ (b ⊓ c)) ≤ r ((a ⊔ b) ⊓ c) :=
    v.mono (sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl))
  have hd : r ((a ⊓ b) ⊔ c) ≤ r ((a ⊔ b) ⊔ c) := v.mono (sup_le_sup inf_le_sup le_rfl)
  unfold rankGap
  rw [hl]
  linarith [v.modular (a ⊔ b) c, v.modular (a ⊓ b) c]

-- Project 11 · P.M72146 · lines 15–25
theorem sup_gap (a a' b b' : L) :
    rankGap r (a ⊔ a') (b ⊔ b') ≤ rankGap r a b + rankGap r a' b' := by
  have right := v.sup_right a' b' b
  rw [sup_comm a', sup_comm b'] at right
  exact (v.triangle _ (b ⊔ a') _).trans (add_le_add (v.sup_right a b a') right)

theorem inf_gap (a a' b b' : L) :
    rankGap r (a ⊓ a') (b ⊓ b') ≤ rankGap r a b + rankGap r a' b' := by
  have right := v.inf_right a' b' b
  rw [inf_comm a', inf_comm b'] at right
  exact (v.triangle _ (b ⊓ a') _).trans (add_le_add (v.inf_right a b a') right)

end RankValuation

-- Project 11 · P.M99433 · lines 27–28, 52–55, 79–82
-- Project 11 · P.M72146 · lines 64–80
-- The finite-sum form follows from nonnegativity and the bound on the
-- summable series. The residue space and rank here are those used to
-- evaluate the local tests, while carrier is the global lattice.
structure RankReduction {A : ArithmeticData} (G : ResidueGeometry A) where
  carrier : Type
  [lat : Lattice carrier]
  rank : carrier → ℝ
  red : ∀ P, carrier → G.Space P
  regular : carrier → Prop
  degree : carrier → ℝ
  defect : Nat.Primes → carrier → carrier → ℝ
  localRank : ∀ P, RankValuation (G.rank P)
  rank_red : ∀ P X, G.rank P (red P X) = rank X
  regular_sup : ∀ X Y, regular X → regular Y → regular (X ⊔ Y)
  regular_inf : ∀ X Y, regular X → regular Y → regular (X ⊓ Y)
  degree_sup : ∀ X Y, regular X → regular Y → degree X + degree Y - 4 ≤ degree (X ⊔ Y)
  degree_inf : ∀ X Y, regular X → regular Y → degree X + degree Y - 4 ≤ degree (X ⊓ Y)
  nonneg : ∀ P X Y, 0 ≤ defect P X Y
  sum_le : ∀ X Y, regular X → regular Y → ∀ s : Finset Nat.Primes,
    ∑ P ∈ s, defect P X Y * Real.log (P : ℕ) ≤ 4 - degree X - degree Y
  gap_sup : ∀ P X Y, regular X → regular Y →
    rankGap (G.rank P) (red P (X ⊔ Y)) (red P X ⊔ red P Y) ≤ defect P X Y
  gap_inf : ∀ P X Y, regular X → regular Y →
    rankGap (G.rank P) (red P (X ⊓ Y)) (red P X ⊓ red P Y) ≤ defect P X Y

attribute [instance] RankReduction.lat

end Selection

end RationalAbcReading.Preliminary
