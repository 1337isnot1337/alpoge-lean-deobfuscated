import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Finiteness.Basic
import RationalAbc.LocalEstimate.GridCancellation

/-!
# Pairings of block submodules

The ambient map carries all the pairings of a single block unchanged.
The input laws below are projections of archive P.M30832:62–70,98–99.
We keep the two negative halves explicit as in P.M73559:72,76.

Write A for the cyclic submodule spanned by e₀ + w e₁ and B for the span
of all basis vectors except e₀. Every N contained in B has zero
intersection with A. Thus A has the same relative index against N
as against B. This proves cancellation for N containing a tail of
the basis. For a finitely generated N in B the two pairings vanish
separately. These cases treat N ≤ B in P.M73559:97–106.
The alternative A ≤ N is treated in BlockIncidence.
-/

noncomputable section
open Filter RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
namespace BlockSubmodule
variable {p m : ℕ}

-- Archive P.M30832:18–22,32. We use the identity basis throughout.
def ContainsTail (N : BlockSubmodule p m) : Prop :=
  ∀ᶠ l in atTop, basisVector l ∈ N

def Admissible (N : BlockSubmodule p m) : Prop := N.FG ∨ ContainsTail N

/-- The base-p logarithm of [A : A ∩ B]. For infinite index, the
natural-number index and hence its real logarithm are defined to be zero. -/
def logIndex (A B : BlockSubmodule p m) : ℝ :=
  Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def hyperplane (p m i : ℕ) : BlockSubmodule p m :=
  Submodule.span _ (basisVector '' {i}ᶜ)

def twistedLine (w : ZMod (p ^ (m + 1))) : BlockSubmodule p m :=
  Submodule.span _ {basisVector 0 + w • basisVector 1}

def secondLine (p m : ℕ) : BlockSubmodule p m :=
  Submodule.span _ {basisVector 1}

theorem basis_mem {i k : ℕ} (ne : k ≠ i) : basisVector k ∈ hyperplane p m i :=
  Submodule.subset_span ⟨k, ne, rfl⟩

theorem tail_hyperplane (p m i : ℕ) : ContainsTail (hyperplane p m i) :=
  (eventually_gt_atTop i).mono fun _ h => basis_mem h.ne'

theorem sup_hyperplanes (p m : ℕ) : hyperplane p m 0 ⊔ hyperplane p m 1 = ⊤ := by
  refine top_unique fun x hx => ?_
  clear hx
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | single i t =>
    have mem : basisVector i ∈ hyperplane p m 0 ⊔ hyperplane p m 1 := by
      rcases eq_or_ne i 0 with rfl | ne
      · exact (le_sup_right : hyperplane p m 1 ≤ hyperplane p m 0 ⊔ hyperplane p m 1) (basis_mem zero_ne_one)
      · exact (le_sup_left : hyperplane p m 0 ≤ hyperplane p m 0 ⊔ hyperplane p m 1) (basis_mem ne)
    simpa [basisVector, Finsupp.smul_single] using Submodule.smul_mem _ t mem

theorem hyperplane_zero {x : BlockVector p m} (hx : x ∈ hyperplane p m 0) : x 0 = 0 := by
  unfold hyperplane at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact Finsupp.single_eq_of_ne (Ne.symm (show i ≠ 0 from hi))
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem inf_line_eq_bot (w : ZMod (p ^ (m + 1))) {N : BlockSubmodule p m}
    (le : N ≤ hyperplane p m 0) : N ⊓ twistedLine w = ⊥ := by
  refine bot_unique fun x hx => ?_
  obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 hx.2
  have zero := hyperplane_zero (le hx.1)
  rw [← e] at zero
  have hc : c = 0 := by simpa [basisVector, Finsupp.single_apply] using zero
  rw [← e, hc, zero_smul]
  exact Submodule.zero_mem _

theorem logIndex_zero {A B : BlockSubmodule p m} (le : A ≤ B) : logIndex A B = 0 := by
  have e : B.toAddSubgroup.relIndex A.toAddSubgroup = 1 := AddSubgroup.relIndex_eq_one.mpr (show A.toAddSubgroup ≤ B.toAddSubgroup from le)
  rw [logIndex, e, Nat.cast_one, Real.logb_one]

theorem logIndex_inter (A B : BlockSubmodule p m) : logIndex A (B ⊓ A) = logIndex A B := by
  unfold logIndex
  rw [show (B ⊓ A).toAddSubgroup = B.toAddSubgroup ⊓ A.toAddSubgroup from rfl,
    AddSubgroup.inf_relIndex_right]

theorem logIndex_line (w : ZMod (p ^ (m + 1))) {N : BlockSubmodule p m}
    (le : N ≤ hyperplane p m 0) :
    logIndex (twistedLine w) N = logIndex (twistedLine w) (hyperplane p m 0) := by
  rw [← logIndex_inter (twistedLine w) N, ← logIndex_inter (twistedLine w) (hyperplane p m 0),
    inf_line_eq_bot w le, inf_line_eq_bot w le_rfl]

end BlockSubmodule
open Sampling BlockSubmodule
namespace BlockImages

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} (b : BlockImages ζ κ j E)

abbrev ambient (β : σ) (N : BlockSubmodule p (j β)) : W.M.UnitFiltration :=
  b.intoAmbient β (b.assign β N)

theorem ambient_inner (β : σ) (A B : BlockSubmodule p (j β)) :
    coneInner (b.ambient β A) (b.ambient β B) = coneInner (b.assign β A) (b.assign β B) :=
  LatticeFiltration.coneInner_mapPreserving _ _ _ (b.φ β).app_inf _ _

theorem second_line (β : σ) : (b.second β).up = b.ambient β (secondLine p (j β)) := by
  rw [b.second_span]
  simp [ambient, intoAmbient, secondLine, levelSpan]

/-- Pairing formulas, the top and modular identities, the distinct-block
law, and the two negative coordinate identifications. Each logIndex
is a logarithm of a relative additive index. -/
structure PairingLaws : Prop where
  top : ∀ β, b.assign β ⊤ = 0
  modular : ∀ β (A B : BlockSubmodule p (j β)), Admissible A → Admissible B →
    b.assign β A ⊞₂ b.assign β B = b.assign β (A ⊔ B) ⊞₂ b.assign β (A ⊓ B)
  finite : ∀ β (A B : BlockSubmodule p (j β)), A.FG → B.FG →
    coneInner (b.assign β A) (b.assign β B) = κ * logIndex (A ⊓ B) ⊥
  mixed : ∀ β (A B : BlockSubmodule p (j β)), A.FG → ContainsTail B →
    coneInner (b.assign β A) (b.assign β B) = -(κ * logIndex A B)
  tails : ∀ β (A B : BlockSubmodule p (j β)), ContainsTail A → ContainsTail B →
    coneInner (b.assign β A) (b.assign β B) = κ * logIndex ⊤ (A ⊔ B)
  cross : ∀ β γ (A : BlockSubmodule p (j β)) (B : BlockSubmodule p (j γ)), β ≠ γ → Admissible A → Admissible B →
    coneInner (b.ambient β A) (b.ambient γ B) = 0
  first_down : ∀ β w, (b.first β w).down = b.ambient β (hyperplane p (j β) 0)
  second_down : ∀ β, (b.second β).down = b.ambient β (hyperplane p (j β) 1)

end BlockImages
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
