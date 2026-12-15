import RationalAbc.LocalEstimate.BlockIncidence

/-!
# Relative indices and pairing laws on a single block

Archive P.M30832:62–70. The three pairings distinguish finitely
generated submodules from submodules containing all sufficiently
late basis vectors. In particular a coordinate line and the span
of the remaining basis vectors have opposite filtrations. A finite
submodule split by the line and hyperplane cancels against that pair.
-/

noncomputable section
open RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
namespace BlockSubmodule
variable {p m : ℕ}

theorem level_full (a : BlockVector p m) : levelSpan a (m + 1) = Submodule.span _ {a} := by
  simp [levelSpan]

theorem level_finite (a : BlockVector p m) (k : ℕ) : (levelSpan a k).FG :=
  Submodule.fg_span_singleton _

theorem level_le_full (a : BlockVector p m) (i : ℕ) : levelSpan a i ≤ levelSpan a (m + 1) := by
  rw [level_full]
  exact (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))

theorem vanishes_at {x : BlockVector p m} {i : ℕ} (hx : x ∈ hyperplane p m i) : x i = 0 := by
  unfold hyperplane at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    exact Finsupp.single_eq_of_ne (Ne.symm (show k ≠ i from hk))
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem coordinate_disjoint (p m i : ℕ) :
    Disjoint (Submodule.span _ {basisVector i}) (hyperplane p m i) := by
  refine disjoint_iff.mpr (bot_unique fun x hx => ?_)
  obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 hx.1
  have zero := vanishes_at hx.2
  rw [← e] at zero
  have hc : c = 0 := by simpa [basisVector] using zero
  rw [← e, hc, zero_smul]
  exact Submodule.zero_mem _

theorem coordinate_sup (p m i : ℕ) :
    Submodule.span _ {basisVector i} ⊔ hyperplane p m i = ⊤ := by
  refine top_unique fun x hx => ?_
  clear hx
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | single k t =>
    have mem : basisVector k ∈ Submodule.span _ {basisVector i} ⊔ hyperplane p m i := by
      rcases eq_or_ne k i with rfl | ne
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right (basis_mem ne)
    simpa [basisVector, Finsupp.smul_single] using Submodule.smul_mem _ t mem

end BlockSubmodule
open BlockSubmodule

variable {p m : ℕ} [Fact p.Prime] {M : ValuedSpace.{0} (PrimeFieldClosure p)}
  {κ : ℝ} {Z : BlockSubmodule p m → M.UnitFiltration}

structure BlockLaws (m : ℕ) {M : ValuedSpace.{0} (PrimeFieldClosure p)}
    (κ : ℝ) (Z : BlockSubmodule p m → M.UnitFiltration) : Prop where
  mass : M.totalValue = 1
  pos : 0 < κ
  bot : Z ⊥ = 0
  top : Z ⊤ = 0
  modular : ∀ A B, Admissible A → Admissible B → Z A ⊞₂ Z B = Z (A ⊔ B) ⊞₂ Z (A ⊓ B)
  finite : ∀ A B : BlockSubmodule p m, A.FG → B.FG → coneInner (Z A) (Z B) = κ * logIndex (A ⊓ B) ⊥
  mixed : ∀ A B : BlockSubmodule p m, A.FG → ContainsTail B → coneInner (Z A) (Z B) = -(κ * logIndex A B)
  tails : ∀ A B : BlockSubmodule p m, ContainsTail A → ContainsTail B → coneInner (Z A) (Z B) = κ * logIndex ⊤ (A ⊔ B)

namespace BlockLaws
variable (h : BlockLaws m κ Z)
include h

theorem sum_of_disjoint {A B : BlockSubmodule p m} (ha : Admissible A) (hb : Admissible B)
    (d : Disjoint A B) : Z A ⊞₂ Z B = Z (A ⊔ B) := by
  rw [h.modular _ _ ha hb, d.eq_bot, h.bot, box_zero]

theorem coordinate_opposite (i : ℕ) :
    LatticeFiltration.IsOpposite (Z (Submodule.span _ {basisVector i})) (Z (hyperplane p m i)) := by
  rw [LatticeFiltration.IsOpposite, h.sum_of_disjoint (.inl (Submodule.fg_span_singleton _))
    (.inr (tail_hyperplane _ _ _)) (coordinate_disjoint p m i), coordinate_sup, h.top]

-- The finite case of archive P.M06831:71. Write A for the coordinate
-- line, B for its complementary hyperplane. The split gives
-- N + B = (N ∩ A) + B and (N ∩ A) ∩ B = 0, hence the index equality.
theorem cancels_split (i : ℕ) {N : BlockSubmodule p m} (fg : N.FG)
    (split : N = (N ⊓ Submodule.span _ {basisVector i}) ⊔ (N ⊓ hyperplane p m i)) :
    LatticeFiltration.CancelsOnSteps (Z (Submodule.span _ {basisVector i})) (Z (hyperplane p m i)) (Z N) := by
  let A : BlockSubmodule p m := Submodule.span _ {basisVector i}
  let B := hyperplane p m i
  have join : N ⊔ B = (N ⊓ A) ⊔ B := by
    calc
      N ⊔ B = ((N ⊓ A) ⊔ (N ⊓ B)) ⊔ B := congrArg (fun X => X ⊔ B) split
      _ = (N ⊓ A) ⊔ B := by rw [sup_assoc, sup_eq_right.mpr (show N ⊓ B ≤ B from inf_le_right)]
  have meet : B ⊓ (N ⊓ A) = ⊥ := ((coordinate_disjoint p m i).symm.mono_right inf_le_right).eq_bot
  have idx : logIndex N B = logIndex (N ⊓ A) ⊥ := by
    rw [← logIndex_sup N B, join, logIndex_sup, ← logIndex_inter, meet]
  refine ((h.coordinate_opposite i).cancelsOnSteps_iff _).2 ?_
  change coneInner (Z N) (Z A) + coneInner (Z N) (Z B) = 0
  rw [h.finite N A fg (Submodule.fg_span_singleton _), h.mixed N B fg (tail_hyperplane _ _ _),
    idx, add_neg_cancel]

end BlockLaws

namespace BlockSubmodule
theorem multiple_of_p {c : ZMod (p ^ (m + 1))} (e : (p : ZMod (p ^ (m + 1))) ^ m * c = 0) :
    ∃ a : ZMod (p ^ (m + 1)), c = p * a := by
  have dvd : p ^ (m + 1) ∣ p ^ m * c.val :=
    (ZMod.natCast_eq_zero_iff _ _).1 (by rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, e])
  conv_lhs at dvd => rw [pow_succ]
  obtain ⟨a, ha⟩ := Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos m) dvd
  exact ⟨a, by rw [← Nat.cast_mul, ← ha, ZMod.natCast_zmod_val]⟩

theorem last_power_zero (p m : ℕ) : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

end BlockSubmodule
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
