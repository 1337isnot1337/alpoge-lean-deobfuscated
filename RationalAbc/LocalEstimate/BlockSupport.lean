import Mathlib.LinearAlgebra.Finsupp.Supported
import RationalAbc.LocalEstimate.BlockPairings

/-!
# Coordinate supports and integer levels of a block

Archive P.M28404. Here a block is the direct sum of countably many
copies of ℤ/(p^(m+1)). For the identity frame, omitting a basis
vector gives the hyperplane where that coordinate vanishes.
Every vector whose coordinate there is one spans a complementary
line, by subtracting the appropriate multiple.

A finitely supported integer function k partitions the coordinates
into its level sets. Only the nonzero levels need indicators with
finite support. For submodules that split over the partition, any
one level, including zero, splits off from its complement.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open Filter
namespace LinearSystems.Coordinates.GaussianGrid.BlockSupport
open BlockSubmodule
variable {p m : ℕ}

abbrev supported (p m : ℕ) (s : Set ℕ) : BlockSubmodule p m := Finsupp.supported _ _ s

theorem hyperplane_eq_supported (a : ℕ) : hyperplane p m a = supported p m {a}ᶜ := (Finsupp.supported_eq_span_single _ _).symm

theorem span_eq_supported (a : ℕ) : Submodule.span _ {(basisVector a : BlockVector p m)} = supported p m {a} := by
  rw [supported, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem mem_hyperplane {a : ℕ} {v : BlockVector p m} : v ∈ hyperplane p m a ↔ v a = 0 := by
  simp [hyperplane_eq_supported, Finsupp.mem_supported']

theorem finite_support_fg (s : Finset ℕ) : (supported p m s).FG := by
  rw [supported, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem cofinite_support_containsTail {s : Set ℕ} (hs : sᶜ.Finite) : ContainsTail (supported p m s) := by
  rw [ContainsTail, ← Nat.cofinite_eq_atTop]
  exact hs.subset fun l hl hs => hl (Finsupp.single_mem_supported (ZMod (p ^ (m + 1))) 1 hs)

theorem isCompl_supported (s : Set ℕ) : IsCompl (supported p m s) (supported p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ]⟩

/-- The coefficient at a reads off the multiple of v. -/
theorem isCompl_of_coord_one {a : ℕ} {v : BlockVector p m} (h : v a = 1) : IsCompl (Submodule.span _ {v}) (hyperplane p m a) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hc : c = 0 := by simpa [h] using mem_hyperplane.1 hw'
    rw [hc, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    rw [← add_sub_cancel (w a • v) w]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (mem_hyperplane.2 (by simp [h]))

theorem hyperplane_containsTail (a : ℕ) : ContainsTail (hyperplane p m a) := hyperplane_eq_supported (p := p) (m := m) a ▸ cofinite_support_containsTail (by simp)

/-- Use zero for the level c = 0, whose indicator may have infinite support. -/
def nonzeroLevel (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ := k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem nonzeroLevel_zero (k : ℕ →₀ ℤ) : nonzeroLevel k 0 = 0 := by
  ext l
  simp [nonzeroLevel]

theorem nonzeroLevel_apply (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) : nonzeroLevel k c l = if k l = c then 1 else 0 := by
  rw [nonzeroLevel, Finsupp.mapRange_apply]
  exact if_congr ⟨And.left, fun h => ⟨h, h ▸ hc⟩⟩ rfl rfl

theorem sum_nonzeroLevel (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • nonzeroLevel k c = k := by
  ext l
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (k l)]
  · by_cases h : k l = 0 <;> simp [nonzeroLevel, h]
  · intro c _ hc
    simp [nonzeroLevel, hc.symm]
  · intro hl
    have h : k l = 0 := by_contra fun h => hl (hs (Finsupp.mem_frange.2 ⟨h, l, rfl⟩))
    simp [h]

theorem supported_complement (k : ℕ →₀ ℤ) (c : ℤ) : supported p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, supported p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]
  congr 1
  ext l
  simp

theorem split_at_level {k : ℕ →₀ ℤ} {N : BlockSubmodule p m} (e : N = ⨆ c, N ⊓ supported p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ supported p m {l | k l = c} ⊔ N ⊓ supported p m {l | k l = c}ᶜ := by
  refine le_antisymm (e.le.trans (iSup_le fun c' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne c' c with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finsupp.supported_mono fun l (hl : k l = c') => hl.trans_ne ne))

end LinearSystems.Coordinates.GaussianGrid.BlockSupport
end RationalAbcReading.LocalGeometry
end
