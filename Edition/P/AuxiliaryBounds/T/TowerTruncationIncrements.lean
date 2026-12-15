/- Reading edition
Shows that each successive tower truncation adds one on a single interval of prescribed
length, with zero initial values and pointwise bounds by the truncation level.
-/

module
public import P.AuxiliaryBounds.L.LevelDataCopySumsAndScales

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

namespace ZeroEstimates

variable {g : ExtendedGridPoint} {Lp : ℕ}

theorem TowerConstants2.trunc_succ_increment_on_interval (t : TowerConstants2 g Lp) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ t.n) :
    ∃ l : ℕ, (∀ i, l ≤ i → i < l + Lp → (t.trunc r).f i = (t.trunc (r - 1)).f i + 1) ∧
      ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc r).f i = (t.trunc (r - 1)).f i := by
  classical
  have hex : ∃ i, t.hConstants2 i < r := ⟨g.K, by rw [t.zero g.K le_rfl]; omega⟩
  have hlt : ∀ i, i < Nat.find hex → r ≤ t.hConstants2 i := fun i hi => not_lt.mp (Nat.find_min hex hi)
  have hTailLtR : ∀ i, Nat.find hex ≤ i → t.hConstants2 i < r := fun i hi =>
    lt_of_le_of_lt (t.anti hi) (Nat.find_spec hex)
  have hn : t.n = t.hConstants2 0 := rfl
  have hLp : Lp ≤ Nat.find hex := by
    by_contra h
    push_neg at h
    have h1 := hTailLtR (Nat.find hex) le_rfl
    have h2 := t.flat (Nat.find hex) h
    omega
  refine ⟨Nat.find hex - Lp, fun i h1 h2 => ?_, fun i h => ?_⟩
  · have a1 := hlt i (by omega)
    have a2 := hTailLtR (i + Lp) (by omega)
    simp only [TowerConstants2.trunc, Nat.min_def]
    split_ifs <;> omega
  · rcases h with h | h
    · have a1 := hlt i (by omega)
      have a2 := hlt (i + Lp) (by omega)
      simp only [TowerConstants2.trunc, Nat.min_def]
      split_ifs <;> omega
    · have a1 := hTailLtR i (by omega)
      have a2 : t.hConstants2 (i + Lp) ≤ t.hConstants2 i := t.anti (by omega)
      simp only [TowerConstants2.trunc, Nat.min_def]
      split_ifs <;> omega

theorem TowerConstants2.trunc_apply_le_level (t : TowerConstants2 g Lp) (r i : ℕ) : (t.trunc r).f i ≤ r := by
  simp only [TowerConstants2.trunc]
  omega

theorem TowerConstants2.trunc_zero_apply (t : TowerConstants2 g Lp) (i : ℕ) : (t.trunc 0).f i = 0 := by
  simp only [TowerConstants2.trunc]
  omega

end ZeroEstimates
