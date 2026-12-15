import RationalAbc.Weights.Coordinates

/-!
# The six deep slots and the shallow slot

In project 11, P.M36453:97–104, the first six Witt vectors retain n
coordinates each. The seventh contributes only its constant coordinate.
Together they supply 6n + 1 variables. At n = 0 the last variable
remains available and there is no index in the first six slots.
-/

namespace RationalAbcReading.WeightedCount.Support

-- Project 11 · P.M36453 · line 97
def sevenSlotDepth (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

-- Project 11 · P.M36453 · lines 99–102
def firstSixCoordinate {n : ℕ} (v : Fin 6 × Fin n) : WittCoordIdx (sevenSlotDepth n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [sevenSlotDepth, this]⟩

-- Project 11 · P.M36453 · line 104
def lastSlotCoordinate (n : ℕ) : WittCoordIdx (sevenSlotDepth n) :=
  ⟨(6, 0), by simp [sevenSlotDepth]⟩

end RationalAbcReading.WeightedCount.Support
