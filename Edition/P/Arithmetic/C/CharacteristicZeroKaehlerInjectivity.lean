/- Reading edition
Proves that every field extension in characteristic zero is formally smooth, and deduces
that the base-change map on Kähler differentials is injective for any tower of
characteristic-zero fields.
-/

import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.TranscendentalRetraction

theorem formally_smooth_of_char_zero (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L :=
    hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

theorem map_base_change_injective (k K L : Type) [Field k] [Field K] [Field L] [CharZero K]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] :
    Function.Injective (KaehlerDifferential.mapBaseChange k K L) := by
  have := formally_smooth_of_char_zero K L
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k K L x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

end ArithmeticCore.ImportedLogarithmicSpecialAck.TranscendentalRetraction
