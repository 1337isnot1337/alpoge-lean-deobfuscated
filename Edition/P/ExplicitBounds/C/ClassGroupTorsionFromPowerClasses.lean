/- Reading edition
Derives a class group torsion estimate from a bound on distinct power classes using the
absolute field discriminant as modulus.
-/

import P.ExplicitBounds.F.FieldCountingReductionStatements
import P.ExplicitBounds.T.TorsionClassGenerators

section

noncomputable section
open NumberField Module CountingFields2

namespace ArithBounds.CountingFieldsBounds2.FieldCountReductions

theorem class_group_torsion_of_power_classes : ClassGroupTorsionFromPowerClasses := by
  intro C hC d l g hl K _ _ hd
  classical
  have hm : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hbound := hC d l g hl K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (FieldCounting.DiscriminantTools.ClassGroupTorsion.gen l c)) hd hm
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using FieldCounting.DiscriminantTools.ClassGroupTorsion.gen_ne_zero l c,
        FieldCounting.DiscriminantTools.ClassGroupTorsion.generator_has_power_valuations _ l c⟩)
    (fun i j h => FieldCounting.DiscriminantTools.ClassGroupTorsion.eq_of_gen_ratio_pow l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end ArithBounds.CountingFieldsBounds2.FieldCountReductions
