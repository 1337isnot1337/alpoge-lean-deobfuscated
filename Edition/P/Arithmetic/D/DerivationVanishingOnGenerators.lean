/- Reading edition
Constructs the intermediate field of constants of a derivation and proves that vanishing
on the base field and a generating family forces the derivation to vanish.
-/

module
public import P.Arithmetic.R.RegularLiftExtensionCriteria

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting

namespace DerivationVanishingOnGenerators

def constants2 (K K' : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (u : Derivation ℚ K' K')
    (hK : ∀ f, u (algebraMap K K' f) = 0) : IntermediateField K K' where
  carrier := {a | u a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' f := hK f
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

end DerivationVanishingOnGenerators

theorem derivation_eq_zero_of_generators : DerivationVanishingOnGenerators := by
  intro K K' ι _ _ _ _ x hx u hK hxu
  have hle : IntermediateField.adjoin K (Set.range x) ≤ DerivationVanishingOnGenerators.constants2 K K' u hK := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hxu i
  ext a
  have ha : a ∈ DerivationVanishingOnGenerators.constants2 K K' u hK := hle (hx ▸ IntermediateField.mem_top)
  exact ha

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
