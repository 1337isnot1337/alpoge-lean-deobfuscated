/- Reading edition
Shows that scaling theta characteristics modulo M by an integer coprime to M is injective,
hence a bijection of the finite characteristic set.
-/

module
public import P.AbelianHeights.G.GaloisConjugationOfThetaConstants

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

private theorem characteristicScale_injective {g M : ℕ} (hM : 0 < M) {k : ℕ}
    (hk : Nat.Coprime k M) : Function.Injective (scaleCharacteristic (g := g) hM k) := by
  intro c c' h
  simp only [scaleCharacteristic, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext h1 (funext fun j => Fin.ext ?_)
  have hj := congrArg (fun f => ((f j : Fin M) : ℕ)) h2
  simp only at hj
  have hModEq : k * (c.2 j : ℕ) ≡ k * (c'.2 j : ℕ) [MOD M] := hj
  have hb := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hk) hModEq
  unfold Nat.ModEq at hb
  rwa [Nat.mod_eq_of_lt (c.2 j).isLt, Nat.mod_eq_of_lt (c'.2 j).isLt] at hb

theorem characteristic_scaling_equiv : CharacteristicScalingIsPerm := by
  intro g M hM k hk
  have hfin : Finite (ThetaCharacteristic g M) :=
    inferInstanceAs (Finite ((Fin g → Fin M) × (Fin g → Fin M)))
  exact ⟨Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (characteristicScale_injective hM hk)), fun _ => rfl⟩

end ArithmeticCore.AbelianHeights2
