/- Reading edition
If uⁿ lies in the base field, the inertia subgroup at a prime has order at most n times
the order of its subgroup fixing u.
-/

module
public import P.Consequences.L.LocalReductionAndInertiaDefinitionsPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
theorem card_inertia_le_mul_stabilizer_card (P : HeightOneSpectrum (𝓞 L)) (u : L) {n : ℕ} (hn : 0 < n)
    (hu : ∃ a : F, u ^ n = algebraMap F L a) :
    Nat.card (inertiaSubgroup2 F P) ≤
      n * Nat.card ↥(inertiaSubgroup2 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u) := by
  classical
  obtain ⟨a, ha⟩ := hu
  set H := inertiaSubgroup2 F P
  have hOrbitSubsetRoots : MulAction.orbit H u ⊆ ((Polynomial.nthRoots n (u ^ n)).toFinset : Set L) := by
    rintro _ ⟨σ, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    change ((σ : L ≃ₐ[F] L) u) ^ n = u ^ n
    rw [← map_pow, ha, AlgEquiv.commutes]
  have hOrbitCard3 : Nat.card (MulAction.orbit H u) ≤ n := by
    rw [Nat.card_coe_set_eq]
    calc (MulAction.orbit H u).ncard
        ≤ ((Polynomial.nthRoots n (u ^ n)).toFinset : Set L).ncard :=
          Set.ncard_le_ncard hOrbitSubsetRoots (Finset.finite_toSet _)
      _ = (Polynomial.nthRoots n (u ^ n)).toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card (Polynomial.nthRoots n (u ^ n)) := Multiset.toFinset_card_le _
      _ ≤ n := Polynomial.card_nthRoots n _
  have hstab : Nat.card (MulAction.stabilizer H u) =
      Nat.card ↥(H ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u) :=
    Nat.card_congr
      { toFun := fun σ => ⟨σ.1.1, σ.1.2, σ.2⟩
        invFun := fun σ => ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hstab, ← Subgroup.card_mul_index (MulAction.stabilizer H u),
    MulAction.index_stabilizer, mul_comm]
  exact Nat.mul_le_mul_right _ hOrbitCard3

end ArithmeticResults
