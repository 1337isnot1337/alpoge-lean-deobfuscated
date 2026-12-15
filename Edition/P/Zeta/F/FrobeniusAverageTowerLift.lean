/- Reading edition
Compares averaged Frobenius values computed in a Galois extension with those in a larger
Galois extension of the same base through a scalar tower, for positive powers.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.L.LiftFibreFinitenessAndUniformity

@[expose] public section

namespace ZetaTheory.LocalFactors

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem averageFrobeniusValue_tower_lift {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsGalois K L] [IsGalois K M] (φ : Gal(L/K) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    averageFrobeniusValue (L := M) (fun g => φ (AlgEquiv.restrictNormalHom L g)) v j = averageFrobeniusValue φ v j := by
  classical
  obtain ⟨c, hc, hCSpec⟩ := TowerLift.exists_uniform_liftFiber_card (L := L) (M := M) v j
  have hA := TowerLift.finite_frobenius_pairs (L := M) v j
  have hB := TowerLift.finite_frobenius_pairs (L := L) v j
  have hmaps : ∀ x ∈ hA.toFinset, TowerLift.restrictPair L x ∈ hB.toFinset := fun x hx => by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact TowerLift.restrictPair_mem_frob_pairs hx
  have hcard : ∀ y ∈ hB.toFinset,
      (hA.toFinset.filter (fun x => TowerLift.restrictPair L x = y)).card = c := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    rw [← hCSpec y hy, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [TowerLift.frobPairFiber]
  have hsum : ∀ y ∈ hB.toFinset, ∑ x ∈ hA.toFinset with TowerLift.restrictPair L x = y,
      φ (AlgEquiv.restrictNormalHom L x.2) = (c : ℂ) * φ y.2 := by
    intro y hy
    rw [Finset.sum_congr rfl (g := fun _ => φ y.2) (fun x hx => by
      rw [← (Finset.mem_filter.1 hx).2]; rfl), Finset.sum_const, hcard y hy, nsmul_eq_mul]
  unfold averageFrobeniusValue
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB,
    Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hsum, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_comm (hB.toFinset.card : ℂ)]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0)

end ZetaTheory.LocalFactors
