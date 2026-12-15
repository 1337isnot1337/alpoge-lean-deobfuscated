/- Reading edition
Shows fibres of Frobenius pairs in a larger Galois extension over pairs in a smaller one
are finite and nonempty, and that a single positive count bounds them uniformly.
-/

module

public import P.Zeta.L.LiftingPowerCongruenceElements
public import P.Zeta.E.EqualLiftFibreCardinalities
public import P.Zeta.C.ConjugationActionOnLiftFibres

@[expose] public section

namespace ZetaTheory.LocalFactors.TowerLift

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

theorem finite_frobenius_pairs (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (frobeniusPrimePairs (L := L) v j).Finite := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod Set.finite_univ).subset ?_
  rintro ⟨P, g⟩ ⟨h1, h2, -⟩
  exact ⟨⟨h1, ⟨h2.symm⟩⟩, Set.mem_univ _⟩

theorem liftFiber_finite [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : (frobPairFiber M v j y).Finite :=
  (finite_frobenius_pairs (L := M) v j).subset fun _ hx => hx.1

theorem liftFiber_nonempty [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    {y : Ideal (𝓞 L) × Gal(L/K)} (hy : y ∈ frobeniusPrimePairs (L := L) v j) :
    (frobPairFiber M v j y).Nonempty := by
  obtain ⟨P, h⟩ := y
  obtain ⟨hP, hPUnder, hh⟩ := hy
  have hinj : Function.Injective (algebraMap (𝓞 L) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hQComapEqP : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = P := hQP
  have hQComapEqIdeal : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) (𝓞 M), ← Ideal.comap_comap, hQComapEqP, hPUnder]
  obtain ⟨g, hg, hgSpec⟩ := exists_lift_of_power_congruence (L := L) v j Q hQComapEqIdeal h (by rw [hQComapEqP]; exact hh)
  exact ⟨(Q, g), ⟨hQ, hQComapEqIdeal, hgSpec⟩, Prod.ext hQComapEqP hg⟩

theorem exists_uniform_liftFiber_card [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K))
    (j : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ y ∈ frobeniusPrimePairs (L := L) v j, (frobPairFiber M v j y).ncard = c := by
  have hpos : ∀ y ∈ frobeniusPrimePairs (L := L) v j, 0 < (frobPairFiber M v j y).ncard := fun y hy =>
    (Set.ncard_pos (liftFiber_finite v j y)).2 (liftFiber_nonempty v j hy)
  by_cases hNonzero : (frobeniusPrimePairs (L := L) v j).Nonempty
  swap
  · exact ⟨1, one_pos, fun y hy => (hNonzero ⟨y, hy⟩).elim⟩
  obtain ⟨y₀, hy₀⟩ := hNonzero
  refine ⟨(frobPairFiber M v j y₀).ncard, hpos y₀ hy₀, fun y hy => ?_⟩
  have hUnderEq : y₀.1.under (𝓞 K) = y.1.under (𝓞 K) := hy₀.2.1.trans hy.2.1.symm
  have : y₀.1.IsPrime := hy₀.1
  have : y.1.IsPrime := hy.1
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) y₀.1 y.1 hUnderEq
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M γ
  have hc := ncard_liftFiber_conj (M := M) v j y₀ τ
  have hy' : (restrictGaloisHom L τ • y₀.1, restrictGaloisHom L τ * y₀.2 * (restrictGaloisHom L τ)⁻¹) ∈ frobeniusPrimePairs (L := L) v j := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hc ▸ (hpos y₀ hy₀).ne')
    exact hx.2 ▸ restrictPair_mem_frob_pairs hx.1
  rw [ncard_liftFiber_eq v j hy hy' hγ, hc]

end ZetaTheory.LocalFactors.TowerLift
