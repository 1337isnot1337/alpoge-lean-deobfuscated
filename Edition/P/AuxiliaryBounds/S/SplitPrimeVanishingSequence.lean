/- Reading edition
For a split prime, constructs algebraic integers with controlled house whose twisted
residues vanish, so that the associated ideal norms are bounded by P^R.
-/

module
public import P.AuxiliaryBounds.I.ImportedChainOfRectangles
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.ZeroEstimates.P.PrimePowerProductsAndBoundedUniformizers
public import P.ZeroEstimates.S.SplitPrimeFrobeniusCounting
public import P.AuxiliaryBounds.B.BoxEstimatesForConjugateBases

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NumberField BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ScalingConsequences
open ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_vanishing_house_seq (w : Setup2 L) (p₀ : Place2 L) (hs : (p₀.1.P : ℕ) ∈ ZeroEstimates.splitPrimes L) (R : ℕ) (hR : 0 < R)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) :
    ∃ π : ℕ → 𝓞 L, (∀ k, NumberField.house (π k : L) ≤ w.supportedSet ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ∧
      (∀ k < R, p₀.1.ι (activeAutomorphism R τ₀ τ₁ (R - 1 - k) • π k) = 0) ∧
      ∀ e : ℕ, 1 ≤ e → Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range R,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
        (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R}) ≤ (p₀.1.P : ℕ) ^ R := by
  classical
  let 𝔮 : (L ≃ₐ[ℚ] L) → Ideal (𝓞 L) := fun σ =>
    Ideal.comap (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) (RingHom.ker p₀.1.ι)
  have hmem : ∀ σ x, x ∈ 𝔮 σ ↔ p₀.1.ι (σ • x) = 0 := fun _ _ => Iff.rfl
  have hprime : ∀ σ, (𝔮 σ).IsPrime := fun σ => by
    haveI := RingHom.ker_isPrime p₀.1.ι
    exact Ideal.comap_isPrime _ _
  have hq : ∀ σ, ((p₀.1.P : ℕ) : 𝓞 L) ∈ 𝔮 σ := fun σ => by
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_natCast]
    exact natCast_mem_ker _
  have hPrimesOver : ∀ σ, 𝔮 σ ∈ (Ideal.span {(((p₀.1.P : ℕ) : ℤ))}).primesOver (𝓞 L) := fun σ => by
    refine ⟨hprime σ, ⟨?_⟩⟩
    refine (span_nat_prime_is_maximal p₀.1.P.2).eq_of_le ?_ ?_
    · haveI := hprime σ
      exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ Ideal.comap _ _
      rw [Ideal.mem_comap, map_natCast]
      exact hq σ
  have hnorm : ∀ σ, Ideal.absNorm (𝔮 σ) = (p₀.1.P : ℕ) := fun σ =>
    (absNorm_eq_and_not_dvd_discr hs (hPrimesOver σ)).1
  obtain ⟨a, ha, hASecond, hao, hAFinal⟩ :=
    ZeroEstimates.Field.ChainGluingData.exists_uniformizer_house_le (w.reduction8.conjugate_basis_bound 1) p₀.1.P (𝔮 τ₀) (hprime τ₀) (hq τ₀)
  obtain ⟨b, hb, hb2, hbo, hBFinal⟩ :=
    ZeroEstimates.Field.ChainGluingData.exists_uniformizer_house_le (w.reduction8.conjugate_basis_bound 1) p₀.1.P (𝔮 τ₁) (hprime τ₁) (hq τ₁)
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    exacts [hAFinal, hBFinal]
  · intro k hk
    by_cases h0 : k = 0
    · have hl : activeAutomorphism R τ₀ τ₁ (R - 1 - k) = τ₀ := by
        unfold activeAutomorphism
        rw [if_pos (by omega)]
      dsimp only
      rw [hl, if_pos h0]
      exact (hmem τ₀ a).1 ha
    · have hl : activeAutomorphism R τ₀ τ₁ (R - 1 - k) = τ₁ := by
        unfold activeAutomorphism
        rw [if_neg (by omega)]
      dsimp only
      rw [hl, if_neg h0]
      exact (hmem τ₁ b).1 hb
  · intro e he
    exact ZeroEstimates.Field.ChainGluingData.absNorm_suffix_sum_ideal_le p₀.1.P e R (fun k => if k = 0 then a else b) (𝔮 τ₀) (𝔮 τ₁)
      (hnorm τ₀) (hnorm τ₁) he (by omega) ⟨ha, hASecond⟩
      (fun k hKNe _ => by rw [if_neg (by omega)]; exact ⟨hb, hb2⟩)
      (fun 𝔯 h1 h2 h3 => hao 𝔯 h1 h2 h3)
      (fun k hKNe _ 𝔯 h1 h2 h3 => by rw [if_neg (by omega)]; exact hbo 𝔯 h1 h2 h3)

end ZeroEstimates.Field.Quantitative2.ScalingConsequences
