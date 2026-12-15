/- Reading edition
Proves the existence of a Galois automorphism of a number field that acts as the
prime-power Frobenius map through the residue embedding of an unramified prime place.
-/

module

public import P.Zeta.G.GridParameterDefinitions

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_frob_at_place (p : Place2 L) :
    ∃ Frame2 : L ≃ₐ[ℚ] L, ∀ a : 𝓞 L, p.1.ι (Frame2 • a) = p.1.ι a ^ (p.1.P : ℕ) := by
  classical
  set Q : Ideal (𝓞 L) := RingHom.ker p.1.ι with hQ
  have : Q.IsPrime := RingHom.ker_isPrime _
  have hPQ : (((p.1.P : ℕ) : ℤ) : 𝓞 L) ∈ Q := by
    rw [Int.cast_natCast]; exact natCast_mem_ker _
  have hQNeBot : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Int.cast_natCast, Nat.cast_eq_zero] at hPQ
    exact p.1.P.2.ne_zero hPQ
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQNeBot
  have : Algebra.IsInvariant ℤ (𝓞 L) (L ≃ₐ[ℚ] L) := by
    refine ⟨fun b hb => ?_⟩
    have hfix : (b : L) ∈ (⊥ : IntermediateField ℚ L) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro g
      have := congrArg (fun x : 𝓞 L => (x : L)) (hb g)
      exact this
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hfix
    have hint : IsIntegral ℤ q := by
      have hb' : IsIntegral ℤ (b : L) := b.2
      rw [← hq] at hb'
      exact isIntegral_algebraMap_iff.mp hb'
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    refine ⟨n, ?_⟩
    apply NumberField.RingOfIntegers.coe_injective
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℤ ℚ L]
    exact hq
  have hQUnder : Q.under ℤ = Ideal.span {((p.1.P : ℕ) : ℤ)} := by
    have hmax : (Ideal.span {((p.1.P : ℕ) : ℤ)}).IsMaximal :=
      (Ideal.span_singleton_prime (by exact_mod_cast p.1.P.2.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp p.1.P.2) |>.isMaximal (by
          simp [p.1.P.2.ne_zero])
    refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.mpr (by simpa using hPQ)
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = (p.1.P : ℕ) := by
    rw [hQUnder, Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv, Nat.card_zmod]
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  refine ⟨σ, fun a => ?_⟩
  have h := hσ a
  rw [hcard] at h
  have h' : p.1.ι (σ • a - a ^ (p.1.P : ℕ)) = 0 := h
  rw [map_sub, map_pow, sub_eq_zero] at h'
  exact h'

end ZetaTheory.PrimeScaleAux
