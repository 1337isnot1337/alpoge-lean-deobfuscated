/- Reading edition
When the prime lies outside the squared reduction kernel, factors its principal ideal and
finds an element of the complementary ideal generating the residue image.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart3

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem exists_complement_and_generator (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* algClosureZMod P) (hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2) :
    ∃ (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽), Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J ∧ ¬ J ≤ RingHom.ker ψ ∧ θ ∈ J ∧
      ψ θ ≠ 0 ∧ ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q) := by
  classical
  set 𝔭 := RingHom.ker ψ with hWithinBounds3
  have hPMemP : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_natCast]
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact CharP.cast_eq_zero (algClosureZMod P) (P : ℕ)
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hPNeBot : 𝔭 ≠ ⊥ := fun h => hP0 (by rw [h] at hPMemP; simpa using hPMemP)
  obtain ⟨J, hJFactor⟩ : 𝔭 ∣ Ideal.span {((P : ℕ) : 𝓞 𝔽)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hPMemP)
  have hJNotLe : ¬ J ≤ 𝔭 := by
    intro h
    apply hP
    have : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 ^ 2 := by
      rw [hJFactor, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.subset_span rfl)
  obtain ⟨j, hjMemJ, hj⟩ := SetLike.not_le_iff_exists.mp hJNotLe
  have hj0 : ψ j ≠ 0 := fun h => hj (RingHom.mem_ker.mpr h)
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 hPNeBot
  have : Finite ψ.range := Finite.of_equiv _ (RingHom.quotientKerEquivRange ψ).toEquiv
  have hF : IsField ψ.range := Finite.isField_of_domain _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ψ.range)ˣ)
  have hPsiNeZero : (⟨ψ j, j, rfl⟩ : ψ.range) ≠ 0 := fun h => hj0 (congrArg Subtype.val h)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hPsiNeZero
  obtain ⟨t, ht⟩ := RingHom.mem_range.mp ((g : ψ.range) * u).2
  have hPsiTJ : ψ (t * j) = (g : ψ.range) := by
    rw [map_mul, ht]
    have := congrArg Subtype.val hu
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [Subring.coe_mul, mul_assoc, mul_comm (u : algClosureZMod P), this, mul_one]
  refine ⟨J, t * j, hJFactor, hJNotLe, J.mul_mem_left t hjMemJ, ?_, fun x => ?_⟩
  · rw [hPsiTJ]; exact fun h => g.ne_zero (Subtype.ext h)
  · by_cases hx : ψ x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hxF : (⟨ψ x, x, rfl⟩ : ψ.range) ≠ 0 := fun h => hx (congrArg Subtype.val h)
      obtain ⟨v, hvInv⟩ := hF.mul_inv_cancel hxF
      obtain ⟨k, hk⟩ :=
        (mem_powers_iff_mem_zpowers).mpr (hg (Units.mkOfMulEqOne _ _ hvInv))
      refine ⟨X ^ k, ?_⟩
      have := congrArg (fun w : (ψ.range)ˣ => ((w : ψ.range) : algClosureZMod P)) hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Subring.coe_pow] at this
      simp [map_pow, hPsiTJ, this]

end ArithmeticCore.NumberFields
