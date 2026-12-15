/- Reading edition
Shows that inertia-fixed elements have integer normalized valuations by comparing
ramification indices over the rationals and the inertia fixed field.
-/

module
public import P.Arithmetic.I.InertiaFixedIntegralValuation
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

@[expose] public section

namespace ArithmeticCore.UniformSelection.Approximation3
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))

abbrev inertiaSubgroup4 : Subgroup (L ≃ₐ[ℚ] L) := w.asIdeal.inertia (L ≃ₐ[ℚ] L)

abbrev inertiaFixedField : IntermediateField ℚ L := FixedPoints.intermediateField (inertiaSubgroup4 w)

instance : IsGaloisGroup (inertiaSubgroup4 w) (𝓞 (inertiaFixedField w)) (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing (inertiaSubgroup4 w) (𝓞 (inertiaFixedField w)) (𝓞 L) (inertiaFixedField w) L

def primeUnder (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    HeightOneSpectrum A where
  asIdeal := w.asIdeal.under A
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot A w.ne_bot

instance (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    w.asIdeal.LiesOver (primeUnder w A).asIdeal := ⟨rfl⟩

theorem is_inertia_at_of_mem_inertia2 (g : L ≃ₐ[ℚ] L) (hg : g ∈ inertiaSubgroup4 w) : ActsTriviallyOnResidueField2 w g := by
  intro y hy
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) (v := w) y hy
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun h => hd (by
    simpa using sub_mem h (hg (d : 𝓞 L)))
  have h1 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
  have key : (g y - y) * algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L)) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
    have e1 : algebraMap (𝓞 L) L (g • (d : 𝓞 L)) = g (algebraMap (𝓞 L) L d) := rfl
    have e2 : algebraMap (𝓞 L) L (g • n) = g (algebraMap (𝓞 L) L n) := rfl
    simp only [map_mul, map_sub, e1, e2]
    linear_combination (algebraMap (𝓞 L) L d) * h1 - g (algebraMap (𝓞 L) L d) * hnd
  have hValMulConjugateOne : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, hValMulConjugateOne, mul_one] at hlt
  exact hlt

theorem order_algebra_map_eq_ramification_idx_mul2 {A K : Type} [CommRing A] [IsDedekindDomain A] [Algebra A (𝓞 L)]
    [Module.IsTorsionFree A (𝓞 L)] [Field K] [Algebra K L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] (v : HeightOneSpectrum A)
    [w.asIdeal.LiesOver v.asIdeal] (x : K) :
    ord2 w (algebraMap K L x) =
      (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * -WithZero.log (v.valuation K x) := by
  rw [ord2, ← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow, nsmul_eq_mul]
  ring

theorem as_ideal_under_int_eq_span_of_over (q : ℕ) (h : Over w q) : w.asIdeal.under ℤ = Ideal.span {(q : ℤ)} := by
  haveI := Fact.mk h.1
  refine ((Int.ideal_span_isMaximal_of_prime q).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact h.2

theorem order_prime_eq_ramification_idx2 (q : ℕ) (h : Over w q) :
    ord2 w (q : L) = ((primeUnder w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℤ) := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast h.1.ne_zero
  have hValQEqExpNegOne : (primeUnder w ℤ).valuation ℚ (q : ℚ) = WithZero.exp (-1 : ℤ) := by
    rw [show (q : ℚ) = algebraMap ℤ ℚ (q : ℤ) by simp, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_singleton _ hq (as_ideal_under_int_eq_span_of_over w q h)
  have := order_algebra_map_eq_ramification_idx_mul2 w (primeUnder w ℤ) (q : ℚ)
  rw [map_natCast, hValQEqExpNegOne, WithZero.log_exp] at this
  rw [this]
  ring

theorem ramification_idx_int_eq_inertia_card :
    ((primeUnder w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℕ) = Nat.card (inertiaSubgroup4 w) := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (primeUnder w ℤ).asIdeal w.asIdeal (primeUnder w ℤ).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (primeUnder w ℤ).asIdeal w.asIdeal (L ≃ₐ[ℚ] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (primeUnder w ℤ).asIdeal w.asIdeal]

theorem ramification_idx_fixed_eq_inertia_card :
    ((primeUnder w (𝓞 (inertiaFixedField w))).asIdeal.ramificationIdx' w.asIdeal : ℕ) =
      Nat.card (inertiaSubgroup4 w) := by
  have htop : w.asIdeal.inertia (inertiaSubgroup4 w) = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun h x => h.2 x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (primeUnder w (𝓞 (inertiaFixedField w))).asIdeal w.asIdeal
      (primeUnder w _).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (primeUnder w (𝓞 (inertiaFixedField w))).asIdeal
      w.asIdeal (inertiaSubgroup4 w),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := inertiaSubgroup4 w)
      (primeUnder w (𝓞 (inertiaFixedField w))).asIdeal w.asIdeal, htop, Subgroup.card_top]

end

theorem normalized_order_int_of_inertia_fixed : InertiaFixedValuationInteger := by
  intro L _ _ _ w q y hYCondition hfix
  have hYMemFixedField : y ∈ inertiaFixedField w := fun g => hfix g (is_inertia_at_of_mem_inertia2 w g g.2)
  let x : inertiaFixedField w := ⟨y, hYMemFixedField⟩
  let v := primeUnder w (𝓞 (inertiaFixedField w))
  have h1 := order_algebra_map_eq_ramification_idx_mul2 w v x
  have h2 := order_prime_eq_ramification_idx2 w q hYCondition
  rw [ramification_idx_int_eq_inertia_card, ← ramification_idx_fixed_eq_inertia_card] at h2
  have hRamificationIdxNeZero : ((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨-WithZero.log (v.valuation (inertiaFixedField w) x), ?_⟩
  have hy : algebraMap (inertiaFixedField w) L x = y := rfl
  rw [normalizedValue2, ← hy, h1, h2, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hRamificationIdxNeZero]

end ArithmeticCore.UniformSelection.Approximation3
