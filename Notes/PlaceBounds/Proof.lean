import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Clearing denominators and bounding all places -/

namespace PlaceBounds
open NumberField

variable {F : Type} [Field F] [NumberField F]

-- Project 01 · P.M98110 · w794822 and w403689 · lines 28–40, combined.
/-- An algebraic integer is exactly an element in the unit ball at every finite place. -/
theorem integral_iff (x : F) : IsIntegral ℤ x ↔ ∀ v : FinitePlace F, v x ≤ 1 := by
  constructor
  · intro hx v
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F v.maximalIdeal (⟨x, hx⟩ : 𝓞 F)
  · intro h
    -- Translate the real absolute value back to the valuation at each prime ideal.
    obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := 𝓞 F) F x fun p => by
        have hp := h (FinitePlace.mk p)
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hp
        exact (WithZeroMulInt.toNNReal_le_one_iff
          (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal p)).mp (by exact_mod_cast hp)
    exact RingOfIntegers.isIntegral_coe y

-- Project 01 · P.M55956 · w925193 · lines 52–65, strengthened to an equivalence.
/-- The reciprocal bounds at finite places say exactly that N clears the denominator. -/
theorem finite_bound_iff (N : ℕ+) (x : F) :
    (∀ v : FinitePlace F, v x ≤ (v ((N : ℕ) : F))⁻¹) ↔
      IsIntegral ℤ (((N : ℕ) : F) * x) := by
  rw [integral_iff]
  refine forall_congr' fun v => ?_
  have pos : 0 < v ((N : ℕ) : F) := FinitePlace.pos_iff.mpr (by exact_mod_cast N.ne_zero)
  rw [map_mul, ← le_inv_mul_iff₀ pos, mul_one]

-- Project 01 · P.M55956 · w429945 · lines 15–24
/-- Multiply an integer denominator by its sign to make it positive. -/
theorem denominator (x : F) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : F) * x) := by
  have alg : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (.of_finite ℚ x)
  obtain ⟨z, nz, hz⟩ := alg.exists_integral_multiple
  refine ⟨z.natAbs, Int.natAbs_pos.mpr nz, ?_⟩
  have hp := hz.smul z.sign
  rw [← mul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at hp
  exact hp

-- Project 01 · P.M55956 · w824527 and w456585 · lines 26–39 and 67–73, adapted.
/-- Take the lcm of the denominators, then a multiple above every infinite-place value. -/
theorem exists_bound {ι : Type} [Finite ι] (x : ι → F) :
    ∃ N : ℕ+, ∀ i, IsIntegral ℤ (((N : ℕ) : F) * x i) ∧
      ∀ v : InfinitePlace F, v (x i) ≤ ((N : ℕ) : ℝ) := by
  let := Fintype.ofFinite ι
  choose d pos clears using fun i => denominator (x i)
  let D := Finset.univ.lcm d
  have hD : 0 < D := Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun i _ => (pos i).ne'
  -- There are only finitely many pairs (i,v), including when the family is empty.
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : ι × InfinitePlace F => p.2 (x p.1)).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_ge M
  let N := D * (m / D + 1)
  have large : m < N := Nat.lt_mul_div_succ m hD
  refine ⟨⟨N, (Nat.zero_le m).trans_lt large⟩, fun i => ⟨?_, fun v => ?_⟩⟩
  · have dvd : d i ∣ N := (Finset.dvd_lcm (f := d) (Finset.mem_univ i)).trans (dvd_mul_right D _)
    change IsIntegral ℤ ((N : F) * x i)
    obtain ⟨k, hk⟩ := dvd
    rw [hk, Nat.cast_mul, mul_comm _ (k : F), mul_assoc]
    exact (isIntegral_natCast k).mul (clears i)
  · have bound : v (x i) ≤ M := hM ⟨(i, v), rfl⟩
    exact (bound.trans hm).trans (Nat.cast_le.mpr large.le)

end PlaceBounds
