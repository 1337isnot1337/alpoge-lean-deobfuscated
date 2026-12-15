/- Reading edition
Identifies reduction with the cast of a prime-power representative and proves that
conjugates avoiding integers one through three remain separated from them at sufficiently
large primes.
-/

module

public import P.ZeroEstimates.P.PrimePowerReductionAndNonvanishing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduction_eq_cast_gather_val (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} (hn : 1 ≤ n) (a : 𝓞 L) :
    w.ι P hP a = (((w.evalOrZero P n a).val : ℕ) : algClosureZMod P) := by
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.castHom_gatherAt hP (j := 1) hn a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.mapApply P hP a, ← w.eval_of_admissible hP, ← h1, ZMod.val_natCast, pow_one]
  exact (CharP.natCast_eq_natCast (algClosureZMod P) (P : ℕ)).2 (Nat.mod_modEq _ _)

theorem eventually_conjugate_reduction_ne {ϖ : 𝓞 L} (hAvoidSmall : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Setup2 L) (P : Nat.Primes) (hP : P ∈ w.SubFamily), C ≤ ((P : ℕ) : ℝ) →
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → w.ι P hP (τ • ϖ) ≠ (v : algClosureZMod P) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ v ∈ Finset.Icc (1 : ℤ) 3,
      ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ), by positivity, ?_⟩
  intro w P hP hC τ v hv1 hVAux heq
  have h0 : w.ι P hP (τ • ϖ - (v : 𝓞 L)) = 0 := by rw [map_sub, map_intCast, heq, sub_self]
  have hdvd := w.prime_dvd_norm_of_gatherAt_eq_zero hP ((w.iota_eq_zero_iff_gatherAt hP _).1 h0)
  have hNormNeZero : Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L)) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff, sub_eq_zero]
    exact hAvoidSmall τ v hv1 hVAux
  have hle : (P : ℕ) ≤ (Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hNormNeZero) (Int.natCast_dvd.1 hdvd)
  have hAbsNormLeSum : ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) ≤ ∑ τ' : L ≃ₐ[ℚ] L,
      ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ) := by
    calc ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ)
        ≤ ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ) :=
          Finset.single_le_sum (f := fun v' : ℤ => ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
            (fun _ _ => by positivity) (Finset.mem_Icc.2 ⟨hv1, hVAux⟩)
      _ ≤ _ := Finset.single_le_sum
          (f := fun τ' : L ≃ₐ[ℚ] L => ∑ v' ∈ Finset.Icc (1 : ℤ) 3,
            ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ τ)
  have hPLeAbsNorm : ((P : ℕ) : ℝ) ≤ ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) := by exact_mod_cast hle
  linarith

end ZetaTheory.GridApproximation.RenamingEquivariance
