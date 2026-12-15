/- Reading edition
Defines a shear adding a multiple of the second residue to the first and proves cone sum
invariance for ordered decreasing profiles under residue hypotheses.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.C.CombinedPointStabilityAndProfileMass
import P.ZeroEstimates.M.ModularShearApproximationBounds
import P.ZeroEstimates.C.CoordinateShearsAndInterpolationNorms

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ConeShear
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroEstimates.Field.Quantitative2.Setup2 L)

def shearResidues {P : Nat.Primes} {n : ℕ} (σ : ZMod ((P : ℕ) ^ n))
    (E : Fin 2 × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) : Fin 2 × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n) :=
  fun i o => if i.1 = 0 then E i o + σ * E (1, i.2) o else E i o

theorem cone_box_sum_shear_eq {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} {A : Fin 2 × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, IsDecreasingProfile n (A i)) (hle : ∀ τ k μ, A (0, τ) k μ ≤ A (1, τ) k μ)
    {ε : ℝ} {E : Fin 2 × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : Fin 2 → SampleDomain → 𝓞 L}
    (hE : w.conjugatesNearResidues P n ε E V)
    (σ : ZMod ((P : ℕ) ^ n)) :
    (coneSum Finset.univ fun i => w.toBase5.cone2 P n (A i) (shearResidues σ E i)) =
      coneSum Finset.univ fun i => w.toBase5.cone2 P n (A i) (E i) := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hU : Uniform2 fun o i => E i o := by convert hE.1
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [Setup2.cone2, dif_neg h7]
  change w.toBase5.coneSum2 P n A (shearResidues σ E) = w.toBase5.coneSum2 P n A E
  rw [Setup2.coneSum_eq_shiftIncrement _ P h7, Setup2.coneSum_eq_shiftIncrement _ P h7]
  congr 1
  have hZeroPairNeOnePair : ∀ τ : L ≃ₐ[ℚ] L, ((0, τ) : Fin 2 × (L ≃ₐ[ℚ] L)) ≠ (1, τ) := fun τ h => by simp at h
  let H : Finset (L ≃ₐ[ℚ] L) → Fin 2 × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = 0 ∧ i.2 ∈ T then E i o + σ * E (1, i.2) o else E i o
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T →
      H (insert a T) = rowShear2 (H T) (0, a) (1, a) σ := by
    intro T a hA2
    funext i o
    rcases i with ⟨k, τ⟩
    fin_cases k
    · by_cases h : τ = a
      · subst h; simp [H, rowShear2, hA2]
      · simp [H, rowShear2, Function.update_apply, h]
    · simp [H, rowShear2, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), (Uniform2 fun o i => H T i o) ∧
      Cone.coneSum2 (w.toBase5.sys P h7) n A (fun o i => H T i o) = Cone.coneSum2 (w.toBase5.sys P h7) n A fun o i => E i o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by funext i o; simp [H]
      rw [h0]
      exact ⟨hU, rfl⟩
    | @insert a T hA2 ih =>
      rw [step T a hA2]
      refine ⟨ZeroEstimates.ConeBounds.nondegenerate_update_unimodular ih.1 (hZeroPairNeOnePair a) σ, ?_⟩
      rw [← ih.2]
      have hZeroRowLeOneRow : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ), A (0, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (1, a) m μ :=
        fun m μ _ => by simpa using hle a m μ
      have hCombinationUpdate := Cone.cone_update_eq (w.toBase5.sys P h7) hA (hZeroPairNeOnePair a) (0 : Fin 2) hZeroRowLeOneRow 1 σ ih.1
      rw [← hCombinationUpdate]
      congr 1
      funext o i
      by_cases hi : i = (0, a)
      · subst hi; simp [rowShear2]
      · simp [rowShear2, Function.update_apply, hi]
  have hSigmaEqHUniv : shearResidues σ E = H Finset.univ := by funext i o; simp [H, shearResidues]
  rw [hSigmaEqHUniv]
  exact (key Finset.univ).2

end ZetaTheory.RealizationSystem.ConeShear
