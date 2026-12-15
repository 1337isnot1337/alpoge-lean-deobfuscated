/- Reading edition
For a Galois number field, finds constants such that for all large x and admissible ζ some
modified limit data has a prime weighting and scale Y between x^A and x^B with vanishing
lifts and large mass.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.ZeroEstimates.D.DenseSplitPrimeIdealPerturbationClusters
public import P.AuxiliaryBounds.C.CompatibleReductionsAtSplitPrimes

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

theorem exists_prime_weighting_vanishing_lift (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : Setup2 L, C ≤ w.supportedSet → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : Setup2 L) (ω : PrimeWeights2) (Y : ℕ), w'.toLocalExpansionData = w.toLocalExpansionData ∧ w'.supportedSet = w.supportedSet ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.HasVanishingLift ω Y ζ ∧ ω.SupportedIn Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ := by
  classical
  obtain ⟨B, C₀, m₀, hC₀, hm₀, hBSpec⟩ := ZeroEstimates.exists_dense_splitPrimeCluster L hA
  refine ⟨B, max C₀ m₀, lt_of_lt_of_le hC₀ (le_max_left _ _), fun w hw => ?_⟩
  have hCZeroLeD : C₀ ≤ w.supportedSet := (le_max_left _ _).trans hw
  have hmZeroLeD : (m₀ : ℝ) ≤ w.supportedSet := (le_max_right _ _).trans hw
  have hEventuallySevenLeRpow : ∀ᶠ x : ℝ in atTop, (7 : ℝ) ≤ x ^ A :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 7
  filter_upwards [hBSpec, hEventuallySevenLeRpow, eventually_gt_atTop 0] with x hx h7 hx0
  intro ζ hζ1 hSqBound
  obtain ⟨Y, S, 𝔞, H, 𝔓, hxAux, hYEq, hApproachValue, hFrameCond, hMass⟩ := hx ζ hζ1 hSqBound
  obtain ⟨-, hFrameAux, -, hdvd, hPrimeAux, hS⟩ := hFrameCond
  have hZetaPos : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ1
  have hSevenLeY : (7 : ℝ) ≤ Y := h7.trans hxAux
  have hYPos : (0 : ℝ) < Y := by linarith
  set S' : Finset Nat.Primes := S.subtype Nat.Prime with hS'
  have hmem : ∀ P : Nat.Primes, P ∈ S' ↔ (P : ℕ) ∈ S := fun P => Finset.mem_subtype
  set Λ : ℝ := ∑ P ∈ S', Real.log ((P : ℕ) : ℝ) with hΛ
  have hLambdaSumEq : Λ = ∑ P ∈ S, Real.log (P : ℝ) := by
    rw [hΛ, hS']
    exact Finset.sum_subtype_of_mem (fun p : ℕ => Real.log (p : ℝ)) (fun p hp => (hS p hp).1.1)
  have hMaxPos : 0 < max C₀ (m₀ : ℝ) := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hnum : 0 < ζ ^ (Module.finrank ℚ L + 1) * (Y : ℝ) := mul_pos (pow_pos hZetaPos _) hYPos
  have hLambdaPos : 0 < Λ := by
    rw [hLambdaSumEq]
    exact lt_of_lt_of_le (div_pos hnum hC₀) hMass
  have hLogPrimeNonneg : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  let ω : PrimeWeights2 :=
    { S := S'
      w := fun P => if P ∈ S' then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      lambda_pos2 := hLambdaPos
      primeGe := by
        intro P hP
        have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (hS _ ((hmem P).1 hP)).2.1
        have h2 : (7 : ℝ) < ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h2.le
      nonneg := by
        intro P
        by_cases hP : P ∈ S'
        · simp only [hP, if_true]
          exact div_nonneg (hLogPrimeNonneg P) hLambdaPos.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      weightSum3 := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self hLambdaPos.ne']
      hWeightLeLogDiv := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  have hPrimesSpec : ∀ P ∈ (↑S' : Set Nat.Primes), Good L P ∧ (𝔓 (P : ℕ)).IsPrime ∧
      Ideal.absNorm (𝔓 (P : ℕ)) = (P : ℕ) := by
    intro P hP
    have hPMem5 := hS _ ((hmem P).1 (Finset.mem_coe.1 hP))
    exact ⟨unramified_of_mem_splitPrimes hPMem5.1, hPMem5.2.2.2.1.1, absNorm_eq_of_mem_primesOver hPMem5.1 hPMem5.2.2.2.1⟩
  refine ⟨w.withPrimeIdeals (↑S') (fun P => 𝔓 (P : ℕ)) hPrimesSpec, ω, Y, rfl, rfl, rfl, hxAux, hYEq, ?_, ?_, ?_⟩
  · have hd : (Fintype.card (w.withPrimeIdeals (↑S') (fun P => 𝔓 (P : ℕ)) hPrimesSpec).D : ℝ) =
        (Module.finrank ℚ L : ℝ) := by
      rw [Module.finrank_eq_card_basis (w.withPrimeIdeals (↑S') (fun P => 𝔓 (P : ℕ)) hPrimesSpec).b]
    refine ⟨fun P hP => ⟨(hS _ ((hmem P).1 hP)).2.1, (hS _ ((hmem P).1 hP)).2.2.1⟩, fun P hP => hP,
      m₀, H, 𝔞, hm₀, hmZeroLeD, hFrameAux, hdvd, ?_, ?_⟩
    · intro φ
      rw [hd]
      obtain ⟨h1, h2⟩ := hPrimeAux φ
      have hn : 0 ≤ ‖φ (H : L)‖ := norm_nonneg _
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right hCZeroLeD hn), ?_⟩
      refine h2.trans (mul_le_mul_of_nonneg_right hCZeroLeD (Real.rpow_nonneg hYPos.le _))
    · intro P hP
      have hPMem5 := hS _ ((hmem P).1 hP)
      have hPMemSet : P ∈ (↑S' : Set Nat.Primes) := Finset.mem_coe.2 hP
      obtain ⟨u, hu, hu1, hu2⟩ := hPMem5.2.2.2.2.2
      refine ⟨?_, u, ?_, ?_, ?_⟩
      · rw [Ne, w.gatherAt_eq_zero_iff _ _ hPrimesSpec hPMemSet, pow_one]
        exact hPMem5.2.2.2.2.1
      · rw [hd]; exact hu
      · rw [w.gatherAt_eq_zero_iff _ _ hPrimesSpec hPMemSet, pow_one]
        exact hu1
      · rw [Ne, w.gatherAt_eq_zero_iff _ _ hPrimesSpec hPMemSet]
        exact hu2
  · intro P hP
    have hPMem5 := hS _ ((hmem P).1 hP)
    have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast hPMem5.2.1
    refine ⟨h1.le, hPMem5.2.2.1.trans ?_⟩
    nlinarith
  · show ζ ^ (Module.finrank ℚ L + 1) * Y / max C₀ (m₀ : ℝ) ≤ Λ
    rw [hLambdaSumEq]
    exact (div_le_div_of_nonneg_left hnum.le hC₀ (le_max_left _ _)).trans hMass

end ZeroEstimates.Field.Quantitative2
