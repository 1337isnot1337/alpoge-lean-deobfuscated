/- Reading edition
Variant of the orbit energy estimate under general position data, with a density parameter
ρ replacing 1/H, bounding expected energy over injective tuples by 10⁵λ²M⁴(δ + ζ + 1/k +
1/t + k³ρ).
-/

module
public import P.AuxiliaryBounds.G.GeneralPositionNormBounds
public import P.AuxiliaryBounds.G.GeneralPositionProfileExpectation
public import P.AuxiliaryBounds.C.ChebyshevOrbitEnergyBound
public import P.AuxiliaryBounds.P.ProfileEnergyAndGramIdentities
public import P.AuxiliaryBounds.W.WindowedLogInnerProduct

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.GeneralPosition2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} {system : Scheme2 D} {n : ℕ}
  {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset CoordSlot}
  {G : Subgroup RenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → SampleDomain → ℤ} {ε₁ δ' δ M η errorTerm9 ζ ρ : ℝ}

private theorem blockMinGram_le_of_bounded2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    blockMinGram p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold blockMinGram
  calc ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (a i))
      = ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a i * a i)) (ZeroEstimates.cut2 p (fun _ => 1)) :=
        Finset.sum_congr rfl fun i _ => LogInnerProduct.logInner_congr_of_mul_eq fun μ _ => by simp
    _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => LogInnerProduct.logInner_le_mul_log (by positivity)
          (fun μ _ => by
            have h1 := ha i μ
            have h2 := (a i μ).2
            simp only [Pi.mul_apply, NNReal.coe_mul]
            nlinarith) (fun μ _ => by simp)
    _ = n * (B ^ 2 * Real.log p) := by simp

private theorem expect_sub_le_of_halving_recursion2 {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (a b c : ι → ℝ) (B C X Z : ℝ) (hC : 0 ≤ C)
    (hCoeffBound15 : ∀ x, P x → b x ≤ a x / 2 + (1 / 2) * (B + c x + C))
    (hR : (𝔼 x, if P x then a x else 0) ≤ (𝔼 x, if P x then b x else 0) + X)
    (hE : (𝔼 x, if P x then c x else 0) ≤ Z) :
    (𝔼 x, if P x then a x - B else 0) ≤ 2 * X + Z + C := by
  have h1 : ∀ x ∈ (Finset.univ : Finset ι), (if P x then a x - B else 0) ≤
      2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C := by
    intro x _
    split_ifs with h
    · have := hCoeffBound15 x h
      linarith
    · linarith
  calc (𝔼 x, if P x then a x - B else 0)
      ≤ 𝔼 x, (2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C) :=
        Finset.expect_le_expect h1
    _ = 2 * (𝔼 x, if P x then a x else 0) - 2 * (𝔼 x, if P x then b x else 0) +
          (𝔼 x, if P x then c x else 0) + C := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_sub_distrib,
          ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    _ ≤ 2 * X + Z + C := by linarith

private theorem parameter_budget_rho_le {k t lam M δ ζ ε₁ ρ L : ℝ} (hk : 3 ≤ k) (ht : 1 ≤ t) (hLamLowerBound : lam = k * t)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hε0 : 0 ≤ ε₁) (hε : ε₁ ≤ δ) (hL : L ≤ M) (hρ : 0 ≤ ρ) :
    2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 + 8 * t * M ^ 2 * (13 * t * M ^ 2))) +
        1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁ ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) := by
  subst hLamLowerBound
  have hKPos : 0 < k := by linarith
  have hTPos : 0 < t := by linarith
  have hMPos : 0 < M := by linarith
  have hMLeFourth : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have hCubeLeFourth : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have hMFourthNonneg : 0 ≤ M ^ 4 := by positivity
  have hA : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 := by positivity
  have hKTSqMFourthNonneg : 0 ≤ k * t ^ 2 * M ^ 4 := by positivity
  have hTermNonneg : 0 ≤ k ^ 2 * t * M ^ 4 := by positivity
  have hD : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by positivity
  have hR : 10 ^ 5 * (k * t) ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) =
      10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) + 10 ^ 5 * (k * t ^ 2 * M ^ 4) + 10 ^ 5 * (k ^ 2 * t * M ^ 4) +
        10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ) := by
    first | (field_simp; ring) | field_simp
  have hDoubleSumEstimate : 2 * (k * (10 ^ 4 * t * (k * t) * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
      8 * t * M ^ 2 * (13 * t * M ^ 2))) = 2 * 10 ^ 4 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) +
        336 * (k * t ^ 2 * M ^ 4) := by ring
  have hSumNonneg : 0 ≤ t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ := by positivity
  have h3a : L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤
      M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right hL hSumNonneg
  have hX : M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      M * t ^ 2 + M * k ^ 2 + M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) := by ring
  have hMTSqBound : M * t ^ 2 ≤ k * t ^ 2 * M ^ 4 := by
    calc M * t ^ 2 ≤ M ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right hMLeFourth (sq_nonneg t)
      _ = 1 * (t ^ 2 * M ^ 4) := by ring
      _ ≤ k * (t ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = k * t ^ 2 * M ^ 4 := by ring
  have hMKSqBound : M * k ^ 2 ≤ k ^ 2 * t * M ^ 4 := by
    calc M * k ^ 2 ≤ M ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_right hMLeFourth (sq_nonneg k)
      _ = 1 * (k ^ 2 * M ^ 4) := by ring
      _ ≤ t * (k ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = k ^ 2 * t * M ^ 4 := by ring
  have hMulLe : M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by
    have hLiftCondition : k ^ 2 + 2 ≤ k ^ 3 := by nlinarith
    have h1 : M * (k ^ 2 + 2) ≤ M ^ 4 * k ^ 3 :=
      mul_le_mul hMLeFourth hLiftCondition (by positivity) hMFourthNonneg
    calc M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) = M * (k ^ 2 + 2) * ((k * t) ^ 2 * ρ) := by ring
      _ ≤ M ^ 4 * k ^ 3 * ((k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by ring
  have hEpsTermLeDeltaTerm : 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ ≤ 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by
    have h1 : M ^ 3 * ε₁ ≤ M ^ 4 * δ := mul_le_mul hCubeLeFourth hε hε0 hMFourthNonneg
    calc 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ = 320 * ((k * t) ^ 2 * (M ^ 3 * ε₁)) := by ring
      _ ≤ 320 * ((k * t) ^ 2 * (M ^ 4 * δ)) := by gcongr
      _ = 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by ring
  rw [hR, hDoubleSumEstimate]
  have hDeltaTermNonneg : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * δ := by positivity
  have hDeltaZetaTermNonneg : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ) := by positivity
  have hExpandEq : 1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      1 / 2 * (L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ)) := by ring
  rw [hExpandEq]
  have hZetaTermNonneg : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * ζ := by positivity
  linarith
open Classical in
theorem injective_orbit_energy_expect_le (F : GeneralPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η errorTerm9 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if IsInjectiveInSet (orbitPoint5 p (sl ∘ ν) G) (excludedProjectivePoints p N') x then
        norm2 (sampledProjectiveLimit p (orbitPoint5 p (sl ∘ ν) G) (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om)) else 0) ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  haveI : Nonempty Θ := F.lifts.nonemptyTheta
  have hy := F.hyps
  have hOneLeT : 1 ≤ t := F.ht
  have hM1 : 1 ≤ M := F.hM
  have hLiftCondition : (3 : ℝ) ≤ k := by exact_mod_cast F.hLiftCondition
  have hEpsOneNonneg : 0 ≤ ε₁ := F.hKLower10.trans F.hDeltaNonneg10
  have hEpsOneLeDeltaSq : ε₁ ≤ δ ^ 2 := by linarith [F.hErrorLeDeltaSq, F.hη, F.hErrorTermNonneg3]
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.hDeltaNonneg]
  have hEpsOneLeOne : ε₁ ≤ 1 := hEpsOneLeDeltaSq.trans F.hδ1
  have hEpsOneLeDelta : ε₁ ≤ δ := hEpsOneLeDeltaSq.trans (by nlinarith [F.hDeltaNonneg])
  have hLamNonneg : 0 ≤ lam := by rw [hy.hLamEq7]; positivity
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have hUniformLeFourM : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → ∀ i μ, (a i μ : ℝ) ≤ 4 * M := by
    intro a ha i μ
    have := ha i μ
    linarith [F.hSM, F.hn]
  have hBlockMinGramBound : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → blockMinGram p n a a ≤ 16 * M ^ 3 := by
    intro a ha
    refine (blockMinGram_le_of_bounded2 (by linarith) (hUniformLeFourM a ha)).trans ?_
    have := F.hnp
    nlinarith [sq_nonneg M]
  have hGramSumBound : blockMinGram p n (pS t lam e om n) (pS t lam e om n) + blockMinGram p n (qStep t lam e om n) (qStep t lam e om n) ≤
      32 * M ^ 3 := by
    have h1 := hBlockMinGramBound _ fun i μ => (profiles_le_add hy i μ).1
    have h2 := hBlockMinGramBound _ fun i μ => (profiles_le_add hy i μ).2.1
    linarith
  have hOneLeScaledCube : 1 ≤ 32 * M ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hM1]
  have hCoeffBound15 : ∀ x : Fin k → Θ × G, IsInjectiveInSet (orbitPoint5 p (sl ∘ ν) G) (excludedProjectivePoints p N') x →
      (∑ j, tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η (orbitPoint5 p (sl ∘ ν) G (x j))
          (sampledProjectiveLimit p (orbitPoint5 p (sl ∘ ν) G) (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν)) x)) -
          (sampledProjectiveLimit p (orbitPoint5 p (sl ∘ ν) G) (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν)) x).degree4 ≤
        norm2 (sampledProjectiveLimit p (orbitPoint5 p (sl ∘ ν) G) (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν)) x) ^ 2 / 2 +
          (1 / 2) * (lam ^ 2 * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om)) +
            profileEnergyDifference (sampledProjectiveResidues p (sl ∘ ν) G x) t lam e om n + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁) := by
    intro x hx
    set w := sampledProjectiveLimit p (orbitPoint5 p (sl ∘ ν) G) (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν)) x with hw
    let v : Fin k → OnePoint (ZMod p) := fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
    have hEvalEq : ∀ j, orbitPoint5 p (sl ∘ ν) G (x j) = embed2 (K := PrimeFieldClosure p) p (v j) := fun j => rfl
    have hVInjective : Function.Injective v := fun i j hij => hx.1 (by simp only [Function.comp_apply, hEvalEq, hij])
    have hsum : ∑ j, tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η (orbitPoint5 p (sl ∘ ν) G (x j)) w =
        ∑ u ∈ sampledProjectiveResidues p (sl ∘ ν) G x, (ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p u)
          (t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord u) w - t * pairing2 F.T.β.η w) := by
      rw [sampledProjectiveResidues, Finset.sum_image (fun i _ j _ h => hVInjective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tangentDefect, hEvalEq, Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective (v j)]
    have hN : (sampledProjectiveResidues p (sl ∘ ν) G x).card = k := by
      rw [sampledProjectiveResidues, Finset.card_image_of_injective _ hVInjective]
      simp
    have hNN : Disjoint (sampledProjectiveResidues p (sl ∘ ν) G x) (liftResidueSet N') := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨c, hc, hcb, -⟩ := hx.2 j
      have hvc : v j = (c : OnePoint (ZMod p)) := (embed2 (K := PrimeFieldClosure p) p).injective hc
      obtain ⟨c', hc', hCoeEq⟩ := Finset.mem_image.1 hu'
      have : c' = c := OnePoint.coe_injective (hCoeEq.trans hvc)
      exact hcb (this ▸ hc')
    have hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ sampledProjectiveResidues p (sl ∘ ν) G x := by
      simp [sampledProjectiveResidues]
    have hWFin : w.HasFiniteDegree2 := (projective_limit_condition p _ _).fin
    have hE := sum_projective_local_pairing_bound system F.hw hy F.exists_uniform_multiplier_of_lifts F.T hN hNN hinf hOneLeScaledCube hGramSumBound hEpsOneNonneg hEpsOneLeOne w hWFin
    rw [hsum]
    exact hE
  have hR := expected_norm_sq_le_sample_sum (orbitPoint5 p (sl ∘ ν) G) (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν)) (excludedProjectivePoints p N') k
    (tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η) (ℓ := 8 * t * M ^ 2) (pointPairs := 13 * t * M ^ 2)
    (ε := 10 ^ 4 * t * lam * M ^ 4 * (δ + ζ)) (norm_orbitFieldElement_le F) (tangentDefect_sub_le_dist F) (by positivity)
    (by have := F.hDeltaNonneg; have := F.hParameterBound8; positivity) (fun w hw A' hA' => expect_pairing_sub_defect_le F w hw A' hA')
  have hE := expected_profile_integral_le F
  have key := expect_sub_le_of_halving_recursion2 (fun x => IsInjectiveInSet (orbitPoint5 p (sl ∘ ν) G) (excludedProjectivePoints p N') x)
    (fun x => norm2 (sampledProjectiveLimit p (orbitPoint5 p (sl ∘ ν) G) (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν)) x) ^ 2)
    (fun x => (∑ j, tangentDefect system n firstCoord secondCoord t lam e om F.T.β.η (orbitPoint5 p (sl ∘ ν) G (x j))
          (sampledProjectiveLimit p (orbitPoint5 p (sl ∘ ν) G) (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν)) x)) -
          (sampledProjectiveLimit p (orbitPoint5 p (sl ∘ ν) G) (orbitFieldElement system n om firstCoord secondCoord t e I₀ G (Lv ∘ ν)) x).degree4)
    (fun x => profileEnergyDifference (sampledProjectiveResidues p (sl ∘ ν) G x) t lam e om n)
    (lam ^ 2 * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om)))
    (10 * lam ^ 2 * (32 * M ^ 3) * ε₁) _ _ (by positivity) hCoeffBound15 hR hE
  refine key.trans ?_
  have := parameter_budget_rho_le hLiftCondition hOneLeT hy.hLamEq7 hM1 F.hDeltaNonneg F.hParameterBound8 hEpsOneNonneg hEpsOneLeDelta F.hnp hρ
  calc _ = 2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
        8 * t * M ^ 2 * (13 * t * M ^ 2))) + 1 / 2 * (n * Real.log p) * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) +
        10 * lam ^ 2 * (32 * M ^ 3) * ε₁ := by ring
    _ ≤ _ := this

end ZeroEstimates.Field.Quantitative2.GeneralPosition2
