/- Reading edition
Proves an elementary decay bound and transfers global approximate comparison inequalities
for graded families, including variants shifted by a scaled box sum of partition elements,
to prime-local approximate comparisons holding for most good primes.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.U.UniformCompatibility
public import P.Zeta.M.ModularDigitReductionErrors
public import P.Zeta.R.ReductionAdditivity
public import P.Zeta.E.EquivariantApproxSingleWitness
public import P.Zeta.R.ReductionBoxApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

namespace DownwardTransfer

theorem exponent_le_vanishing_bound {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    4 * o + 2 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hEightPowSixLeT : (8 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (8 : ℝ) ^ 6 ≤ 10 ^ 6).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hTPos _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast hTPos.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast hTPos.le]; congr 1; norm_num
  have hOneDivTEqASix : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast hTPos.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have hALeEighth : a ≤ 1 / 8 := by
    by_contra hc
    push_neg at hc
    have h1 : (1 / 8 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have hOneDivTLeEighthPow : 1 / T ≤ (1 / 8 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) hEightPowSixLeT
    linarith
  rw [h2]
  rw [h3] at ho
  have hsq : 0 ≤ a ^ 2 := by positivity
  have hb : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have hASqMulALe : a ^ 2 * a ≤ a ^ 2 * (1 / 8) := mul_le_mul_of_nonneg_left hALeEighth hsq
  have hASqMulProductLe : a ^ 2 * (a * a ^ 3) ≤ a ^ 2 * (1 / 8 * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hALeEighth hb (by positivity) (by norm_num)) hsq
  have hACubeEq : a ^ 3 = a ^ 2 * a := by ring
  have hASixEq : a ^ 6 = a ^ 2 * (a * a ^ 3) := by ring
  have : 2 / T = 2 * a ^ 6 := by rw [← hOneDivTEqASix]; ring
  nlinarith

end DownwardTransfer

theorem approx_le_zero_of_le_partition (hT : PrimePowerApproximation.isAdmissible2 sc) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ)
    (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (hLogQBound7 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : StructuralData w (∀ α, ZMod (Q α))} {y : StructuralData w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le liftAdd ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hAdmissible23 : TransferCertificate.HasUniformPathApproximation ξ sc.G sc.G o) (hyR : TransferCertificate.HasUniformPathApproximation y sc.G sc.G o)
    {xiPrime2 yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (hXiPrimeEqv : ∀ P, Eqv (xiPrime2 P)) (hYPrimeEqv : ∀ P, Eqv (yp P)) (hξ : HasPrimewiseApproximation sc τ' ξ xiPrime2 ε) (hy : HasPrimewiseApproximation sc τ' y yp ε) :
    sc.ω.ForMostGoodPrimes (2 * ε + PrimePowerApproximation.lowDigitSum sc 1) fun P => ApproxLe (δ + 4 * ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 1) (xiPrime2 P) (yp P) := by
  classical
  have he : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z, hZSpec, -⟩ := exists_nondegenerate_indep ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : SampleDomain => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : SampleDomain → ∀ α, ZMod (Q α) := fun o => (Z o).1 with hAConditions
  set X : SampleDomain → ∀ α, ZMod (q α) := fun o => (Z o).2 with hdStep
  have hAXNondegenerate : Uniform2 fun o => (A o, X o) := hZSpec
  have hA : Uniform2 A := nondegenerate_fst_of_pair hAXNondegenerate
  have hX : Uniform2 X := nondegenerate_snd_of_pair hAXNondegenerate
  have hA' : Uniform2 fun o => liftAdd (A o) (X o) := (DigitReduction2.carry_digit_decomposition 1 hAXNondegenerate).1
  have hAXBound := hle.2 A X hAXNondegenerate
  have hONonneg : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := hAdmissible23 A hA
    exact dist_nonneg.trans hz
  have hTOEstimate := DownwardTransfer.exponent_le_vanishing_bound hT.1 ho
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω
    (CompatSwap.compat_uniform_in_inputs hXiPrimeEqv hξ) (CompatSwap.compat_uniform_in_inputs hYPrimeEqv hy)) (ReductionAdditivity.reduce_add_close_mostPrimes (hAdmissible23 A hA) (hyR X hX)))
    (ReductionAdditivity.reduce_add_close_mostPrimes (hAdmissible23 _ hA') (hyR X hX))
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM ?_ ?_
  · rw [he]
    have h2 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  rintro P hPMem ⟨⟨⟨g1, g2⟩, r1⟩, r2⟩
  obtain ⟨-, hExpAux, hExpSpec, hExpMul, hEA, hDetermined, hES⟩ := DigitReduction2.carry_digit_decomposition ((P : ℕ) ^ sc.n) hAXNondegenerate
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hPMem).2
  have hm0 : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hEDivTLeOne : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.power_bound]
  have hτ1 : τ' ≤ 1 := hTauLe5.trans (sc.tauBound2.trans (pow_le_one₀ (div_nonneg sc.tPowInvPos.le (by linarith)) hEDivTLeOne))
  have hSmallQPos : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hLargeQPos : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hSmallQLeLargeQ : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [hLargeQPos α])
  have hPrimePowDivSmallQLe : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (hSmallQPos α)]; nlinarith [hq α]
  have hPrimePowDivLargeQLe : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (hSmallQPos α) (hSmallQLeLargeQ α)).trans (hPrimePowDivSmallQLe α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [hLargeQPos α])]; nlinarith [hQ α]
  refine NondegeneratePair.approxLe_of_equivariant_witness (hXiPrimeEqv P) (hYPrimeEqv P) hExpMul ?_
  have d1 := g1 _ hA' _ (NondegeneratePair.nondegenerate_pair_add_left hExpMul) fun α => (hES α).trans (by linarith [hPrimePowDivLargeQLe α, hPrimePowDivSmallQLe α, hwr α])
  have d2 := g1 A hA hExpAux (nondegenerate_fst_of_pair hExpMul) fun α => (hEA α).trans (by linarith [hPrimePowDivLargeQLe α, hPrimePowDivSmallQLe α])
  have d3 := g2 X hX hExpSpec (nondegenerate_snd_of_pair hExpMul) fun α => (hDetermined α).trans (by linarith [hPrimePowDivSmallQLe α])
  have hReducedDistLeDelta : dist (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X)) (w.A.restrictValue P (ξ.Y A ⊞₂ y.Y X)) ≤ δ :=
    (w.reduceFiltration_dist_le P _ _).trans (by rw [dist_comm]; exact hAXBound)
  rw [← (w.core P).isometry_pushforward.dist_eq, Core.pushforward_add, Core.pushforward_add]
  set a' := w.A.restrictValue P (ξ.Y fun o => liftAdd (A o) (X o))
  set a := w.A.restrictValue P (ξ.Y A)
  set b := w.A.restrictValue P (y.Y X)
  set i' := (w.core P).shiftIncrement (xiPrime2 P fun o => hExpAux o + hExpSpec o)
  set i := (w.core P).shiftIncrement (xiPrime2 P hExpAux)
  set j := (w.core P).shiftIncrement (yp P hExpSpec)
  have u1 := MetricCone.dist_box_eq_of_compatible i' j a' b
  have hPairDistEstimate := MetricCone.dist_box_eq_of_compatible a b i j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have hDistJBComm : dist j b = dist b j := dist_comm _ _
  have hReducedDistEq : dist (a' ⊞₂ b) (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X)) =
      dist (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X)) (a' ⊞₂ b) := dist_comm _ _
  have hTwoDivTEq : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
  linarith [dist_triangle (i' ⊞₂ j) (a' ⊞₂ b) (i ⊞₂ j),
    dist_triangle (a' ⊞₂ b) (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ y.Y X))
      (w.A.restrictValue P (ξ.Y A ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.restrictValue P (ξ.Y A ⊞₂ y.Y X)) (a ⊞₂ b) (i ⊞₂ j)]

theorem approxLe_add_partition_of_le (hT : PrimePowerApproximation.isAdmissible2 sc) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ)
    (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (hLogQBound7 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : StructuralData w (∀ α, ZMod (Q α))} {y : StructuralData w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le liftAdd ξ (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hAdmissible23 : TransferCertificate.HasUniformPathApproximation ξ sc.G sc.G o) (hyR : TransferCertificate.HasUniformPathApproximation y sc.G sc.G o)
    {xiPrime2 yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (hXiPrimeEqv : ∀ P, Eqv (xiPrime2 P)) (hYPrimeEqv : ∀ P, Eqv (yp P)) (hξ : HasPrimewiseApproximation sc τ' ξ xiPrime2 ε) (hy : HasPrimewiseApproximation sc τ' y yp ε) :
    sc.ω.ForMostGoodPrimes (2 * ε + PrimePowerApproximation.lowDigitSum sc 1) fun P => ApproxLe (δ + 4 * ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 1) (xiPrime2 P)
      (fun E => coneSum Finset.univ (fun α => θ • partitionValue (w.core P).W' fun o => E o α) ⊞₂ yp P E) :=
  AdaptedRange.box_approx_of_reduction_le hT hτ hTauLe5 hCardSigmaBound hq hlq hQ hLogQBound7 θ hθ hle ho hAdmissible23 hyR hXiPrimeEqv hYPrimeEqv hξ hy

end ZetaTheory.Full2
