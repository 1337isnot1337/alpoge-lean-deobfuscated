/- Reading edition
Establishes profile support between one and each supported prime and bounds prime
evaluation distances from gathered points to negative signed digit elements.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.S.SignedDigitPairingBounds
public import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GatheredGramLowerBounds.SignedDigitPrimeDistance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem profile_support_lt_prime {m : ℕ} {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) : ∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := by
  obtain ⟨-, -, g, ⟨⟨-, ⟨-, hK, hScaleAux, hlo, -, hfl, hScaleCond, -⟩⟩, -⟩, -, hProfile2⟩ := ha
  have hT := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hScaleAux
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hLoLtP : sc.lo < ((P : ℕ) : ℝ) := by
    have h := (hScaleCond P hP).1
    rw [hfl]
    exact_mod_cast h
  have hlt : g.β * sc.T < ((P : ℕ) : ℝ) :=
    lt_of_le_of_lt ((le_self_pow₀ hOneLeBetaMulT (by omega)).trans hlo) hLoLtP
  exact fun τ => ZeroEstimates.WideScale.bandConstant_support_between (hProfile2 τ).2.1 hOneLeBeta hK hlt

theorem for_most_primes_dist_neg_expansion_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (topFiltration : SignedDigitExpansion) :
    sc.ω.ForMostGoodPrimes (1 / 10) fun P => dist (w.reduce2 P (R.evalOrZero a q X)) (w.reduce2 P (topFiltration.neg2 w.W)) ≤
      sc.e + √((norm2 (R.evalOrZero a q X) + sc.e) ^ 2 + norm2 (topFiltration.neg2 w.W) ^ 2 + 2 * totalWeightSum m a) := by
  classical
  obtain ⟨-, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  have hst : ∀ τ, IsDecreasingProfile m (a τ) := fun τ => by
    obtain ⟨-, -, g, -, -, hProfile2⟩ := ha
    exact (hProfile2 τ).1
  obtain ⟨-, -, hM⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.SubFamily := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  have hPCond := profile_support_lt_prime hc ha hP
  have hExistsE := GatheredPointApproximation.prime_power_reduction_estimate hc ha hq hX P hP
  rw [← hn] at hExistsE
  obtain ⟨E, hENondeg2, hESpec⟩ := hExistsE
  set x := R.evalOrZero a q X with hx
  obtain ⟨c0, hc0⟩ : ∃ c0 : (w.A.res P).M.F,
      c0 = coneSum Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a i.2) (E i) :=
    ⟨_, rfl⟩
  have h1 : dist (w.reduce2 P x) c0 ≤ sc.e := by
    subst hc0
    exact hQ E ⟨hENondeg2, fun α τ' => (hESpec α τ').trans (by linarith [sc.tauPos] : sc.τ / 4 ≤ sc.τ)⟩
  have hMapNegEq : w.reduce2 P (topFiltration.neg2 w.W) = topFiltration.neg2 (w.A.res P) := by
    unfold SignedDigitExpansion.neg2
    rw [w.reduceAt_smul_renaming hSp, w.reduceAt_indexElement hSp]
  have hnB : norm2 (topFiltration.neg2 (w.A.res P)) = norm2 (topFiltration.neg2 w.W) := by
    rw [← hMapNegEq]; exact (w.reduceAt_firstMoment_and_norm hSp _).2
  rw [hMapNegEq]
  have hEPointwiseNondeg : ∀ i, Uniform2 (E i) := fun i => ((nondegenerate_family_iff (E := fun i o => E i o)).1 (by convert hENondeg2)).1 i
  have hNegWeightLe : ∀ i : Unit × (L ≃ₐ[ℚ] L),
      -totalWeight5 m (a i.2) ≤ pairing2 (topFiltration.neg2 (w.A.res P)) (w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (a i.2) (E i)) := by
    intro i
    have hDepthStep : IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (a i.2) := by rw [hn]; exact hst i.2
    have h := w.toBase5.neg_mass_le_gram_cone P h7 hDepthStep (hEPointwiseNondeg i) topFiltration
    have hConeWeightEq : ZeroEstimates.Cone.mass2 P (InfiniteDepthScaling.depth sc m).n (a i.2) = totalWeight5 m (a i.2) :=
      (ZeroEstimates.cone_mass_eq_totalWeight w.uniform_zilber_pink_of_reduction P hDepthStep.1 (hPCond i.2) le_rfl).trans (by rw [hn])
    rw [hConeWeightEq] at h
    exact h.trans_eq (inner_comm _ _)
  have hpos : -totalWeightSum m a ≤ pairing2 c0 (topFiltration.neg2 (w.A.res P)) := by
    have hsum : ∑ i : Unit × (L ≃ₐ[ℚ] L), -totalWeight5 m (a i.2) = -totalWeightSum m a := by
      rw [Finset.sum_neg_distrib, Fintype.sum_prod_type]
      simp [totalWeightSum]
    rw [← hsum]
    subst hc0
    exact ((Finset.sum_le_sum fun i _ => hNegWeightLe i).trans (sum_inner_le_inner_finset_box_sum _ Finset.univ _)).trans_eq (inner_comm _ _)
  have hnc : norm2 c0 ≤ norm2 x + sc.e := by
    have hDistTriangle := dist_triangle c0 (w.reduce2 P x) 0
    have hDistLeE : dist c0 (w.reduce2 P x) ≤ sc.e := (dist_comm _ _).trans_le h1
    have hNormCZeroEqDist : norm2 c0 = dist c0 0 := rfl
    have hr0 : norm2 (w.reduce2 P x) = dist (w.reduce2 P x) 0 := rfl
    have hr : norm2 (w.reduce2 P x) = norm2 x := (w.reduceAt_firstMoment_and_norm hSp _).2
    linarith
  have hdc : dist c0 (topFiltration.neg2 (w.A.res P)) ≤
      √((norm2 x + sc.e) ^ 2 + norm2 (topFiltration.neg2 w.W) ^ 2 + 2 * totalWeightSum m a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_inner, hnB]
    have h0 := normOf_nonneg c0
    nlinarith
  calc dist (w.reduce2 P x) (topFiltration.neg2 (w.A.res P))
      ≤ dist (w.reduce2 P x) c0 + dist c0 (topFiltration.neg2 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm2 x + sc.e) ^ 2 + norm2 (topFiltration.neg2 w.W) ^ 2 + 2 * totalWeightSum m a) := add_le_add h1 hdc

end ZetaTheory.RealizationSystem.GatheredGramLowerBounds.SignedDigitPrimeDistance
