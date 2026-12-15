/- Reading edition
Shows that a gathered point satisfies the combined approximation conditions and constructs
nondegenerate residue approximations to its Galois conjugates at each supported prime.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.V.VanishingWeightEnergyEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GatheredPointApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}

theorem finset_box_sum_unit {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u : Unit → X) :
    coneSum Finset.univ u = u () := by
  simp only [coneSum, Finset.univ_unique, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, box_zero]

theorem normalized_model_identities {m : ℕ} {a : GaloisWeightFamily L} (ha : ShiftChainCondition w sc c B m a) :
    w.supportedSet ≤ sc.T ∧ w.Support2 sc.ω ∧ (InfiniteDepthScaling.depth sc m).n = m := by
  obtain ⟨h1, h2, g, hR, -, -⟩ := ha
  obtain ⟨-, -, hStructure, hExpNonneg3⟩ := hR
  refine ⟨?_, hStructure.supported4, InfiniteDepthScaling.depth_n_of_bounds h1 h2⟩
  rcases le_or_gt w.supportedSet 1 with h | h
  · linarith [sc.hundred_le_T]
  · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans hExpNonneg3

theorem is_good_combined_point_gather_at (R : RealizationSystem w sc c B) {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (ha : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (fun _ => w.galoisIntegerLift 1 X) (R.evalOrZero a q X) := by
  have h := R.hApproximation8 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.hundred_le_T]) (fun _ => ha) (fun _ => hq)
    (fun _ => hX) (fun _ => le_rfl)
  rw [finset_box_sum_unit] at h
  simpa only [one_smul] using h

theorem prime_power_reduction_estimate {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ m), w.conjugatesNearResidues P m (sc.τ / 4) E (fun _ => w.galoisIntegerLift 1 X) := by
  obtain ⟨inWitness, hIn, -⟩ := normalized_model_identities ha
  obtain ⟨-, -, g, ⟨⟨⟨-, hInvBetaLeTau⟩, ⟨-, -, hTPowLeBeta, hlo, -⟩⟩, -, -, hExpNonneg3⟩, -, -⟩ := ha
  have hPs : P ∈ w.SubFamily := hIn hP
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.hundred_le_T
  have hτ := sc.tauPos
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hBetaTLeLo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hOneLeBetaMulT (by omega)).trans hlo
  have hLoPos : 0 < sc.lo := by linarith
  have hYNonneg : 0 ≤ sc.Y := hP0.trans hPLeY
  have hPPowLeYPow : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 hPLeY m
  have hPrimePowLeQ : ((P : ℕ) ^ m : ℕ) ≤ q := by
    have h1 : (P : ℝ) ^ m ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have hOneLeLo : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg hYNonneg m]
      linarith [hq.1]
    exact_mod_cast h1
  have hUX : Uniform2 fun o (_ : Unit) => X o := by
    let e : ResidueVector w.D q ≃ (Unit → ResidueVector w.D q) :=
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
    exact AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX e
  obtain ⟨E, hEProperty, hEBound⟩ := w.exists_conjugates_near_residues (ν := Unit) hPs m (q := fun _ => q) q hPrimePowLeQ (fun _ => le_rfl)
    (fun _ => X) hUX
  refine ⟨E, hEProperty, fun α τ' => (hEBound α τ').trans ?_⟩
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hFourCardDLeT : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.supportedSet 25 with h | h
    · linarith
    · have h2 : w.supportedSet ^ 2 ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hYPowLoLeQ : sc.Y ^ m * sc.lo ≤ q := hq.1
  push_cast
  rw [div_le_iff₀ hQPos]
  have hOneLeTauBeta : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hInvBetaLeTau (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have hFourCardLeTauLo : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have hYPowNonneg : 0 ≤ sc.Y ^ m := pow_nonneg hYNonneg m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left hPPowLeYPow (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * q := mul_le_mul_of_nonneg_left hYPowLoLeQ (by linarith)

end ZetaTheory.RealizationSystem.GatheredPointApproximation
