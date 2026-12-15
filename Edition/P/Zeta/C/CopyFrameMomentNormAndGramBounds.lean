/- Reading edition
Proves zero first moments for gathered elements and additivity of first moments over
finite box sums, then derives polynomial norm bounds and inverse-power lower Gram bounds
for copy frames.
-/

module

public import P.Zeta.C.CopyFrameDefinitions
public import P.Zeta.W.WeightedBoxSumCombinations
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.F.FinsetBoxSumBasics
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.G.GatheredSumGramLowerBounds
public import P.Zeta.A.AdditiveCouplingGramLowerBound
public import P.Zeta.G.GatheredChainRowTransferBound
public import P.Zeta.P.PartitionAndGatheredProfileNormBounds
public import P.Zeta.G.GatheredProfileGeometry
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gatherAt_firstMoment_eq_zero (E : ZeroDensityData2 L) {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {X : SampleDomain → ResidueVector E.w.D q}
    (hf : E.SizeParams m a q) (hX : Uniform2 X) : (E.ℛ.evalOrZero a q X).mean2 = 0 := by
  obtain ⟨h1, hn, -, ha, hq⟩ := hf
  exact (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem finset_box_sum_firstMoment (E : ZeroDensityData2 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (coneSum s u).mean2 = ∑ i ∈ s, (u i).mean2 := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).mean2 = (l.map Filtration2.mean2).sum := by
    intro l
    induction l with
    | nil => simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Filtration2.degree_box, ih]
  unfold coneSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem copyFrame_moment_and_norm_bounds : ∀ κ : ℕ, ∃ κ' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    F.p.mean2 = 0 ∧ F.cutAtSix.mean2 = 0 ∧ norm2 F.p ≤ E.Z ^ κ' ∧ norm2 F.cutAtSix ≤ E.Z ^ κ' := by
  intro κ
  obtain ⟨depth6, hR⟩ := norm_gather_sq_le (L := L)
  obtain ⟨cF, hF⟩ := exists_const_size_conditions (L := L)
  refine ⟨κ + 2, depth6 + cF, fun E hE F hM => ?_⟩
  obtain ⟨hConstantCase2, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, hNondegCoords2, -, -⟩ := nondegenerate_digit_families F
  have hSizeParams : E.SizeParams F.m F.exceptionRateNNReal F.q := hConstantCase2 F.exceptionRateNNReal (by simp) F.q (by simp)
  have hSizeS2 : E.SizeParams F.m F.s F.q₁ := hConstantCase2 F.s (by simp) F.q₁ (by simp)
  have hfy : E.SizeParams F.m F.y F.q₁ := hConstantCase2 F.y (by simp) F.q₁ (by simp)
  have hFamilyNondeg4 : ∀ k, Uniform2 (F.coords3 k) := fun k => GatheredGramBounds.nondegenerate_of_joint E F.coords3 hNondegCoords2 k
  have hp0 : F.p.mean2 = 0 := by
    show (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k)).mean2 = 0
    rw [Filtration2.degree_box, gatherAt_firstMoment_eq_zero E hSizeParams hUX, finset_box_sum_firstMoment,
      Finset.sum_eq_zero fun k _ => gatherAt_firstMoment_eq_zero E hSizeS2 (hFamilyNondeg4 k), add_zero]
  have hFirstMomentZero : F.cutAtSix.mean2 = 0 := by
    show (coneSum Finset.univ fun k => E.ℛ.evalOrZero F.y F.q₁ (F.coords3 k)).mean2 = 0
    rw [finset_box_sum_firstMoment]
    exact Finset.sum_eq_zero fun k _ => gatherAt_firstMoment_eq_zero E hfy (hFamilyNondeg4 k)
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hnr : ∀ {q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {X : SampleDomain → ResidueVector E.w.D q}, E.SizeParams F.m a q → Uniform2 X →
      norm2 (E.ℛ.evalOrZero a q X) ≤ E.Z := by
    intro q _ a X hf hX
    have h := hR E (hE.mono (by omega)) F.m q a X hf hX
    have h0 := normOf_nonneg (E.ℛ.evalOrZero a q X)
    nlinarith
  have hsum : ∀ a : GaloisWeightFamily L, E.SizeParams F.m a F.q₁ →
      norm2 (coneSum Finset.univ fun k => E.ℛ.evalOrZero a F.q₁ (F.coords3 k)) ≤ E.Z ^ (κ + 1) := by
    intro a hf
    have h1 := ZetaTheory.GluedChainBounds.Construction21.norm_finsetBoxSum_le (E := E) Finset.univ fun k => E.ℛ.evalOrZero a F.q₁ (F.coords3 k)
    have h2 : ∑ k : Fin F.M, norm2 (E.ℛ.evalOrZero a F.q₁ (F.coords3 k)) ≤ ∑ _k : Fin F.M, E.Z :=
      Finset.sum_le_sum fun k _ => hnr hf (hFamilyNondeg4 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (F.M : ℝ) * E.Z ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hM (by linarith)
    rw [pow_succ]
    linarith
  have hZLePowSucc : E.Z ≤ E.Z ^ (κ + 1) := by simpa using pow_le_pow_right₀ hOneLeZ (show 1 ≤ κ + 1 by omega)
  have hZ2 : 2 * E.Z ^ (κ + 1) ≤ E.Z ^ (κ + 2) := by
    rw [show κ + 2 = (κ + 1) + 1 by omega, pow_succ E.Z (κ + 1)]; nlinarith [one_le_pow₀ (n := κ + 1) hOneLeZ, E.hundred_le]
  refine ⟨hp0, hFirstMomentZero, ?_, ?_⟩
  · show norm2 (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k)) ≤ _
    have h1 := ZetaTheory.WeightedNormEstimates2.norm_box_le_add (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X) (coneSum Finset.univ fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k))
    have h2 := hnr hSizeParams hUX
    have h3 := hsum F.s hSizeS2
    linarith
  · have h3 := hsum F.y hfy
    have : norm2 F.cutAtSix ≤ E.Z ^ (κ + 1) := h3
    linarith [one_le_pow₀ (n := κ + 1) hOneLeZ]

theorem copyFrame_gram_lower_bounds (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (F.M : ℝ) ≤ E.Z ^ κ → (∀ j, -(E.Z ^ k)⁻¹ ≤ pairing2 (F.gatheredCopy j) F.p) ∧ -(E.Z ^ k)⁻¹ ≤ pairing2 F.p F.averageCopy := by
  intro κ k
  obtain ⟨cF, hF⟩ := exists_const_size_conditions (L := L)
  refine ⟨cF + (k + 2 * κ + 3), fun E hE F hM => ?_⟩
  obtain ⟨hConstantCase2, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, hNondegCoords2, hUc, -⟩ := nondegenerate_digit_families F
  have hFamilyNondeg4 : ∀ k, Uniform2 (F.coords3 k) := fun k => GatheredGramBounds.nondegenerate_of_joint E F.coords3 hNondegCoords2 k
  have hSizeParams : E.SizeParams F.m F.exceptionRateNNReal F.q := hConstantCase2 F.exceptionRateNNReal (by simp) F.q (by simp)
  have hSizeS2 : E.SizeParams F.m F.s F.q₁ := hConstantCase2 F.s (by simp) F.q₁ (by simp)
  have hfc : E.SizeParams F.m F.c F.q := hConstantCase2 F.c (by simp) F.q (by simp)
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hneg : ∀ {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : GaloisWeightFamily L} {X : SampleDomain → ResidueVector E.w.D q}
      {X' : SampleDomain → ResidueVector E.w.D q'}, E.SizeParams F.m a q → E.SizeParams F.m a' q' → Uniform2 X → Uniform2 X' →
      -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero a' q' X') := by
    intro q q' _ _ a a' X X' hf hf' hX hX'
    obtain ⟨h1, hn, -, ha, hq⟩ := hf
    obtain ⟨hOnePrime, hn', -, ha', hq'⟩ := hf'
    exact E.ℛ.gram_gather_gather_lower_bound hc1 ⟨h1, hn, E.g, E.width_params_exist, E.hAdmit, ha⟩ ⟨hOnePrime, hn', E.g, E.width_params_exist, E.hAdmit, ha'⟩ hq hq' hX hX'
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.tPowInvPos.le (by positivity)
  have hETSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2 * κ + 1))⁻¹ := AdditiveCouplingBounds.e_mul_T_sq_le_inv_Z_pow E _ (hE.mono (by omega))
  set ε := E.sc.e * E.sc.T ^ 2 with hε
  have hPDef : F.p = E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k) := rfl
  have h1 : ∀ j, -((F.M : ℝ) + 1) * ε ≤ pairing2 (F.gatheredCopy j) F.p := by
    intro j
    rw [hPDef]
    have hb := inner_box_left_of_compatible (F.gatheredCopy j) (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X) (coneSum Finset.univ fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k))
    have ht := HasVanishingBaseTail.sum_gram_le_gram_total Finset.univ (fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k)) (F.gatheredCopy j)
    have h0 : -ε ≤ pairing2 (F.gatheredCopy j) (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X) := hneg hfc hSizeParams (hUc j) hUX
    have hs : ∑ _k : Fin F.M, (-ε) ≤ ∑ k : Fin F.M, pairing2 (F.gatheredCopy j) (E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k)) :=
      Finset.sum_le_sum fun k _ => hneg hfc hSizeS2 (hUc j) (hFamilyNondeg4 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have h2 : -((F.M : ℝ) * ((F.M : ℝ) + 1)) * ε ≤ pairing2 F.p F.C := by
    have ht := HasVanishingBaseTail.sum_gram_le_gram_total Finset.univ F.gatheredCopy F.p
    have hl : ∀ l, -((F.M : ℝ) + 1) * ε ≤ pairing2 F.p (F.gatheredCopy l) := fun l => by rw [inner_comm]; exact h1 l
    have hs : ∑ _l : Fin F.M, (-((F.M : ℝ) + 1) * ε) ≤ ∑ l : Fin F.M, pairing2 F.p (F.gatheredCopy l) :=
      Finset.sum_le_sum fun l _ => hl l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hC : coneSum Finset.univ F.gatheredCopy = F.C := rfl
    rw [hC] at ht
    linarith
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.hOneLeM7
  have hK : 0 ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by positivity
  have h3 : -((F.M : ℝ) * ((F.M : ℝ) + 1) * ε) ≤ pairing2 F.p F.averageCopy := by
    have hGramScaled : pairing2 F.p F.averageCopy = (((F.M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * pairing2 F.p F.C := by
      show pairing2 F.p ((F.M : ℝ≥0)⁻¹ • F.C) = _
      rw [inner_smul_right2]
    rw [hGramScaled]
    push_cast
    have hInvMNonneg : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    have hInvMLeOne : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have h4 := mul_le_mul_of_nonneg_left h2 hInvMNonneg
    have h5 := mul_le_of_le_one_left hK hInvMLeOne
    linarith
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hMSuccProdLe : (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ 2 * E.Z ^ (2 * κ) := by
    have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ hOneLeZ
    have hMSuccLeTwiceZPow : (F.M : ℝ) + 1 ≤ 2 * E.Z ^ κ := by linarith
    calc (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ E.Z ^ κ * (2 * E.Z ^ κ) :=
          mul_le_mul hM hMSuccLeTwiceZPow (by positivity) (by positivity)
      _ = 2 * E.Z ^ (2 * κ) := by rw [two_mul κ, pow_add]; ring
  have hScaledInvZPowLe : 2 * E.Z ^ (2 * κ) * (E.Z ^ (k + 2 * κ + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hA : 0 < E.Z ^ (2 * κ) := by positivity
    have hB : 0 < E.Z ^ k := by positivity
    rw [show E.Z ^ (k + 2 * κ + 1) = E.Z ^ (2 * κ) * E.Z ^ k * E.Z by rw [pow_succ, pow_add]; ring]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : (E.Z ^ k)⁻¹ * (E.Z ^ (2 * κ) * E.Z ^ k * E.Z) = E.Z ^ (2 * κ) * E.Z := by
      field_simp
    rw [he]
    nlinarith
  have hMSuccProdEpsLe : (F.M : ℝ) * ((F.M : ℝ) + 1) * ε ≤ (E.Z ^ k)⁻¹ := by
    have h7 := mul_le_mul hMSuccProdLe hETSqLeInvZPow hε0 (by positivity)
    linarith
  have hSuccEpsLeProd : ((F.M : ℝ) + 1) * ε ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by
    have hSuccEpsNonneg : 0 ≤ ((F.M : ℝ) + 1) * ε := by positivity
    nlinarith
  refine ⟨fun j => ?_, by linarith⟩
  have := h1 j
  linarith

end ZetaTheory.ZeroDensityData2.CopyFrameBounds

end
