/- Reading edition
Defines a quantitative independent height-transfer site property for permuting symmetries,
derives its existence from box estimates and independent-site hypotheses, proves
monotonicity of independence, and instantiates sites at scaling parameters.
-/

module

public import P.Zeta.G.GridParameterDefinitions
public import P.Zeta.F.FiniteRationalFamilyForGatheredPairs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def HasBoundedTransferSites (h : LocalExpansionData L) (supportedSet c : ℝ) (cp : PermutingSymmetry h.toExt) : Prop :=
  ∀ (p : Place2 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
    1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
    (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
    (∀ i, norm2 (fixedProj (ℓ i).1) ≤ o ∧ norm2 (fixedProj (ℓ i).2) ≤ o) →
    (∀ i, norm2 (ℓ i).1 ≤ ρ / 2 ∧ norm2 (ℓ i).2 ≤ ρ / 2) →
    2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
    (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → supportedSet ≤ Real.exp E →
    ∃ S : ImportedHeightTransferSite h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (centeredPairOrbitNeighborhood h.toExt ℓ o) A ρ (c * supportedSet * ρ ^ 2 * o)

theorem exists_symmetry_transfer_sites (hR : ExistsIndependentSites L) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : LocalExpansionData L) (supportedSet : ℝ) (m0 : ℕ),
    BoxEstimates h supportedSet m0 → ∃ cp : PermutingSymmetry h.toExt, HasBoundedTransferSites h supportedSet c cp := hR

theorem indep_mono4 {h : LocalExpansionData L} {cp : PermutingSymmetry h.toExt} {p : Place2 L} {S : ImportedHeightTransferSite h cp p}
    {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hI : Indep S 𝒢 A ρ γ) (hsub : 𝒢' ⊆ 𝒢)
    (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (0 : ℝ) ≤ A := A.2
  have hAMulGammaLe : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ hA
  refine ⟨fun y u hy => hI.size y u (hsub hy), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hy z hz hap m hm hd
    linarith [hI.sup y u (hsub hy) z hz hap m hm hd]
  · intro y u hy z hz hap o ho hr
    linarith [hI.trace_zero_on_real_span y u (hsub hy) z hz hap o ho hr]
  · intro y u hy z v hz hWitness hap
    exact (hI.abs_sub_le_of_box_perturbation y u (hsub hy) z v hz hWitness hap).trans hAMulGammaLe
  · intro y u hy z v hz hWitness hap
    exact (hI.drop y u (hsub hy) z v hz hWitness hap).trans hAMulGammaLe
  · intro y u hy z v hz hWitness hap
    linarith [hI.sub y u (hsub hy) z v hz hWitness hap]
  · intro y u hy z v hz hWitness hap o ho hr
    linarith [hI.strip y u (hsub hy) z v hz hWitness hap o ho hr]

theorem nonempty_height_transfer_site {h : LocalExpansionData L} {supportedSet c : ℝ} {cp : PermutingSymmetry h.toExt} (hs : HasBoundedTransferSites h supportedSet c cp) (p : Place2 L) :
    Nonempty (ImportedHeightTransferSite h cp p) := by
  have hTwoLeMaxAddTwo : (2 : ℝ) ≤ max 2 supportedSet + 2 := by have := le_max_left (2 : ℝ) supportedSet; linarith
  have hMaxAddTwoNonneg : (0 : ℝ) ≤ max 2 supportedSet + 2 := by linarith
  have hMaxAddThreeLeExp : max 2 supportedSet + 2 + 1 ≤ Real.exp (max 2 supportedSet + 2) := Real.add_one_le_exp _
  have h1 : (1 : ℝ) ≤ Real.exp (max 2 supportedSet + 2) := Real.one_le_exp hMaxAddTwoNonneg
  obtain ⟨S, -, -⟩ := hs p Empty (fun i => i.elim) 1 0 0 2 (1 / 2) (max 2 supportedSet + 2) le_rfl le_rfl
    (by norm_num) (by norm_num) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) hTwoLeMaxAddTwo
    (by rw [Fintype.card_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le)
    (Real.exp_pos _).le (Real.exp_pos _).le (by exact_mod_cast h1) (by linarith)
    (by rw [one_div, inv_inv]; linarith) (by linarith [le_max_right (2 : ℝ) supportedSet])
  exact ⟨S⟩

theorem exists_transferSite_at_scaling {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {depth6 : ℕ} {B' : ℝ} (ℛ : RealizationSystem w sc depth6 B') {c : ℝ}
    (hc : 1 ≤ c) {cp : PermutingSymmetry w.toExt} (hs : HasBoundedTransferSites w.toLocalExpansionData w.supportedSet c cp) (p : Place2 L) (g : ExtendedGridPoint) (Z : ℝ)
    (hcR : 4 ≤ depth6) (hBoundT : (depth6 : ℝ) ≤ sc.T) (he : sc.e = (sc.T ^ depth6)⁻¹) (hY : sc.lo ≤ sc.Y)
    (hg : w.HasBalancedWitness depth6 sc g) (hB : g.β * sc.T ≤ B') (hA : 1 ≤ g.β * Z) (hBetaZLe : g.β * Z ≤ Real.exp (sc.T ^ 5))
    (hG : sc.G ≤ Real.exp (sc.T ^ 5)) (hExpNonneg3 : w.supportedSet ≤ Real.exp (sc.T ^ 5)) :
    ∃ S : ImportedHeightTransferSite w.toLocalExpansionData cp p, S.len ≤ Real.exp ((sc.T ^ 5) ^ c * c) ∧
      Indep S (gatheredPairSet ℛ g) (g.β * Z).toNNReal sc.T (c * max w.supportedSet 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2))) := by
  obtain ⟨ι, hι, ℓ, hcard, hℓ, hmem⟩ :=
    ZetaTheory.RealizationSystem.exists_finite_rational_invariant_family ℛ g (by omega) (by omega) he.ge hY hg hB
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hTPowPos : (0 : ℝ) < sc.T ^ depth6 := by positivity
  have he1 : sc.e * sc.T ^ depth6 = 1 := by rw [he]; exact inv_mul_cancel₀ hTPowPos.ne'
  have h4 : sc.T ^ 4 ≤ sc.T ^ depth6 := pow_le_pow_right₀ hOneLeT hcR
  have hP : 10 * sc.T ^ 3 ≤ sc.T ^ depth6 := by
    have hTFourthEq : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right hT (pow_pos hTPos 3).le
    nlinarith [pow_pos hTPos 3]
  have hTLeFifth : sc.T ≤ sc.T ^ 5 := le_self_pow₀ hOneLeT (by norm_num)
  have hT4LeT5 : sc.T ^ 4 ≤ sc.T ^ 5 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTSqLeTFifth : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTFifthAddOneLeExp : sc.T ^ 5 + 1 ≤ Real.exp (sc.T ^ 5) := Real.add_one_le_exp _
  have ho : 0 < 10 * (sc.e * sc.T ^ 2) := by positivity
  have hTenETSqLeInvT : 10 * (sc.e * sc.T ^ 2) ≤ sc.T⁻¹ := by
    rw [← one_div, le_div_iff₀ hTPos]
    calc 10 * (sc.e * sc.T ^ 2) * sc.T = sc.e * (10 * sc.T ^ 3) := by ring
      _ ≤ sc.e * sc.T ^ depth6 := mul_le_mul_of_nonneg_left hP he0.le
      _ = 1 := he1
  have hInvLeExp : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ Real.exp (sc.T ^ 5) := by
    have hOneLeTSq : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ hOneLeT
    have hinv : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ sc.T ^ depth6 := by
      rw [inv_le_comm₀ ho hTPowPos, ← he]
      nlinarith [mul_le_mul_of_nonneg_left hOneLeTSq he0.le]
    have hTPowLeExpFifth : sc.T ^ depth6 ≤ Real.exp (sc.T ^ 5) := by
      have hTLeExpT : sc.T ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
      calc sc.T ^ depth6 ≤ Real.exp sc.T ^ depth6 := pow_le_pow_left₀ hTPos.le hTLeExpT depth6
        _ = Real.exp (depth6 * sc.T) := (Real.exp_nat_mul sc.T depth6).symm
        _ ≤ Real.exp (sc.T ^ 5) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right hBoundT hTPos.le
          nlinarith
    exact hinv.trans hTPowLeExpFifth
  have hBetaZCastEq : ((g.β * Z).toNNReal : ℝ) = g.β * Z := Real.coe_toNNReal _ (by linarith)
  obtain ⟨S, hlen, hI⟩ := hs p ι ℓ (g.β * Z).toNNReal sc.G sc.G sc.T (10 * (sc.e * sc.T ^ 2)) (sc.T ^ 5)
    (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hBetaZCastEq]; exact hA) (by linarith) ho hTenETSqLeInvT
    (fun i => ⟨(hℓ i).1, (hℓ i).2.1⟩) (fun i => ⟨(hℓ i).2.2.2.2.1, (hℓ i).2.2.2.2.2⟩)
    (fun i => ⟨(hℓ i).2.2.1, (hℓ i).2.2.2.1⟩) (by nlinarith)
    (hcard.trans (Real.exp_le_exp.mpr hT4LeT5)) hG hG (by rw [hBetaZCastEq]; exact hBetaZLe) (by linarith) hInvLeExp hExpNonneg3
  have hsub : gatheredPairSet ℛ g ⊆ centeredPairOrbitNeighborhood w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
    intro y hy
    obtain ⟨m, q, hq, a, a', X, hm1, hmn, ha, ha', hadm, hX, rfl⟩ := hy
    exact @hmem m q hq a a' X hm1 hmn ha ha' hadm hX
  have hγ : c * w.supportedSet * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) ≤
      c * max w.supportedSet 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) (by positivity)) ho.le
  exact ⟨S, hlen, indep_mono4 hI hsub hγ⟩

end ZetaTheory.PrimeScaleAux
