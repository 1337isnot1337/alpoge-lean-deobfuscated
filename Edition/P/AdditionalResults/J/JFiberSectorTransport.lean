/- Reading edition
Assume JFiberIsOrbit so that equal j-values on the upper half-plane yield an SL₂(ℤ) relation.
For a generic pair of germs at a varying coordinate i, choose a common ramification exponent
and a height threshold. Above it, when the ratio gives the j-value at i, finitely many sector
parametrizations account for the other coordinates up to separate SL₂(ℤ) transformations.
-/

import Mathlib
import P.AdditionalResults.E.ExponentialChartLiftsAndSectorPieces
import P.AdditionalResults.P.PuiseuxSplittingOfMonicPolys
import P.AdditionalResults.J.JInvariantAnalyticProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P.SectorCovers

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem exists_SL_of_jComplex_eq (hJFiber : JFiberIsOrbit) {w z : ℂ} (hw : w ∈ upperHalf) (hz : z ∈ upperHalf) (h : jComplex z = jComplex w) :
    ∃ g : SL(2, ℤ), z = mobius_action g w := by
  let τ : ℍ := ⟨w, hw⟩
  let τ' : ℍ := ⟨z, hz⟩
  have h1 : jScaled τ = jScaled τ' := by
    rw [← jComplex_coe, ← jComplex_coe]
    exact h.symm
  obtain ⟨g, hg⟩ := hJFiber τ τ' h1
  refine ⟨g, ?_⟩
  have h2 : (τ' : ℂ) = ((g • τ : ℍ) : ℂ) := by rw [hg]
  rw [← changeCoordinates_eq_smul] at h2
  exact h2

theorem exists_upperHalfPlaneParametrization_cover_of_isGenericPair (hJFiber : JFiberIsOrbit) {n : ℕ} (V : AlgebraicCurveData n) (i : Fin n) (hi : i ∈ V.S) (A B : analyticGerms)
    (hGenericPair : IsGenericPair A B) :
    ∃ (M : ℕ+) (minShift : ℝ), 0 ≤ minShift ∧ ∀ heightShift : ℝ, minShift ≤ heightShift →
      ∀ (baseExponent : ℕ) (baseChart : ℂ → ℂ), DifferentiableOn ℂ baseChart (ball 0 1) →
        (∃ Control : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖baseChart q‖ ≤ Control) →
        (∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (baseChart q).im) →
      ∃ sectorPieces : Finset (UpperHalfPlaneParametrization n),
        (∀ β ∈ sectorPieces, β.e i = baseExponent ∧ β.φ i = baseChart ∧
          ∀ k, k ∉ V.S → β.e k = 0 ∧ ∃ w : ℂ, ∀ q, β.φ k q = w) ∧
        ∀ z : Fin n → ℂ, (∀ k, z k ∈ upperHalf) → jMap z ∈ V.V → ∀ u : ℂ, 0 < u.im →
          germRepresentative B (expTwoPiI (u + Complex.I * heightShift) ^ (M : ℕ)) ≠ 0 →
          jComplex (z i) = germRepresentative A (expTwoPiI (u + Complex.I * heightShift) ^ (M : ℕ)) /
            germRepresentative B (expTwoPiI (u + Complex.I * heightShift) ^ (M : ℕ)) →
          ∃ β ∈ sectorPieces, ∀ k, k ≠ i → ∃ g : SL(2, ℤ), z k = mobius_action g (β.β u k) := by
  classical
  have hw : ∀ k, ∃ w : ℂ, w ∈ upperHalf ∧ jComplex w = V.c k := fun k => by
    obtain ⟨τ, hτ⟩ := ModularUnlikelyIntersections.J.jScaled_surjective (V.c k)
    exact ⟨τ, τ.im_pos, by rw [jComplex_coe, hτ]⟩
  choose w hwH hwj using hw
  set F : Fin n → Polynomial analyticGerms := fun k => homogenizeCoefficients (V.relationPoly3 i k) A B with hFDef
  have hF : ∀ k ∈ V.S, F k ≠ 0 := fun k hk => specializePoly_ne_zero hGenericPair (V.relationPolyNeZero i hi k hk)
  have h2 : ∀ k, ∃ (e : ℕ+) (m : Multiset analyticGerms), k ∈ V.S → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x : ℂ,
      (specializeCoefficients (F k) (s ^ (e : ℕ))).IsRoot x →
        ∃ y ∈ m, x = germRepresentative y s / germRepresentative (F k).leadingCoeff (s ^ (e : ℕ)) := by
    intro k
    by_cases hk : k ∈ V.S
    · obtain ⟨e, m, h⟩ := approx_roots_by_germs_holds (F k) (hF k hk)
      exact ⟨e, m, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose rootExponent rootGerms hP using h2
  set leadCoeffs : Fin n → analyticGerms := fun k => powSubst (rootExponent k) (F k).leadingCoeff with hLeadingDef
  have hLeadNe : ∀ k ∈ V.S, leadCoeffs k ≠ 0 := fun k hk =>
    powSubst_ne_zero _ (leadingCoeff_ne_zero.mpr (hF k hk))
  have h3 : ∀ k (y : analyticGerms), ∃ f : ℕ+, k ∈ V.S → ∀ m : ℕ+, ∃ (e' : ℕ) (φ : analyticGerms),
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ minHeight : ℝ, ∀ u : ℂ, minHeight ≤ u.im →
        germRepresentative y (expTwoPiI u ^ ((f * m : ℕ+) : ℕ)) / germRepresentative (leadCoeffs k) (expTwoPiI u ^ ((f * m : ℕ+) : ℕ)) =
          jComplex ((e' : ℂ) * u + germRepresentative φ (expTwoPiI u)) := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨f, hf⟩ := germ_ratio_as_j_holds y (leadCoeffs k) (hLeadNe k hk)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose fL hFL using h3
  have h4 : ∀ k (y : analyticGerms) (m : ℕ+), ∃ (e' : ℕ) (φ : analyticGerms) (minHeight : ℝ), k ∈ V.S →
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∀ u : ℂ, minHeight ≤ u.im →
        germRepresentative y (expTwoPiI u ^ ((fL k y * m : ℕ+) : ℕ)) / germRepresentative (leadCoeffs k) (expTwoPiI u ^ ((fL k y * m : ℕ+) : ℕ)) =
          jComplex ((e' : ℂ) * u + germRepresentative φ (expTwoPiI u)) := by
    intro k y m
    by_cases hk : k ∈ V.S
    · obtain ⟨e', φ, h1, minHeight, h2⟩ := hFL k y hk m
      exact ⟨e', φ, minHeight, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose eL phaseGerm heightThreshold hL using h4
  obtain ⟨commonDenom, hProductEq⟩ : ∃ commonDenom : ℕ, commonDenom = (∏ k ∈ V.S, (rootExponent k : ℕ)) *
      ∏ k ∈ V.S, ∏ y ∈ (rootGerms k).toFinset, ((rootExponent k : ℕ) * (fL k y : ℕ)) := ⟨_, rfl⟩
  have hDenomPos : 0 < commonDenom := by
    rw [hProductEq]
    exact Nat.mul_pos (Finset.prod_pos fun k _ => PNat.pos _)
      (Finset.prod_pos fun k _ => Finset.prod_pos fun y _ => Nat.mul_pos (PNat.pos _) (PNat.pos _))
  have hDvdDenom : ∀ k ∈ V.S, (rootExponent k : ℕ) ∣ commonDenom := fun k hk => by
    rw [hProductEq]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun k => (rootExponent k : ℕ)) hk) _
  have hMulDvd : ∀ k ∈ V.S, ∀ y ∈ (rootGerms k).toFinset, (rootExponent k : ℕ) * (fL k y : ℕ) ∣ commonDenom :=
    fun k hk y hy => by
      rw [hProductEq]
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun y => (rootExponent k : ℕ) * (fL k y : ℕ)) hy).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ y ∈ (rootGerms k).toFinset, (rootExponent k : ℕ) * (fL k y : ℕ)) hk)) _
  set quotients : Fin n → ℕ := fun k => commonDenom / (rootExponent k : ℕ) with hDef6
  have hdk : ∀ k ∈ V.S, quotients k * (rootExponent k : ℕ) = commonDenom := fun k hk => Nat.div_mul_cancel (hDvdDenom k hk)
  have hCoeffNeZero3 : ∀ k ∈ V.S, quotients k ≠ 0 := fun k hk h => by
    have := hdk k hk
    rw [h, zero_mul] at this
    omega
  set mult : Fin n → analyticGerms → ℕ+ := fun k y => Nat.toPNat' (commonDenom / ((rootExponent k : ℕ) * (fL k y : ℕ)))
    with hPNatDef
  have hMultEq : ∀ k ∈ V.S, ∀ y ∈ (rootGerms k).toFinset, ((fL k y * mult k y : ℕ+) : ℕ) = quotients k := by
    intro k hk y hy
    obtain ⟨c, hc⟩ := hMulDvd k hk y hy
    have he : 0 < (rootExponent k : ℕ) := PNat.pos _
    have hf : 0 < (fL k y : ℕ) := PNat.pos _
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc
        omega
      · exact h
    have h1 : commonDenom / ((rootExponent k : ℕ) * (fL k y : ℕ)) = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (Nat.mul_pos he hf)
    have h2 : quotients k = (fL k y : ℕ) * c := by
      simp only [hDef6]
      rw [hc, mul_assoc]
      exact Nat.mul_div_cancel_left _ he
    simp only [hPNatDef, PNat.mul_coe, h1, Nat.toPNat'_coe, if_pos hc0, h2]
  have hEventually : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ k ∈ V.S,
      (∀ x : ℂ, (specializeCoefficients (F k) ((q ^ quotients k) ^ (rootExponent k : ℕ))).IsRoot x →
        ∃ y ∈ rootGerms k, x = germRepresentative y (q ^ quotients k) / germRepresentative (F k).leadingCoeff ((q ^ quotients k) ^ (rootExponent k : ℕ))) ∧
      (∀ x y : ℂ, germRepresentative B (q ^ commonDenom) ≠ 0 → x = germRepresentative A (q ^ commonDenom) / germRepresentative B (q ^ commonDenom) →
        evalEval x y (V.relationPoly3 i k) = 0 → (specializeCoefficients (F k) (q ^ commonDenom)).IsRoot y) ∧
      germRepresentative (leadCoeffs k) (q ^ quotients k) = germRepresentative (F k).leadingCoeff ((q ^ quotients k) ^ (rootExponent k : ℕ)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((GermReparam.tendsto_pow_punctured (quotients k) (hCoeffNeZero3 k hk)).eventually (hP k hk)).and
      (((GermReparam.tendsto_pow_nhds_zero_of_ne commonDenom hDenomPos.ne').eventually (specializePoly_root_of_eval (V.relationPoly3 i k) A B)).filter_mono
        nhdsWithin_le_nhds |>.and ?_)
    exact ((GermReparam.tendsto_pow_nhds_zero_of_ne (quotients k) (hCoeffNeZero3 k hk)).eventually
      (GermReparam.rep_powSubst (rootExponent k) (F k).leadingCoeff)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hEventually)
  obtain ⟨yMin, hSmall, hBound⟩ := exists_im_bound_norm_expTwoPiI_lt hε
  have h5 : ∀ k (y : analyticGerms), ∃ hYLeM : ℝ, k ∈ V.S → ∀ heightShift : ℝ, hYLeM ≤ heightShift →
      DifferentiableOn ℂ (fun q => (eL k y (mult k y) : ℂ) * (Complex.I * heightShift) +
        germRepresentative (phaseGerm k y (mult k y)) ((Real.exp (-2 * Real.pi * heightShift) : ℂ) * q)) (ball 0 1) ∧
      (∃ Control : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(eL k y (mult k y) : ℂ) * (Complex.I * heightShift) +
        germRepresentative (phaseGerm k y (mult k y)) ((Real.exp (-2 * Real.pi * heightShift) : ℂ) * q)‖ ≤ Control) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((eL k y (mult k y) : ℂ) * (Complex.I * heightShift) +
        germRepresentative (phaseGerm k y (mult k y)) ((Real.exp (-2 * Real.pi * heightShift) : ℂ) * q)).im := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨hYLeM, hThreshold⟩ := exists_height_shifted_germ_bounds (phaseGerm k y (mult k y)) (eL k y (mult k y))
        (hL k y (mult k y) hk).1
      exact ⟨hYLeM, fun _ => hThreshold⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose levelBound7 hYProperty using h5
  set rootSet : Finset analyticGerms := V.S.biUnion (fun k => (rootGerms k).toFinset) with hAuxDef
  obtain ⟨maxBound, hMaxBound⟩ := exists_upper_bound_finset (V.S ×ˢ rootSet)
    (fun p => max (levelBound7 p.1 p.2) (heightThreshold p.1 p.2 (mult p.1 p.2)))
  refine ⟨⟨commonDenom, hDenomPos⟩, max (max yMin 0) maxBound, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro heightShift hy1 baseExponent baseChart hLeft4 hMiddle2 hRight6
  have hYMinLe : yMin ≤ heightShift := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy1
  have hYNonneg : 0 ≤ heightShift := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy1
  have hBoundsLeY : ∀ k ∈ V.S, ∀ y ∈ (rootGerms k).toFinset, levelBound7 k y ≤ heightShift ∧ heightThreshold k y (mult k y) ≤ heightShift := by
    intro k hk y hy
    have h := hMaxBound (k, y) (Finset.mem_product.mpr ⟨hk, Finset.mem_biUnion.mpr ⟨k, hk, hy⟩⟩)
    have h' := le_trans h (le_max_right _ _ |>.trans hy1)
    exact ⟨le_trans (le_max_left _ _) h', le_trans (le_max_right _ _) h'⟩
  set nomeBound : ℝ := Real.exp (-2 * Real.pi * heightShift) with hRhoDef5
  set T : Fin n → Finset analyticGerms := fun k => if k ∈ V.S ∧ k ≠ i then (rootGerms k).toFinset else {0}
    with hTDef
  set orderMap : (Fin n → analyticGerms) → Fin n → ℕ := fun σ k =>
    if k = i then baseExponent else if k ∈ V.S then eL k (σ k) (mult k (σ k)) else 0 with hFirstDef
  set branchMap : (Fin n → analyticGerms) → Fin n → ℂ → ℂ := fun σ k =>
    if k = i then baseChart else if k ∈ V.S then (fun q => (eL k (σ k) (mult k (σ k)) : ℂ) *
      (Complex.I * heightShift) + germRepresentative (phaseGerm k (σ k) (mult k (σ k))) ((nomeBound : ℂ) * q)) else fun _ => w k
    with hSecondDef
  have hDiffOn : ∀ σ ∈ Fintype.piFinset T, ∀ k, DifferentiableOn ℂ (branchMap σ k) (ball 0 1) ∧
      (∃ Control : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖branchMap σ k q‖ ≤ Control) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (branchMap σ k q).im := by
    intro σ hσ k
    by_cases hki : k = i
    · simp only [hSecondDef, if_pos hki]
      exact ⟨hLeft4, hMiddle2, hRight6⟩
    · by_cases hk : k ∈ V.S
      · have hSigma8 : σ k ∈ (rootGerms k).toFinset := by
          have := Fintype.mem_piFinset.mp hσ k
          simpa only [hTDef, if_pos (And.intro hk hki)] using this
        simp only [hSecondDef, if_neg hki, if_pos hk]
        exact hYProperty k (σ k) hk heightShift (hBoundsLeY k hk (σ k) hSigma8).1
      · simp only [hSecondDef, if_neg hki, if_neg hk]
        exact ⟨differentiableOn_const _, ⟨‖w k‖, fun _ _ => le_rfl⟩,
          ⟨(w k).im, hwH k, fun _ _ => le_rfl⟩⟩
  let mk : (σ : Fin n → analyticGerms) → σ ∈ Fintype.piFinset T → UpperHalfPlaneParametrization n := fun σ hσ =>
    sectorPieceOfBounds (orderMap σ) (branchMap σ) (fun k => (hDiffOn σ hσ k).1)
      (exists_uniform_norm_and_im_bounds _ (fun k => (hDiffOn σ hσ k).2.1) (fun k => (hDiffOn σ hσ k).2.2))
  refine ⟨(Fintype.piFinset T).attach.image (fun σ => mk σ.1 σ.2), ?_, ?_⟩
  · intro β hβ
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.mp hβ
    refine ⟨by simp [mk, sectorPieceOfBounds, hFirstDef], by simp [mk, sectorPieceOfBounds, hSecondDef], fun k hk => ?_⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    refine ⟨by simp [mk, sectorPieceOfBounds, hFirstDef, hki, hk], w k, fun q => by
      simp [mk, sectorPieceOfBounds, hSecondDef, hki, hk]⟩
  · intro z hz hV u hu hB hA
    set q0 := expTwoPiI (u + Complex.I * heightShift) with hQ0Def
    have hq0Ne : q0 ≠ 0 := expTwoPiI_ne_zero2 _
    have hDistLt : dist q0 0 < ε := by
      rw [dist_zero_right]
      exact hBound _ (by simp; linarith)
    have hE := hball hDistLt (Set.mem_compl_singleton_iff.mpr hq0Ne)
    change germRepresentative B (q0 ^ commonDenom) ≠ 0 at hB
    change jComplex (z i) = germRepresentative A (q0 ^ commonDenom) / germRepresentative B (q0 ^ commonDenom) at hA
    have hex : ∀ k, ∃ y : analyticGerms, k ∈ V.S → k ≠ i → y ∈ rootGerms k ∧
        jComplex (z k) = germRepresentative y (q0 ^ quotients k) / germRepresentative (F k).leadingCoeff ((q0 ^ quotients k) ^ (rootExponent k : ℕ)) := by
      intro k
      by_cases hk : k ∈ V.S
      · have hSpecializedRoot := (hE k hk).2.1 (jComplex (z i)) (jComplex (z k)) hB hA (V.relationPolyEval i hi k hk (jMap z) hV)
        rw [← hdk k hk, pow_mul] at hSpecializedRoot
        obtain ⟨y, hy, hx⟩ := (hE k hk).1 (jComplex (z k)) hSpecializedRoot
        exact ⟨y, fun _ _ => ⟨hy, hx⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose chosenRoot hMemSpec5 using hex
    set σ : Fin n → analyticGerms := fun k => if k ∈ V.S ∧ k ≠ i then chosenRoot k else 0 with hSigmaDef
    have hσ : σ ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases h : k ∈ V.S ∧ k ≠ i
      · simp only [hSigmaDef, hTDef, if_pos h]
        exact Multiset.mem_toFinset.mpr (hMemSpec5 k h.1 h.2).1
      · simp [hSigmaDef, hTDef, if_neg h]
    refine ⟨mk σ hσ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩, fun k hki => ?_⟩
    have hBetaMem : (mk σ hσ).β u k ∈ upperHalf := sector_mem_upper _ hu k
    apply exists_SL_of_jComplex_eq hJFiber hBetaMem (hz k)
    by_cases hk : k ∈ V.S
    · have hSigma8 : σ k = chosenRoot k := by simp [hSigmaDef, hk, hki]
      obtain ⟨hy, hx⟩ := hMemSpec5 k hk hki
      have hMemFinset : chosenRoot k ∈ (rootGerms k).toFinset := Multiset.mem_toFinset.mpr hy
      have hlift := (hL k (chosenRoot k) (mult k (chosenRoot k)) hk).2 (u + Complex.I * heightShift) (by
        have := (hBoundsLeY k hk (chosenRoot k)   hMemFinset).2
        simp
        linarith)
      rw [hMultEq k hk (chosenRoot k) hMemFinset, ← hQ0Def, (hE k hk).2.2] at hlift
      rw [hx, hlift]
      congr 1
      simp only [mk, sectorPieceOfBounds, UpperHalfPlaneParametrization.β,    hFirstDef, hSecondDef, if_neg hki, if_pos hk, hSigma8]
      rw [← expTwoPiI_add_I_mul_real, ← hQ0Def]
      ring
    · rw [show jComplex (z k) = V.c k from V.const k hk (jMap z) hV, ← hwj k]
      congr 1
      simp [mk, sectorPieceOfBounds, UpperHalfPlaneParametrization.β, hFirstDef, hSecondDef, hki, hk]

end

end ModularUnlikelyIntersections.P.SectorCovers
