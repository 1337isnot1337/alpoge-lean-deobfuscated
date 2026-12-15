/- Reading edition
Proves linear combination identities for finite sums of real-valued functions and uses
them to establish the final assembly step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open Set Filter

namespace ArithmeticCore.MilnorWood2.Core

private lemma fin_three_linear_comb_eq {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c m : ℝ} (h₀ : B 0 = α)
    (h₁ : B 1 = m • ψ + c • α) (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 1 + c * z 2) • α + (m * z 1) • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sum_add_single_smul {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem final_assembly_step : FinalAssemblyStep := by
  intro l e between hBetweenEstimate n m X _ A U ψ κ θ hData ε hε
  have hMap := hData.regular8
  have hCoverFst := hMap.1
  have hm : (0 : ℝ) < m := by exact_mod_cast hData.pos
  have hm0 : (m : ℝ) ≠ 0 := hm.ne'
  obtain ⟨c₁, hc1Spec, hc1Free⟩ := hData.free
  have hfα : U.IsLogSumOfSquares U.α := (l.hData27 _ X U hCoverFst).2.2.2.2.2.2.1
  have hModelBound : ∀ φ, U.IsLogSumOfSquares φ → U.IsAdmissibleFunction φ := fun φ h => Submodule.subset_span h
  have hScaledAlpha : U.IsAdmissibleFunction ((c₁ : ℝ) • U.α) := by
    have := hModelBound _ hfα
    unfold BranchedDomain.IsAdmissibleFunction at *
    exact Submodule.smul_mem _ _ this
  have hKappa : U.IsAdmissibleFunction κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    have h1 := hModelBound _ hc1Spec
    unfold BranchedDomain.IsAdmissibleFunction at *
    rw [h]
    exact sub_mem h1 hScaledAlpha
  have hPsi : U.IsAdmissibleFunction ψ := by
    have h : ψ = (m : ℝ)⁻¹ • (((m : ℝ) • ψ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α) := by
      simp [smul_smul, inv_mul_cancel₀ hm0]
    have h1 := hModelBound _ hc1Free
    unfold BranchedDomain.IsAdmissibleFunction at *
    rw [h]
    exact Submodule.smul_mem _ _ (sub_mem h1 hScaledAlpha)
  have hCombination : ∀ a b c : ℝ, U.IsAdmissibleFunction (a • U.α + b • ψ + c • κ) := by
    intro a b c
    have h1 := hModelBound _ hfα
    unfold BranchedDomain.IsAdmissibleFunction at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b hPsi)) (Submodule.smul_mem _ c hKappa)
  have hMixRows : ∀ u : ℤ × ℤ × ℤ,
      U.mixRows ((m : ℝ) • ψ) κ u = (u.1 : ℝ) • U.α + ((m : ℝ) * u.2.1) • ψ + (u.2.2 : ℝ) • κ := by
    intro u; funext x; simp only [BranchedDomain.mixRows, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, (m : ℝ) • ψ + (c₁ : ℝ) • U.α, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = (m : ℝ) • ψ + (c₁ : ℝ) • U.α := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have hBasisIndep : ∀ i, U.IsLogSumOfSquares (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using hc1Free
    · simpa [hB₂] using hc1Spec
  have hsum := fin_three_linear_comb_eq hB₀ hB₁ hB₂
  have hSumStep : ∀ z : Fin 3 → ℝ, U.IsAdmissibleFunction (∑ i, z i • B i) := fun z => by rw [hsum]; exact hCombination _ _ _
  obtain ⟨v, hv⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.volume3 (∑ i, z i • B i) := ⟨_, rfl⟩
  have hLipschitz : LocallyLipschitz v := hv ▸ (e.finalBound2 n X (Fin 3) U B hMap fun i => hModelBound _ (hBasisIndep i)).1
  have hvNonneg : ∀ z, 0 ≤ v z := fun z => by rw [hv]; exact (e.slopeLower n X U _ hMap (hSumStep z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [hv, h]
    exact (e.slopeLower n X U _ hMap (hSumStep z)).2.1 s hs
  obtain ⟨c, hc⟩ := hData.exact
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0]) := by
    intro x hx hdx
    refine e.limit n (c + 1) v x ![-(c₁ : ℝ), 0, 1] ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0] (2 * n + 4)
      hLipschitz.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [hv] at hpos
    obtain ⟨V', l', hl', hVPrime, hVBound⟩ := e.ratioBound n X U _ hMap (hSumStep _) hpos ε' hε'
    obtain ⟨lowerUnit, hLowerUnitEq⟩ : ∃ lowerUnit : ℤ × ℤ × ℤ, lowerUnit = (w 0 + c₁ * w 1 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨upperUnit, hvc⟩ : ∃ upperUnit : ℤ × ℤ × ℤ, upperUnit = lowerUnit + (((c + 1 : ℕ) : ℤ), 0, 0) := ⟨_, rfl⟩
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α =
        U.mixRows ((m : ℝ) • ψ) κ lowerUnit := by
      rw [hsum, hMixRows]; funext x; simp [hLowerUnitEq]; ring
    have hSumEq : ∑ i, (fun i => (w i : ℝ)) i • B i = U.mixRows ((m : ℝ) • ψ) κ lowerUnit := by
      rw [hsum, hMixRows]; funext x; simp [hLowerUnitEq]
    have hShiftSumEq : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 ((c + 1 : ℕ) : ℝ) : Fin 3 → ℝ) i • B i =
        U.mixRows ((m : ℝ) • ψ) κ upperUnit := by
      rw [hsum, hMixRows]; funext x; simp [hvc, hLowerUnitEq]; ring_nf; simp
    rw [e₀] at hVPrime
    have hlPos : (0 : ℝ) < l' := by exact_mod_cast hl'
    have hAdmissible : U.IsAdmissibleFunction (U.mixRows ((m : ℝ) • ψ) κ lowerUnit) := by rw [hMixRows]; exact hCombination _ _ _
    obtain ⟨V, hVSpec, hVBound2⟩ := hBetweenEstimate n c l' X U V' _ hMap hAdmissible (hc lowerUnit) hl' hVPrime
    have hMixShift : U.mixRows ((m : ℝ) • ψ) κ lowerUnit + ((c : ℝ) + 1) • U.α = U.mixRows ((m : ℝ) • ψ) κ upperUnit := by
      rw [hMixRows, hMixRows]; funext x; simp [hvc, hLowerUnitEq]; ring
    rw [hMixShift] at hVSpec
    obtain ⟨⟨J, hVSpan⟩, -⟩ := id hVSpec
    have hNonvanish := (l.change _ X U V J hMap hVSpan).2.2.1
    have hH := (e.closing_estimate n X V hVSpan.1).1
    have hKappaEq : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.genericLineDegree (B i)) / (n + 1) = V.genericLineDegree κ := by
      have hAlphaBound := (hH U.α (hNonvanish _ (hModelBound _ hfα))).2.1 c₁
      have hKappaBound := (hH κ (hNonvanish _ hKappa)).2.2 _ (hNonvanish _ hScaledAlpha)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, hKappaBound, hAlphaBound]
      simp
      field_simp
      ring
    refine ⟨V.indexWeight, V'.indexWeight / l' ^ (n + 1), (n + 1) * V'.genericLineDegree U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.genericLineDegree (B i), ?_, fun t => ?_, ?_, fun i t => ?_, ?_⟩
    · rw [hv, le_div_iff₀ (by positivity), mul_comm]
      exact hVBound
    · refine (e.slopeGap n X U V' (U.mixRows ((m : ℝ) • ψ) κ lowerUnit) U.α l' t hMap hAdmissible hfα hlPos hVPrime).trans_eq ?_
      rw [hv]; dsimp only; rw [sum_add_single_smul, hSumEq, hB₀]
    · push_cast; exact hVBound2
    · have h := e.slopeGap n X U V (U.mixRows ((m : ℝ) • ψ) κ upperUnit) (B i) 1 t hMap (by rw [hMixRows]; exact hCombination _ _ _)
        (hBasisIndep i) one_pos (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [hv]; dsimp only; rw [sum_add_single_smul, hShiftSumEq]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := between n m M X A U V ψ κ θ upperUnit hData hVSpec η hη
      refine ⟨R, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [hKappaEq]; exact ha k hk
      · simpa only [hB₀] using hb' k hk
      · refine (hcc k hk).trans_eq ?_
        rw [hv]; dsimp only; congr 2
        rw [hsum, hMixRows]
        funext x
        simp [hvc, hLowerUnitEq, Matrix.vecHead, Matrix.vecTail]
        field_simp
        ring
  obtain ⟨hPairNondeg2, hHouseNonneg, -⟩ := e.slope_gap_input n X U hMap
  have hDerivEstimate := e.derivEstimate (Fin 3) v _ hLipschitz hvNonneg hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.volume3 (U.α + t • (κ - ψ)) := by
    intro t ht
    have h := hDerivEstimate t ht.le
    have e₁ : v (Pi.single 0 1) = U.volume3 U.α := by
      rw [hv]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0])) =
        U.volume3 (U.α + t • (κ - ψ)) := by
      rw [hv]; dsimp only; rw [hsum]; congr 1; funext x; simp; field_simp; ring
    rw [e₁, e₂, hHouseNonneg] at h
    exact lt_of_lt_of_le (by exact_mod_cast hPairNondeg2) h
  have hKappaSubPsi : U.IsAdmissibleFunction (κ - ψ) := by
    convert hCombination 0 (-1) 1 using 1
    funext x; simp; ring
  exact e.dual n X U (κ - ψ) hMap hKappaSubPsi (Or.inl hpos) ε hε

end ArithmeticCore.MilnorWood2.Core
