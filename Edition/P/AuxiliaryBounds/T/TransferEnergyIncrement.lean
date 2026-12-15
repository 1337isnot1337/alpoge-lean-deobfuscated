/- Reading edition
Under transfer hypotheses and approximate lifts of sheared coordinates modulo prime
powers, lower-bounds the increase in squared norm of a filtration fibre by a transfer cost
minus a shear error budget.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
public import P.AuxiliaryBounds.F.FieldReductionNormSandwich
import P.AuxiliaryBounds.E.EqualProfileShiftInvariance
import P.AuxiliaryBounds.P.PencilCostEqualsTransferCost
import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
import P.AuxiliaryBounds.I.InterlacedProfileShearEstimate
import P.AuxiliaryBounds.R.ReindexedShearInterpolation
import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
import P.AuxiliaryBounds.F.FibreInterpolationEnergyIncrement
import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
import P.AuxiliaryBounds.I.IntegerShearExpansionData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.TransferCost
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {ω : PrimeWeights2} {n : ℕ} {T scale12 supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {component2 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L}
  {cN : Fin k → ℤ} {D : LocalModels.Data2 w.W.M k}

open Classical in
theorem energy_increment_lower_bound (hI : TransferHypotheses w ω n T scale12 supportUpper τ gatherBound ε e₁ R B j component2 b k V cN D) (h3 : 3 * τ ≤ gatherBound)
    {P : Nat.Primes} (hPMem5 : P ∈ ω.S) (coordMap9 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hWProp5 : w.conjugatesNearResidues P n τ coordMap9 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (hDistLeE : ∀ v, dist (w.reduce2 P (D.z v)) (w.toBase5.coneSum2 P n b
      (rowShear2 coordMap9 (none, component2) (some (.inr j), component2) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : 𝓞 L) (hu : ∀ v, w.primePowerReduction P 1 (component2 • u - ((cN v : ℤ) : 𝓞 L)) ≠ 0)
    {t : ℝ} (hOneLe41 : 1 ≤ t) (ht : t ≤ scale12) {Θ : Type} [Fintype Θ] (Z : SampleDomain → Θ) (hDataZ : Uniform2 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : prob (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ gatherBound / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMem3 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, determinedBy (V (some γ)) Z)
    (E₁ : w.ExpansionData (k + 1)) (hCastSucc2 : ∀ v : Fin k, E₁.mappedLift v.castSucc = upperShear2 ((cN v : ℤ) : 𝓞 L))
    (hLast6 : E₁.mappedLift (Fin.last k) = upperShear2 (component2 • u)) (hZCastSucc : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.reduce2 P (E₁.z (Fin.last k))) (t.toNNReal • partitionValue (w.A.res P) Z) ≤ 3)
    (affine_height_le_projection_add_const : ∀ hP : P ∈ w.SubFamily, ∀ nd : Fin (k + 1) → OnePoint (algClosureZMod P), Function.Injective nd →
      (∀ v, firstRowForm (w.ι P hP) (E₁.mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reduce2 P (E₁.z v)) → ∀ (s : OnePoint (algClosureZMod P)) (p : L × L), p ≠ 0 →
        norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm2 ((E₁.h w.W.mass).eval2 p) ^ 2 + 1) :
    2 * k * transferCost2 n b j component2 A₀ t - shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm2 ((E₁.h w.W.mass).eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hPMem5
  have hP : P ∈ w.SubFamily := hI.hω (Finset.mem_coe.2 hPMem5)
  have hk := hI.hk
  have hT := hI.hT
  have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hTau := hI.hτ
  have hTauLeErr := hI.hTauLeErr
  have hMulSpecNonneg : 0 ≤ scale12 := by linarith only [hI.hScaleLarge]
  have hTNonneg2 : 0 ≤ T := by linarith only [hT]
  have hOneLeOptionCard : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have hAutCardEqCardD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have hIndexCardLeT : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [hAutCardEqCardD, mul_comm]
    exact hI.hcard
  have hSupportBounds : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.hPrimeCondition3 P hPMem5)⟩
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (hDistLeE ⟨0, by omega⟩)
  obtain ⟨κ', hκ'⟩ : ∃ κ' : σ₀ ⊕ σ₁ → Θ → 𝓞 L, ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ' γ (Z o) :=
    ⟨fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0, fun γ hγ o => by
      have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
      simp only [dif_pos h]
      exact hA γ hγ _ _ h.choose_spec.symm⟩
  obtain ⟨s, hs, E', hEPrimeSpec, -, -, hCard, hCardIter, hIterSpec, hNonneg⟩ :=
    exists_shifted_residue_error_bounds w hP h7 n j component2 b hI.heq hI.hb V coordMap9 hWProp5 u Z κ (τ' := gatherBound / 3) hκ A₀ κ' hκ'
  obtain ⟨gatherLift, hLiftCastEqGather, hLiftSpec⟩ : ∃ gatherLift : ℤ, ((gatherLift : ℤ) : ZMod ((P : ℕ) ^ 1)) = w.primePowerReduction P 1 (component2 • u) ∧
      prob (fun o => pencilCombination E' ((none : Option (σ₀ ⊕ σ₁)), component2) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)
        (some gatherLift) o ≠ w.primePowerReduction P n (component2 • κ (Z o))) ≤ 2 * τ + gatherBound / 3 := by
    rcases Nat.eq_zero_or_pos n with hNZero | hn1
    · subst hNZero
      refine ⟨((w.primePowerReduction P 1 (component2 • u)).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · have hsub : Subsingleton (ZMod ((P : ℕ) ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
        have hz : ∀ o, ¬ (pencilCombination E' ((none : Option (σ₀ ⊕ σ₁)), component2) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)
            (some (((w.primePowerReduction P 1 (component2 • u)).val : ℕ) : ℤ)) o ≠ w.primePowerReduction P 0 (component2 • κ (Z o))) :=
          fun o h => h (Subsingleton.elim _ _)
        have h0 : prob (fun o => pencilCombination E' ((none : Option (σ₀ ⊕ σ₁)), component2)
            ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) (some (((w.primePowerReduction P 1 (component2 • u)).val : ℕ) : ℤ)) o ≠
              w.primePowerReduction P 0 (component2 • κ (Z o))) = 0 := by
          unfold prob
          simp only [hz, Set.setOf_false, MeasureTheory.measureReal_empty]
        rw [h0]
        linarith only [hTau, hTauLeErr]
    · refine ⟨s, ?_, hCardIter⟩
      rw [← w.castHom_gatherAt hP (j := 1) (n := n) hn1 (component2 • u), ← hs, map_intCast]
  have hLiftNeNode : ∀ v, ((gatherLift : ℤ) : ZMod (P : ℕ)) ≠ ((cN v : ℤ) : ZMod (P : ℕ)) := by
    intro v h
    apply hu v
    rw [map_sub, ← hLiftCastEqGather, w.gatherAt_intCast hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (gatherLift - cN v) (P : ℕ)).1 (by push_cast; rw [h, sub_self])
  set nodeSet : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hBoxDef4
  have hNodeInjective : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : nodeSet.card = k := by
    rw [hBoxDef4, Finset.card_image_of_injective _ hNodeInjective]
    simp
  have hInftyNotMemNodes : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ nodeSet := by simp [hBoxDef4]
  have hLiftPointEq : optionToProjLine (P : ℕ) (some gatherLift) = ((gatherLift : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := rfl
  have hNodeNeLiftPoint : ∀ v, ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ≠ optionToProjLine (P : ℕ) (some gatherLift) := by
    intro v h
    rw [hLiftPointEq] at h
    exact hLiftNeNode v (OnePoint.coe_injective h).symm
  have hLiftPointNotMemNodes : optionToProjLine (P : ℕ) (some gatherLift) ∉ nodeSet := by
    rw [hBoxDef4, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact hNodeNeLiftPoint v h
  have hNoneShiftNotMem : ((none : Option (σ₀ ⊕ σ₁)), component2) ∉ windowIndexSet A₀ component2 := by simp [windowIndexSet]
  have hInrShiftNotMem : ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) ∉ windowIndexSet A₀ component2 := by simp [windowIndexSet, hjNotMem3]
  have hTauErrorLeBound : 2 * τ + gatherBound / 3 ≤ gatherBound := by linarith only [h3]
  have hDisagreementBound : ∀ α ∈ windowIndexSet A₀ component2, prob (fun o => E' α o ≠ (fun (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ =>
      α.1.elim (w.primePowerReduction P n (α.2 • κ θ)) fun γ => w.primePowerReduction P n (α.2 • κ' γ θ)) α (Z o)) ≤ gatherBound := by
    rintro ⟨indexOpt, automorphism⟩ hα
    simp only [windowIndexSet, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨τ'', hTauMem15, rfl, rfl⟩
    · exact (hNonneg γ hγ automorphism).trans hTauLeErr
    · exact (hIterSpec τ'' hTauMem15).trans hTauErrorLeBound
  obtain ⟨hcong, hnorm, -, -⟩ := shear_interpolation_estimate_reindex (w.sys P h7) b nodeSet (i := ((none : Option (σ₀ ⊕ σ₁)), component2))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)) w.uniform_zilber_pink_of_reduction (by linarith only [hT]) (hI.hn P hPMem5)
    (by simp) hIndexCardLeT hI.hb hI.hLowerBound17 hSupportBounds hI.hint hInftyNotMemNodes (by rw [hNcard]; exact hk)
    (by rw [hNcard]; exact hI.hEval13) (by linarith only [hI.hScaleLarge]) E' hEPrimeSpec
  set x := shearedFieldElement (w.sys P h7) n b E' ((none : Option (σ₀ ⊕ σ₁)), component2)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) with hxDef
  have hNoneShiftEstimate := interlaced_profile_shear_estimate (w.sys P h7) b nodeSet (i := ((none : Option (σ₀ ⊕ σ₁)), component2))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)) w.uniform_zilber_pink_of_reduction (by linarith only [hT]) (hI.hn P hPMem5) (by simp) hIndexCardLeT
    hI.hb hI.hLowerBound17 hSupportBounds hI.hint hInftyNotMemNodes (by rw [hNcard]; exact hk) (by rw [hNcard]; exact hI.hEval13)
    (le_trans hTau hTauLeErr) hI.hCardErrLeHalf E' hEPrimeSpec (some gatherLift) hLiftPointNotMemNodes Z hDataZ hΘ (windowIndexSet A₀ component2) hNoneShiftNotMem hInrShiftNotMem
    (fun θ => w.primePowerReduction P n (component2 • κ θ)) (fun α θ => α.1.elim (w.primePowerReduction P n (α.2 • κ θ)) fun γ => w.primePowerReduction P n (α.2 • κ' γ θ))
    (hLiftSpec.trans hTauErrorLeBound) hDisagreementBound t.toNNReal (by rw [Real.coe_toNNReal _ (by linarith only [hOneLe41])]; exact ht)
  have hInftyEstimate := hNoneShiftEstimate OnePoint.infty
  rw [hNcard, pencilCost_eq_transferCost w.uniform_zilber_pink_of_reduction b j component2 hI.hb hSupportBounds hI.heq (fun m μ => (hI.hint m μ).1) A₀
    (by linarith only [hOneLe41] : (0 : ℝ) ≤ t)] at hInftyEstimate
  have hx0 : norm2 (x 0) ≤ scale12 * T := by
    have hF : (fun o α => rowShear2 E' ((none : Option (σ₀ ⊕ σ₁)), component2)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => E' α o := by
      funext o α
      simp [rowShear2]
    have h1 := Cone.norm_cone_sum_le (w.sys P h7) hI.hb (ϱ := scale12.toNNReal) (F := fun o α => E' α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hMulSpecNonneg).2 (hI.hLowerBound17 α 0 μ)) hEPrimeSpec
    have hXZeroEq : x 0 = Cone.coneSum2 (w.sys P h7) n b fun o α => E' α o := by
      rw [hxDef, shearedFieldElement, hF]
    rw [hXZeroEq]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ hMulSpecNonneg]
    refine mul_le_mul_of_nonneg_left ?_ hMulSpecNonneg
    have hNMulLogPNonneg : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hIndexCardLeT (hI.hn P hPMem5) hNMulLogPNonneg hTNonneg2
      _ = T := Real.sqrt_mul_self hTNonneg2
  have hxs : ∀ s, norm2 (x s) ≤ scale12 * T := by
    intro s
    have e : norm2 (x s) = norm2 (x 0) :=
      (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have hNodeNormBound : ∀ u, norm2 (extendByZeroAtInfinity2 x u) ≤ scale12 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [extendByZeroAtInfinity2, OnePoint.elim_infty]; rw [norm2, dist_self]; positivity
    | coe a => exact hxs _
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (algClosureZMod P) := AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)
  let nd : Fin k → OnePoint (algClosureZMod P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  let extendedNodes : Fin (k + 1) → OnePoint (algClosureZMod P) := fun v => Fin.lastCases (ρ (optionToProjLine (P : ℕ) (some gatherLift))) nd v
  have hnd : Function.Injective nd := ρ.injective.comp hNodeInjective
  have hNodeNeLast : ∀ v, nd v ≠ ρ (optionToProjLine (P : ℕ) (some gatherLift)) := fun v h => hNodeNeLiftPoint v (ρ.injective h)
  have hExtendedInjective : Function.Injective extendedNodes := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [extendedNodes, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (hNodeNeLast u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [extendedNodes, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (hNodeNeLast u)
      | cast u' => simp only [extendedNodes, Fin.lastCases_castSucc] at h; rw [hnd h]
  have hN : Finset.univ.image nd = nodeSet.map ρ := by
    rw [hBoxDef4, Finset.map_eq_image, Finset.image_image]
    rfl
  have hExtendedImage : Finset.univ.image extendedNodes = (insert (optionToProjLine (P : ℕ) (some gatherLift)) nodeSet).map ρ := by
    rw [Finset.map_insert, ← hN]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', extendedNodes,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    tauto
  have hIntEval : ∀ c : ℤ, firstRowForm (w.ι P hP) (upperShear2 ((c : ℤ) : 𝓞 L))
      (LocalModels.point2 (ρ ((c : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) = 0 := by
    intro c
    simp [ρ, AuxiliaryTheory.PrimeCoordinates.embed2, firstRowForm, LocalModels.point2, upperShear2]
  have hPK : ((P : ℕ) : algClosureZMod P) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)), ZMod.natCast_self, map_zero]
  have hι : w.ι P hP (component2 • u) = ((gatherLift : ℤ) : algClosureZMod P) := by
    rw [w.mapApply P hP, ← w.prime_power_reduction_eq_of_mem hP 1 (component2 • u), ← hLiftCastEqGather, ← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    push_cast
    simp [hPK]
  have hShiftEvalZero : firstRowForm (w.ι P hP) (upperShear2 (component2 • u)) (LocalModels.point2 (ρ (optionToProjLine (P : ℕ) (some gatherLift)))) = 0 := by
    simp [ρ, AuxiliaryTheory.PrimeCoordinates.embed2, firstRowForm, LocalModels.point2, upperShear2, optionToProjLine, hι]
  set nodeData := IntegerMatrixExpansion.liftDataOfIntRows w cN D hI.hg hI.hfin (by omega) with hLiftDef2
  have hNodeEvalZero : ∀ v, firstRowForm (w.ι P hP) (nodeData.mappedLift v) (LocalModels.point2 (nd v)) = 0 := fun v => hIntEval (cN v)
  have hExtendedEvalZero : ∀ v, firstRowForm (w.ι P hP) (E₁.mappedLift v) (LocalModels.point2 (extendedNodes v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [hLast6]; simp only [extendedNodes, Fin.lastCases_last]; exact hShiftEvalZero
    | cast v => rw [hCastSucc2 v]; simp only [extendedNodes, Fin.lastCases_castSucc]; exact hIntEval (cN v)
  let nodeExtension : OnePoint (algClosureZMod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.reduce2 P (D.z v)) 0
  have hNodeExtensionApply : ∀ v, nodeExtension (nd v) = w.reduce2 P (nodeData.z v) := fun v => hnd.extend_apply _ _ _
  let extendedValues : OnePoint (algClosureZMod P) → (w.A.res P).M.F := Function.extend extendedNodes (fun v => w.reduce2 P (E₁.z v)) 0
  have hExtendedValuesApply : ∀ v, extendedValues (extendedNodes v) = w.reduce2 P (E₁.z v) := fun v => hExtendedInjective.extend_apply _ _ _
  have hNormSqLeLimitSq : norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 ≤ norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) nodeExtension (ρ OnePoint.infty)) ^ 2 :=
    (reduction_norm_sandwich w ω hI.hω nodeData).1 P hP nd hnd hNodeEvalZero nodeExtension hNodeExtensionApply (ρ OnePoint.infty) (0, 1) (by simp)
  have hExtendedLimitEstimate := affine_height_le_projection_add_const hP extendedNodes hExtendedInjective hExtendedEvalZero extendedValues hExtendedValuesApply (ρ OnePoint.infty) (0, 1) (by simp)
  set F₁ := t.toNNReal • partitionValue (w.core P).W' Z with hExpansion9
  let shiftedNodeValues : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun r => (w.core P).shiftIncrement (extendByZeroAtInfinity2 x (Function.invFun ρ r))
  let extendedNodeValues : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun r =>
    (w.core P).shiftIncrement (Function.update (extendByZeroAtInfinity2 x) (optionToProjLine (P : ℕ) (some gatherLift)) F₁ (Function.invFun ρ r))
  have hShiftedNodeValuesApply : ∀ v, shiftedNodeValues (nd v) = (w.core P).shiftIncrement (x (cN v)) := by
    intro v
    simp only [shiftedNodeValues, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).shiftIncrement (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have hNodeDistLeError : ∀ v, dist (w.reduce2 P (D.z v)) (shiftedNodeValues (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).shiftIncrement (x (cN v)) = w.toBase5.coneSum2 P n b (rowShear2 E' ((none : Option (σ₀ ⊕ σ₁)), component2)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) (cN v : ZMod ((P : ℕ) ^ n))) := by
      rw [ZeroEstimates.Setup2.conePoint_eq_core_shift w.toBase5 P h7]
      rfl
    rw [hShiftedNodeValuesApply, e, hCard]
    exact hDistLeE v
  have hExtendedValuesCastSucc : ∀ v, extendedNodeValues (extendedNodes v.castSucc) = shiftedNodeValues (nd v) := by
    intro v
    simp only [extendedNodeValues, shiftedNodeValues, extendedNodes, Fin.lastCases_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (hNodeNeLiftPoint v)]
  have hF₁ : (w.core P).shiftIncrement F₁ = t.toNNReal • partitionValue (w.A.res P) Z := by
    rw [hExpansion9, Core.shift_increment_smul, Core.pushforward_partition_element _ hDataZ.1]
  have hNodeLimitDist : dist (supportFiberLimit (P : ℕ) (Finset.univ.image nd) nodeExtension (ρ OnePoint.infty))
      (supportFiberLimit (P : ℕ) (Finset.univ.image nd) shiftedNodeValues (ρ OnePoint.infty)) ≤ k * e₁ := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hnd h]
    calc ∑ v, dist (nodeExtension (nd v)) (shiftedNodeValues (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hNodeExtensionApply]; exact hNodeDistLeError v
      _ = k * e₁ := by simp
  have hExtendedLimitDist : dist (supportFiberLimit (P : ℕ) (Finset.univ.image extendedNodes) extendedValues (ρ OnePoint.infty))
      (supportFiberLimit (P : ℕ) (Finset.univ.image extendedNodes) extendedNodeValues (ρ OnePoint.infty)) ≤ k * e₁ + 3 := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hExtendedInjective h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (extendedValues (extendedNodes v.castSucc)) (extendedNodeValues (extendedNodes v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hExtendedValuesApply, hExtendedValuesCastSucc, hZCastSucc]; exact hNodeDistLeError v
        _ = k * e₁ := by simp
    · rw [hExtendedValuesApply]
      simp only [extendedNodeValues, extendedNodes, Fin.lastCases_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  have hInterpNormEq : norm2 (fibreInterp (P : ℕ) nodeSet (extendByZeroAtInfinity2 x) OnePoint.infty) =
      norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) shiftedNodeValues (ρ OnePoint.infty)) := by
    rw [hN]
    have hhom : supportFiberLimit (P : ℕ) (nodeSet.map ρ) shiftedNodeValues (ρ OnePoint.infty) = (w.core P).shiftIncrement
        (supportFiberLimit (P : ℕ) (nodeSet.map ρ) (fun r => extendByZeroAtInfinity2 x (Function.invFun ρ r)) (ρ OnePoint.infty)) :=
      supportFiberLimit_map (P : ℕ) (nodeSet.map ρ) _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).size2 Unit)
    rw [hhom, ((w.core P).pushforward_gram_and_norm_from_zero _ 0).2]
    rfl
  have hInsertedInterpNorm : norm2 (fibreInterp (P : ℕ) (insert (optionToProjLine (P : ℕ) (some gatherLift)) nodeSet)
      (Function.update (extendByZeroAtInfinity2 x) (optionToProjLine (P : ℕ) (some gatherLift)) F₁) OnePoint.infty) =
      norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image extendedNodes) extendedNodeValues (ρ OnePoint.infty)) := by
    rw [hExtendedImage]
    have hhom : supportFiberLimit (P : ℕ) ((insert (optionToProjLine (P : ℕ) (some gatherLift)) nodeSet).map ρ) extendedNodeValues (ρ OnePoint.infty) =
        (w.core P).shiftIncrement (supportFiberLimit (P : ℕ) ((insert (optionToProjLine (P : ℕ) (some gatherLift)) nodeSet).map ρ)
          (fun r => Function.update (extendByZeroAtInfinity2 x) (optionToProjLine (P : ℕ) (some gatherLift)) F₁ (Function.invFun ρ r))
          (ρ OnePoint.infty)) :=
      supportFiberLimit_map (P : ℕ) _ _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).size2 Unit)
    rw [hhom, ((w.core P).pushforward_gram_and_norm_from_zero _ 0).2]
    rfl
  have hHZLeTwoT : AuxiliaryTheory.PrimeCoordinates.H Z ≤ 2 * T := by
    refine (entropy_le_log_card hDataZ.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (by exact_mod_cast h0) hΘ).trans (by rw [Real.log_exp])
  have hSqrtTwoTLeT : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
  have hFOneNormBound : norm2 F₁ ≤ t * T := by
    rw [hExpansion9, normOf_smul, Real.coe_toNNReal _ (by linarith only [hOneLe41])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hOneLe41])
    calc norm2 (partitionValue (w.core P).W' Z) = √(norm2 (partitionValue (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
      _ = √(AuxiliaryTheory.PrimeCoordinates.H Z) := by rw [normFromZero_partitionElement_sq hDataZ.1]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt hHZLeTwoT
      _ ≤ T := hSqrtTwoTLeT
  have hInterpNormBound : norm2 (fibreInterp (P : ℕ) nodeSet (extendByZeroAtInfinity2 x) OnePoint.infty) ≤ k * (scale12 * T) := by
    refine (FibreInterpolation.norm_fibreInterp_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => hNodeNormBound u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have hInsertedInterpNorm2 : norm2 (fibreInterp (P : ℕ) (insert (optionToProjLine (P : ℕ) (some gatherLift)) nodeSet)
      (Function.update (extendByZeroAtInfinity2 x) (optionToProjLine (P : ℕ) (some gatherLift)) F₁) OnePoint.infty) ≤ k * (scale12 * T) + t * T := by
    refine (FibreInterpolation.norm_fibreInterp_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert hLiftPointNotMemNodes, Function.update_self, add_comm]
    refine add_le_add ?_ hFOneNormBound
    refine (Finset.sum_le_card_nsmul nodeSet _ (scale12 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hLiftPointNotMemNodes hu)]; exact hNodeNormBound u
    · rw [hNcard, nsmul_eq_mul]
  rw [hInterpNormEq, hInsertedInterpNorm] at hInftyEstimate
  rw [hInterpNormEq] at hInterpNormBound
  rw [hInsertedInterpNorm] at hInsertedInterpNorm2
  set A := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image extendedNodes) extendedValues (ρ OnePoint.infty)) with hA
  set A' := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image extendedNodes) extendedNodeValues (ρ OnePoint.infty)) with hA'
  set B₀ := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) nodeExtension (ρ OnePoint.infty)) with hB₀
  set B' := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) shiftedNodeValues (ρ OnePoint.infty)) with hB'
  have hAPrimeSubErrorLeA : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (supportFiberLimit (P : ℕ) (Finset.univ.image extendedNodes) extendedNodeValues (ρ OnePoint.infty))
      (supportFiberLimit (P : ℕ) (Finset.univ.image extendedNodes) extendedValues (ρ OnePoint.infty)) 0
    rw [dist_comm] at hExtendedLimitDist
    simp only [hA, hA', norm2] at this ⊢
    linarith
  have hBZeroLeBPrimeAddError : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (supportFiberLimit (P : ℕ) (Finset.univ.image nd) nodeExtension (ρ OnePoint.infty))
      (supportFiberLimit (P : ℕ) (Finset.univ.image nd) shiftedNodeValues (ρ OnePoint.infty)) 0
    simp only [hB₀, hB', norm2] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by linarith only [hThreeLeK]
  have hQ : 0 ≤ scale12 * T := by positivity
  have hSumLeTwiceProduct : (k : ℝ) * (scale12 * T) + t * T ≤ 2 * k * (scale12 * T) := by
    have : t * T ≤ scale12 * T := mul_le_mul_of_nonneg_right ht hTNonneg2
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have hNormComparison := FibreInterpolation.sq_sub_le_sq_of_close (normOf_nonneg _) (normOf_nonneg _) (by positivity) hAPrimeSubErrorLeA hInsertedInterpNorm2
  have hNormEstimate := FibreInterpolation.supportFiberLimit_zero2 (normOf_nonneg _) hBZeroLeBPrimeAddError hInterpNormBound (by positivity)
  have h1 : 2 * ((k : ℝ) * (scale12 * T) + t * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have := mul_le_mul hSumLeTwiceProduct hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have hMulSpecLeMulT : scale12 ≤ scale12 * T := by nlinarith only [hT, hI.hScaleLarge]
    have : e₁ * e₁ ≤ (e₁ + 3) * (scale12 * T) := mul_le_mul (by linarith) (hI.he₁.trans hMulSpecLeMulT) he₀ (by linarith)
    have hKSqNonneg : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this hKSqNonneg]
  have hCrossTermBound : 2 * ((k : ℝ) * (scale12 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (scale12 * T) ≤ k ^ 2 * (e₁ + 3) * (scale12 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (scale12 * T))
      linarith only [this]
    linarith only [this]
  have hTenMulSqTNonneg : 0 ≤ 10 * scale12 ^ 2 * T := by positivity
  have hScaledErrorNonneg : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (scale12 * T) := by positivity
  unfold shearErrorBudget
  linarith only [hExtendedLimitEstimate, hNormSqLeLimitSq, hNormComparison, hNormEstimate, hInftyEstimate, h1, h2', hCrossTermBound, hTenMulSqTNonneg, hScaledErrorNonneg]

end ZeroEstimates.Field.Quantitative2.TransferCost
