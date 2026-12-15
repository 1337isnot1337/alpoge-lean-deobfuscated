/- Reading edition
Combines transfer hypotheses, adapted residues and fibre approximations to show that k
times the transfer cost minus an error budget is at most the gain in squared norm.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
public import P.AuxiliaryBounds.F.FieldReductionNormSandwich
public import P.AuxiliaryBounds.A.AppendInfinityChartToExpansion
public import P.AuxiliaryBounds.T.TransferCostForExcludedIndex
import P.AuxiliaryBounds.I.InterlacedProfileShearEstimate
import P.AuxiliaryBounds.R.ReindexedShearInterpolation
import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
import P.AuxiliaryBounds.F.FibreInterpolationEnergyIncrement
import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
import P.AuxiliaryBounds.T.TransferWindowAndIntegerMatrixLemmas
import P.AuxiliaryBounds.C.ConeShiftAndReductionErrors

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.InfinityChartExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {ω : PrimeWeights2} {n : ℕ} {T scale12 supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {component2 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L}
  {cN : Fin k → ℤ} {D : LocalModels.Data2 w.W.M k}

open Classical in
theorem energy_increment_lower_bound2 (hI : TransferHypotheses w ω n T scale12 supportUpper τ gatherBound ε e₁ R B j component2 b k V cN D) (h3 : 3 * τ ≤ gatherBound)
    {P : Nat.Primes} (hPMem5 : P ∈ ω.S) (coordMap7 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hRep15 : w.conjugatesNearResidues P n τ coordMap7 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (hDistLe23 : ∀ v, dist (w.reduce2 P (D.z v)) (w.toBase5.coneSum2 P n b
      (rowShear2 coordMap7 (none, component2) (some (.inr j), component2) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (hOneLe41 : 1 ≤ t) (ht : t ≤ scale12) {Θ : Type} [Fintype Θ] (Z : SampleDomain → Θ) (hDataZ : Uniform2 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : prob (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ gatherBound / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMem3 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, determinedBy (V (some γ)) Z)
    (E₁ : w.ExpansionData (k + 1)) (hLiftCast2 : ∀ v : Fin k, E₁.mappedLift v.castSucc = upperShear2 ((cN v : ℤ) : 𝓞 L))
    (hLiftLast2 : E₁.mappedLift (Fin.last k) = infinityChartLift) (hzCast : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.reduce2 P (E₁.z (Fin.last k))) (t.toNNReal • partitionValue (w.A.res P) Z) ≤ 3)
    (affine_height_le_projection_add_const : ∀ hP : P ∈ w.SubFamily, ∀ nd : Fin (k + 1) → OnePoint (algClosureZMod P), Function.Injective nd →
      (∀ v, firstRowForm (w.ι P hP) (E₁.mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reduce2 P (E₁.z v)) → ∀ (s : OnePoint (algClosureZMod P)) (p : L × L), p ≠ 0 →
        norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm2 ((E₁.h w.W.mass).eval2 p) ^ 2 + 1) :
    2 * k * transferCost2 n b j component2 A₀ t - shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm2 ((E₁.h w.W.mass).eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have hPMemSub : P ∈ w.SubFamily := hI.hω (Finset.mem_coe.2 hPMem5)
  have hPGeSeven : 7 ≤ (P : ℕ) := ω.primeGe P hPMem5
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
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
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (hDistLe23 ⟨0, by omega⟩)
  have hTau := hI.hτ
  have hErrNonneg : 0 ≤ gatherBound := hTau.trans hI.hTauLeErr
  have hTauLeThird : τ ≤ gatherBound / 3 := by linarith only [h3]
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hImageEq18
  have hNodeInjective : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hCardNPrime : N'.card = k := by
    rw [hImageEq18, Finset.card_image_of_injective _ hNodeInjective]
    simp
  have hInftyNotMem : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ N' := by simp [hImageEq18]
  have hSupportBounds : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.hPrimeCondition3 P hPMem5)⟩
  have hIndep : Uniform2 fun o (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => coordMap7 α o := by convert hRep15.1
  obtain ⟨hcong, hnorm, -, -⟩ := shear_interpolation_estimate_reindex (w.sys P hPGeSeven) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), component2))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)) w.uniform_zilber_pink_of_reduction (by linarith only [hT]) (hI.hn P hPMem5)
    (by simp) hIndexCardLeT hI.hb hI.hLowerBound17 hSupportBounds hI.hint hInftyNotMem (by rw [hCardNPrime]; exact hk)
    (by rw [hCardNPrime]; exact hI.hEval13) (by linarith only [hI.hScaleLarge]) coordMap7 hIndep
  set x := shearedFieldElement (w.sys P hPGeSeven) n b coordMap7 ((none : Option (σ₀ ⊕ σ₁)), component2)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) with hxDef
  let f : σ₀ ⊕ σ₁ → Θ → 𝓞 L := fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0
  have hf : ∀ γ ∈ A₀, ∀ o, V (some γ) o = f γ (Z o) := by
    intro γ hγ o
    have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact hA γ hγ o h.choose h.choose_spec.symm
  let predictedVal : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ =>
    if α.1 = some (.inr j) then w.primePowerReduction P n (α.2 • κ θ) else α.1.elim 0 fun γ => w.primePowerReduction P n (α.2 • f γ θ)
  let shiftedFn : Θ → ZMod ((P : ℕ) ^ n) := fun θ => w.primePowerReduction P n (component2 • κ θ)
  have hMismatchLe : ∀ τ'', prob (fun o => coordMap7 (some (.inr j), τ'') o ≠ w.primePowerReduction P n (τ'' • κ (Z o))) ≤ gatherBound := by
    intro τ''
    refine (TransferWindowLemmas.prob_le_add_of_imp_or3 (B := fun o => coordMap7 (some (.inr j), τ'') o ≠ w.primePowerReduction P n (τ'' • V (some (.inr j)) o))
      (C := fun o => κ (Z o) ≠ V (some (.inr j)) o) ?_ (hRep15.2 _ _) hκ).trans (by linarith only [hTauLeThird, hErrNonneg])
    intro o h
    by_contra hc
    push_neg at hc
    exact h (by rw [hc.1, hc.2])
  have hL : prob (fun o => pencilCombination coordMap7 ((none : Option (σ₀ ⊕ σ₁)), component2) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)
      none o ≠ shiftedFn (Z o)) ≤ gatherBound := hMismatchLe component2
  have hShiftSpec := TransferWindowLemmas.none_not_mem_transferWindowSet A₀ j component2
  have hValSpec := TransferWindowLemmas.inr_self_not_mem_transferWindowSet hjNotMem3 component2
  have hMismatchAll : ∀ α ∈ transferWindowSet A₀ j component2, prob (fun o => coordMap7 α o ≠ predictedVal α (Z o)) ≤ gatherBound := by
    rintro ⟨a, τ''⟩ hα
    rcases TransferWindowLemmas.mem_transferWindowSet_cases hα with ⟨γ, hγ, ha⟩ | ⟨ha, hl⟩
    · simp only at ha
      subst ha
      have hSomeNe : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he => hjNotMem3 (Option.some_injective _ he ▸ hγ)
      have hGather : ∀ o, predictedVal (some γ, τ'') (Z o) = w.primePowerReduction P n (τ'' • V (some γ) o) := fun o => by
        simp only [predictedVal, if_neg hSomeNe, Option.elim_some]
        rw [hf γ hγ o]
      refine le_trans (ZeroEstimates.probability_mono fun o h => ?_) ((hRep15.2 (some γ) τ'').trans (by linarith only [hTauLeThird, hErrNonneg]))
      rwa [hGather o] at h
    · simp only at ha
      subst ha
      set τ₂ := τ''
      have hGather : ∀ o, predictedVal (some (.inr j), τ₂) (Z o) = w.primePowerReduction P n (τ₂ • κ (Z o)) := fun o => by
        simp only [predictedVal, if_pos rfl]
      refine le_trans (ZeroEstimates.probability_mono fun o h => ?_) (hMismatchLe τ₂)
      rwa [hGather o] at h
  have hTNonneg3 : (0 : ℝ) ≤ t := by linarith only [hOneLe41]
  have hBound := interlaced_profile_shear_estimate (w.sys P hPGeSeven) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), component2))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)) w.uniform_zilber_pink_of_reduction (by linarith only [hT]) (hI.hn P hPMem5) (by simp) hIndexCardLeT
    hI.hb hI.hLowerBound17 hSupportBounds hI.hint hInftyNotMem (by rw [hCardNPrime]; exact hk) (by rw [hCardNPrime]; exact hI.hEval13) hErrNonneg hI.hCardErrLeHalf
    coordMap7 hIndep none (by simpa [optionToProjLine] using hInftyNotMem) Z hDataZ hΘ (transferWindowSet A₀ j component2) hShiftSpec hValSpec shiftedFn predictedVal hL hMismatchAll t.toNNReal
    (by rw [Real.coe_toNNReal _ hTNonneg3]; exact ht)
  have wi' := hBound OnePoint.infty
  have hgm := pencilCost_eq_transferCost_notMem w.uniform_zilber_pink_of_reduction (p := (P : ℕ)) (n := n) b j component2 hI.hb hSupportBounds (fun m μ => (hI.hint m μ).1) A₀ hjNotMem3
    hTNonneg3
  have hgp : optionToProjLine (P : ℕ) none = OnePoint.infty := rfl
  have hRelation : pencilCost (P : ℕ) n b ((none : Option (σ₀ ⊕ σ₁)), component2) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)
      (transferWindowSet A₀ j component2) t.toNNReal = transferCost2 n b j component2 A₀ t := by
    exact hgm
  rw [hRelation, hCardNPrime, hgp] at wi'
  have hCoreEq : ∀ v, (w.core P).shiftIncrement (x (cN v)) = w.toBase5.coneSum2 P n b (rowShear2 coordMap7 ((none : Option (σ₀ ⊕ σ₁)), component2)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [ZeroEstimates.Setup2.conePoint_eq_core_shift w.toBase5 P hPGeSeven]
    rfl
  have hCastEq : ∀ v, x (((cN v : ZMod P)).val : ℤ) = x (cN v) := fun v =>
    hcong _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have hMulSpecNonneg : 0 ≤ scale12 := by linarith only [hI.hScaleLarge]
  have hTNonneg2 : 0 ≤ T := by linarith only [hT]
  have hx0 : norm2 (x 0) ≤ scale12 * T := by
    have hF : (fun o α => rowShear2 coordMap7 ((none : Option (σ₀ ⊕ σ₁)), component2)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => coordMap7 α o := by
      funext o α
      simp [rowShear2]
    have h1 := Cone.norm_cone_sum_le (w.sys P hPGeSeven) hI.hb (ϱ := scale12.toNNReal) (F := fun o α => coordMap7 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hMulSpecNonneg).2 (hI.hLowerBound17 α 0 μ)) (by convert hRep15.1)
    have hXZeroEq : x 0 = Cone.coneSum2 (w.sys P hPGeSeven) n b fun o α => coordMap7 α o := by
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
  have hEmbeddingInfty : AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [AuxiliaryTheory.PrimeCoordinates.embed2]
  have hEmbedEq : ∀ v, ZeroEstimates.FibreInterpolation.intLiftPoints P cN v =
      AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (ZeroEstimates.FibreInterpolation.embedding_intCast P (cN v)).symm
  have hInjective3 : Function.Injective (ZeroEstimates.FibreInterpolation.intLiftPoints P cN) := fun a a' h => by
    rw [hEmbedEq, hEmbedEq] at h
    exact hNodeInjective ((AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective h)
  have hInvFunEq : ∀ v, Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P)) (ZeroEstimates.FibreInterpolation.intLiftPoints P cN v) =
      ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [hEmbedEq]; exact Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective _
  have hInvFunInfty : Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P)) OnePoint.infty = OnePoint.infty := by
    rw [← hEmbeddingInfty]; exact Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective _
  have hMapEq : N'.map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) = Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPoints P cN) := by
    rw [hImageEq18, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (hEmbedEq v).symm
  have hInsertMapEq : (insert OnePoint.infty N').map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) =
      Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN) := by
    rw [Finset.map_insert, hMapEq]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ',
      ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty, Fin.lastCases_castSucc, Fin.lastCases_last, hEmbeddingInfty]
    tauto
  set z : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
    Function.extend (ZeroEstimates.FibreInterpolation.intLiftPoints P cN) (fun v => w.reduce2 P (D.z v)) 0 with hzDef
  have hz : ∀ v, z (ZeroEstimates.FibreInterpolation.intLiftPoints P cN v) = w.reduce2 P (D.z v) := fun v => hInjective3.extend_apply _ _ v
  set extendedVals := Function.update z OnePoint.infty (w.reduce2 P (E₁.z (Fin.last k))) with extendedValues
  have hNeInfty : ∀ v, ZeroEstimates.FibreInterpolation.intLiftPoints P cN v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, extendedVals (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN v) = w.reduce2 P (E₁.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [extendedValues, ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty]
    | cast u => simp [extendedValues, ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty, Function.update_of_ne (hNeInfty u), hz, hzCast]
  set F₁ := t.toNNReal • partitionValue (w.core P).W' Z with hExpansion9
  set nodeValues3 : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).shiftIncrement (extendByZeroAtInfinity2 x (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s)) with hfw
  set nodeValues2 : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).shiftIncrement (Function.update (extendByZeroAtInfinity2 x) OnePoint.infty F₁ (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s))
    with updatedValues
  have hEncodedEq : ∀ v, nodeValues3 (ZeroEstimates.FibreInterpolation.intLiftPoints P cN v) = w.toBase5.coneSum2 P n b (rowShear2 coordMap7
      ((none : Option (σ₀ ⊕ σ₁)), component2) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, hInvFunEq]
    rw [← hCoreEq, ← hCastEq]
    rfl
  have hProjEq : ∀ v, nodeValues2 (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN v.castSucc) = nodeValues3 (ZeroEstimates.FibreInterpolation.intLiftPoints P cN v) := by
    intro v
    simp only [updatedValues, hfw, ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty, Fin.lastCases_castSucc, hInvFunEq]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have hLocZ : Loc Z := hDataZ.1
  have hInjective2 : Function.Injective (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty] at h; exact absurd h.symm (hNeInfty u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty] at h; exact absurd h (hNeInfty u)
      | cast u' => simp only [ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty, Fin.lastCases_castSucc] at h; rw [hInjective3 h]
  have hDistBound : dist (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPoints P cN)) z OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPoints P cN)) nodeValues3 OnePoint.infty) ≤ k * e₁ := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hInjective3 h]
    calc ∑ v, dist (z (ZeroEstimates.FibreInterpolation.intLiftPoints P cN v)) (nodeValues3 (ZeroEstimates.FibreInterpolation.intLiftPoints P cN v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, hEncodedEq]; exact hDistLe23 v
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).shiftIncrement F₁ = t.toNNReal • partitionValue (w.A.res P) Z := by
    rw [hExpansion9, Core.shift_increment_smul, Core.pushforward_partition_element _ hLocZ]
  have hDistBoundAux : dist (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN)) extendedVals OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN)) nodeValues2 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hInjective2 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (extendedVals (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN v.castSucc))
            (nodeValues2 (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, hProjEq, hzCast, hEncodedEq]; exact hDistLe23 v
        _ = k * e₁ := by simp
    · rw [hzI]
      simp only [updatedValues, ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty, Fin.lastCases_last, hInvFunInfty, Function.update_self]
      rw [hF₁]; exact hy
  have hNodeNormBound : ∀ u, norm2 (extendByZeroAtInfinity2 x u) ≤ scale12 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [extendByZeroAtInfinity2, OnePoint.elim_infty]; rw [norm2, dist_self]; positivity
    | coe a => exact hxs _
  have hHeightLe : AuxiliaryTheory.PrimeCoordinates.H Z ≤ 2 * T := by
    refine (entropy_le_log_card hLocZ).trans ?_
    rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) hΘ).trans (by rw [Real.log_exp])
  have hNormFOneLe : norm2 F₁ ≤ t * √(2 * T) := by
    rw [hExpansion9, normOf_smul, Real.coe_toNNReal _ hTNonneg3]
    refine mul_le_mul_of_nonneg_left ?_ hTNonneg3
    calc norm2 (partitionValue (w.core P).W' Z) = √(norm2 (partitionValue (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
      _ = √(AuxiliaryTheory.PrimeCoordinates.H Z) := by rw [normFromZero_partitionElement_sq hLocZ]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt hHeightLe
  have hInterpNormLe : norm2 (fibreInterp (P : ℕ) N' (extendByZeroAtInfinity2 x) OnePoint.infty) ≤ k * (scale12 * T) := by
    refine (ZeroEstimates.FibreInterpolation.norm_fibreInterp_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => hNodeNormBound u).trans ?_
    rw [hCardNPrime, nsmul_eq_mul]
  have hInsertNormLe2 : norm2 (fibreInterp (P : ℕ) (insert OnePoint.infty N') (Function.update (extendByZeroAtInfinity2 x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (scale12 * T) + t * √(2 * T) := by
    refine (ZeroEstimates.FibreInterpolation.norm_fibreInterp_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert hInftyNotMem, Function.update_self, add_comm]
    refine add_le_add ?_ hNormFOneLe
    refine (Finset.sum_le_card_nsmul N' _ (scale12 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hInftyNotMem hu)]; exact hNodeNormBound u
    · rw [hCardNPrime, nsmul_eq_mul]
  have hInterpNormEq : norm2 (fibreInterp (P : ℕ) N' (extendByZeroAtInfinity2 x) OnePoint.infty) =
      norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPoints P cN)) nodeValues3 OnePoint.infty) := by
    rw [TransferWindowLemmas.norm_fibreInterp_eq_mapped w P, hMapEq, hEmbeddingInfty]
  have hInsertNormLe : norm2 (fibreInterp (P : ℕ) (insert OnePoint.infty N') (Function.update (extendByZeroAtInfinity2 x) OnePoint.infty F₁)
      OnePoint.infty) = norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN)) nodeValues2 OnePoint.infty) := by
    rw [TransferWindowLemmas.norm_fibreInterp_eq_mapped w P, hInsertMapEq, hEmbeddingInfty]
  rw [hInterpNormEq, hInsertNormLe] at wi'
  rw [hInterpNormEq] at hInterpNormLe
  rw [hInsertNormLe] at hInsertNormLe2
  set E := TransferWindowLemmas.expansionDataOfIntCoeffs w cN D hI.hg hI.hfin (by omega) with hEDef11
  have hVanish : ∀ v, firstRowForm (w.ι P hPMemSub) (E.mappedLift v) (LocalModels.point2 (ZeroEstimates.FibreInterpolation.intLiftPoints P cN v)) = 0 := by
    intro v
    simp [hEDef11, TransferWindowLemmas.expansionDataOfIntCoeffs, ZeroEstimates.FibreInterpolation.intLiftPoints, firstRowForm, LocalModels.point2, upperShear2]
  have hVanishAux : ∀ v, firstRowForm (w.ι P hPMemSub) (E₁.mappedLift v) (LocalModels.point2 (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [hLiftLast2]; simp [ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty, firstRowForm, LocalModels.point2, infinityChartLift]
    | cast u => rw [hLiftCast2]; simp [ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty, ZeroEstimates.FibreInterpolation.intLiftPoints, firstRowForm, LocalModels.point2, upperShear2]
  have hNormSqLe : norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 ≤
      norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPoints P cN)) z OnePoint.infty) ^ 2 :=
    (reduction_norm_sandwich w ω hI.hω E).1 P hPMemSub (ZeroEstimates.FibreInterpolation.intLiftPoints P cN) hInjective3 hVanish z hz OnePoint.infty (0, 1)
      (by simp)
  have hLowBound := affine_height_le_projection_add_const hPMemSub (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN) hInjective2 hVanishAux extendedVals hzI OnePoint.infty (0, 1) (by simp)
  set normExtended := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN)) extendedVals OnePoint.infty)
  set normProj := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN)) nodeValues2 OnePoint.infty)
  set normZ := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPoints P cN)) z OnePoint.infty)
  set normEnc := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPoints P cN)) nodeValues3 OnePoint.infty)
  have hTriangleLow : normProj - (k * e₁ + 3) ≤ normExtended := by
    have := dist_triangle (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN)) nodeValues2 OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPointsWithInfty P cN)) extendedVals OnePoint.infty) 0
    rw [dist_comm] at hDistBoundAux
    simp only [normExtended, normProj, norm2] at this ⊢
    linarith
  have hTriangleUp : normZ ≤ normEnc + k * e₁ := by
    have := dist_triangle (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPoints P cN)) z OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (ZeroEstimates.FibreInterpolation.intLiftPoints P cN)) nodeValues3 OnePoint.infty) 0
    simp only [normZ, normEnc, norm2] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ scale12 * T := by positivity
  have hSqrtLeT : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left hTNonneg2]; nlinarith only [hT]
  have hSumLeTwoK : (k : ℝ) * (scale12 * T) + t * √(2 * T) ≤ 2 * k * (scale12 * T) := by
    have : t * √(2 * T) ≤ scale12 * T := mul_le_mul ht hSqrtLeT (Real.sqrt_nonneg _) hMulSpecNonneg
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have hFieldBound := ZeroEstimates.FibreInterpolation.sq_sub_le_sq_of_close (normOf_nonneg _) (normOf_nonneg _) (by positivity) hTriangleLow hInsertNormLe2
  have hFieldEst := ZeroEstimates.FibreInterpolation.supportFiberLimit_zero2 (normOf_nonneg _) hTriangleUp hInterpNormLe (by positivity)
  have h1 : 2 * ((k : ℝ) * (scale12 * T) + t * √(2 * T)) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have := mul_le_mul hSumLeTwoK hδ (by positivity) (by positivity)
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
  linarith only [hLowBound, hNormSqLe, hFieldBound, hFieldEst, wi', h1, h2', hCrossTermBound, hTenMulSqTNonneg, hScaledErrorNonneg]

end ZeroEstimates.Field.Quantitative2.InfinityChartExtension
