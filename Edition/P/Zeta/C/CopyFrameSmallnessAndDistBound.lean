/- Reading edition
Defines option-indexed modulus, sample, and profile combinators for pairing a base sample
with copies, and proves smallness of gathered copy sums alongside a distance bound on the
combined scaled embedding.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.G.GatheredPartitionSumFlatness
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift.SuperadditivityInputs
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def optionModulus {M : ℕ} (firstMod secondMod : ℕ) : Option (Fin M) → ℕ
  | none => firstMod
  | some _ => secondMod

instance instNeZeroOptionModulus {M firstMod secondMod : ℕ} [NeZero firstMod] [NeZero secondMod] :
    ∀ i : Option (Fin M), NeZero (optionModulus (M := M) firstMod secondMod i)
  | none => ‹_›
  | some _ => ‹_›

def optionSample {D : Type} {M firstMod secondMod : ℕ} (U : SampleDomain → ResidueVector D firstMod) (T : Fin M → SampleDomain → ResidueVector D secondMod) :
    ∀ i : Option (Fin M), SampleDomain → ResidueVector D (optionModulus firstMod secondMod i)
  | none => U
  | some k => T k

def optionSampleEquiv (D : Type) (M firstMod secondMod : ℕ) :
    (ResidueVector D firstMod × (Fin M → ResidueVector D secondMod)) ≃ ∀ i : Option (Fin M), ResidueVector D (optionModulus firstMod secondMod i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

def optionProfile2 {M : ℕ} (a b : GaloisWeightFamily L) : Option (Fin M) → GaloisWeightFamily L
  | none => a
  | some _ => b

theorem copies_small_and_embedding_dist_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : SampleDomain → ResidueVector E.w.D F.q,
      Uniform2 (fun ω => (X₀ ω, fun k => F.coords3 k ω)) →
      Small2 E.w.toExt E.sc.T F.cutAtSix ∧ Small2 E.w.toExt E.sc.T (shiftCopiesGather F) ∧
        dist (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀ ⊞₂ shiftCopiesGather F)) ImportedChain.o ≤ E.A * E.sc.T := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ZetaTheory.GatheredSumEstimates.isFlatAt_boxSum_gather_partition (L := L) (κ + 1)
  obtain ⟨c₂, h₂⟩ := ZetaTheory.ZeroDensityData2.exists_const_size_conditions (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM X₀ hU => ?_⟩
  classical
  haveI := F.hq
  haveI := F.hq₁
  have hEnvFirst : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  obtain ⟨hMemAll, -⟩ := h₂ E (hE.mono (le_max_right _ _)) F
  have hSizeQOne : E.SizeParams F.m F.y F.q₁ := hMemAll F.y (by simp) F.q₁ (by simp)
  have fs : E.SizeParams F.m F.s F.q₁ := hMemAll F.s (by simp) F.q₁ (by simp)
  have hSizeParams : E.SizeParams F.m F.fixedSiteWeight F.q := hMemAll F.fixedSiteWeight (by simp) F.q (by simp)
  let combinedFamily : ∀ i, SampleDomain → ResidueVector E.w.D (optionModulus F.q F.q₁ i) := optionSample X₀ F.coords3
  have hCombinedNondeg : Uniform2 fun ω i => combinedFamily i ω := by
    have h' := nondegenerate_comp_equiv hU (optionSampleEquiv E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := nondegenerate_family_iff.1 hCombinedNondeg
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hp : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ hOneLeZ
  have hMLeZPow : (F.M : ℝ) ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have hM1 : (F.M : ℝ) + 1 ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have hCardEmptyLeZPow : (Fintype.card Empty : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_empty, Nat.cast_zero]; positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, coneSum Finset.univ u = 0 := fun u => by
    rw [Finset.univ_eq_empty]; exact ZeroEstimates.boxSum_empty u
  have hGatherSumSmall : ∀ a : GaloisWeightFamily L, E.SizeParams F.m a F.q₁ →
      Small2 E.w.toExt E.sc.T (coneSum Finset.univ fun k => E.ℛ.evalOrZero a F.q₁ (F.coords3 k)) := by
    intro a ha
    have ht := h₁ E hEnvFirst (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.coords3 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 0) (by rw [Fintype.card_fin]; exact hMLeZPow) hCardEmptyLeZPow (fun _ => ha)
      (fun k => hX'.1 (some k)) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simpa only [one_smul, h0, box_zero] using ht.1
  have hfo : ∀ i, E.SizeParams F.m (optionProfile2 (M := F.M) F.fixedSiteWeight F.s i) (optionModulus F.q F.q₁ i) := by
    intro i
    rcases i with _ | _
    · exact hSizeParams
    · exact fs
  have hCombinedEstimate := h₁ E hEnvFirst (ν := Option (Fin F.M)) (μ := Empty) F.m (optionProfile2 F.fixedSiteWeight F.s) (optionModulus F.q F.q₁) combinedFamily
    (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; exact hM1) hCardEmptyLeZPow hfo hX'.1
    (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have hx : ∀ i, InFixedPolar (E.ℛ.evalOrZero (optionProfile2 F.fixedSiteWeight F.s i) (optionModulus F.q F.q₁ i) (combinedFamily i)) ∧
      Invariant2 (combinedFamily i) (E.ℛ.evalOrZero (optionProfile2 F.fixedSiteWeight F.s i) (optionModulus F.q F.q₁ i) (combinedFamily i)) := by
    intro i
    have hTm : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (optionProfile2 F.fixedSiteWeight F.s i) :=
      ⟨(hfo i).1, (hfo i).2.1, E.g, E.width_params_exist, E.hAdmit, (hfo i).2.2.2.1⟩
    exact ⟨E.ℛ.outputNode (combinedFamily i) hTm (hfo i).2.2.2.2 (hX'.1 i), E.ℛ.fix (combinedFamily i) hTm (hfo i).2.2.2.2 (hX'.1 i)⟩
  haveI : E.w.W.IsDense := E.w.toLocalExpansionData.isDense
  obtain ⟨𝒦, hKSpec, hmem, -⟩ := exists_flatSubcone_of_indep hX'.2 hx
  have huniv : (Finset.univ : Finset (Option (Fin F.M))) =
      insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; rcases i with _ | _ <;> simp
  have hsum : coneSum Finset.univ (fun i => E.ℛ.evalOrZero (optionProfile2 F.fixedSiteWeight F.s i) (optionModulus F.q F.q₁ i) (combinedFamily i)) =
      E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀ ⊞₂ shiftCopiesGather F := by
    rw [huniv, finset_box_sum_insert_of_flat hKSpec (by simp) (fun i _ => hmem i),
      ZeroEstimates.boxSum_map hKSpec _ _ (fun i _ => hmem i)]
    rfl
  have hGatherAddSmall : Small2 E.w.toExt E.sc.T (E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀ ⊞₂ shiftCopiesGather F) := by
    rw [← hsum]
    simpa only [one_smul, h0, box_zero] using hCombinedEstimate.1
  refine ⟨hGatherSumSmall F.y hSizeQOne, hGatherSumSmall F.s fs, ?_⟩
  refine le_trans (le_of_eq (E.S.stageFactor.dist_center_origin _)) ?_
  refine (Filtration2.norm_truncation_le E.S.stageFactor.mass_eq_one _).trans ?_
  rw [normOf_smul]
  exact mul_le_mul_of_nonneg_left hGatherAddSmall.2 (NNReal.coe_nonneg _)

end ZetaTheory.ZeroDensityData2.CopyFrameShift.SuperadditivityInputs

end
