/- Reading edition
Combines box bounds for each block of a sigma-indexed family into one box bound for the
whole family, with explicitly enlarged radius, accumulated degree and error parameters.
-/

module

public import P.Zeta.C.ConjugateBoxSumApproximation
public import P.Zeta.N.NestedBoxSumSigma
public import P.Zeta.R.RationalApproximationOfSums
public import P.Zeta.B.BoxAssemblyErrorArithmetic
public import P.ZeroEstimates.E.EquivariantRoundedAverages
public import P.ZeroEstimates.R.RationalBoxSumsWithAdjustedHeight
public import P.ZeroEstimates.G.GramBoxIdentitiesForFixedPolar
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.ZeroEstimates.A.ApproximantMonotonicity

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem boxBound_sigma_combine (w : Setup2 L) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] {sc : InfiniteDepthScaling} {q : ∀ b, σ b → ℕ}
    [∀ b α, NeZero (q b α)] {a : ∀ b, σ b → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ b α, w.VanishingWeightsFamily sc (q b α) (a b α)) {R ε : ℝ} (D : β → ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card β : ℝ) * R ≤ sc.T) (hN : (Fintype.card (Σ b, σ b) : ℝ) ≤ sc.T)
    (hExpNonneg3 : w.supportedSet ^ 10 ≤ sc.T) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (hIndexJ : ∀ b, conjugateBoxSumApprox w (J b) R (D b) ε) :
    conjugateBoxSumApprox w (fun p : (Σ b, σ b) => J p.1 p.2) (2 * w.supportedSet * Fintype.card β * R + 1)
      (∑ b, D b + w.supportedSet * sc.T ^ 3) (4 * w.supportedSet * (ε + 1 / sc.T)) := by
  classical
  intro X hX
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hc : (100 : ℝ) ≤ w.supportedSet := w.growthBound4.hundred
  have hc0 : 0 ≤ w.supportedSet := by linarith
  obtain ⟨hXNondeg, hXI⟩ := (nondegenerate_family_iff (E := X)).mp hX
  let sigmaCurryEquiv : (∀ p : (Σ b, σ b), ResidueVector w.D (q p.1 p.2)) ≃ (∀ b, ∀ α : σ b, ResidueVector w.D (q b α)) :=
    ⟨fun f b α => f ⟨b, α⟩, fun f p => f p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  let blockFamily : ∀ b, SampleDomain → ∀ α : σ b, ResidueVector w.D (q b α) := fun b o α => X ⟨b, α⟩ o
  have hBlocksNondeg : Uniform2 fun o (b : β) => blockFamily b o := Locality.nondegenerate_comp_equiv hX sigmaCurryEquiv
  obtain ⟨hBlockNondeg, hBlocksIndep⟩ := (nondegenerate_family_iff (E := blockFamily)).mp hBlocksNondeg
  have hD0 : ∀ b, 0 ≤ D b := by
    intro b
    obtain ⟨E, -, -, hE, -⟩ := exists_disjoint_uniform_copy (∀ α : σ b, ResidueVector w.D (q b α)) ∅
    obtain ⟨y, hy, -⟩ := hIndexJ b (fun α ω => E ω α) hE
    exact le_trans (Ext.height_nonneg30 _ hy.fin) hy.ht
  let blockMap : ∀ b, (SampleDomain → ∀ α : σ b, ResidueVector w.D (q b α)) → w.W.M.F := fun b E =>
    w.combinedConjugateBoxSum (J b) fun α ω => E ω α
  have hBlockMapEqv : ∀ b, Eqv (blockMap b) := by
    intro b g' E hE
    show g' • coneSum Finset.univ _ = coneSum Finset.univ _
    rw [smul_finset_box_sum]
    congr 1
    funext α
    show g' • coneSum Finset.univ _ = coneSum Finset.univ _
    rw [smul_finset_box_sum]
    congr 1
    funext τ'
    exact (Setup2.RationalApproximantFamily.symmetric2 w (J b α τ').toRationalApproximantFamily).eqv g' (fun ω => E ω α)
      (((nondegenerate_family_iff (E := fun α ω => E ω α)).mp hE).1 α)
  have hBlockMapPolar : ∀ b E, Uniform2 E → InFixedPolar (blockMap b E) := fun b E hE =>
    (Setup2.generator_sums_fixed_and_polar w (J b) (fun α ω => E ω α)
      fun α => ((nondegenerate_family_iff (E := fun α ω => E ω α)).mp hE).1 α).2.2
  have hreg : w.combinedConjugateBoxSum (fun p : (Σ b, σ b) => J p.1 p.2) X = coneSum Finset.univ fun b => blockMap b (blockFamily b) := by
    haveI : w.W.IsDense := w.toExt.isDense
    have hSigmaFamily := Setup2.generator_sums_fixed_and_polar w (fun p : (Σ b, σ b) => J p.1 p.2) X hXNondeg
    obtain ⟨indexSet, hK, hmem, -⟩ := exists_flatSubcone_of_indep hXI (x := fun p => w.sumVanishingWeights (J p.1 p.2) (X p))
      fun p => ⟨(hSigmaFamily.1 p).2, (hSigmaFamily.1 p).1⟩
    exact BoxSumAssembly.boxSum_sigma_eq_nested hK _ hmem
  rcases isEmpty_or_nonempty (Σ b, σ b) with hEmpty5 | hNe
  ·
    have h0 : w.combinedConjugateBoxSum (fun p : (Σ b, σ b) => J p.1 p.2) X = 0 := by
      unfold Setup2.combinedConjugateBoxSum
      rw [Finset.univ_eq_empty, boxSum_empty]
    refine ⟨0, (Ext.IsRat.topPath (h := w.toExt)).mono (by positivity)
      (add_nonneg (Finset.sum_nonneg fun b _ => hD0 b) (by positivity)), ?_⟩
    rw [h0, dist_self]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hK1 : (1 : ℝ) ≤ Fintype.card (Σ b, σ b) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty β := ⟨(Classical.arbitrary (Σ b, σ b)).1⟩
  have hOneLeCard : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hCardBetaLeT : (Fintype.card β : ℝ) ≤ sc.T := by nlinarith
  set δ : ℝ := 1 / sc.T ^ 2 with hSEq4
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hSEq4, div_le_one (by positivity)]; nlinarith
  have hCardBetaMulDelta : (Fintype.card β : ℝ) * δ ≤ 1 / 100 := by
    have e : (Fintype.card β : ℝ) * δ = (Fintype.card β : ℝ) / sc.T * (1 / sc.T) := by
      rw [hSEq4]; field_simp
    have h1 : (Fintype.card β : ℝ) / sc.T ≤ 1 := by rw [div_le_one hTPos]; exact hCardBetaLeT
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hHundredLeT
    rw [e]
    calc (Fintype.card β : ℝ) / sc.T * (1 / sc.T) ≤ 1 * (1 / 100) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 100 := one_mul _
  obtain ⟨g, I, hId, hIn⟩ := hBlocksIndep.exists_injective_variable_code
  let renamedBlocks : ∀ b, SampleDomain → ∀ α : σ b, ResidueVector w.D (q b α) := fun b => rename2 g (blockFamily b)
  have hRenamedBlocksNondeg : ∀ b, Uniform2 (renamedBlocks b) := fun b => (hBlockNondeg b).rename2 g
  have hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ (w.supportedSet * R) (D b + w.supportedSet * R * Real.log (2 * R / δ)) ∧
      dist y₀ (blockMap b (renamedBlocks b)) ≤ (w.supportedSet + 1) * (ε * √(Fintype.card (σ b))) + δ ∧ norm2 (fixedProj y₀) ≤ δ :=
    fun b => RoundedAverage.exists_rat_small_fixed_proj w (hBlockMapPolar b _ (hRenamedBlocksNondeg b))
      (hIndexJ b (fun α ω => renamedBlocks b ω α) (hRenamedBlocksNondeg b)) hR hδ hδ1
  obtain ⟨y, hyR, hyApprox⟩ := BoxSumAssembly.exists_rational_points_sum_close w blockMap hBlockMapEqv hBlockMapPolar
    (fun b => D b + w.supportedSet * R * Real.log (2 * R / δ))
    (fun b => (w.supportedSet + 1) * (ε * √(Fintype.card (σ b))) + δ) renamedBlocks hRenamedBlocksNondeg hy₀ I hIn hId
  set radius : ℝ := w.supportedSet * R + 2 * δ - 2 with hRadiusEq2
  have hOneLeRadius : 1 ≤ radius := by rw [hRadiusEq2]; nlinarith
  have key : ∀ b, ∃ approxElem : w.W.M.F, w.isFiniteBasic approxElem ∧ GridBounded approxElem δ (radius + 2) ∧
      w.integratedScore approxElem ≤ D b + w.supportedSet * R * Real.log (2 * R / δ) ∧ dist approxElem (y b) ≤ 2 * δ ∧ |approxElem.mean2| ≤ 2 * δ := by
    intro b
    obtain ⟨approxElem, h1, h2, h3, h4, h5⟩ := (hyR b).discretize hδ (R' := radius + 2) (by rw [hRadiusEq2]; linarith)
    exact ⟨approxElem, h1, ⟨h2.1, h2.2.1, h2.2.2⟩, h3, h4, h5⟩
  choose qq hq using key
  set S : ℝ := (Fintype.card β : ℝ) * (radius + 2) with hSDef5
  have hRadiusEstimate := adjustedD_list_box_sum_bound w hδ hδ1 hOneLeRadius (N := Fintype.card β) (S := S) rfl
    (Finset.univ.toList.map qq) (by simp) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨(hq i).1, (hq i).2.1⟩)
  have hsum : ∀ f : w.W.M.F → ℝ, ((Finset.univ.toList.map qq).map f).sum = ∑ b, f (qq b) := fun f => by
    rw [List.map_map]
    exact Finset.sum_map_toList _ _
  have hlen : (Finset.univ.toList.map qq).length = Fintype.card β := by simp
  have hne' : Finset.univ.toList.map qq ≠ [] := by
    simpa using (Finset.univ_nonempty (α := β)).ne_empty
  have hbq : (Finset.univ.toList.map qq).foldr (· ⊞₂ ·) 0 = coneSum Finset.univ qq := rfl
  rw [hbq, hlen] at hRadiusEstimate
  obtain ⟨hfin, hOneLeMul, hProductAux⟩ := hRadiusEstimate
  have hm := hOneLeMul hne'
  have hr : PrimeCoordinates.IsBoundedBy (coneSum Finset.univ qq) S := ⟨hm.2.1, hm.2.2⟩
  have hAbsFirstMomentLe : |(coneSum Finset.univ qq).mean2| ≤ 2 * Fintype.card β * δ := by
    rw [show (coneSum Finset.univ qq).mean2 = ∑ b, (qq b).mean2 from firstMoment_finsetBoxSum (h := w.toLocalExpansionData) _ _]
    calc |∑ b, (qq b).mean2| ≤ ∑ b, |(qq b).mean2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.2
      _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let originData : w.LocalPointData := ⟨∅, fun _ => ImportedChain.o, fun p => (w.stageFactor p).height_origin⟩
  have hAdjustedDEqHeight : ∀ z : w.W.M.F, w.adjustedD originData z = w.integratedScore z := fun z => by simp [LocalExpansionData.adjustedD, originData]
  have hSumHeightBound : w.integratedScore (coneSum Finset.univ qq) ≤ ∑ b, D b +
      Fintype.card β * (w.supportedSet * R * Real.log (2 * R / δ)) +
      Fintype.card β * (w.supportedSet * S * Real.log (2 * S / δ)) := by
    have h := hProductAux originData
    rw [hsum] at h
    simp only [hAdjustedDEqHeight] at h
    have h2 : ∑ b, w.integratedScore (qq b) ≤ ∑ b, (D b + w.supportedSet * R * Real.log (2 * R / δ)) :=
      Finset.sum_le_sum fun b _ => (hq b).2.2.1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have hS' : S = Fintype.card β * (w.supportedSet * R + 2 * δ) := by rw [hSDef5, hRadiusEq2]; ring
  have hHeightEstimate := BoxSumAssembly.log_error_sum_le_cube hHundredLeT hc hExpNonneg3 hR hOneLeCard hRT hSEq4 hS'
  have hCenteredRat := Ext.IsRat.center2 hfin hr
  refine ⟨g⁻¹ • (coneSum Finset.univ qq).center2, Setup2.IsRat.g w (hCenteredRat.mono ?_ ?_) g⁻¹, ?_⟩
  ·
    have h1 : S ≤ w.supportedSet * Fintype.card β * R + 2 * Fintype.card β * δ := by rw [hS']; ring_nf; rfl
    have h2 : 0 ≤ w.supportedSet * Fintype.card β * R := by positivity
    linarith
  · linarith
  · have hB : g • coneSum Finset.univ (fun b => blockMap b (blockFamily b)) = coneSum Finset.univ fun b => blockMap b (renamedBlocks b) := by
      rw [smul_finset_box_sum]
      congr 1
      funext b
      exact hBlockMapEqv b g (blockFamily b) (hBlockNondeg b)
    rw [hreg, ← _root_.dist_smul g, smul_inv_smul, hB]
    have hSumDistLe : dist (coneSum Finset.univ qq) (coneSum Finset.univ y) ≤ 2 * Fintype.card β * δ := by
      calc dist (coneSum Finset.univ qq) (coneSum Finset.univ y) ≤ ∑ b, dist (qq b) (y b) := dist_finset_box_sum_le_sum_dist _ _ _
        _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.1
        _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hCenteredSumDistLe : dist (coneSum Finset.univ qq).center2 (coneSum Finset.univ fun b => blockMap b (renamedBlocks b)) ≤
        √(∑ b, ((w.supportedSet + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2) + Fintype.card β * δ +
          4 * Fintype.card β * δ := by
      have h1 := dist_triangle (coneSum Finset.univ qq).center2 (coneSum Finset.univ qq)
        (coneSum Finset.univ fun b => blockMap b (renamedBlocks b))
      have h2 := dist_triangle (coneSum Finset.univ qq) (coneSum Finset.univ y)
        (coneSum Finset.univ fun b => blockMap b (renamedBlocks b))
      have h3 : dist (coneSum Finset.univ qq).center2 (coneSum Finset.univ qq) = |(coneSum Finset.univ qq).mean2| :=
        dist_centered_self (h := w.toLocalExpansionData) _
      linarith
    have hsq : ∑ b, ((w.supportedSet + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
        2 * (w.supportedSet + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
      have hBlockErrorSqLe : ∀ b, ((w.supportedSet + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
          2 * (w.supportedSet + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2 := by
        intro b
        have hs : √(Fintype.card (σ b) : ℝ) ^ 2 = Fintype.card (σ b) := Real.sq_sqrt (Nat.cast_nonneg _)
        have e : ((w.supportedSet + 1) * (ε * √(Fintype.card (σ b)))) ^ 2 =
            (w.supportedSet + 1) ^ 2 * ε ^ 2 * √(Fintype.card (σ b) : ℝ) ^ 2 := by ring
        rw [hs] at e
        nlinarith [sq_nonneg ((w.supportedSet + 1) * (ε * √(Fintype.card (σ b))) - δ)]
      calc ∑ b, ((w.supportedSet + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2
          ≤ ∑ b, (2 * (w.supportedSet + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2) :=
            Finset.sum_le_sum fun b _ => hBlockErrorSqLe b
        _ = 2 * (w.supportedSet + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have hErrorEstimate := BoxSumAssembly.sqrt_error_le_scaled hHundredLeT hc hε hK1 (Nat.cast_nonneg _) hCardBetaLeT hSEq4
      (Finset.sum_nonneg fun b _ => sq_nonneg _) hsq
    linarith

end ZetaTheory.ParameterEstimates
