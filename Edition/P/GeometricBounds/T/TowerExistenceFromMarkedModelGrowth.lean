/- Reading edition
Combines marked branch data, local monodromy towers and the monodromy criterion to
construct a growth tower, using a trivial tower for the empty domain.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding

private theorem log_order_unique2 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ}
    (ha : HasLogGrowth σ φ a) (hb : HasLogGrowth σ φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hLogTendsto : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    have hLogSqEq : (fun s : ℂ => Real.log (‖s‖ ^ 2)) = fun s => 2 * Real.log ‖s‖ := by
      funext s
      rw [Real.log_pow]
      norm_num
    rw [hLogSqEq]
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs, hs', hsLe⟩ :=
    (hc.and (hc'.and (hLogTendsto.eventually (eventually_le_atBot (-((c + c' + 1) / |a - b|)))))).exists
  have hcpos : 0 ≤ c := (abs_nonneg _).trans hs
  have hcNonneg : 0 ≤ c' := (abs_nonneg _).trans hs'
  set L := Real.log (‖s‖ ^ 2)
  have hdiff : |(a - b) * L| ≤ c + c' := by
    have hsplit : (a - b) * L = (φ (σ s) - b * L) - (φ (σ s) - a * L) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul] at hdiff
  have hL : (c + c' + 1) / |a - b| ≤ |L| := by
    have := neg_abs_le L
    linarith
  rw [div_le_iff₀ hpos] at hL
  nlinarith

private theorem not_admissible_of_empty_domain {X : Type} [TopologicalSpace X] {m : ℕ} {U : BranchedDomain X m}
    (hU : U.Ω = ∅) (σ : ℂ → X) : ¬U.IsMeromorphicPuncturedDisk σ := by
  intro hσ
  obtain ⟨s, -, hs⟩ := hσ.1.exists
  rw [hU] at hs
  exact hs

private theorem is_covering_map_on_id_univ {X : Type} [TopologicalSpace X] : IsCoveringMapOn (id : X → X) univ := by
  intro x _
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.setCongr (preimage_id)).trans (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

@[instance_reducible]
private def unitAction3 (Z : Type) : MulAction Unit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def trivialTower (X : Type) [TopologicalSpace X] : TowerConstants2 X where
  G := Unit
  Z := X
  act := unitAction3 X
  π := id
  principal := by
    let := unitAction3 X
    exact
      { covering := is_covering_map_on_id_univ
        cont := fun _ => continuous_id
        inv := fun _ _ => rfl
        surj := fun x _ => ⟨x, rfl⟩
        trans := fun z z' _ h => ⟨(), h.symm, fun _ _ => rfl⟩ }
  N _ := ⊤
  residual := ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun g hg => (hg rfl).elim⟩
  anti _ _ _ := le_rfl
  free g _ _ _ := rfl
  T := Unit
  basePoint30 := unitAction3 Unit
  t₀ := ()
  c _ _ := 0
  orderLaws := ⟨fun _ _ => by simp, fun _ _ _ => by simp [Order.cyclicSum], fun _ _ _ _ => by simp; positivity⟩
  compose2 _ _ _ := rfl

theorem tower_exists_of_marked_growth : MarkedGrowthToTowerStep := by
  intro hAssembled hCombinedInput6 hCombinedStep2 hCombinedEstimate5 m k d n X _ U y ψ θ hk hProjHeight hOmegaPos hy hGood hModelAux
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨trivialTower X, fun σ _ hσ _ => (not_admissible_of_empty_domain hempty σ hσ).elim,
      fun σ _ hσ _ => (not_admissible_of_empty_domain hempty σ hσ).elim⟩
  let Q : MarkedBranchData k d n := (hCombinedInput6 k d n hk hProjHeight).some
  let agreeOn : X → AdmissibleParameters2 k (d + 2) n := fun x => ⟨y x, hGood x⟩
  have hAgreeCont : Continuous agreeOn := hy.subtype_mk _
  obtain ⟨A, Ω, hOmegaOpen, hMapsTo⟩ := hCombinedStep2 k d n Q (agreeOn x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ agreeOn ⁻¹' Ω := hOmegaPos.subset_isClopen (hMapsTo.1.preimage hAgreeCont) ⟨x₀, hx₀, hOmegaOpen⟩
  have hmono := hCombinedEstimate5 k d n Q A Ω ⟨0, hk⟩ hMapsTo
  obtain ⟨A', hA'⟩ := hAssembled.hGlobalInput3 (AdmissibleParameters2 k (d + 2) n) X A agreeOn hAgreeCont
  have hEventuallyMem : ∀ σ, U.IsMeromorphicPuncturedDisk σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (agreeOn ∘ σ) s ∧ (agreeOn ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨hAgreeCont.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, hModel28, hψ, -⟩ := (hModelAux σ hσ).1
    rw [log_order_unique2 ha hψ]
    exact (hA' σ).1 _ (hmono (agreeOn ∘ σ) N e u (hEventuallyMem σ hσ) hModel28).1
  · refine (hA' σ).2 (a = 0) ?_
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨N, u, hModel28, hnormal⟩ := (hModelAux σ hσ).2 ha
      have hiff : ((0 : ℤ) = 0 ∧ (u 0).MatchedGenerated) = ((0 : ℝ) = 0) := propext ⟨fun _ => rfl, fun _ => ⟨rfl, hnormal⟩⟩
      have hbase := (hmono (agreeOn ∘ σ) N 0 u (hEventuallyMem σ hσ) hModel28).2
      rwa [hiff] at hbase
    · obtain ⟨N, e, u, hModel28, -, hθ⟩ := (hModelAux σ hσ).1
      have hiff : (e = 0 ∧ (u 0).MatchedGenerated) = (a = 0) :=
        propext ⟨fun h => log_order_unique2 ha (hθ h.1 h.2), fun h => (ha0 h).elim⟩
      have hbase := (hmono (agreeOn ∘ σ) N e u (hEventuallyMem σ hσ) hModel28).2
      rwa [hiff] at hbase

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
