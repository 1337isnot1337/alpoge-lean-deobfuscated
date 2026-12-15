/- Reading edition
Combines root, frame, edge and monodromy hypotheses with tower pullback, using uniqueness
of logarithmic growth and a trivial tower for the empty domain.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.RootMonodromy

private theorem unique_asymptotic_coefficient {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ}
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

private theorem not_adapted_lift_of_empty {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}
    (hU : U.Ω = ∅) (σ : ℂ → X) : ¬U.IsMeromorphicPuncturedDisk σ := by
  intro hσ
  obtain ⟨s, -, hs⟩ := hσ.1.exists
  rw [hU] at hs
  exact hs

private theorem is_covering_map_on_id_univ2 {X : Type} [TopologicalSpace X] : IsCoveringMapOn (id : X → X) univ := by
  intro x _
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.setCongr (preimage_id)).trans (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

@[instance_reducible]
private def trivialUnitAction (Z : Type) : MulAction Unit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def trivialTowerConstants (X : Type) [TopologicalSpace X] : TowerConstants2 X where
  G := Unit
  Z := X
  act := trivialUnitAction X
  π := id
  principal := by
    let := trivialUnitAction X
    exact
      { covering := is_covering_map_on_id_univ2
        cont := fun _ => continuous_id
        inv := fun _ _ => rfl
        surj := fun x _ => ⟨x, rfl⟩
        trans := fun z z' _ h => ⟨(), h.symm, fun _ _ => rfl⟩ }
  N _ := ⊤
  residual := ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun g hg => (hg rfl).elim⟩
  anti _ _ _ := le_rfl
  free g _ _ _ := rfl
  T := Unit
  basePoint30 := trivialUnitAction Unit
  t₀ := ()
  c _ _ := 0
  orderLaws := ⟨fun _ _ => by simp, fun _ _ _ => by simp [Order.cyclicSum], fun _ _ _ _ => by simp; positivity⟩
  compose2 _ _ _ := rfl

theorem tower_step_of_local_monodromy : FinalMonodromyStep := by
  intro hLemma4 hLemma2 hLemma3 hLemma hOrderReduction hCombinedEstimate6 n k d X _ U y ψ θ hk hCond hCond2 hy hyValid
    hModelAux8
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨trivialTowerConstants X, fun σ _ hσ _ => (not_adapted_lift_of_empty hempty σ hσ).elim,
      fun σ _ hσ _ => (not_adapted_lift_of_empty hempty σ hσ).elim⟩
  choose ε hε using fun u => hLemma3 k d (hLemma4 (d + 2)).some (hLemma2 k (d + 2) hk).some u hk
  let Q : GaloisBasis k (d + 2) := ⟨(hLemma4 (d + 2)).some, (hLemma2 k (d + 2) hk).some, ε, hε, hk, hCond⟩
  let yLift : X → Good k (d + 2) := fun x => ⟨y x, hyValid x⟩
  have hContinuous8 : Continuous yLift := hy.subtype_mk _
  obtain ⟨A, Ω, hASpec, hOmegaSpec⟩ := hOrderReduction k d Q (yLift x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ yLift ⁻¹' Ω := hCond2.subset_isClopen (hOmegaSpec.1.preimage hContinuous8) ⟨x₀, hx₀, hASpec⟩
  have hmono := hCombinedEstimate6 k d Q A Ω ⟨0, hk⟩ hOmegaSpec
  obtain ⟨A', hA'⟩ := hLemma (Good k (d + 2)) X A yLift hContinuous8
  have hEvContMem : ∀ σ, U.IsMeromorphicPuncturedDisk σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (yLift ∘ σ) s ∧ (yLift ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨hContinuous8.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, hModelEq, hcusp, hψ, -⟩ := hModelAux8 σ hσ
    rw [unique_asymptotic_coefficient ha hψ]
    exact (hA' σ).1 _ (hmono (yLift ∘ σ) N e u (hEvContMem σ hσ) hModelEq hcusp).1
  · obtain ⟨N, e, u, hModelEq, hcusp, -, hθ⟩ := hModelAux8 σ hσ
    have hiff : (e = 0 ∧ (u 0).MatchedGenerated) ↔ a = 0 :=
      hθ.symm.trans ⟨fun h0 => unique_asymptotic_coefficient ha h0, fun h => h ▸ ha⟩
    have hMonoStep := (hA' σ).2 _ (hmono (yLift ∘ σ) N e u (hEvContMem σ hσ) hModelEq hcusp).2
    rwa [hiff] at hMonoStep

end ArithmeticCore.MilnorWood2.RootMonodromy
