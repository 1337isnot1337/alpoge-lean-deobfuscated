/- Reading edition
Shows that when scale parameters grow and their squares are dominated by logarithms of the
base sequence, the product tends to infinity and suitable scale data exists.
-/

module
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
import P.Auxiliary.B.BoxDefectAsymptoticSuperadditivity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem tendsto_lam_mul_log {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hLamLowerBound : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have pos : (0 : ℝ) < max c 1 := lt_max_of_lt_right one_pos
  refine tendsto_atTop_mono' 𝒰 ?_ ((tendsto_natCast_atTop_atTop.comp hLamLowerBound).atTop_div_const pos)
  filter_upwards [hc, hLamLowerBound.eventually_ge_atTop 1] with J hIndexJ h1
  have one : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have sq : (lam J : ℝ) ^ 2 ≤ max c 1 * Real.log (u J) :=
    hIndexJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _))
  rw [Function.comp_apply, div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left sq (by positivity : (0 : ℝ) ≤ lam J)]

theorem coneLimitData_nonempty (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hLamLowerBound : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.ConeLimitData 𝒰 u lam) := by
  let σ : UltrafilterScale := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_lam_mul_log hLamLowerBound hu⟩
  have hl : StageRepresentative.AdmissibleScale σ lam := ⟨hLamLowerBound, hu.imp fun c hc => hc.mono fun J hIndexJ =>
    (show (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J)) by
      nlinarith [mul_le_mul_of_nonneg_left hIndexJ (Nat.cast_nonneg (lam J) : (0 : ℝ) ≤ lam J)])⟩
  obtain ⟨stageRep⟩ := (StageRepresentative.rankStructure d σ).exists_realization4
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ : ∃ (N : Type) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraLimit σ.𝒰 (fun _ => A.M.Sub Unit) N) :=
    CompleteValuedLattice.exists_ultraproduct_of_bdd σ.𝒰 _ 1 fun _ => A.mass.le
  obtain ⟨a, ha⟩ := StageRepresentative.exists_lifted_group_action stageRep
  obtain ⟨mv, hMv⟩ := a.exists_isometry_action_hom
  have hIter : ∀ (g : ℕ → finiteRenamingGroup CoordSlot) (c : ℕ) (y : ℕ → A.M.F), A.UniformlyBounded lam c y → ∀ n,
      (StageRepresentative.stageFactor stageRep 𝔘).nu2 (StageRepresentative.weightLevelSet 𝔘 lam fun J => A.toEquivariantModel.modularAction (g J) (y J)) =
          a.actOnChains g ((StageRepresentative.stageFactor stageRep 𝔘).nu2 (StageRepresentative.weightLevelSet 𝔘 lam y)) ∧
        (StageRepresentative.stageFactor stageRep 𝔘).b (StageRepresentative.weightLevelSet 𝔘 lam fun J => A.toEquivariantModel.modularAction (g J) (y J)) (a.actOnChains g n) =
          (StageRepresentative.stageFactor stageRep 𝔘).b (StageRepresentative.weightLevelSet 𝔘 lam y) n := by
    intro g c y hy n
    obtain ⟨γ₀, γ, hGamma, hGammaAux, -, hnb⟩ := StageRepresentative.exists_equivariant_renaming_isometry stageRep 𝔘 a ha g
    have e : StageRepresentative.weightLevelSet 𝔘 lam (fun J => A.toEquivariantModel.modularAction (g J) (y J)) = γ (StageRepresentative.weightLevelSet 𝔘 lam y) := by
      ext β
      rw [StageRepresentative.scaled_ultralimit_action_step 𝔘 hl hy g hGamma β, hGammaAux]
    rw [e]
    exact hnb _ n
  exact ⟨{
    𝔏 := 𝔏
    v := StageRepresentative.stageFactor stageRep 𝔘
    cls := StageRepresentative.weightLevelSet 𝔘 lam
    mv := mv
    map_mem_base := fun g n hn => (congrArg (· ∈ (StageRepresentative.stageFactor stageRep 𝔘).B) (hMv g n)).mpr (StageRepresentative.renaming_mem_closure_points stageRep a ha g hn)
    volumeCompat := fun g n => (congrArg (StageRepresentative.stageFactor stageRep 𝔘).volume3 (hMv g n)).trans (a.volume3 g n.pt.2)
    modularAction_unit := fun g => (hMv g _).trans (a.actOnChains_origin g)
    tendsto_scaled_inner2 := fun _ _ _ hy hz => StageRepresentative.tendsto_scaled_inner2 𝔘 hl hy hz
    tendsto_scaled_degree := fun _ _ hy => StageRepresentative.tendsto_scaled_degree 𝔘 hl hy
    scaled_ultralimit_add := fun _ _ _ hy hz => StageRepresentative.scaled_ultralimit_add 𝔘 hl hy hz
    tendsto_scaled_dist_smul := fun _ _ _ ξ hy hz => StageRepresentative.tendsto_scaled_dist_smul 𝔘 hl hy hz ξ
    nu_action := fun c y g hy => (hIter g c y hy ImportedChain.o).1.trans (hMv g _).symm
    pairing_action_invariant := fun c y g n hy => (congrArg ((StageRepresentative.stageFactor stageRep 𝔘).b _) (hMv g n)).trans (hIter g c y hy n).2
    logLimit := fun _ _ _ _ _ x _ h hx => by
      have hx' : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 _) :=
        hx.congr' (hl.ne_zero_of_ne_zero.mono fun J hIndexJ => (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hIndexJ)).symm)
      refine (StageRepresentative.tendsto_laurentVolumeCorrection stageRep 𝔘 hl h hx').congr fun J => ?_
      exact (show _ / (_ * (_ * _)) = _ by ring)
    kappaBound := fun _ _ _ κ hy hz h n hn h0 =>
      StageRepresentative.stageFactor_add_lower_bound_of_mem stageRep 𝔘 hl hy hz (h.mono fun J hIndexJ => hIndexJ.trans_eq (by change _ = κ * (_ * (_ * _)); ring)) n hn h0 }⟩

end DegreeTheory
end AuxiliaryTheory
