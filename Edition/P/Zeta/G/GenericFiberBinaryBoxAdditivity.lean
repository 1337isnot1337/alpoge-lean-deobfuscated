/- Reading edition
Proves that for two integer-step filtration families fixed by jointly nondegenerate
variables, the chart-glued generic fiber of their pointwise box sum lies within distance
10k of the box sum of their generic fibers.
-/

module

public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.G.GradedDataGroupEquivariance
public import P.Zeta.G.GenericFiberAdditivityBound
public import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ChartLift2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open TransferCertificate Locality

variable {w : ZeroEstimates.Setup2}

theorem dist_genericFiber_box_le {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt) {A : SampleDomain → Γ} {X : SampleDomain → Δ} (hAIdentity : Uniform2 (pair2 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (hy' : ∀ v, LocalModels.IsIntegerStep (y' v) R')
    (hs : ∀ v, LocalModels.IsIntegerStep (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, Invariant2 A (y v)) (hX : ∀ v, Invariant2 X (y' v)) :
    dist ((gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) y R hy).supportFiltration.eval2
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) y' R' hy').supportFiltration.eval2
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h
    have h3 := hCoeffBound15.1
    rw [h.1, h.2] at h3
    simp at h3
  obtain ⟨J, hJSpec⟩ := hAIdentity.1
  have hADependsOnJ : DependsOn A (J : Set CoordSlot) := by
    intro ω ω' h
    exact congrArg Prod.fst (hJSpec h)
  have hXDependsOnJ : DependsOn X (J : Set CoordSlot) := by
    intro ω ω' h
    exact congrArg Prod.snd (hJSpec h)
  obtain ⟨g₀, I', hDisj, hex⟩ := exists_involutive_swap_disjoint J J
  have hRenamedXDependsOnIPrime : DependsOn (rename2 g₀ X) (I' : Set CoordSlot) := by
    have h := hex.depends_on_rename (J := ∅) (by simp) (Z := X) (by simpa using hXDependsOnJ)
    simpa using h
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 hDisj).1.symm
  have hANondegenerate : Uniform2 A := Locality.nondegenerate_fst_of_pair hAIdentity
  have hUY : Uniform2 (rename2 g₀ X) := (Locality.nondegenerate_snd_of_pair hAIdentity).rename2 g₀
  have hPairNondegenerate : Uniform2 (pair2 A (rename2 g₀ X)) := nondegenerate_pair_iff.2 ⟨hANondegenerate, hUY, indep_of_disjoint_supports hADependsOnJ hRenamedXDependsOnIPrime hdisj⟩
  obtain ⟨g, hgA, hGSpec⟩ := conj_pair hAIdentity.1 hPairNondegenerate.1 (same_law_of_nondegenerate hAIdentity hPairNondegenerate)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, Invariant2 (rename2 g₀ X) (g • y' v) := fun v => by
    rw [← hGSpec]
    exact (hX v).smul g
  have hint : ∀ v, LocalModels.IsIntegerStep (g • y v) R := fun v => EffectiveMixedShimuraModelForm.FiltrationApproximation.isIntegerStep_modularAction (hy v) g
  have hint' : ∀ v, LocalModels.IsIntegerStep (g • y' v) R' := fun v => EffectiveMixedShimuraModelForm.FiltrationApproximation.isIntegerStep_modularAction (hy' v) g
  have hints : ∀ v, LocalModels.IsIntegerStep (g • (y v ⊞₂ y' v)) (R + R') := fun v => EffectiveMixedShimuraModelForm.FiltrationApproximation.isIntegerStep_modularAction (hs v) g
  have hSmulSum : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toEquivariantModel.actOn_add g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, LocalModels.IsIntegerStep (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← hSmulSum v]
    exact hints v
  have key := GenericFiberAdditivity.dist_genericFiber_add_le hν hCoeffBound15 hPairNondegenerate (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix hADependsOnJ hRenamedXDependsOnIPrime hdisj
  have hShiftedStep : ∀ (u₁ secondVolume : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, LocalModels.IsIntegerStep (u₁ v) S)
      (h₂ : ∀ v, LocalModels.IsIntegerStep (secondVolume v) S), u₁ = secondVolume →
      (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) u₁ S h₁).supportFiltration.eval2
          ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) secondVolume S h₂).supportFiltration.eval2
          ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ secondVolume S h₁ h₂ e
    subst e
    rfl
  have hNuPair2 := GradedDataEquivariance.gradedData_genericFiber_smul (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v))
    (pairwise_chart_det_ne_zero hν) g (fun v => y v ⊞₂ y' v) (R + R') hs hints hp
  have E2 := GradedDataEquivariance.gradedData_genericFiber_smul (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v))
    (pairwise_chart_det_ne_zero hν) g y' R' hy' hint' hp
  have hNuPair := GradedDataEquivariance.gradedData_genericFiber_smul (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v))
    (pairwise_chart_det_ne_zero hν) g y R hy hint hp
  have L1 := hShiftedStep (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (hSmulSum v).symm)
  have hYShiftedStep := hShiftedStep (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans hNuPair2, E2, hYShiftedStep.symm.trans hNuPair] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toEquivariantModel.actOn_add g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end ZetaTheory.ChartLift2
