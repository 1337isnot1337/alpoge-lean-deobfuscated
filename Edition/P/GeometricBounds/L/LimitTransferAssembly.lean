/- Reading edition
Combines tower refinement constants, a base data input and a limit argument to deduce a
polynomial cover statement on suitable bases.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

theorem limit_transfer_assembly : ExtendByPolynomialExhaustion := by
  intro hAux lintegral_le_of_superlevel_bounds towerRefine limit
  obtain ⟨c, hc⟩ := towerRefine
  refine ⟨c, ?_⟩
  intro n Y _ _ C a Δ φ f M hC hbase hMono hanti hf hM
  obtain ⟨B, hBCover, hBSpec11, hB⟩ := lintegral_le_of_superlevel_bounds (n + 1) Δ
  have hloc : ∀ k, ∃ F, (C.restrict2 (B k)).IsRegularAlong F ∧
      (∀ x, C.p x ∈ B k → affineGraphEquation a (C.p x) = 0 → F x = f x) ∧
      ∫⁻ x in C.p ⁻¹' B k, wt F (φ k + 2 • C.α) x ∂C.μ ≤
        c * ENNReal.ofReal (1 + Hyperbolic2.normSq2 a) * M := fun k =>
    hc n Y C a (B k) (φ k) f M hC (hB k).1 (hB k).2.1 (by rw [hbase]; exact (hB k).2.2)
      (hMono k) hf (hM k)
  choose F hContDiff5 hEqOn11 hIntegrableF2 using hloc
  have hGerm := hAux.germ (n + 1) Y C hC
  have hAlphaCont : Continuous C.α := by
    have hp : Continuous C.p := hC.cont
    refine Continuous.log (by unfold Hyperbolic2.normSq2; fun_prop) (fun x => ?_)
    have : 0 ≤ Hyperbolic2.normSq2 (C.p x) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg ‖C.p x i‖)
    linarith
  have hcont : ∀ k, ContinuousOn (φ k + 2 • C.α) C.domain4 := fun k =>
    ((hGerm.smooth ℝ (φ k) (hMono k).1).1).add (hAlphaCont.const_smul 2).continuousOn
  have hFinite : c * ENNReal.ofReal (1 + Hyperbolic2.normSq2 a) * (M : ENNReal) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (by simp)
  obtain ⟨G, ν, hν, hG, hlim, hint⟩ := limit (n + 1) Y C B (fun k => φ k + 2 • C.α) F
    (c * ENNReal.ofReal (1 + Hyperbolic2.normSq2 a) * M) hC hBCover (fun k => (hB k).1.1)
    (hBSpec11.trans hbase.symm) hcont (fun i j hij => add_le_add (hanti hij) le_rfl) hFinite
    (fun k => ⟨hContDiff5 k, hIntegrableF2 k⟩)
  refine ⟨G, hG, ?_, hint⟩
  intro x hx h0
  have hx' : C.p x ∈ ⋃ k, B k := by rw [hBSpec11, ← hbase]; exact hx
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hx'
  have hEventuallyEq : ∀ᶠ j in Filter.atTop, f x = F (ν j) x := by
    filter_upwards [Filter.eventually_ge_atTop k₀] with j hj
    exact (hEqOn11 (ν j) x (hBCover (hj.trans (hν.id_le j)) hk₀) h0).symm
  exact tendsto_nhds_unique (hlim x hx) (tendsto_const_nhds.congr' hEventuallyEq)

end ArithmeticCore.MilnorWood2.TensorValuationExtension
