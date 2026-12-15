/- Reading edition
Combines scaling, continuity, integer step, estimate, fixing, approximation and matched
generation inputs to establish the local monodromy statement for marked branch data near a
base parameter.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Filter Topology Complex

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open Monodromy RootMonodromy

theorem local_monodromy_assembly_holds : LocalTrivialMonodromyStep := by
  intro hAssembled hScale continuous_all hIntegerSteps hExistsEstimate hFixing hApprox hMatchedGen k d n Q A Ω v hR u₀ hAux
  obtain ⟨η, L, a, β, hEstimate⟩ := hExistsEstimate k (d + 2) n u₀ Q.pos
  obtain ⟨O₁, hCols, hcols⟩ := hApprox k d n Q _ L a β hEstimate
  obtain ⟨O₂, hMatched, hclosed⟩ := hMatchedGen k d n Q _ L a β hEstimate
  have hScaleCont : Continuous fun w : ℂ × MarkedPlanePresentation k (d + 2) n => w.2.scale_transfer_props w.1 :=
    continuousOn_univ.1 (hScale k (d + 2) n).1.continuousOn
  have hExpNeZero : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (u₀.scale_transfer_props (exp (η * I))).MatchedGenerated :=
    (((hScale k (d + 2) n).2 u₀ _).2.2.1 hExpNeZero).1.2 hAux
  refine ⟨(fun u : MarkedPlanePresentation k (d + 2) n => u.scale_transfer_props (exp (η * I))) ⁻¹' (O₁ ∩ O₂), ?_, ?_⟩
  · exact ((hScaleCont.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds
      (inter_mem hCols hMatched)
  intro x g hx0 hX hLift
  obtain ⟨γ, hγ, hπ, hPath⟩ := hLift
  have hPiCont : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact hPiCont.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, hPath, A.principal.inv]
  let H : ℝ × ℝ → AdmissibleParameters2 k (d + 2) n := fun p =>
    ⟨(x p.1).1.scale_transfer_props (exp (η * p.2 * I)),
      (((hScale k (d + 2) n).2 (x p.1).1 _).2.2.1 (exp_ne_zero _)).2.1.2 (x p.1).2⟩
  have hHCont : Continuous H := by
    refine Continuous.subtype_mk (hScaleCont.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have hHZero : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((hScale k (d + 2) n).2 (x θ).1 1).1
  have hHPeriodic : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → AdmissibleParameters2 k (d + 2) n := fun θ => H (θ, 1)
  have hXCont : Continuous x' := hHCont.comp (Continuous.prodMk continuous_id continuous_const)
  have hXFst : ∀ θ, (x' θ).1 = (x θ).1.scale_transfer_props (exp (η * I)) := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have hPathX : hasLiftWithMonodromy A x' g :=
    (hAssembled.hLocalInput7 (AdmissibleParameters2 k (d + 2) n) A g).2 H hHCont hHPeriodic (hHZero ▸ ⟨γ, hγ, hπ, hPath⟩)
  have hXMem : x' 0 ∈ Ω := by
    have hc : Continuous fun t : ℝ => H (0, t) := hHCont.comp (Continuous.prodMk continuous_const continuous_id)
    rcases isClopen_iff.1 (hR.1.preimage hc) with h | h
    · have : (0 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by
        show H (0, 0) ∈ Ω
        rw [show H (0, 0) = x 0 from congrFun hHZero 0]; exact hx0
      rw [h] at this; exact this.elim
    · show H (0, 1) ∈ Ω
      have : (1 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by rw [h]; exact mem_univ _
      exact this
  have hmem : ∀ θ, (x' θ).1 ∈ O₁ ∩ O₂ := fun θ => by rw [hXFst]; exact hX θ
  have hContinuousComp : Continuous (Q.all ∘ x') := (continuous_all k d n Q).1.comp hXCont
  obtain ⟨φ, hφ⟩ := ((hAssembled.hOrderData _ _ Q.R'.K Q.R'.cocycle).1 _ hContinuousComp).1.exists
  rw [(hR.2 x' φ g hXCont hXMem hφ hPathX).1]
  obtain ⟨col, hCol⟩ := (hcols (x' 0) (hmem 0).1).1
  have hfix := hFixing _ Q.R' (Q.all ∘ x') L a col φ hEstimate.1.1 hContinuousComp
    (fun θ => (hcols (x' θ) (hmem θ).1).1) hCol hφ
  have hFix : IsLabelingIsomorphism φ (Q.ε' (x' 0)) (Q.ε' (x' 0)) := by
    have h := (hIntegerSteps k d n Q).2 x' φ hXCont hφ
    have h2 : x' (2 * Real.pi) = x' 0 := hHPeriodic 1
    rwa [h2] at h
  exact hAssembled.monodromy_package_assembled.flat (d + n) (Fin k) (Q.ε' (x' 0)) φ col hFix fun i =>
    ⟨(hfix (col i)).2, fun w => (hclosed (x' 0) (hmem 0).2 col hCol).1 hnorm i w⟩

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
