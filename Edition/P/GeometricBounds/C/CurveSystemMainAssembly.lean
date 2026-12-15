/- Reading edition
Assembles eight component hypotheses including transport monodromy properties to prove the
main curve-system conclusion for a parametrized family over an open domain around a base
point.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Complex

namespace ArithmeticCore.MilnorWood2.RootMonodromy

theorem assemble_curve_system_main : MatchedTrivialityStep := by
  intro hBase hThetaType hScale hReduce hMain hExistsEstimate hColumns hData k d Q A Ω v hR u₀ hAux
  obtain ⟨η, L, a, β, hEstimate⟩ := hExistsEstimate k (d + 2) u₀ Q.pos
  obtain ⟨-, O', hOProp, hcols⟩ := hColumns k d Q _ L a β hEstimate
  have hActionCont : Continuous fun w : ℂ × WeightedPlaneAndMonicCoefficients k (d + 2) => WeightedPlaneAndMonicCoefficients.scale_transfer_props w.1 w.2 :=
    continuous_iff_continuousAt.2 fun w => ((hScale k (d + 2)).1 w (mem_univ _)).continuousAt
  have hExpNe : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (WeightedPlaneAndMonicCoefficients.scale_transfer_props (exp (η * I)) u₀).MatchedGenerated :=
    (((hScale k (d + 2)).2 u₀ _).2.2.2.1 hExpNe).2.1.2 hAux
  refine ⟨(fun u => WeightedPlaneAndMonicCoefficients.scale_transfer_props (exp (η * I)) u) ⁻¹' O', ?_, ?_⟩
  · exact ((hActionCont.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds hOProp
  intro x g hx0 hX hLift
  obtain ⟨γ, hγ, hπ, hPath⟩ := hLift
  have hPiCont : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact hPiCont.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, hPath, A.principal.inv]
  let H : ℝ × ℝ → Good k (d + 2) := fun p =>
    ⟨WeightedPlaneAndMonicCoefficients.scale_transfer_props (exp (η * p.2 * I)) (x p.1).1,
      (((hScale k (d + 2)).2 (x p.1).1 _).2.2.2.1 (exp_ne_zero _)).2.2.2 (x p.1).2⟩
  have hHCont : Continuous H := by
    refine Continuous.subtype_mk (hActionCont.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have hHZero : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((hScale k (d + 2)).2 (x θ).1 1).1
  have hHPeriodic : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → Good k (d + 2) := fun θ => H (θ, 1)
  have hXCont : Continuous x' := hHCont.comp (Continuous.prodMk continuous_id continuous_const)
  have hXShift : ∀ θ, (x' θ).1 = WeightedPlaneAndMonicCoefficients.scale_transfer_props (exp (η * I)) (x θ).1 := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have hRot : hasLiftWithMonodromy A x' g :=
    (hReduce (Good k (d + 2)) A g).2 H hHCont hHPeriodic (hHZero ▸ ⟨γ, hγ, hπ, hPath⟩)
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
  have hmem : ∀ θ, (x' θ).1 ∈ O' := fun θ => by rw [hXShift]; exact hX θ
  have hContDot : Continuous fun θ => (x' θ).degreeSteps :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp hXCont)) _
  obtain ⟨φ, hφ⟩ := ((hThetaType _ _ Q.R.K Q.R.cocycle).1 _ hContDot).1.exists
  rw [(hR.2 x' φ g hXCont hXMem hφ hRot).1]
  obtain ⟨col, hColMem, hColSpec⟩ := hcols (x' 0) (hmem 0)
  have hfix := hData k (d + 2) Q.R x' L a col φ hEstimate.1 hXCont
    (fun θ => ⟨_, ((hcols (x' θ) (hmem θ)).choose_spec).1⟩) hColMem hφ
  have hEpsRel : Monodromy.IsLabelingIsomorphism φ (Q.ε (x' 0)) (Q.ε (x' 0)) := by
    have h := (hMain k d Q).2 x' φ hXCont hφ
    have h2 : x' (2 * Real.pi) = x' 0 := hHPeriodic 1
    rwa [h2] at h
  refine hBase.flat d (Fin k) (Q.ε (x' 0)) φ col hEpsRel fun i => ⟨(hfix (col i)).2, ?_⟩
  exact (hColSpec (col i) ((hColMem.2 i).1)).2.2.1 (hnorm (β (col i)))

end ArithmeticCore.MilnorWood2.RootMonodromy
