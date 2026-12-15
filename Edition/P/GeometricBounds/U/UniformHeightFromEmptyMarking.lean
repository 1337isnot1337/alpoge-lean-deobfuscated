/- Reading edition
Specializes the pointed differential height bound to the empty family of marked points to
obtain the uniform differential height bound.
-/

import P.GeometricBounds.D.DifferentialHeightReductionFramework

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalGermData

theorem uniform_differential_of_empty_marking : UniformDifferentialOfEmptyMarking := by
  intro g r ε B hBPos F E _ _ _ _ _ hr A S hReduction hSProp m hm
  obtain ⟨χ', -, hle⟩ := hBPos F E hr A Fin.elim0 S hReduction (fun i => Fin.elim0 i)
    (fun w hw => by
      obtain ⟨ι, μ, O, R, hdisc, hO, hR, hBound120, hsmooth⟩ := hSProp w hw
      exact ⟨ι, μ, O, R, hdisc, hO, hR, hBound120, hsmooth, fun i => Fin.elim0 i⟩)
  intro η θ hη hθ hfin
  refine hle m hm η θ (fun v => ?_) (fun v => ?_) hfin
  · obtain ⟨⟨hneg, hBound120⟩, h0, hEtaProp⟩ := hη v
    exact ⟨⟨hneg, 0, fun _ _ => by simpa using hBound120⟩, h0, hEtaProp⟩
  · obtain ⟨⟨hneg, hBound120⟩, h0, hint⟩ := hθ v
    exact ⟨⟨hneg, 0, fun c _ => by simpa using hBound120⟩, h0, hint⟩

end ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
