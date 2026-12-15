/- Reading edition
Constructs a uniform points bound using a level-nine function of the context budget
together with the context capacity estimate and the supplied hypotheses.
-/

import P.UniformPoints.I.ImportedIrreducibleCoverImplication
import P.UniformPoints.E.EffectiveIrreducibleComponentCovers
set_option autoImplicit false

theorem UniformPoints2.EffectiveAlgebraicCharts.W.uniform_points_of_context_capacity : UniformPoints2.W.IrreducibleCoverFromFramework := fun hFieldInput6 =>
  ⟨fun σ => ImportedFramework.U 9 (UniformPoints2.EffectiveAlgebraicCharts.W.budget σ), UniformPoints2.EffectiveAlgebraicCharts.W.iterated_bound_le_exponential_bound, fun _ _ _ _ _ u _ l _ c => UniformPoints2.EffectiveAlgebraicCharts.W.exists_bounded_irreducible_cover hFieldInput6 u l c⟩
