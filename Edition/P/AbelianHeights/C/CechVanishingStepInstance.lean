/- Reading edition
Obtains the Čech vanishing step directly from the previously established explicit
inequalities package.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.U.UniformSyzygyFromLifts

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

theorem cech_vanishing_step_holds : CechVanishingStep := WittVectors2.uniform_syzygy_of_transcendence_construction

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
