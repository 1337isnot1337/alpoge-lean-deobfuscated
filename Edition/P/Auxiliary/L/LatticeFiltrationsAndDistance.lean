/- Reading edition
Defines Filtration2 L and IsFiltration for antitone left-continuous maps R to L with sup
top, inf bot, and integrable weighted tails on Ioi 0 and Iio 0. Defines shiftOverlap and
filtrationDist as sqrt of twice the r > 0 symmetrized overlap integral.
-/

module

public import P.Auxiliary.V.ValuedModularLatticesAndCompleteness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

@[ext] structure Filtration2 (L : Type*) [CompleteValuedLattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  posTailIntegrable : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  negTailIntegrable : IntegrableOn (fun a => a * (mass2 L - val (step a))) (Set.Iio 0)

structure IsFiltration {L : Type*} [CompleteValuedLattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  posTailIntegrable : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  negTailIntegrable : IntegrableOn (fun a => a * (mass2 L - val (step a))) (Set.Iio 0)

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
@[reducible] def ofIsFiltration (s : ℝ → L) (h : IsFiltration s) : Filtration2 L := ⟨s, h.anti, h.left, h.top,
    h.bot, h.posTailIntegrable, h.negTailIntegrable⟩
theorem isFiltration_step (x : Filtration2 L) : IsFiltration x.step := ⟨x.anti, x.left, x.top, x.bot,
    x.posTailIntegrable, x.negTailIntegrable⟩
def shiftOverlap (x y : Filtration2 L) (r : ℝ) : ℝ := ∫ a, ValuedLattice.rel (x.step a) (y.step (a - r))
def filtrationDist (x y : Filtration2 L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftOverlap x y r + shiftOverlap y x r))
end Filtration2

end AuxiliaryTheory
