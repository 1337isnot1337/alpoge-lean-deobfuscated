/- Reading edition
Shows that partition elements from a refining sequence of maps on a uniform finite
variable all lie in a single flat subcone.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.A.AntitoneStepListSubcone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.StepPathGramFormula

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

theorem exists_flat_subcone_of_refining {Γ : Type} [Fintype Γ] {Θ : Type} (X : SampleDomain → Γ) (hX : Uniform2 X) (g : ℕ → Γ → Θ)
    (hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b) :
    ∃ 𝒦 : Set w.A.M.F, FlatSubcone 𝒦 ∧ ∀ i, partitionValue w.A.toEquivariantModel (fun o => g i (X o)) ∈ 𝒦 := by
  obtain ⟨I, hI⟩ := hX.1
  set Y : ℕ → ConfigPartition CoordSlot := fun i => Setoid.ker fun o => g i (X o) with hY
  have hon : ∀ i, (Y i).DependsOnlyOn I := by
    intro i
    rw [ConfigPartition.DependsOnlyOn, Setoid.le_def]
    intro ω ω' h
    show g i (X ω) = g i (X ω')
    congr 1
    exact hI fun m hm => congrFun h ⟨m, hm⟩
  have anti : Antitone Y := by
    intro i j hij
    rw [Setoid.le_def]
    intro ω ω' h
    exact hg i j hij _ _ h
  have : Finite (Setoid Γ) :=
    Finite.of_injective (fun s : Setoid Γ => s.r) fun a b h => by cases a; cases b; cases h; rfl
  have hfin : (Set.range Y).Finite := by
    refine (Set.finite_range fun s : Setoid Γ => Setoid.comap X s).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Setoid.ker (g i), Setoid.ext fun a b => Iff.rfl⟩
  obtain ⟨m, hm⟩ := hfin.exists_minimal (Set.range_nonempty Y)
  obtain ⟨n, hn⟩ := hm.prop
  have hYEventuallyConst : ∀ i, n ≤ i → Y i = Y n := fun i hi =>
    le_antisymm (anti hi) (hn ▸ hm.2 ⟨i, rfl⟩ (hn ▸ anti hi))
  obtain ⟨𝒦, hKSpec, hmem⟩ := exists_flat_subcone_of_antitone w.A.toEquivariantModel hon anti hYEventuallyConst
  exact ⟨𝒦, hKSpec, fun i => hmem i⟩

end ZetaTheory.GradedFlag.StepPathGramFormula
