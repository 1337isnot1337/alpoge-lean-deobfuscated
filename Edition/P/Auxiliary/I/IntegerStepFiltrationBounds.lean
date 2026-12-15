/- Reading edition
Shows integer-step filtrations are supported in bounded windows, reduces their integrals
to finite sums over integer points, and proves uniform bounds stable under box sums, group
actions, and constant filtrations.
-/

module

public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace LocalModels.IsIntegerStep
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z : M.F} {r r' : ℕ}

theorem bounded2 (h : IsIntegerStep z r) : z.SupportedIn r where
  low a ha := top_unique (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans h.2.2.le)
theorem of_bounded (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.SupportedIn r) : IsIntegerStep z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (by linarith)⟩
theorem of_le2 (h : IsIntegerStep z r) (le : r ≤ r') : IsIntegerStep z r' :=
  h.mono le
theorem integral_eq_sum (h : IsIntegerStep z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  have hW := h.bounded2
  simpa using integral_eq_sum_ceil_grid (f := fun a => χ (z.step a)) one_pos (r := r)
    (fun a => by simp [← h.1 a]) (fun a ha => by simp [hW.low a (by simpa using ha), h₁])
    fun a ha => by simp [hW.high a (by simpa using ha), h₀]
theorem box3 {y : M.F} (hy : IsIntegerStep y r) (hz : IsIntegerStep z r') : IsIntegerStep (y ⊞₂ z) (r + r') :=
  hy.box hz
end LocalModels.IsIntegerStep

namespace ArithmeticModel.UniformlyBounded
variable {A : ArithmeticModel} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem of_le2 (h : A.UniformlyBounded lam c y) (le : c ≤ c') : A.UniformlyBounded lam c' y :=
  fun J => ⟨(h J).1, (h J).2.of_le2 (by gcongr)⟩
theorem box (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c' z) :
    A.UniformlyBounded lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, by rw [add_mul]; exact (hy J).2.box3 (hz J).2⟩
private theorem is_integer_step_rename {w : A.M.F} {r : ℕ} (h : LocalModels.IsIntegerStep w r) (g : finiteRenamingGroup CoordSlot) :
    LocalModels.IsIntegerStep (A.toEquivariantModel.modularAction g w) r := by
  have e b := congrArg (Filtration2.step · b) (A.toEquivariantModel.actOn_zero g)
  refine ⟨fun a => by simp only [EquivariantModel.actOn_step, ← h.1 a], ?_, ?_⟩
  · simpa [EquivariantModel.actOn_step, Filtration2.zero_step, h.2.1] using e 0
  · simpa [EquivariantModel.actOn_step, Filtration2.zero_step, h.2.2] using e 1
theorem modularAction (hy : A.UniformlyBounded lam c y) (g : ℕ → finiteRenamingGroup CoordSlot) :
    A.UniformlyBounded lam c fun J => A.toEquivariantModel.modularAction (g J) (y J) :=
  fun J => ⟨(hy J).1.modularAction _, is_integer_step_rename (hy J).2 _⟩
theorem const (A : ArithmeticModel) (lam : ℕ → ℕ) : A.UniformlyBounded lam 1 fun J => Filtration2.const (lam J) := fun J =>
  ⟨by simpa [Filtration2.zero_translate] using isFiniteBasic.topPath.translate2 (A := A) (lam J : ℝ),
    by simpa [Filtration2.zero_translate] using LocalModels.IsIntegerStep.topPath.translate2 (lam J : ℤ)⟩
theorem bounded2 (h : A.UniformlyBounded lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).SupportedIn c := by
  refine ((h J).2.bounded2.smul _).mono ?_
  rcases eq_or_ne (lam J : ℝ) 0 with h0 | h0 <;> simp [h0, mul_comm (c : ℝ)]
end ArithmeticModel.UniformlyBounded

theorem Filtration2.step_inv_smul {L : Type*} [CompleteValuedLattice L] {n : ℕ} (hn : n ≠ 0) (y : Filtration2 L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  simp [Filtration2.smul_step_of_ne_zero, hn]
end AuxiliaryTheory
