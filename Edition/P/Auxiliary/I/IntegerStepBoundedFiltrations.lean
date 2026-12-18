/- Reading edition
Links IsIntegerStep to SupportedIn and sums ∫ χ (z.step a) on Ioc (-r) r when χ ⊥ = χ ⊤
= 0. Proves UniformlyBounded closure under enlargement, ⊞₂, coordinate renamings, and
const, shows ((lam J)⁻¹ • y J).SupportedIn c, and computes (n⁻¹ • y).step for n ≠ 0.
-/

module

public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
public import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace LocalModels.IsIntegerStep
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z : M.F} {r r' : ℕ}

theorem bounded2 (h : IsIntegerStep z r) : z.SupportedIn r where
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r : ℤ) : ℝ) < a by exact_mod_cast ha)

theorem of_bounded (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.SupportedIn r) : IsIntegerStep z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩

theorem of_le2 (h : IsIntegerStep z r) (le : r ≤ r') : IsIntegerStep z r' := of_bounded h.1 (h.bounded2.mono (Nat.cast_le.2 le))

theorem integral_eq_sum (h : IsIntegerStep z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using (grid_bounded_one_iff_integer_step.2 h).integral_eq_sum one_pos χ h₀ h₁ (r := r) (by simp)

theorem box3 {y : M.F} (hy : IsIntegerStep y r) (hz : IsIntegerStep z r') : IsIntegerStep (y ⊞₂ z) (r + r') :=
  grid_bounded_one_iff_integer_step.1 (Nat.cast_add (R := ℝ) r r' ▸ (grid_bounded_one_iff_integer_step.2 hy).box one_pos (grid_bounded_one_iff_integer_step.2 hz))
end LocalModels.IsIntegerStep

namespace ArithmeticModel.UniformlyBounded
variable {A : ArithmeticModel} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem of_le2 (h : A.UniformlyBounded lam c y) (le : c ≤ c') : A.UniformlyBounded lam c' y :=
  fun J => ⟨(h J).1, (h J).2.of_le2 (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.UniformlyBounded lam c y) (hz : A.UniformlyBounded lam c' z) : A.UniformlyBounded lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.box3 (hz J).2⟩

theorem actOn (hy : A.UniformlyBounded lam c y) (g : ℕ → finiteRenamingGroup CoordSlot) : A.UniformlyBounded lam c fun J => A.toEquivariantModel.actOn (g J) (y J) :=
  fun J => ⟨(hy J).1.actOn _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (SubmoduleModel.Hom.app_top _), (congrArg _ (hy J).2.2.2).trans (SubmoduleModel.Hom.app_bot _)⟩

theorem const (A : ArithmeticModel) (lam : ℕ → ℕ) : A.UniformlyBounded lam 1 fun J => Filtration2.const (lam J) := fun J => by
  refine ⟨by simpa only [Filtration2.zero_translate] using isFiniteBasic.zero_filtration.translate2 (lam J), .of_bounded (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [Filtration2.step_const, this]
  · exact fun a ha => Filtration2.step_const_of_le (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => Filtration2.step_const_of_lt (by simpa using ha)

theorem bounded2 (h : A.UniformlyBounded lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).SupportedIn c := by
  refine ((h J).2.bounded2.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end ArithmeticModel.UniformlyBounded

theorem Filtration2.step_inv_smul {L : Type*} [CompleteValuedLattice L] {n : ℕ} (hn : n ≠ 0) (y : Filtration2 L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [Filtration2.smul_step_of_ne_zero (by simpa using hn)]
  simp

end AuxiliaryTheory
