import RationalAbc.LocalEstimate.SectionShift

/-!
# Price of a shifted section

At each tolerance take the cheapest admissible approximation, charging
the finite generator's degree divided by pᶠ. The supremum over tolerances
is an extended nonnegative real. Pullback multiplies the finite charge
by p. In the other direction we can use the very same generator one
stage later, which divides its normalized price by p. These bounds
match even for sections with infinite price.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open scoped ENNReal
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SectionModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {M : ValuedSpace.{0} K} {L : Type} [CompleteValuedLattice L] {C : Type}
  (D : SectionModel p M L C) (charge : C → ℝ)

-- Project 11 · P.M57330 · lines 29–30
def price (x : L) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (c : C)
    (_ : ApproximatedAt p D.sample (fun s => D.read s x) f c ε),
      ENNReal.ofReal (charge c / (p : ℝ) ^ f)

-- Project 11 · P.M75643 · lines 118–128, within one completion
theorem price_le {x y : L} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f c, ApproximatedAt p D.sample (fun s => D.read s x) f c ε →
      ∃ g d, ApproximatedAt p D.sample (fun s => D.read s y) g d ε ∧
        a * (charge d / (p : ℝ) ^ g) ≤ b * (charge c / (p : ℝ) ^ f)) :
    a * D.price charge y ≤ b * D.price charge x := by
  simp only [price, ENNReal.mul_iSup,
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f c => le_iInf fun hx => ?_
  obtain ⟨g, d, hy, le⟩ := h ε f c hx
  refine iInf₂_le_of_le g d (iInf_le_of_le hy ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

-- Project 11 · P.M14359 · lines 92–98
theorem price_shift (pull : ∀ c, charge (D.pull c) = (p : ℝ) * charge c) (x : L) :
    D.price charge (D.shift.1 x) = (p : ℝ≥0∞) * D.price charge x := by
  have nz := (Fact.out : p.Prime).ne_zero
  rw [← one_mul (D.price charge (D.shift.1 x)), ← Nat.cast_one]
  refine le_antisymm (D.price_le charge one_ne_zero nz fun ε f c h =>
    ⟨f, D.pull c, D.pull_approx (fun s => D.read_shift s x) h, ?_⟩)
    (D.price_le charge nz one_ne_zero fun ε f c h =>
      ⟨f + 1, c, D.next_approx (fun s => D.read_shift s x) h, ?_⟩)
  · rw [pull, Nat.cast_one, one_mul, mul_div_assoc]
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 nz
    rw [Nat.cast_one, one_mul, pow_succ]
    exact le_of_eq (by field_simp)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SectionModel
