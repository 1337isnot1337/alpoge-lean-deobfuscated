/- Reading edition
Combines bad reduction estimates with arithmetic height bounds to control top form
multiplier degrees after field extension and relative Faltings heights.
-/

import P.Arithmetic.A.AckermannPointsAndHeightBounds
import P.AdditionalResults.A.AbelianEnumerationCorollaryTransfer
import P.AdditionalResults.A.AckermannBoundsForAbelianVarieties

namespace NumberFieldHeights4

open NumberField Module AbelianVariety2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Neron2 CategoryTheory AlgebraicGeometry

def AbelianVariety2.toHeightModel2 {K : Type} [Field K] (A : AbelianVariety2 K) : ArithmeticCore.AbelianHeights2.AbelianVariety2 K :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

def RegularTopFormHeightBound (c : ℕ → ℕ → ℕ) (p : ∀ (K : Type) [Field K] [NumberField K] (A : ArithmeticCore.AbelianHeights2.AbelianVariety2 K),
    ArithmeticCore.AbelianHeights2.ImportedTopFormModel K A.functionField2 A.dim → ℝ → Prop) : Prop :=
  forallGroupLevels c fun {K _ A} P q C => A.dim2 ≠ 0 → IsDense (maps2 P) →
    ∀ m : ArithmeticCore.AbelianHeights2.ImportedTopFormModel K A.toHeightModel2.functionField2 A.toHeightModel2.dim, m.Regular2 →
      ∃ H ≤ C * (1 + Real.log |(discr K : ℝ)|) * q, p K A.toHeightModel2 m H

theorem AbelianVariety2.GoodReduction3.toHeightModel2 {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {w} (h : A.GoodReduction3 w) :
    A.toHeightModel2.HasGoodReductionAt2 w := fun γ hγ ⟨p, _, e, a, b⟩ n P hn o =>
  Additive.toMul.injective (Over.OverMorphism.ext
    ((((cmFieldPropertiesProof.1 K).2 A).2.1 w).1 h p e { γ with commutes' := hγ } n P.toMul a b hn o))

theorem height_bound_of_bad_reduction_bound {c : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} {p} (badLocus : BadReductionHeightBound c) (h : ConductorHeightBoundShape C p)
    {c' : ℕ → ℕ → ℕ} (e : ∀ g d, c' g d = (g + 1 + C g 0 d) * c g d) : RegularTopFormHeightBound c' p := by
  obtain rfl : c' = _ := funext₂ e
  intro K _ A m X P q hq g₀ dense f hf
  obtain ⟨S, good, sum⟩ := badLocus K A m X P q hq g₀ dense
  refine ⟨_, ?_, h 0 K A.toHeightModel2 S (fun w hw => (good w hw).toHeightModel2) f hf⟩
  change (A.dim2 / 2 + _ : ℝ) * _ + C A.dim2 0 _ ≤ _
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self (add_nonneg s₀ D₀) d₁
  have low := div_nonneg (add_nonneg s₀ D₀) (zero_le_one.trans d₁)
  push_cast
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize ∑ w ∈ S, Real.log _ = s at s₀ sum le
  generalize Real.log _ = D at D₀ le
  have g₁ := Nat.cast_nonneg (α := ℝ) A.dim2
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.dim2 0 (finrank ℚ K))
  have key : 1 + t ≤ (1 + D) * (c A.dim2 (finrank ℚ K) * q) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (add_nonneg (add_nonneg g₁ zero_le_one) C₀)]

def degreeBound21 (g d : ℕ) : ℕ := (g + 1 + _root_.ack 28 (g + d + 5)) * _root_.ack 9 (g + d + 5)

def StableMultiplierDegreeBound : Prop := RegularTopFormHeightBound degreeBound21 fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : ArithmeticCore.AbelianHeights2.AbelianVariety2 L') [Algebra A.functionField2 A'.functionField2],
    ArithmeticCore.AbelianHeights2.IsCompositum2 (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.functionField2 A'.functionField2) →
      ∀ 𝒩 : ImportedSmoothModel A' (𝓞 L'), 𝒩.IsNeron2 ∨ IsProper 𝒩.hom →
        DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 L' A'.functionField2)) H

def RelativeFaltingsHeightBound : Prop :=
  RegularTopFormHeightBound degreeBound21 fun K _ _ _ m H => m.relFaltingsHeight2 ≤ ((finrank ℚ K * H : ℝ) : EReal)

theorem ExplicitAbelianHeightBounds.bounded_images_form_sublattice (h : ExplicitAbelianHeightBounds) : StableMultiplierDegreeBound ∧ RelativeFaltingsHeightBound :=
  ⟨height_bound_of_bad_reduction_bound h.2.2.1 ArithmeticCore.Effective.DualAssembly.importedStableNeronHeightBound fun _ _ => by rw [degreeBound21, add_zero],
    height_bound_of_bad_reduction_bound h.2.2.1 ArithmeticCore.Effective.DualAssembly.height_bound_ack fun _ _ => by rw [degreeBound21, add_zero]⟩

end NumberFieldHeights4
