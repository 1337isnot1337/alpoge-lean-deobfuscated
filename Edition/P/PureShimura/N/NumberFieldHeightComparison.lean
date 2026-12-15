/- Reading edition
Relates projective heights of number field points to logarithmic Weil heights, proves a
discriminant term is nonnegative, and derives a height condition for theta coordinates.
-/

import P.PureShimura.T.ThetaHeightBoundStatementInterfaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.SizeAtMost2
open Matrix MvPolynomial Filter Topology PureShimura2.H
open Siegel2.F (AlgNumbers embed2)
open MixedShimura2 (IsAlgebraicUltralimit)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2)
open Module (finrank)
variable (h0 : MixedShimura2.Special2.GlobalSections2) {k : ComplexSubfield} [NumberField k]
theorem discriminantTerm_nonneg (k : ComplexSubfield) [NumberField k] : 0 ≤ logRootDiscriminant2 k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
include h0
theorem projectiveHeight_mul_finrank {κ : Type} [Fintype κ] {w : κ → k} (n : w ≠ 0) : projectiveHeight (fun i => (w i : ℂ)) * finrank ℚ k = Height.logHeight w := by
  have d : (finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [((h0.1 κ fun i => (w i : ℂ)).1 (Height.logHeight w / finrank ℚ k)
    ⟨k, ‹_›, w, 1, one_ne_zero, n, fun i => (one_mul _).symm, (div_mul_cancel₀ _ d).symm⟩).1, div_mul_cancel₀ _ d]
theorem logHeight_div_finrank_le_projectiveHeight {κ : Type} [Fintype κ] {w : κ → k} {c : κ} (e : w c = 1) (b : κ) :
    Height.logHeight₁ (w b) / finrank ℚ k ≤ projectiveHeight fun i => (w i : ℂ) := by
  have d : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  rw [div_le_iff₀ d, projectiveHeight_mul_finrank h0 (fun z => one_ne_zero (e.symm.trans (congrFun z c))), Height.logHeight₁_eq_logHeight, ← e]
  exact le_of_eq_of_le (congrArg _ (funext fun i => by fin_cases i <;> rfl)) (Height.logHeight_comp_le ![b, c] w)
theorem exists_integral_monic_minpoly_lift (hCombined3 : ThetaMatrixArithmetic.IntegralScalingHeightBound) {D : Datum2} {C : D.ThetaFamilyData} {y : Vec2 D.n ℝ} (h : C.Support2 k y) {c₁ : Fin (C.r 3)} (n : C.θ 3 y c₁ ≠ 0) {η : ℝ}
    (hEtaNonneg12 : 0 ≤ η) (b : projectiveHeight (embed2 (C.θ 3) c₁ y) * finrank ℚ k ≤ η) : C.HasIntegralHeightBound k y η := by
  obtain ⟨w, hw⟩ : ∃ w : Fin (C.r 3) → k, embed2 (C.θ 3) c₁ y = fun i => (w i : ℂ) := ⟨fun i => ⟨_, h.2.2.2 i c₁⟩, rfl⟩
  have hwNeZero : w ≠ 0 := fun z => div_ne_zero n n ((congrFun hw c₁).trans (by rw [z]; rfl))
  obtain ⟨s, s0, hs⟩ := hCombined3 k _ w hwNeZero
  rw [hw, projectiveHeight_mul_finrank h0 hwNeZero] at b
  refine ⟨hEtaNonneg12, s / C.θ 3 y c₁, div_ne_zero (fun z => s0 (Subtype.ext z)) n, fun i => ?_⟩
  have e : s / C.θ 3 y c₁ * C.θ 3 y i = algebraMap k ℂ (s * w i) := by
    rw [map_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact congrArg _ (congrFun hw i)
  rw [e]
  exact ⟨(s * w i).2, map_isIntegral_int _ (hs i).1, fun σ => ((hs i).2 (σ.toRingHom.comp (algebraMap k ℂ))).trans (Real.exp_le_exp.2 b)⟩

end PureShimura2.Z.SizeAtMost2
