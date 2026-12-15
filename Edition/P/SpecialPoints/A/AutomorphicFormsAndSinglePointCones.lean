/- Reading edition
Constructs the space of fixed-weight forms, reduces simultaneous vanishing to finitely
many tests, and characterizes single-point cones through nonzero scalar multiples.
-/

import P.SpecialPoints.F.FormsClosureAndOrbitTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FinitenessProof.WronskianPowerBounds
open Matrix PureShimura2 HermitianTransfer.B HermitianTransfer.FrameTransport B.FormAlgebra MvPolynomial
variable {D : Datum2} {Γ Λ : Subgroup (IntGL D.n)} {k j r : ℕ} {f : Frame2 D.L D.y₀ → ℂ} {θ : Fin r → Frame2 D.L D.y₀ → ℂ} {J J' : Vec2 D.n ℝ}
  {B B' : Frame2 D.L D.y₀}
variable (Γ k) in
def nonzeroPointFinset : Submodule ℂ (Frame2 D.L D.y₀ → ℂ) where
  carrier := {f | IsForm2 D.L D.y₀ Γ k f}
  add_mem' := isForm_add
  zero_mem' := isForm_zero
  smul_mem' := fun c f h => by
    have := isForm_mul (f := fun _ => c) (k := 0) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖c‖ ^ 2, fun _ _ _ => by simp⟩ h
    rw [zero_add] at this
    exact this
theorem le_partition2 (l : Λ ≤ Γ) (h : IsForm2 D.L D.y₀ Γ k f) : IsForm2 D.L D.y₀ Λ k f := ⟨h.1, h.2, fun γ u => h.3 γ (l u), h.4⟩
theorem is_form_eval_homogeneous2 (h : ∀ i, IsForm2 D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    IsForm2 D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, P.coeff m • ∏ i ∈ m.support, θ i ^ m i from funext fun B => by simp [eval_eq]]
  refine (nonzeroPointFinset Γ (k * j)).sum_mem fun m u => (nonzeroPointFinset Γ _).smul_mem _ ?_
  rw [← show ∑ i ∈ m.support, m i = j from by_contra fun z => mem_support_iff.1 u (p.coeff_eq_zero z), Finset.mul_sum]
  exact isForm_prod _ fun i => isForm_pow (h i) _
def vanishesOnFramesAt (f : Frame2 D.L D.y₀ → ℂ) (J : Vec2 D.n ℝ) : Prop := ∀ B, IsAdaptedFrame2 D.L D.y₀ J B → f B = 0
theorem arithmetic_of_contains_finite_index (lv : F.CanonicalHeights2) (l : Λ ≤ Γ) (g : Γ ≤ D.level2 1) (h : (Λ.subgroupOf (D.level2 1)).FiniteIndex) : IsArithmeticSubgroup D.L D.y₀ Γ :=
  ⟨fun _ u => HasLocalProductExpansion.isAut_unipotent_real lv (g u), _, Set.finite_range fun q : D.level2 1 ⧸ Λ.subgroupOf (D.level2 1) => q.out.1, fun γ u =>
    ⟨_, ⟨(⟨γ, HasLocalProductExpansion.mem_level_one_of_isAut lv u⟩ : D.level2 1), rfl⟩, l (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))⟩⟩
theorem fin (lv : F.CanonicalHeights2) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : PureShimuraBounds2.B.HasBoundedEqualityExpansion) (a : IsArithmeticSubgroup D.L D.y₀ Γ) {ι : Type} (g : ι → Frame2 D.L D.y₀ → ℂ)
    (h : ∀ i, ∃ k, IsForm2 D.L D.y₀ Γ k (g i)) : ∃ s : Set ι, s.Finite ∧ ∀ J ∈ D.X, (∀ i ∈ s, vanishesOnFramesAt (g i) J) → ∀ i, vanishesOnFramesAt (g i) J := by
  obtain ⟨_, ⟨s, u, rfl⟩, m⟩ := (exists_bezout_on_zero_locus D Γ a).1.wf ((fun s : Set ι => {J ∈ D.X | ∀ i ∈ s, vanishesOnFramesAt (g i) J}) '' {s | s.Finite})
    ⟨_, ∅, Set.finite_empty, rfl⟩ (Set.forall_mem_image.2 fun s _ => (coordForm D Γ (fun γ u => HasLocalProductExpansion.mem_level_one_of_isAut lv (a.1 γ u)) _).1
      ⟨g '' s, Set.forall_mem_image.2 fun i _ => h i, Set.ext fun J => and_congr_right fun _ =>
        ⟨fun z => Set.forall_mem_image.2 z, fun z i v => z _ ⟨i, v, rfl⟩⟩⟩)
  exact ⟨s, u, fun J x y i => (m ⟨insert i s, u.insert i, rfl⟩ (fun _ z => ⟨z.1, fun i v => z.2 i (.inr v)⟩) ⟨x, y⟩).2 i (.inl rfl)⟩
variable (fr : HasLocalProductExpansion.LocalStructureStatement)
include fr
theorem eq_zero_of_zsmul_eq_zero (u : IsAdaptedFrame2 D.L D.y₀ J B) (v : IsAdaptedFrame2 D.L D.y₀ J B') (k : ℕ) : ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ f, IsForm2 D.L D.y₀ Γ k f → f B' = s * f B := by
  obtain ⟨B₀, T, d, _, -, -, -, h⟩ := fr D
  obtain ⟨w, hwProp, hwSpec, -⟩ := ((h J u.1).2.2.2.2.2 B u).2
  obtain ⟨w', hwPrimeProp, hwPrimeSpec, -⟩ := ((h J u.1).2.2.2.2.2 B' v).2
  refine ⟨w.det ^ k / w'.det ^ k, div_ne_zero (pow_ne_zero k hwProp) (pow_ne_zero k hwPrimeProp), fun Γ f a => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k hwPrimeProp), mul_comm (w.det ^ k)]
  exact ((congrArg (f · * _) hwPrimeSpec).trans (a.wt _ _ (h J u.1).1 w' hwPrimeProp)).trans ((congrArg (f · * _) hwSpec).trans (a.wt _ _ (h J u.1).1 w hwProp)).symm
variable (h : ∀ i, IsForm2 D.L D.y₀ Γ k (θ i))
include h
theorem mem_singleton_cone_iff (u : IsAdaptedFrame2 D.L D.y₀ J B) {x} : x ∈ cone2 D.L D.y₀ θ {J} ↔ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B :=
  ⟨by
    rintro ⟨_, rfl, B', v, s, s0, rfl⟩
    obtain ⟨t, t0, e⟩ := eq_zero_of_zsmul_eq_zero fr u v k
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => by rw [e Γ _ (h i), mul_assoc]⟩, fun e => ⟨J, rfl, B, u, e⟩⟩
theorem image_cone_eq_of_aut_proportional (σ : ℂ ≃+* ℂ) (u : IsAdaptedFrame2 D.L D.y₀ J B) (v : IsAdaptedFrame2 D.L D.y₀ J' B') {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, σ (θ i B) = s * θ i B') :
    (σ ∘ ·) '' cone2 D.L D.y₀ θ {J} = cone2 D.L D.y₀ θ {J'} := Set.ext fun x => by
  simp only [Set.mem_image, mem_singleton_cone_iff fr h u, mem_singleton_cone_iff fr h v]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, t0, rfl⟩, rfl⟩
    exact ⟨σ t * s, mul_ne_zero (by simpa using t0) s0, funext fun i => by simp [e, mul_assoc]⟩
  · rintro ⟨t, t0, rfl⟩
    exact ⟨_, ⟨σ.symm (t * s⁻¹), by simp [t0, s0], rfl⟩, funext fun i => by simp [e, mul_assoc, s0]⟩
end PureShimuraBounds2.FinitenessProof.WronskianPowerBounds
