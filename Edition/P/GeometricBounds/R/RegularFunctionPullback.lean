/- Reading edition
Proves that regular functions with polynomial growth relative to the discriminant pull
back to regular functions along continuous maps whose coordinate pullbacks are regular,
via closure properties of growth bounds.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.OrderedLevels.RegularPullback
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} {n : ℕ}

private lemma one_le_one_add_sum_norm_sq2 (v : ComplexVec n) : 1 ≤ 1 + normSq2 v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma norm_apply_le_one_add_sum_norm_sq2 (v : ComplexVec n) (i : Fin n) : ‖v i‖ ≤ 1 + normSq2 v := by
  have h : ‖v i‖ ^ 2 ≤ normSq2 v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  nlinarith [sq_nonneg (‖v i‖ - 1), norm_nonneg (v i)]

private lemma exists_nonneg_norm_eval_le (Q : MvPolynomial (Fin n) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ComplexVec n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + normSq2 ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ m i‖ ≤ ∏ i, (1 + normSq2 ξ) ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_one_add_sum_norm_sq2 ξ i) _
    _ = (1 + normSq2 ξ) ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + normSq2 ξ) ^ Q.totalDegree := by
        refine pow_le_pow_right₀ (one_le_one_add_sum_norm_sq2 ξ) ?_
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private def HasWeightedPolynomialUpperBound (W : BranchedDomain X n) (φ : X → ℝ) : Prop :=
  ∃ (a b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ W.Ω,
    ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x ≤ C * (1 + normSq2 (W.p x)) ^ b

private lemma HasWeightedPolynomialUpperBound.mono {W : BranchedDomain X n} {φ ψ : X → ℝ} (hφ : HasWeightedPolynomialUpperBound W φ)
    (h : ∀ x ∈ W.Ω, ψ x ≤ φ x) : HasWeightedPolynomialUpperBound W ψ := by
  obtain ⟨a, b, C, hCNonneg, hC⟩ := hφ
  exact ⟨a, b, C, hCNonneg, fun x hx =>
    (mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg (norm_nonneg _) _)).trans (hC x hx)⟩

private lemma HasWeightedPolynomialUpperBound.const (W : BranchedDomain X n) {c : ℝ} (hc : 0 ≤ c) :
    HasWeightedPolynomialUpperBound W fun _ => c :=
  ⟨0, 0, c, hc, fun x _ => by simp⟩

private lemma HasWeightedPolynomialUpperBound.mul {W : BranchedDomain X n} {φ ψ : X → ℝ} (hφ : HasWeightedPolynomialUpperBound W φ)
    (hψ : HasWeightedPolynomialUpperBound W ψ) (hPsiNonneg : ∀ x ∈ W.Ω, 0 ≤ ψ x) : HasWeightedPolynomialUpperBound W fun x => φ x * ψ x := by
  obtain ⟨a, b, C, hCNonneg, hC⟩ := hφ
  obtain ⟨a', b', C', hCprimeNonneg, hC'⟩ := hψ
  refine ⟨a + a', b + b', C * C', mul_nonneg hCNonneg hCprimeNonneg, fun x hx => ?_⟩
  have hs := zero_le_one.trans (one_le_one_add_sum_norm_sq2 (W.p x))
  calc ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ (a + a') * (φ x * ψ x)
        = (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x) * (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a' * ψ x) := by
          ring
    _ ≤ (C * (1 + normSq2 (W.p x)) ^ b) * (C' * (1 + normSq2 (W.p x)) ^ b') :=
        mul_le_mul (hC x hx) (hC' x hx) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hPsiNonneg x hx))
          (mul_nonneg hCNonneg (pow_nonneg hs _))
    _ = C * C' * (1 + normSq2 (W.p x)) ^ (b + b') := by ring

private lemma HasWeightedPolynomialUpperBound.pow {W : BranchedDomain X n} {φ : X → ℝ} (hφ : HasWeightedPolynomialUpperBound W φ)
    (hPhiNonneg : ∀ x ∈ W.Ω, 0 ≤ φ x) (k : ℕ) : HasWeightedPolynomialUpperBound W fun x => φ x ^ k := by
  induction k with
  | zero => exact HasWeightedPolynomialUpperBound.mono (HasWeightedPolynomialUpperBound.const W zero_le_one) fun x _ => by simp
  | succ k ih =>
    exact HasWeightedPolynomialUpperBound.mono (HasWeightedPolynomialUpperBound.mul ih hφ hPhiNonneg) fun x _ => le_of_eq (pow_succ _ _)

private lemma HasWeightedPolynomialUpperBound.add {W : BranchedDomain X n} {φ ψ : X → ℝ} (hφ : HasWeightedPolynomialUpperBound W φ)
    (hψ : HasWeightedPolynomialUpperBound W ψ) : HasWeightedPolynomialUpperBound W fun x => φ x + ψ x := by
  obtain ⟨K, hK0, hK⟩ := exists_nonneg_norm_eval_le W.Δ
  obtain ⟨a, b, C, hCNonneg, hC⟩ := hφ
  obtain ⟨a', b', C', hCprimeNonneg, hC'⟩ := hψ
  refine ⟨a + a', W.Δ.totalDegree * (a + a') + b + b', K ^ a' * C + K ^ a * C', by positivity,
    fun x hx => ?_⟩
  have hs := one_le_one_add_sum_norm_sq2 (W.p x)
  have hs0 : 0 ≤ 1 + normSq2 (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + normSq2 (W.p x)
  set d := W.Δ.totalDegree
  have e1 : D ^ a' * (D ^ a * φ x) ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
    calc D ^ a' * (D ^ a * φ x) ≤ D ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg hCNonneg (pow_nonneg hs0 _))
      _ = K ^ a' * C * s ^ (d * a' + b) := by ring
      _ ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) hCNonneg)
  have e2 : D ^ a * (D ^ a' * ψ x) ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
    calc D ^ a * (D ^ a' * ψ x) ≤ D ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_left (hC' x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg hCprimeNonneg (pow_nonneg hs0 _))
      _ = K ^ a * C' * s ^ (d * a + b') := by ring
      _ ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) hCprimeNonneg)
  calc D ^ (a + a') * (φ x + ψ x) = D ^ a' * (D ^ a * φ x) + D ^ a * (D ^ a' * ψ x) := by ring
    _ ≤ _ := by linarith

private lemma HasWeightedPolynomialUpperBound.finset_sum12 {W : BranchedDomain X n} {ι : Type} (s : Finset ι) (φ : ι → X → ℝ)
    (h : ∀ i ∈ s, HasWeightedPolynomialUpperBound W (φ i)) : HasWeightedPolynomialUpperBound W fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HasWeightedPolynomialUpperBound.mono (HasWeightedPolynomialUpperBound.const W le_rfl) fun x _ => by simp
  | insert i s hi ih =>
    refine HasWeightedPolynomialUpperBound.mono (HasWeightedPolynomialUpperBound.add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) fun x _ => le_of_eq ?_
    rw [Finset.sum_insert hi]

variable [TopologicalSpace X]

private lemma HasWeightedPolynomialUpperBound.norm_of_regular {W : BranchedDomain X n} {g : X → ℂ} (hg : W.IsRegularFunction g) :
    HasWeightedPolynomialUpperBound W fun x => ‖g x‖ := by
  obtain ⟨a, C, hC⟩ := hg.2
  refine ⟨a, a * (W.Δ.totalDegree + 1), max C 0, le_max_right _ _, fun x hx => (hC x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans (one_le_one_add_sum_norm_sq2 _)) _)

private lemma HasWeightedPolynomialUpperBound.regular_of_holomorphic {W : BranchedDomain X n} {f : X → ℂ} (hf : W.IsRegularAlong f)
    (hb : HasWeightedPolynomialUpperBound W fun x => ‖f x‖) : W.IsRegularFunction f := by
  obtain ⟨K, hK0, hK⟩ := exists_nonneg_norm_eval_le W.Δ
  obtain ⟨a, b, C, hCNonneg, hC⟩ := hb
  refine ⟨hf, a + b, K ^ b * C, fun x hx => ?_⟩
  have hs := one_le_one_add_sum_norm_sq2 (W.p x)
  have hs0 : 0 ≤ 1 + normSq2 (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + normSq2 (W.p x)
  set d := W.Δ.totalDegree
  calc D ^ (a + b) * ‖f x‖ = D ^ b * (D ^ a * ‖f x‖) := by ring
    _ ≤ D ^ b * (C * s ^ b) := mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
    _ ≤ (K * s ^ d) ^ b * (C * s ^ b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg hCNonneg (pow_nonneg hs0 _))
    _ = K ^ b * C * s ^ (b * (d + 1)) := by ring
    _ ≤ K ^ b * C * s ^ ((a + b) * (d + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
          (mul_nonneg (pow_nonneg hK0 _) hCNonneg)

private lemma regular_mv_polynomial_eval2 (additionLawsExistIff : BoxEstimates) {W : BranchedDomain X n} (hW : W.IsFiniteCover) {m : ℕ}
    (t : Fin m → X → ℂ) (ht : ∀ i, W.IsRegularFunction (t i)) (Q : MvPolynomial (Fin m) ℂ) :
    W.IsRegularFunction fun x => MvPolynomial.eval (fun i => t i x) Q := by
  have L := additionLawsExistIff.regular_of_holomorphic n X W hW
  induction Q using MvPolynomial.induction_on with
  | C c => exact L.2.2.1 _ _ (L.1 (MvPolynomial.C c)) fun x _ => by simp
  | add p q hp hq => exact L.2.2.1 _ _ (L.2.1 _ _ hp hq).1 fun x _ => by simp
  | mul_X p i hp => exact L.2.2.1 _ _ (L.2.1 _ _ hp (ht i)).2 fun x _ => by simp

theorem regular_comp_of_regular_coords (additionLawsExistIff : BoxEstimates) {Y : Type} [TopologicalSpace Y] {k : ℕ} {U : BranchedDomain X n}
    {V : BranchedDomain Y k} {ι : Y → X} (hU : U.IsFiniteCover) (hV : V.IsFiniteCover) (hι : ContinuousOn ι V.Ω)
    (hmaps : MapsTo ι V.Ω U.Ω) (hCoordRegular : ∀ i, V.IsRegularFunction fun y => U.p (ι y) i) {f : X → ℂ}
    (hf : U.IsRegularFunction f) : V.IsRegularFunction (f ∘ ι) := by
  have hFiberTsum := additionLawsExistIff.hAddition3 n X U hU
  have hRegOfBound := additionLawsExistIff.regular_of_holomorphic k Y V hV
  have hHoloComp : V.IsRegularAlong (f ∘ ι) := by
    intro O τ hτ ξ hξ
    have hONhds : O ∈ 𝓝 ξ := hτ.1.mem_nhds hξ
    have hx : ι (τ ξ) ∈ U.Ω := hmaps (hτ.2.2 ξ hξ).1
    obtain ⟨O', ρ, hρ, hxNotMem, hRhoX, hFixRho⟩ := (hFiberTsum.2.2.2.2.1 f).1 hf.1 _ hx
    have hloc := hFiberTsum.2.2.2.1 O' ρ hρ _ hxNotMem
    rw [hRhoX] at hloc
    have hcont : ContinuousAt (ι ∘ τ) ξ :=
      (hι.comp hτ.2.1 fun η hη => (hτ.2.2 η hη).1).continuousAt hONhds
    have htend : Tendsto (ι ∘ τ) (𝓝 ξ) (𝓝[U.Ω] (ι (τ ξ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [hONhds] with η hη using hmaps (hτ.2.2 η hη).1
    have heq : ∀ᶠ η in 𝓝 ξ, ρ (U.p (ι (τ η))) = ι (τ η) := htend.eventually hloc
    have hpd : DifferentiableAt ℂ (fun η => U.p (ι (τ η))) ξ :=
      differentiableAt_pi.2 fun i => ((hCoordRegular i).1 O τ hτ).differentiableAt hONhds
    have hfd : DifferentiableAt ℂ (f ∘ ρ) (U.p (ι (τ ξ))) := hFixRho.differentiableAt (hρ.1.mem_nhds hxNotMem)
    refine ((hfd.comp ξ hpd).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [heq] with η hη
    simp only [Function.comp_apply, hη]
  have hD : V.IsRegularFunction fun y => MvPolynomial.eval (U.p (ι y)) U.Δ :=
    regular_mv_polynomial_eval2 additionLawsExistIff hV (fun i y => U.p (ι y) i) hCoordRegular U.Δ
  have hInvRegular : V.IsRegularFunction (fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ :=
    hRegOfBound.2.2.2.2.1 _ hD fun y hy => hU.2.1 _ (hmaps hy)
  obtain ⟨b, C, hC⟩ := hf.2
  have hHeightBound : HasWeightedPolynomialUpperBound V fun y => 1 + normSq2 (U.p (ι y)) :=
    (HasWeightedPolynomialUpperBound.const V zero_le_one).add (HasWeightedPolynomialUpperBound.finset_sum12 Finset.univ _ fun i _ =>
      (HasWeightedPolynomialUpperBound.norm_of_regular (hCoordRegular i)).pow (fun _ _ => norm_nonneg _) 2)
  have hB : HasWeightedPolynomialUpperBound V fun y => ‖(fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ y‖ ^ b *
      (max C 0 * (1 + normSq2 (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1))) :=
    ((HasWeightedPolynomialUpperBound.norm_of_regular hInvRegular).pow (fun _ _ => norm_nonneg _) b).mul
      ((HasWeightedPolynomialUpperBound.const V (le_max_right C 0)).mul
        (hHeightBound.pow (fun y _ => zero_le_one.trans (one_le_one_add_sum_norm_sq2 _)) _)
        fun y _ => pow_nonneg (zero_le_one.trans (one_le_one_add_sum_norm_sq2 _)) _)
      fun y _ => mul_nonneg (le_max_right C 0) (pow_nonneg (zero_le_one.trans (one_le_one_add_sum_norm_sq2 _)) _)
  refine HasWeightedPolynomialUpperBound.regular_of_holomorphic hHoloComp (hB.mono fun y hy => ?_)
  have hΔ : MvPolynomial.eval (U.p (ι y)) U.Δ ≠ 0 := hU.2.1 _ (hmaps hy)
  have h := hC (ι y) (hmaps hy)
  have hs0 : 0 ≤ (1 + normSq2 (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1)) :=
    pow_nonneg (zero_le_one.trans (one_le_one_add_sum_norm_sq2 _)) _
  have hD0 : 0 < ‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ := norm_pos_iff.2 hΔ
  simp only [Pi.inv_apply, norm_inv, Function.comp_apply]
  calc ‖f (ι y)‖ = (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖⁻¹) ^ b *
        (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ ^ b * ‖f (ι y)‖) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hD0.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0))
          (pow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)

end ArithmeticCore.MilnorWood2.OrderedLevels.RegularPullback
