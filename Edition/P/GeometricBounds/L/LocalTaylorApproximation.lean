/- Reading edition
Defines approximation of a function by a polynomial in shifted coordinates up to vanishing
order D, and proves closure under sums, scalars, products, powers and congruence.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open Filter Topology

namespace ArithmeticCore.MilnorWood2.Core.FiniteBaseLocusGivesSystem.TaylorApproximation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {x : X} {D : ℕ}

def IsTaylorApprox (U : BranchedDomain X n) (x : X) (D : ℕ) (f : X → ℂ) (q : MvPolynomial (Fin n) ℂ) : Prop :=
  U.VanishesAt2 (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x D

theorem vanishes_at_add {f g : X → ℂ} (hf : U.VanishesAt2 f x D) (hg : U.VanishesAt2 g x D) :
    U.VanishesAt2 (fun z => f z + g z) x D := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, (h₁.and h₂).mono fun z hz => ?_⟩
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C₁ * ‖U.p z - U.p x‖ ^ D + C₂ * ‖U.p z - U.p x‖ ^ D := add_le_add hz.1 hz.2
    _ = (C₁ + C₂) * ‖U.p z - U.p x‖ ^ D := by ring

theorem vanishes_at_sub {f g : X → ℂ} (hf : U.VanishesAt2 f x D) (hg : U.VanishesAt2 g x D) :
    U.VanishesAt2 (fun z => f z - g z) x D := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, (h₁.and h₂).mono fun z hz => ?_⟩
  calc ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
    _ ≤ C₁ * ‖U.p z - U.p x‖ ^ D + C₂ * ‖U.p z - U.p x‖ ^ D := add_le_add hz.1 hz.2
    _ = (C₁ + C₂) * ‖U.p z - U.p x‖ ^ D := by ring

theorem vanishes_at_congr {f g : X → ℂ} (hfg : ∀ z ∈ U.Ω, f z = g z) (hf : U.VanishesAt2 f x D) :
    U.VanishesAt2 g x D := by
  obtain ⟨C, h⟩ := hf
  refine ⟨C, (h.and self_mem_nhdsWithin).mono fun z hz => ?_⟩
  rw [← hfg z hz.2]
  exact hz.1

theorem vanishes_at_mul_left {f g : X → ℂ} (hg : ContinuousWithinAt g U.Ω x) (hf : U.VanishesAt2 f x D) :
    U.VanishesAt2 (fun z => g z * f z) x D := by
  obtain ⟨C, h⟩ := hf
  have hb : ∀ᶠ z in 𝓝[U.Ω] x, ‖g z‖ < ‖g x‖ + 1 := hg.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(‖g x‖ + 1) * C, (h.and hb).mono fun z hz => ?_⟩
  have h0 : 0 ≤ C * ‖U.p z - U.p x‖ ^ D := (norm_nonneg _).trans hz.1
  calc ‖g z * f z‖ = ‖g z‖ * ‖f z‖ := norm_mul _ _
    _ ≤ (‖g x‖ + 1) * (C * ‖U.p z - U.p x‖ ^ D) :=
        mul_le_mul hz.2.le hz.1 (norm_nonneg _) (by positivity)
    _ = (‖g x‖ + 1) * C * ‖U.p z - U.p x‖ ^ D := by ring

theorem vanishes_at_mono (hp : ContinuousWithinAt U.p U.Ω x) {f : X → ℂ} {d : ℕ} (hDegLe89 : d ≤ D)
    (hf : U.VanishesAt2 f x D) : U.VanishesAt2 f x d := by
  obtain ⟨C, h⟩ := hf
  have hq : ContinuousWithinAt (fun z => U.p z - U.p x) U.Ω x := hp.sub continuousWithinAt_const
  have hb : ∀ᶠ z in 𝓝[U.Ω] x, ‖U.p z - U.p x‖ < 1 := by
    have := hq.norm.eventually (gt_mem_nhds (show ‖U.p x - U.p x‖ < 1 by simp))
    exact this
  refine ⟨max C 0, (h.and hb).mono fun z hz => ?_⟩
  calc ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ D := hz.1
    _ ≤ max C 0 * ‖U.p z - U.p x‖ ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ‖U.p z - U.p x‖ ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz.2.le hDegLe89) (le_max_right _ _)

theorem continuous_within_eval_shift (hp : ContinuousWithinAt U.p U.Ω x) (q : MvPolynomial (Fin n) ℂ) :
    ContinuousWithinAt (fun z => MvPolynomial.eval (U.p z - U.p x) q) U.Ω x := by
  exact (MvPolynomial.continuous_eval q).continuousAt.comp_continuousWithinAt (hp.sub continuousWithinAt_const)

theorem continuous_within_prod_pow {r : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, ContinuousWithinAt (g i) U.Ω x)
    (β : Fin r → ℕ) : ContinuousWithinAt (fun z => ∏ i, g i z ^ β i) U.Ω x := by
  exact tendsto_finsetProd _ fun i _ => (hg i).pow (β i)

theorem taylor_approx_self (q : MvPolynomial (Fin n) ℂ) :
    IsTaylorApprox U x D (fun z => MvPolynomial.eval (U.p z - U.p x) q) q := by
  exact ⟨0, Eventually.of_forall fun z => by simp⟩

theorem taylor_approx_congr {f g : X → ℂ} {q : MvPolynomial (Fin n) ℂ} (hfg : ∀ z ∈ U.Ω, f z = g z)
    (h : IsTaylorApprox U x D f q) : IsTaylorApprox U x D g q := by
  exact vanishes_at_congr (fun z hz => by simp only [hfg z hz]) h

theorem taylor_approx_zero : IsTaylorApprox U x D (fun _ => 0) 0 := by
  exact ⟨0, Eventually.of_forall fun z => by simp⟩

theorem taylor_approx_add {f g : X → ℂ} {q r : MvPolynomial (Fin n) ℂ} (hf : IsTaylorApprox U x D f q)
    (hg : IsTaylorApprox U x D g r) : IsTaylorApprox U x D (fun z => f z + g z) (q + r) := by
  refine vanishes_at_congr (fun z _ => ?_) (vanishes_at_add hf hg)
  simp only [map_add]
  ring

theorem taylor_approx_const_mul (a : ℂ) {f : X → ℂ} {q : MvPolynomial (Fin n) ℂ} (h : IsTaylorApprox U x D f q) :
    IsTaylorApprox U x D (fun z => a * f z) (a • q) := by
  refine vanishes_at_congr (fun z _ => ?_) (vanishes_at_mul_left (g := fun _ => a) continuousWithinAt_const h)
  simp only [MvPolynomial.smul_eval]
  ring

theorem taylor_approx_sum {ι : Type} (s : Finset ι) {f : ι → X → ℂ} {q : ι → MvPolynomial (Fin n) ℂ}
    (h : ∀ i ∈ s, IsTaylorApprox U x D (f i) (q i)) : IsTaylorApprox U x D (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (taylor_approx_zero : IsTaylorApprox U x D (fun _ => 0) 0)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact taylor_approx_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem taylor_approx_mul (hp : ContinuousWithinAt U.p U.Ω x) {f g : X → ℂ} {q r : MvPolynomial (Fin n) ℂ}
    (hg : ContinuousWithinAt g U.Ω x) (hf : IsTaylorApprox U x D f q) (hgr : IsTaylorApprox U x D g r) :
    IsTaylorApprox U x D (fun z => f z * g z) (q * r) := by
  have h₁ := vanishes_at_mul_left hg hf
  have h₂ := vanishes_at_mul_left (continuous_within_eval_shift hp q) hgr
  refine vanishes_at_congr (fun z _ => ?_) (vanishes_at_add h₁ h₂)
  simp only [map_mul]
  ring

theorem taylor_approx_prod_pow (hp : ContinuousWithinAt U.p U.Ω x) {r : ℕ} {g : Fin r → X → ℂ}
    {G : Fin r → MvPolynomial (Fin n) ℂ} (hg : ∀ i, ContinuousWithinAt (g i) U.Ω x)
    (hG : ∀ i, IsTaylorApprox U x D (g i) (G i)) (β : Fin r → ℕ) :
    IsTaylorApprox U x D (fun z => ∏ i, g i z ^ β i) (∏ i, G i ^ β i) := by
  classical
  have hPowBound : ∀ i (k : ℕ), IsTaylorApprox U x D (fun z => g i z ^ k) (G i ^ k) := by
    intro i k
    induction k with
    | zero => simpa using taylor_approx_self (U := U) (x := x) (D := D) (1 : MvPolynomial (Fin n) ℂ)
    | succ k ih =>
      simpa only [pow_succ] using taylor_approx_mul hp (hg i) ih (hG i)
  suffices ∀ s : Finset (Fin r), IsTaylorApprox U x D (fun z => ∏ i ∈ s, g i z ^ β i) (∏ i ∈ s, G i ^ β i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using taylor_approx_self (U := U) (x := x) (D := D) (1 : MvPolynomial (Fin n) ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact taylor_approx_mul hp (tendsto_finsetProd _ fun i _ => (hg i).pow (β i)) (hPowBound a (β a)) ih

end ArithmeticCore.MilnorWood2.Core.FiniteBaseLocusGivesSystem.TaylorApproximation
