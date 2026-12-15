/- Reading edition
Computes the Levi form of log(δ + ‖g‖²) for analytic g, using Cauchy–Schwarz to show it is
nonnegative, and gives an exact formula for a single analytic function.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

section
open Hyperbolic2
open scoped ContDiff

theorem contDiff_normSq11 (m : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (normSq2 : ComplexVec m → ℝ) := by
  have h : (normSq2 : ComplexVec m → ℝ) = fun z => ∑ i, ‖z i‖ ^ 2 := rfl
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem normSq_nonneg17 {m : ℕ} (w : ComplexVec m) : 0 ≤ normSq2 w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem deriv_log_add (δ : ℝ) :
    deriv (fun t : ℝ => Real.log (δ + t)) = fun t => (δ + t)⁻¹ := by
  funext t
  rw [deriv_comp_const_add Real.log δ t, Real.deriv_log]

theorem deriv_deriv_log_add (δ t : ℝ) (h : δ + t ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (δ + t))) t = -((δ + t) ^ 2)⁻¹ := by
  rw [deriv_log_add]
  have h2 : HasDerivAt (fun s : ℝ => (δ + s)⁻¹) (-1 / (δ + t) ^ 2) t :=
    ((hasDerivAt_id' t).const_add δ).inv h
  rw [h2.deriv]
  ring

theorem norm_star_dot_sq_le {m : ℕ} (w u : ComplexVec m) :
    ‖star w ⬝ᵥ u‖ ^ 2 ≤ normSq2 w * normSq2 u := by
  have h1 : ‖star w ⬝ᵥ u‖ ≤ ∑ i, ‖w i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc ‖star w ⬝ᵥ u‖ ^ 2 ≤ (∑ i, ‖w i‖ * ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem levi_log_normSq_comp (hL : leviFormCalculus) {n m : ℕ} (δ : ℝ) (hδ : 0 < δ) (g : ComplexVec n → ComplexVec m)
    (y : ComplexVec n) (hg : AnalyticAt ℂ g y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + normSq2 (g z))) y ∧ ∀ v,
      leviForm2 (fun z => Real.log (δ + normSq2 (g z))) y v =
        normSq2 (fderiv ℂ g y v) / (δ + normSq2 (g y)) -
          ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 / (δ + normSq2 (g y)) ^ 2 := by
  have hpos : ∀ w : ComplexVec m, δ + normSq2 w ≠ 0 := fun w => by
    have := normSq_nonneg17 w
    exact ne_of_gt (by linarith)
  have hShift : ∀ (k : WithTop ℕ∞) (s : ℝ), δ + s ≠ 0 →
      ContDiffAt ℝ k (fun t : ℝ => Real.log (δ + t)) s := fun k s hs =>
    (contDiffAt_const.add contDiffAt_id).log hs
  have hF : ∀ (k : WithTop ℕ∞) (w : ComplexVec m),
      ContDiffAt ℝ k (fun w : ComplexVec m => Real.log (δ + normSq2 w)) w := fun k w =>
    (contDiffAt_const.add (contDiff_normSq11 m).contDiffAt).log (hpos w)
  have hcomp : (fun z => Real.log (δ + normSq2 (g z))) =
      (fun w : ComplexVec m => Real.log (δ + normSq2 w)) ∘ g := rfl
  constructor
  · have hContDiff : ContDiffAt ℝ ∞ g y := hg.contDiffAt.restrict_scalars ℝ
    exact (hF ∞ (g y)).comp y hContDiff
  · intro v
    rw [hcomp, hL.2.1 (ComplexVec n) (ComplexVec m) _ g y v (hF 2 (g y)) hg]
    have h3 := hL.2.2.1 (ComplexVec m) (fun t : ℝ => Real.log (δ + t)) normSq2 (g y) (fderiv ℂ g y v)
      ((contDiff_normSq11 m).contDiffAt) (hShift 2 _ (hpos (g y)))
    have h4 := hL.2.2.2 m (g y) (fderiv ℂ g y v)
    have h5 : (fun w : ComplexVec m => Real.log (δ + normSq2 w)) =
        (fun t : ℝ => Real.log (δ + t)) ∘ normSq2 := rfl
    rw [h5, h3, deriv_deriv_log_add δ _ (hpos (g y)), deriv_log_add, h4.1, h4.2]
    ring

theorem levi_log_normSq_nonneg (hL : leviFormCalculus) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) {ι : Type} [Fintype ι]
    (G : ComplexVec n → ι → ℂ) (y : ComplexVec n) (hG : ∀ i, AnalyticAt ℂ (fun z => G z i) y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + normSq2 (G z))) y ∧
      ∀ v, 0 ≤ leviForm2 (fun z => Real.log (δ + normSq2 (G z))) y v := by
  set e := Fintype.equivFin ι
  set g : ComplexVec n → ComplexVec (Fintype.card ι) := fun z k => G z (e.symm k) with hDef20
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun k => hG (e.symm k)
  have hsum : (fun z => Real.log (δ + normSq2 (G z))) = fun z => Real.log (δ + normSq2 (g z)) := by
    funext z
    congr 2
    exact Fintype.sum_equiv e _ _ fun i => by simp [hDef20]
  rw [hsum]
  obtain ⟨h1, h2⟩ := levi_log_normSq_comp hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v]
  have hN := normSq_nonneg17 (g y)
  have hU := normSq_nonneg17 (fderiv ℂ g y v)
  have hcs := norm_star_dot_sq_le (g y) (fderiv ℂ g y v)
  have hD : 0 < δ + normSq2 (g y) := by linarith
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hD]
  have hs : ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 ≤ (δ + normSq2 (g y)) * normSq2 (fderiv ℂ g y v) := by
    nlinarith
  calc ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 * (δ + normSq2 (g y))
      ≤ (δ + normSq2 (g y)) * normSq2 (fderiv ℂ g y v) * (δ + normSq2 (g y)) :=
        mul_le_mul_of_nonneg_right hs hD.le
    _ = normSq2 (fderiv ℂ g y v) * (δ + normSq2 (g y)) ^ 2 := by ring

theorem levi_log_single (hL : leviFormCalculus) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (l : ComplexVec n → ℂ)
    (y : ComplexVec n) (hl : AnalyticAt ℂ l y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
      leviForm2 (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v =
        δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2 := by
  set g : ComplexVec n → ComplexVec 1 := fun z _ => l z with hDef20
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun _ => hl
  have hn : ∀ z, normSq2 (g z) = ‖l z‖ ^ 2 := fun z => by simp [normSq2, hDef20]
  have hsum : (fun z => Real.log (δ + ‖l z‖ ^ 2)) = fun z => Real.log (δ + normSq2 (g z)) := by
    funext z
    rw [hn]
  have hd : fderiv ℂ g y = ContinuousLinearMap.pi fun _ => fderiv ℂ l y :=
    fderiv_pi fun _ => hl.differentiableAt
  rw [hsum]
  obtain ⟨h1, h2⟩ := levi_log_normSq_comp hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v, hn, hd]
  have hD : 0 < δ + ‖l y‖ ^ 2 := by positivity
  simp only [normSq2, dotProduct, Fin.sum_univ_one, ContinuousLinearMap.pi_apply, Pi.star_apply,
    hDef20, norm_mul, norm_star, mul_pow]
  field_simp
  ring

end

theorem log_plurisubharmonic_facts : DeriveRegularizedLogLeviFormulas := by
  intro K n y δ hδ
  exact ⟨fun ι _ G hG => levi_log_normSq_nonneg K.leviForm2 δ hδ G y hG,
    fun l hl => levi_log_single K.leviForm2 δ hδ l y hl⟩

end ArithmeticCore.MilnorWood2.TensorValuationExtension
