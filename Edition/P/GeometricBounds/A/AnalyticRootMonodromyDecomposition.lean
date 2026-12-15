/- Reading edition
Combines diagonal torus monodromy factorization, continuous root-to-polynomial lifting,
and analytic cluster separation to prove the monodromy property for analytic families of
distinct complex roots.
-/

import P.GeometricBounds.M.MonodromyStepInterface
import P.GeometricBounds.T.TrivialMonodromyOfDisjointDisks
import P.GeometricBounds.R.RigidClusterRotationMonodromy
import P.GeometricBounds.A.AnalyticRootClusterHierarchy

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open Order Monodromy Complex

private theorem exists_diagonal_monodromy_factor (hH : transportMonodromyProperties) {d : ℕ} (R : RootTrackingData d) (x : ℝ × ℝ → SeparableCoeffs d) (hx : Continuous x)
    (h₁ : Function.Periodic x (2 * Real.pi, 0)) (h₂ : Function.Periodic x (0, 2 * Real.pi))
    (g : MulAut (Order.InvolutionGroup d)) (hg : IsRegularAlong R.K (fun θ => x (θ, θ)) g) :
    ∃ g₁ g₂, IsRegularAlong R.K (fun θ => x (θ, 0)) g₁ ∧ IsRegularAlong R.K (fun θ => x (0, θ)) g₂ ∧ g = g₂ * g₁ := by
  have H := hH (SeparableCoeffs d) (MulAut (Order.InvolutionGroup d)) R.K R.cocycle
  obtain ⟨g₁, hg₁⟩ := (H.1 (fun θ => x (θ, 0)) (hx.comp (by fun_prop))).1.exists
  obtain ⟨g₂, hg₂⟩ := (H.1 (fun θ => x (0, θ)) (hx.comp (by fun_prop))).1.exists
  refine ⟨g₁, g₂, hg₁, hg₂, ?_⟩
  have hd := (H.2 x g₁ g₂ hx h₁ h₂ hg₁ hg₂).2
  exact (H.1 (fun θ => x (θ, θ)) (hx.comp (by fun_prop))).1.unique hg hd

private theorem exists_continuous_poly_of_roots (hN : monicPolynomialRootFacts) {E : Type} [TopologicalSpace E] {d : ℕ}
    (Z : E → Fin d → ℂ) (hDataZ : Continuous Z) (hinj : ∀ t, Function.Injective (Z t)) :
    ∃ x : E → SeparableCoeffs d, Continuous x ∧ ∀ t, monicPolyOfCoeffs (x t).1 = ∏ i, (X - C (Z t i)) := by
  obtain ⟨-, -, ⟨v, hVMem, hvSpec8⟩, -, -⟩ := hN d 0
  refine ⟨fun t => ⟨v (Z t), ?_⟩, ?_, fun t => hvSpec8 (Z t)⟩
  · show (monicPolyOfCoeffs (v (Z t))).Separable
    rw [hvSpec8]
    exact separable_prod_X_sub_C_iff.mpr (hinj t)
  · exact ((continuousOn_univ.mp hVMem.continuousOn).comp hDataZ).subtype_mk _

private theorem exp_nat_mul_add_two_pi_I (m : ℕ) (a : ℝ) :
    exp (m * ((a + 2 * Real.pi : ℝ) : ℂ) * I) = exp (m * (a : ℂ) * I) := by
  have : (m : ℂ) * ((a + 2 * Real.pi : ℝ) : ℂ) * I = m * (a : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem monodromy_of_analytic_roots : CircleFactorizationStep := by
  intro hH hN hC hB d R y hy hinj hMon2
  obtain ⟨ω, hω⟩ := AnalyticClusterHierarchy.exists_angle_eventually_separated_clusters y hy hinj hMon2
  refine ⟨ω, hω.mono fun r hr => ?_⟩
  obtain ⟨L, H, ρ, hL, hHPos, hHL, hY⟩ := hr
  intro m x g hvSpec8 hYNonneg2
  obtain ⟨Y, hYNonneg, hYAux, hYProperty, hYProp, hFamily⟩ := hY m
  have hmi : ∀ a b : SeparableCoeffs d, monicPolyOfCoeffs a.1 = monicPolyOfCoeffs b.1 → a = b :=
    fun a b h => Subtype.ext ((hN d b.1).2.2.2.1 a.1 h)
  have hSingleStep : ∀ l < L, ∀ x' : ℝ → SeparableCoeffs d, (∀ θ, monicPolyOfCoeffs (x' θ).1 = ∏ i, (X - C (Y l θ i))) →
      ∀ g', IsRegularAlong R.K x' g' → ∃ (g₁ g₂ : MulAut (Order.InvolutionGroup d)) (x₂ : ℝ → SeparableCoeffs d), Continuous x₂ ∧
        (∀ θ, monicPolyOfCoeffs (x₂ θ).1 = ∏ i, (X - C (Y (l + 1) θ i))) ∧ IsRegularAlong R.K x₂ g₂ ∧ g' = g₂ * g₁ ∧
        ∃ col : Fin d → ℕ, Monotone col ∧ isColorTwist col m g₁ ∧ ∀ p q i j, R.y (x' 0) p = Y l 0 i →
          R.y (x' 0) q = Y l 0 j → (col p = col q ↔ H (l + 1) i = H (l + 1) j) := by
    intro l hl x' hr' g' hg'
    have hlLe : l ≤ L := hl.le
    set T : ℝ × ℝ → Fin d → ℂ := fun θ =>
      H (l + 1) + exp (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I) • (Y l θ.2 - H (l + 1)) with hT
    have hTCont : Continuous T := by
      have := hYProperty l
      fun_prop
    have hTDist : ∀ θ i, ‖T θ i - H (l + 1) i‖ ≤ ρ l i := by
      intro θ i
      have h1 := ((hFamily l hlLe θ.2).2 i).1
      simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
      rw [show (m : ℂ) * ((θ.1 - θ.2 : ℝ) : ℂ) * I = ((m * (θ.1 - θ.2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h1
    have hTi : ∀ θ, Function.Injective (T θ) := by
      intro θ i j hij
      by_contra hNonzero
      by_cases hh : H (l + 1) i = H (l + 1) j
      · apply hNonzero
        apply (hFamily l hlLe θ.2).1
        have := hij
        simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hh, add_right_inj] at this
        have he := Complex.exp_ne_zero (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I)
        have := mul_left_cancel₀ he this
        linear_combination this
      · have hs := ((hFamily l hlLe θ.2).2 i).2 j hh
        have hi := hTDist θ i
        have hj := hTDist θ j
        have hReLe := (Complex.abs_re_le_norm (T θ i - H (l + 1) i))
        have rj := (Complex.abs_re_le_norm (T θ j - H (l + 1) j))
        rw [Complex.sub_re] at hReLe rj
        rw [hij] at hReLe hi
        rcases hs with hs | hs <;> · rw [abs_le] at hReLe rj; linarith
    obtain ⟨shrinkCoord, hxScale, hrScale⟩ := exists_continuous_poly_of_roots hN T hTCont hTi
    have hdiag : x' = fun θ => shrinkCoord (θ, θ) := by
      funext θ
      apply hmi
      rw [hr', hrScale]
      simp [hT]
    have hper : ∀ a b : ℝ, shrinkCoord (a + 2 * Real.pi, b) = shrinkCoord (a, b) ∧ shrinkCoord (a, b + 2 * Real.pi) = shrinkCoord (a, b) := by
      intro a b
      constructor <;> apply hmi <;> rw [hrScale, hrScale]
      · have : T (a + 2 * Real.pi, b) = T (a, b) := by
          simp only [hT]
          rw [show a + 2 * Real.pi - b = (a - b) + 2 * Real.pi by ring, exp_nat_mul_add_two_pi_I]
        rw [this]
      · have : T (a, b + 2 * Real.pi) = T (a, b) := by
          simp only [hT]
          rw [hYProp l b, ← exp_nat_mul_add_two_pi_I m (a - (b + 2 * Real.pi)),
            show a - (b + 2 * Real.pi) + 2 * Real.pi = a - b by ring]
        rw [this]
    obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := exists_diagonal_monodromy_factor hH R shrinkCoord hxScale
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).1)
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).2) g' (hdiag ▸ hg')
    refine ⟨g₁, g₂, fun θ => shrinkCoord (0, θ), hxScale.comp (by fun_prop), fun θ => ?_, hg₂, rfl, ?_⟩
    · rw [hrScale, hYAux]
      congr 1; funext i; congr 2
      simp only [hT]
      congr 3
      push_cast; ring
    · have hsep : ∀ i j, H (l + 1) i ≠ H (l + 1) j →
          (H (l + 1) i).re + ‖Y l 0 i - H (l + 1) i‖ < (H (l + 1) j).re - ‖Y l 0 j - H (l + 1) j‖ ∨
          (H (l + 1) j).re + ‖Y l 0 j - H (l + 1) j‖ < (H (l + 1) i).re - ‖Y l 0 i - H (l + 1) i‖ := by
        intro i j hij
        have hs := ((hFamily l hlLe 0).2 i).2 j hij
        have hi := ((hFamily l hlLe 0).2 i).1
        have hj := ((hFamily l hlLe 0).2 j).1
        rcases hs with hs | hs
        · left; linarith
        · right; linarith
      have hRootsProd : ∀ θ : ℝ, monicPolyOfCoeffs (shrinkCoord (θ, 0)).1 =
          ∏ i, (X - C (H (l + 1) i + exp (m * θ * I) * (Y l 0 i - H (l + 1) i))) := by
        intro θ
        rw [hrScale]
        congr 1; funext i; congr 2
        simp [hT]
      obtain ⟨col, hcol, hColBound2, hrel⟩ := RigidClusterRotationMonodromy.exists_monodromy_col_of_clusters hB R (fun θ => shrinkCoord (θ, 0)) (Y l 0) (H (l + 1)) m g₁
        (hxScale.comp (by fun_prop)) (hFamily l hlLe 0).1 hsep hRootsProd hg₁
      refine ⟨col, hcol, hColBound2, fun p q i j hp hq => ?_⟩
      have hDiagEq : x' 0 = shrinkCoord (0, 0) := by rw [hdiag]
      rw [hDiagEq] at hp hq
      exact hrel p q i j hp hq
  have hStepInduction : ∀ k, k ≤ L → ∀ x' : ℝ → SeparableCoeffs d, Continuous x' →
      (∀ θ, monicPolyOfCoeffs (x' θ).1 = ∏ i, (X - C (Y (L - k) θ i))) → ∀ g', IsRegularAlong R.K x' g' →
      ∃ hLiftMem14 : List (MulAut (Order.InvolutionGroup d)), (∀ ψ ∈ hLiftMem14, ∃ col', Monotone col' ∧ isColorTwist col' m ψ) ∧
        g' = hLiftMem14.prod := by
    intro k
    induction k with
    | zero =>
      intro _ x' hx' hr' g' hg'
      refine ⟨[], by simp, ?_⟩
      simp only [List.prod_nil]
      exact TrivialMonodromyDisjointDisks.monodromy_eq_one_of_disjoint_re_disks hC R x' (Y L) (H (L + 1)) (ρ L) g' hx' (by simpa using hr')
        (fun θ i => ((hFamily L le_rfl θ).2 i).1)
        (fun i j hij => ((hFamily L le_rfl 0).2 i).2 j (hHL.ne hij)) hg'
    | succ k ih =>
      intro hk x' _ hr' g' hg'
      obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, hColBound2, -⟩ := hSingleStep (L - (k + 1)) (by omega) x' hr' g' hg'
      obtain ⟨hLiftMem14, hLiftSpec15, rfl⟩ := ih (by omega) x₂ hx₂
        (by rw [show L - k = L - (k + 1) + 1 by omega]; exact hr₂) g₂ hg₂
      refine ⟨hLiftMem14 ++ [g₁], fun ψ hψ => ?_, by simp [List.prod_append]⟩
      rcases List.mem_append.1 hψ with h | h
      · exact hLiftSpec15 ψ h
      · rw [List.mem_singleton.1 h]; exact ⟨col, hcol, hColBound2⟩
  have hr0 : ∀ θ, monicPolyOfCoeffs (x θ).1 = ∏ i, (X - C (Y 0 θ i)) := fun θ => by rw [hYNonneg]; exact hvSpec8 θ
  obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, hColBound2, hrel⟩ := hSingleStep 0 hL x hr0 g hYNonneg2
  obtain ⟨hLiftMem14, hLiftSpec15, rfl⟩ := hStepInduction (L - 1) (by omega) x₂ hx₂
    (by rw [show L - (L - 1) = 0 + 1 by omega]; exact hr₂) g₂ hg₂
  refine ⟨col, g₁, hLiftMem14, rfl, hcol, hColBound2, hLiftSpec15, fun p q i j hp hq => ?_⟩
  have hz : Y 0 0 = y (circleMap 0 r ω) := by rw [hYNonneg]; simp
  rw [← hz] at hp hq
  rw [hrel p q i j hp hq, hHPos]

end ArithmeticCore.MilnorWood2.RootMonodromy
