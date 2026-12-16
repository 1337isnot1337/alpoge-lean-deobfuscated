/- Reading edition
Proves scaling and shift identities for pair2, positive homogeneity of eval3
under F.PositivelyHomogeneous for t ≥ 0, and for nonzero tensors a cut bound via
Reaches.value_le and convexity of eval3 in geometry and (s, a) via ex_log_convex.
-/

module

public import P.Auxiliary.P.PairingProductsAndRowComparison

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BoostedLimit

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem scale_scale (e : WeightedTensorFamily A) (a b : ℝ) : (e.scaleGeometryAndWeights a).scaleGeometryAndWeights b =
    e.scaleGeometryAndWeights (b * a) := by
  simp only [WeightedTensorFamily.scaleGeometryAndWeights, smul_smul, mul_assoc]

omit [Fintype A] in
theorem up_zero (e : WeightedTensorFamily A) : e.up 0 = e := by
  simp only [WeightedTensorFamily.up, add_zero]

omit [Fintype A] in
theorem scale_up_eq_up_scale (e : WeightedTensorFamily A) (c t : ℝ) : (e.up c).scaleGeometryAndWeights t =
    (e.scaleGeometryAndWeights t).up (t * c) := by
  simp only [WeightedTensorFamily.up, WeightedTensorFamily.scaleGeometryAndWeights, mul_add]
  rfl

theorem scale_base_eq_base (t : ℝ) : (WeightedTensorFamily.basis2 A).scaleGeometryAndWeights t = WeightedTensorFamily.basis2 A := by
  simp only [WeightedTensorFamily.basis2, WeightedTensorFamily.scaleGeometryAndWeights, smul_zero, mul_zero]

theorem basis_radius : (WeightedTensorFamily.basis2 A).radius2 = 0 := by
  simp [WeightedTensorFamily.basis2, WeightedTensorFamily.radius2]

theorem stack_up_eq_up_sum {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, WeightedTensorFamily (B p)) (c : P → ℝ) :
    (WeightedTensorFamily.stack fun p => (e p).up (c p)) = (WeightedTensorFamily.stack e).up (∑ p, c p) := by
  simp only [WeightedTensorFamily.stack, WeightedTensorFamily.up, sum_add_distrib]
  rfl

theorem exists_identity_tensor_ne_zero [Nonempty A] : ∃ ω, (WeightedTensorFamily.basis2 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (WeightedTensorFamily.basis2 A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [WeightedTensorFamily.basis2] at h1

theorem pair_base_T_ne_zero (s : ℝ) {u : WeightedTensorFamily A} (hu : ∃ ω, u.T ω ≠ 0) : (pair2 s (WeightedTensorFamily.basis2 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (pair2 s (WeightedTensorFamily.basis2 A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [pair2, contract2, WeightedTensor.up, WeightedTensorFamily.basis2, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem pair_scale_eq_scale_pair (s t : ℝ) (τ u : WeightedTensorFamily A) : pair2 (t * s) (τ.scaleGeometryAndWeights t)
    (u.scaleGeometryAndWeights t) = (pair2 s τ u).scaleGeometryAndWeights t := by
  simp only [pair2, contract2, WeightedTensor.up, WeightedTensor.scaleGeometryAndWeights, WeightedTensor.withGeometry,
      WeightedTensorFamily.scaleGeometryAndWeights]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem pair_scale_value_eq_mul (hF : F.PositivelyHomogeneous) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : WeightedTensorFamily A) :
    (pair2 (t * s) (τ.scaleGeometryAndWeights t) (u.scaleGeometryAndWeights t)).eval3 F = t * (pair2 s τ u).eval3 F := by
  rw [pair_scale_eq_scale_pair, WeightedTensor.value_scale F hF _ ht]

theorem pair_up_value_eq_add (s c : ℝ) (τ u : WeightedTensorFamily A) : (pair2 s (τ.up c) u).eval3 F = (pair2 s τ u).eval3 F + c := by
  rw [← WeightedTensor.value_up]
  congr 1
  simp only [pair2, contract2, WeightedTensor.up, WeightedTensorFamily.up]
  congr 1
  ring

theorem self_value_scale_eq_mul (hF : F.PositivelyHomogeneous) {t : ℝ} (ht : 0 ≤ t) (τ : WeightedTensorFamily A) :
    (τ.scaleGeometryAndWeights t).evalAtBasis F = t * τ.evalAtBasis F := by
  have h := pair_scale_value_eq_mul F hF 0 ht τ (WeightedTensorFamily.basis2 A)
  rwa [mul_zero, scale_base_eq_base] at h

theorem self_value_up_eq_add (c : ℝ) (τ : WeightedTensorFamily A) : (τ.up c).evalAtBasis F =
    τ.evalAtBasis F + c := pair_up_value_eq_add F 0 c τ _

theorem ex_eq_exp_value {a : WeightedTensor} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.eval3 F / G) := by simp [WeightedTensor.ex, h]

theorem pair_base_base_value_zero [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (pair2 s (WeightedTensorFamily.basis2 A)
    (WeightedTensorFamily.basis2 A)).eval3 F = 0 := by
  have h := ex_identity_pair_eq_one (A := A) F hs 1
  rwa [ex_eq_exp_value F (pair_base_T_ne_zero s exists_identity_tensor_ne_zero), div_one, Real.exp_eq_one_iff] at h

theorem pair_value_le_base_add_self (s : ℝ) {τ u : WeightedTensorFamily A} (h : (pair2 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (pair2 0 τ (WeightedTensorFamily.basis2 A)).T ≠ 0) :
    (pair2 s τ u).eval3 F ≤ (pair2 s (WeightedTensorFamily.basis2 A) u).eval3 F + τ.evalAtBasis F := by
  have cut := WeightedTensor.Reaches.value_le F (pair_reaches_product_zero_shift s τ u) h
  rwa [WeightedTensor.value_mul F (pair_base_T_ne_zero s hu) (by exact hτ), WeightedTensor.value_shift F _ hτ] at cut

theorem eval_with_geometry_convex (a : WeightedTensor) (h : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v,
    a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.withGeometry ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).eval3 F ≤
      (1 - θ) * (a.withGeometry y w c).eval3 F + θ * (a.withGeometry y' w' c').eval3 F := by
  have key := WeightedTensor.ex_log_convex F a y y' w w' c c' hθ one_pos
  rw [ex_eq_exp_value F (by exact h), ex_eq_exp_value F (by exact h), ex_eq_exp_value F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem pair_value_convex_in_scale {τ u : WeightedTensorFamily A} (h : (pair2 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (pair2 ((1 - θ) * s + θ * s') τ (u.scaleGeometryAndWeights ((1 - θ) * a + θ * a'))).eval3 F ≤
      (1 - θ) * (pair2 s τ (u.scaleGeometryAndWeights a)).eval3 F + θ * (pair2 s' τ (u.scaleGeometryAndWeights a')).eval3 F := by
  refine le_of_eq_of_le ?_ (eval_with_geometry_convex F (pair2 0 τ u) h (pair2 s τ (u.scaleGeometryAndWeights a)).y
      (pair2 s' τ (u.scaleGeometryAndWeights a')).y
    (pair2 s τ (u.scaleGeometryAndWeights a)).wt (pair2 s' τ (u.scaleGeometryAndWeights a')).wt (pair2 s τ
        (u.scaleGeometryAndWeights a)).w0 (pair2 s' τ (u.scaleGeometryAndWeights a')).w0 hθ)
  congr 1
  simp only [pair2, contract2, WeightedTensor.up, WeightedTensor.withGeometry, WeightedTensorFamily.scaleGeometryAndWeights]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end AuxiliaryTheory.PlanarValuation.BoostedLimit
