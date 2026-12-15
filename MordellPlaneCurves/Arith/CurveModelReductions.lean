import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic
import MordellPlaneCurves.Arith.ModelSpecs
import MordellPlaneCurves.Arith.NumberFieldBasis
import MordellPlaneCurves.Arith.PolynomialHeights
import MordellPlaneCurves.Arith.ResultantBounds
import MordellPlaneCurves.Arith.SmoothPlaneForms
import MordellPlaneCurves.Arith.SmoothPlaneHeights
import MordellPlaneCurves.Arith.SmoothPlaneShear
import MordellPlaneCurves.Arith.WittModelSpecs

/-!
# Superelliptic and Smooth Plane Curve Reductions to `ModelData`

Reading edition of project 11 curve-model reduction modules:
- `P.M30392` (lines 1–57): superelliptic model reduction proving
  `SuperellipticModelSpec (fun _ m => m + 2)` and
  `SuperellipticModelReductionProp (fun _ m => m + 2)` (`superellipticModelSpec_holds` / `w174230`).
- `P.M93058` (lines 1–199): finiteness avoidance for choosing a small integer parameter
  `j ≤ 2 * N ^ 3` such that `diffForm G 1 j (MvPolynomial.C (j ^ 2))` does not vanish
  over discriminant zeros when the gradient never vanishes (`exists_small_nonvanishing_diffForm_param` /
  `w963491`).
- `P.M83681` (lines 1–44): resultant common-divisor degree bound for `normalizedShear G u v`
  (`exists_small_normalizedShear_gcd_bound` / `w053365`).
- `P.M93694` (lines 1–101): smooth plane curve reduction proving
  `SmoothPlaneModelSpec (fun N => 100 * (N + 1) ^ 6)` and
  `SmoothTernaryModelReductionProp (fun N => 100 * (N + 1) ^ 6)`
  (`smoothPlaneModelSpec_holds` / `w836797`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
assembly modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial

/-! ### Superelliptic Curve Model Reduction (`P.M30392`) -/

-- Project 11 · P.M30392 · lines 10–57
section SuperellipticReduction

-- w041655
private theorem absLogHt_add_nat_le {F : Type} [Field F] [NumberField F] (y : F) (n : ℕ) :
    absoluteLogHeight (y + n) ≤ absoluteLogHeight y + n * Real.log 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (absoluteLogHeight_arith_identities F (y + n)).1
    push_cast
    rw [← add_assoc]
    linarith

-- w133175
private theorem exists_nat_eval_ne_zero {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : f ≠ 0) :
    ∃ j ≤ f.natDegree, f.eval (j : F) ≠ 0 := by
  by_contra! H
  apply hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (ι := Fin (f.natDegree + 1))
    (f := fun i => ((i : ℕ) : F)) (fun i k hik => Fin.ext (Nat.cast_injective hik))
    (fun i => H i (Nat.lt_succ_iff.mp i.2)) ?_
  simp

/-- Superelliptic curve model reduction `SuperellipticModelSpec (fun _ m => m + 2)`. (`w174230`) -/
theorem superellipticModelSpec_holds : SuperellipticModelSpec (fun _ m => m + 2) := by
  intro N m a F _ _ hN ha hm f hf hfm
  have hf0 : f ≠ 0 := hf.ne_zero
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  have hN1 : 1 ≤ N := by omega
  have haN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hdeg : f.natDegree = a * N ∨ f.natDegree + 1 = a * N := by rw [hfm]; exact hm
  have hle : f.natDegree ≤ a * N := by omega
  obtain ⟨j, hj, hjnz⟩ := exists_nat_eval_ne_zero hf0
  refine ⟨superellipticForm f (a * N) N, 1, (j : F), 0, ⟨ha1, hN, isBivariateForm_superellipticForm f hN1,
    MvPolynomial.isHomogeneous_zero _ _ _, irreducible_map_superellipticForm hf hN1 hdeg haN,
      fun h h1 h2 => ?_⟩,
    ?_, fun s t hst => ?_⟩
  · rw [totalDegree_eq_zero_of_dvd_superelliptic_resultants hf hN1 hdeg hjnz h1 h2, zero_add]
    have h3 : 3 * N ≤ a * (N - 1) * N := Nat.mul_le_mul_right N ha
    have h4 : a * N * (N - 1) = a * (N - 1) * N := by ring
    omega
  · have hG := bivariatePolyHeight_superellipticForm_le (N := N) hle hN1
    have hU : 0 ≤ polyHeight f := Finset.sum_nonneg fun _ _ =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have h1 : absoluteLogHeight (1 : F) = 0 := by simp [absoluteLogHeight, Height.logHeight₁_one]
    have h0 : mvPolyHeight (0 : BivariatePoly F) = 0 := by simp [mvPolyHeight]
    have hj' : absoluteLogHeight (j : F) ≤ m := by
      have h := absLogHt_add_nat_le (0 : F) j
      rw [zero_add, show absoluteLogHeight (0 : F) = 0 by
          simp [absoluteLogHeight, Height.logHeight₁_zero], zero_add] at h
      have hl : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast hfm ▸ hj
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast
    rw [h1, h0]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hU]
  · rw [eval₂_superellipticForm hle, hst, sub_self]

/-- Alias of `superellipticModelSpec_holds` typed as `SuperellipticModelReductionProp`. (`w174230`) -/
theorem superellipticModelReductionProp_holds :
    SuperellipticModelReductionProp (fun _ m => m + 2) :=
  superellipticModelSpec_holds

end SuperellipticReduction

/-! ### Small Parameter Choice for Sheared Plane Curves (`P.M93058`, `P.M83681`) -/

section SmoothPlaneDiffFormChoice

variable {F : Type} [Field F]

-- Project 11 · P.M93058 · lines 10–198

-- w310208
private theorem eval_scaled_bivariate {K : Type} [Field K] {n : ℕ} {P : BivariatePoly K}
    (hP : P.IsHomogeneous n) (c x z : K) :
    MvPolynomial.eval ![c * x, c * z] P = c ^ n * MvPolynomial.eval ![x, z] P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := exponent_sum_eq_degree hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [← h, pow_add]
  ring

-- w541129
private theorem evalTernary_scaled_of_deg {K : Type} [Field K] {n : ℕ} {H : (BivariatePoly K)[X]}
    (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i)) (hz : ∀ i, n < i → H.coeff i = 0)
    (c x y z : K) :
    evalTernary H (c * x) (c * y) (c * z) = c ^ n * evalTernary H x y z := by
  have hd : H.natDegree < n + 1 := Nat.lt_succ_of_le
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hz)
  unfold evalTernary
  rw [Polynomial.eval₂_eq_sum_range' _ hd, Polynomial.eval₂_eq_sum_range' _ hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [eval_scaled_bivariate (hH i), mul_pow,
    show c ^ n = c ^ (n - i) * c ^ i by rw [← pow_add, Nat.sub_add_cancel hi]]
  ring

-- w974256
private theorem evalTernary_liftBivariateForm_scaled {K : Type} [Field K] [Algebra F K] {n : ℕ}
    {H : (BivariatePoly F)[X]} (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i))
    (hz : ∀ i, n < i → H.coeff i = 0) (c x y z : K) :
    evalTernary (liftBivariateForm K H) (c * x) (c * y) (c * z) =
      c ^ n * evalTernary (liftBivariateForm K H) x y z :=
  evalTernary_scaled_of_deg
    (fun i => by rw [liftBivariateForm, Polynomial.coeff_map]; exact (hH i).map _)
    (fun i hi => by rw [liftBivariateForm, Polynomial.coeff_map, hz i hi, map_zero]) c x y z

-- w191065
private theorem evalTernary_liftBivariateForm_diffForm (K : Type) [Field K] [Algebra F K]
    (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F) (x y z : K) :
    evalTernary (liftBivariateForm K (diffForm G α β lam)) x y z =
      algebraMap F K α * evalTernary (liftBivariateForm K (pderivPoly 0 G)) x y z +
        algebraMap F K β * evalTernary (liftBivariateForm K (pderivPoly 1 G)) x y z +
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F K) lam) *
          evalTernary (liftBivariateForm K (derivative G)) x y z := by
  simp only [evalTernary, liftBivariateForm, diffForm, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    MvPolynomial.map_C, MvPolynomial.eval_C]

-- w749066
private theorem eval_dehomogenize_bivariate {K : Type} [Field K] (P : BivariatePoly K) (t : K) :
    (dehomogenize P).eval t = MvPolynomial.eval ![1, t] P := by
  have h : (Polynomial.evalRingHom t).comp dehomogenize = MvPolynomial.eval ![1, t] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize]
    · intro i
      fin_cases i <;> simp [dehomogenize]
  exact RingHom.congr_fun h P

-- v708517
private theorem shear_param_card_bound (N : ℕ) : (N * (1 * (N - 1)) + 1) * (N * 2) ≤ 2 * N ^ 3 := by
  rcases N with _ | M
  · simp
  · simp only [one_mul, Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (M * M), Nat.zero_le M]

private theorem coeff_pderivPoly' {K : Type} [Field K] (i : Fin 2) (G : (BivariatePoly K)[X])
    (n : ℕ) : (pderivPoly i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [pderivPoly, Polynomial.coeff_monomial, h]

private theorem isHomogeneous_resultantNorm_derivative' {K : Type} [Field K] {N : ℕ}
    {G : (BivariatePoly K)[X]} (hF : IsBivariateForm 1 N G) :
    (resultantNorm G (derivative G)).IsHomogeneous (N * (1 * (N - 1))) := by
  refine resultantNorm_isHomogeneous hF (fun i => ?_) fun i hi => ?_
  · rw [coeff_derivative]
    by_cases hiN : i + 1 ≤ N
    · have h1 := (hF.hom (i + 1) hiN).mul (MvPolynomial.isHomogeneous_C _ ((i : K) + 1))
      rw [← map_natCast (MvPolynomial.C : K →+* BivariatePoly K), ← map_one MvPolynomial.C,
        ← map_add]
      simpa only [add_zero, show 1 * (N - 1) - 1 * i = 1 * (N - (i + 1)) by omega] using h1
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; omega), zero_mul]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; omega), zero_mul]

private theorem coeff_diffForm_const_isHomogeneous {K : Type} [Field K] {N : ℕ}
    {G : (BivariatePoly K)[X]} (hF : IsBivariateForm 1 N G) (α β c : K) (i : ℕ) :
    ((diffForm G α β (MvPolynomial.C c)).coeff i).IsHomogeneous (N - 1 - i) := by
  simp only [diffForm, coeff_add, coeff_C_mul, coeff_pderivPoly', coeff_derivative]
  rcases lt_or_ge i N with hi | hi
  · have hGi : (G.coeff i).IsHomogeneous (N - i) := by simpa using hF.hom i hi.le
    have hx (k : K) (idx : Fin 2) :
        (MvPolynomial.C k * MvPolynomial.pderiv idx (G.coeff i)).IsHomogeneous (N - 1 - i) := by
      convert (MvPolynomial.isHomogeneous_C _ k).mul (pderiv_is_homogeneous hGi idx)
        using 1
      omega
    have hd : (MvPolynomial.C c * (G.coeff (i + 1) * ((i : BivariatePoly K) + 1))).IsHomogeneous
        (N - 1 - i) := by
      have hGi1 : (G.coeff (i + 1)).IsHomogeneous (N - (i + 1)) := by
        simpa using hF.hom (i + 1) hi
      have h1 : ((i : BivariatePoly K) + 1).IsHomogeneous 0 := by
        rw [← map_natCast (MvPolynomial.C : K →+* BivariatePoly K), ← map_one MvPolynomial.C,
          ← map_add]
        exact MvPolynomial.isHomogeneous_C _ _
      convert (MvPolynomial.isHomogeneous_C _ c).mul (hGi1.mul h1) using 1
      omega
    exact ((hx α 0).add (hx β 1)).add hd
  · have hpi (idx : Fin 2) : MvPolynomial.pderiv idx (G.coeff i) = 0 := by
      rcases hi.eq_or_lt with rfl | hlt
      · rw [← hF.deg, hF.monic.coeff_natDegree, Derivation.map_one_eq_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; exact hlt), map_zero]
    rw [hpi 0, hpi 1, coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; omega)]
    simp [MvPolynomial.isHomogeneous_zero]

private theorem coeff_diffForm_const_eq_zero {K : Type} [Field K] {N : ℕ}
    {G : (BivariatePoly K)[X]} (hF : IsBivariateForm 1 N G) (α β c : K) {i : ℕ} (hi : N ≤ i) :
    (diffForm G α β (MvPolynomial.C c)).coeff i = 0 := by
  simp only [diffForm, coeff_add, coeff_C_mul, coeff_pderivPoly', coeff_derivative]
  have hpi (idx : Fin 2) : MvPolynomial.pderiv idx (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | hlt
    · rw [← hF.deg, hF.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; exact hlt), map_zero]
  rw [hpi 0, hpi 1, coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; omega)]
  simp

/-- Assume the gradient never vanishes projectively and the discriminant is nonzero.
For some natural number `j ≤ 2 * N ^ 3`, the form `diffForm G 1 j (MvPolynomial.C (j ^ 2))` is
nonzero at every zero `(x,y,z)` of `G` over a discriminant zero `(x,z) ≠ (0,0)`. (`w963491`) -/
theorem exists_small_nonvanishing_diffForm_param [CharZero F] {N : ℕ} {G : (BivariatePoly F)[X]}
    (hF : IsBivariateForm 1 N G) (hΔ : resultantNorm G (derivative G) ≠ 0)
    (hGrad : ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      evalTernary (liftBivariateForm _ (pderivPoly 0 G)) x y z ≠ 0 ∨
        evalTernary (liftBivariateForm _ (pderivPoly 1 G)) x y z ≠ 0 ∨
        evalTernary (liftBivariateForm _ (derivative G)) x y z ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) (resultantNorm G (derivative G))) = 0 →
      evalTernary (liftBivariateForm _ G) x y z = 0 →
      evalTernary (liftBivariateForm _ (diffForm G 1 j (MvPolynomial.C ((j : F) ^ 2)))) x y z ≠ 0 := by
  classical
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap
      (algebraMap F _).injective
  have hΔhom : (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
      (resultantNorm G (derivative G))).IsHomogeneous
      (N * (1 * (N - 1))) := (isHomogeneous_resultantNorm_derivative' hF).map _
  have hΔnz : MvPolynomial.map (algebraMap F (AlgebraicClosure F))
      (resultantNorm G (derivative G)) ≠ 0 := by
    intro h
    apply hΔ
    apply MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
    rw [map_zero]
    exact h
  obtain ⟨p, hp⟩ : ∃ p : (AlgebraicClosure F)[X],
      p = dehomogenize (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
          (resultantNorm G (derivative G))) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := by
    intro h
    refine hΔnz (eq_of_dehomogenize_eq hΔhom (MvPolynomial.isHomogeneous_zero _ _ _) ?_)
    rw [← hp, h, map_zero]
  have hT : p.roots.toFinset.card ≤ N * (1 * (N - 1)) :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans
      (hp ▸ (nat_degree_dehomogenize_le_total_degree _).trans (hΔhom.totalDegree hΔnz).le))
  obtain ⟨B, hB⟩ : ∃ B : Finset (AlgebraicClosure F × AlgebraicClosure F),
      B = insert (0, 1) (p.roots.toFinset.image fun t => (1, t)) := ⟨_, rfl⟩
  have hBc : B.card ≤ N * (1 * (N - 1)) + 1 := by
    rw [hB]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hT) 1)
  have hGmonic : (liftBivariateForm (AlgebraicClosure F) G).Monic := hF.monic.map _
  obtain ⟨Y, hY⟩ : ∃ Y : AlgebraicClosure F × AlgebraicClosure F → Finset (AlgebraicClosure F),
      ∀ b, Y b = ((liftBivariateForm (AlgebraicClosure F) G).map
          (MvPolynomial.eval ![b.1, b.2])).roots.toFinset :=
    ⟨_, fun _ => rfl⟩
  have hYcard : ∀ b, (Y b).card ≤ N := fun b => by
    rw [hY]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (le_of_eq ?_))
    rw [hGmonic.natDegree_map, liftBivariateForm, hF.monic.natDegree_map, hF.deg]
  obtain ⟨Q, hQ⟩ : ∃ Q : AlgebraicClosure F × AlgebraicClosure F → AlgebraicClosure F →
      (AlgebraicClosure F)[X],
      ∀ b y, Q b y = C (evalTernary (liftBivariateForm _ (derivative G)) b.1 y b.2) * X ^ 2 +
        C (evalTernary (liftBivariateForm _ (pderivPoly 1 G)) b.1 y b.2) * X +
        C (evalTernary (liftBivariateForm _ (pderivPoly 0 G)) b.1 y b.2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset (AlgebraicClosure F),
      J = B.biUnion fun b => (Y b).biUnion fun y => (Q b y).roots.toFinset := ⟨_, rfl⟩
  have hJcard : J.card ≤ B.card * (N * 2) := by
    rw [hJ]
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (N * 2) fun b _ => ?_).trans (le_of_eq (smul_eq_mul _ _))
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun y _ => ?_).trans ?_
    · rw [hQ]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_quadratic_le)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right 2 (hYcard b)
  have hlt : J.card < ((Finset.range (2 * N ^ 3 + 1)).image fun j : ℕ =>
      (j : AlgebraicClosure F)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (hJcard.trans ((Nat.mul_le_mul_right _ hBc).trans
      (shear_param_card_bound N)))
  obtain ⟨e, he, heJ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), fun x y z hxz hΔxz hGxyz hdiff => heJ ?_⟩
  obtain ⟨c, hc, hb⟩ : ∃ c : AlgebraicClosure F, c ≠ 0 ∧ (c * x, c * z) ∈ B := by
    rw [hB]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := hxz.resolve_left (not_not.2 hx)
      refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
      rw [hx, mul_zero, inv_mul_cancel₀ hz]
      exact Finset.mem_insert_self _ _
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [inv_mul_cancel₀ hx]
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x⁻¹ * z, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hp, eval_dehomogenize_bivariate]
      have h := eval_scaled_bivariate hΔhom x⁻¹ x z
      rw [inv_mul_cancel₀ hx, hΔxz, mul_zero] at h
      exact h
  have hGhom : ∀ i, (G.coeff i).IsHomogeneous (N - i) := fun i => by
    by_cases hi : i ≤ N
    · have h := hF.hom i hi
      rwa [one_mul] at h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; omega)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  have hGz : ∀ i, N < i → G.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; exact hi)
  have hdiffhom : ∀ i,
      ((diffForm G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i).IsHomogeneous (N - 1 - i) :=
    coeff_diffForm_const_isHomogeneous hF 1 (j : F) ((j : F) ^ 2)
  have hdiffz : ∀ i, N - 1 < i →
      (diffForm G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i = 0 := fun i hi =>
    coeff_diffForm_const_eq_zero hF 1 (j : F) ((j : F) ^ 2) (by omega)
  have hGc : evalTernary (liftBivariateForm _ G) (c * x) (c * y) (c * z) = 0 := by
    rw [evalTernary_liftBivariateForm_scaled hGhom hGz, hGxyz, mul_zero]
  have hfb := evalTernary_liftBivariateForm_scaled (K := AlgebraicClosure F) hdiffhom hdiffz c x y z
  rw [hdiff, mul_zero, evalTernary_liftBivariateForm_diffForm] at hfb
  simp only [map_one, map_natCast, map_pow, one_mul] at hfb
  have hcxyz : c * x ≠ 0 ∨ c * y ≠ 0 ∨ c * z ≠ 0 := by
    rcases hxz with h | h
    · exact Or.inl (mul_ne_zero hc h)
    · exact Or.inr (Or.inr (mul_ne_zero hc h))
  have hQnz : Q (c * x, c * z) (c * y) ≠ 0 := by
    intro h0
    rw [hQ] at h0
    rcases hGrad _ _ _ hcxyz with h | h | h
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 0) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 1) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 2) h0
  have hy : c * y ∈ Y (c * x, c * z) := by
    rw [hY, Multiset.mem_toFinset, mem_roots ((hGmonic.map _).ne_zero), IsRoot.def,
      Polynomial.eval_map]
    exact hGc
  have hjroot : (Q (c * x, c * z) (c * y)).IsRoot (j : AlgebraicClosure F) := by
    rw [hQ, IsRoot.def]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination hfb
  rw [hJ]
  exact Finset.mem_biUnion.2 ⟨_, hb, Finset.mem_biUnion.2
      ⟨_, hy, Multiset.mem_toFinset.2 ((mem_roots hQnz).2 hjroot)⟩⟩

-- Project 11 · P.M83681 · lines 14–43
/-- For a smooth projective plane curve `G` of degree `N ≥ 4` and `(u, v)` with `G(u, 1, v) ≠ 0`,
there exists `j ≤ 2 * N ^ 3` satisfying the `ModelData.R` resultant common-divisor degree bound for
`normalizedShear G u v`. (`w053365`) -/
theorem exists_small_normalizedShear_gcd_bound [CharZero F] {N : ℕ} (hN : 4 ≤ N)
    {G : MvPolynomial (Fin 3) F} (hS : IsSmoothPlaneCurve N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : BivariatePoly F,
      h ∣ resultantNorm (normalizedShear G u v) (derivative (normalizedShear G u v)) →
      h ∣ resultantNorm (normalizedShear G u v)
        (diffForm (normalizedShear G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
      h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := normalizedShear G u v
  have hF : IsBivariateForm 1 N G' := isBivariateForm_normalizedShear hS.1 hc
  have hΔ : resultantNorm G' (derivative G') ≠ 0 :=
    resultantNorm_derivative_ne_zero_of_monic_irreducible hF.monic (irreducible_liftBivariateForm_normalizedShear hS hc)
  obtain ⟨j, hj, hnz⟩ := exists_small_nonvanishing_diffForm_param hF hΔ
    fun x y z hp => exists_evalTernary_deriv_ne_zero_of_isSmoothPlaneCurve hS hc hp
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have hΔhom : (resultantNorm G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) :=
    isHomogeneous_resultantNorm_derivative' hF
  have h0 : h.totalDegree = 0 := by
    refine totalDegree_eq_zero_of_dvd_no_common_zero hΔhom hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [map_resultantNorm _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (eval_resultantNorm_eq_zero_iff (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _
          x z).1 hΦ
    exact hnz x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end SmoothPlaneDiffFormChoice

/-! ### Smooth Plane Curve Model Reduction (`P.M93694`) -/

-- Project 11 · P.M93694 · lines 8–100
section SmoothPlaneReduction

section HeightHelpers

variable {F : Type} [Field F] [NumberField F]

-- w552000
private theorem absLogHt_nonneg (x : F) : 0 ≤ absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

-- w658758
private theorem absLogHt_one : absoluteLogHeight (1 : F) = 0 := by
  rw [absoluteLogHeight, Height.logHeight₁_one, zero_div]

-- w229109
private theorem absLogHt_natCast_le (n : ℕ) : absoluteLogHeight (n : F) ≤ n := by
  have h := absLogHt_add_nat_le (0 : F) n
  have h0 : absoluteLogHeight (0 : F) = 0 := by
    rw [absoluteLogHeight, Height.logHeight₁_zero, zero_div]
  rw [zero_add, h0, zero_add] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

-- w834171
private theorem mvPolyHeight_C_le {σ : Type} (c : F) :
    mvPolyHeight (MvPolynomial.C c : MvPolynomial σ F) ≤ absoluteLogHeight c := by
  classical
  unfold mvPolyHeight
  by_cases hc : c = 0
  · subst hc
    simp [absLogHt_nonneg]
  · simp [MvPolynomial.support_C, hc]

-- w893037
private theorem mvPolyHeight_nonneg' {σ : Type} (P : MvPolynomial σ F) : 0 ≤ mvPolyHeight P :=
  Finset.sum_nonneg fun _ _ => absLogHt_nonneg _

end HeightHelpers

/-- Smooth plane curve model reduction `SmoothPlaneModelSpec (fun N => 100 * (N + 1) ^ 6)`.
(`w836797`) -/
theorem smoothPlaneModelSpec_holds : SmoothPlaneModelSpec (fun N => 100 * (N + 1) ^ 6) := by
  intro N F _ _ hN G hS
  have hG0 : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hS.2 (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
    simp at hi
  obtain ⟨u, v, hu, hv, hc⟩ := exists_small_nonvanishing_shear_point hS.1 hG0
  obtain ⟨j, hj, hR⟩ := exists_small_normalizedShear_gcd_bound hN hS hc
  have hH := bivariatePolyHeight_normalizedShear_le (F := F) hS.1 hu hv
  have hA := mvPolyHeight_nonneg' G
  set A := mvPolyHeight G with hAdef
  set Q : ℝ := ((N : ℝ) + 1) ^ 6 with hQdef
  have hQ1 : (1 : ℝ) ≤ Q := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hQ2 : ((N : ℝ) + 1) ^ 2 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have hQ3 : ((N : ℝ) + 1) ^ 3 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have hQA : 0 ≤ Q * A := mul_nonneg (by linarith) hA
  refine ⟨normalizedShear G u v, 1, j, MvPolynomial.C ((j : F) ^ 2),
    ⟨le_rfl, by omega, isBivariateForm_normalizedShear hS.1 hc, MvPolynomial.isHomogeneous_C _ _,
      irreducible_liftBivariateForm_normalizedShear hS hc, hR⟩, ?_, ?_⟩
  · have hj1 : (j : ℝ) ≤ 2 * Q := by
      have : j ≤ 2 * (N + 1) ^ 6 :=
        hj.trans (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num))))
      rw [hQdef]
      exact_mod_cast this
    have hj2 : ((j ^ 2 : ℕ) : ℝ) ≤ 4 * Q := by
      have : j ^ 2 ≤ 4 * (N + 1) ^ 6 := by
        calc j ^ 2 ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hj 2
          _ = 4 * N ^ 6 := by ring
          _ ≤ 4 * (N + 1) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
      rw [hQdef]
      exact_mod_cast this
    have h3 := absLogHt_add_nat_le (0 : F) j
    have h4 : mvPolyHeight (MvPolynomial.C ((j : F) ^ 2) : BivariatePoly F) ≤ ((j ^ 2 : ℕ) : ℝ) := by
      refine (mvPolyHeight_C_le _).trans ?_
      have := absLogHt_add_nat_le (0 : F) (j ^ 2)
      rw [zero_add, show absoluteLogHeight (0 : F) = 0 by
          simp [absoluteLogHeight, Height.logHeight₁_zero], zero_add] at this
      have hl : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have hpow : absoluteLogHeight (((j ^ 2 : ℕ) : F)) ≤ ((j ^ 2 : ℕ) : ℝ) := by
        nlinarith [(Nat.cast_nonneg (j ^ 2) : (0 : ℝ) ≤ ((j ^ 2 : ℕ) : ℝ))]
      simpa [Nat.cast_pow] using hpow
    have hjle : absoluteLogHeight (j : F) ≤ j := by
      rw [zero_add, show absoluteLogHeight (0 : F) = 0 by
          simp [absoluteLogHeight, Height.logHeight₁_zero], zero_add] at h3
      have hl : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [absLogHt_one]
    push_cast
    nlinarith
  · intro P _ hPG i k hi
    push_cast
    rcases absoluteLogHeight_ratio_le_or_exists_shear_root hS.1 hu hv hc hPG hi with
        h | ⟨s, t, hst, h⟩
    · left
      nlinarith
    · right
      refine ⟨s, t, hst, ?_⟩
      have hT := absLogHt_nonneg t
      have h5 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + absoluteLogHeight t) ≤ 3 * Q * (1 + absoluteLogHeight t) := by
        gcongr
      have hQt : 0 ≤ Q * absoluteLogHeight t := mul_nonneg (by linarith) hT
      nlinarith

/-- Alias of `smoothPlaneModelSpec_holds` typed as `SmoothTernaryModelReductionProp`. (`w836797`) -/
theorem smoothTernaryModelReductionProp_holds :
    SmoothTernaryModelReductionProp (fun N => 100 * (N + 1) ^ 6) :=
  smoothPlaneModelSpec_holds

end SmoothPlaneReduction

end MordellPlaneCurvesReading.Arith
