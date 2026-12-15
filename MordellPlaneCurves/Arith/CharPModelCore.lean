import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import MordellPlaneCurves.Arith.ModelNormalization
import MordellPlaneCurves.Arith.WittDepthTwo

/-!
# Characteristic-p Depth-Two Witt Model Core and Nonvanishing

Reading edition of project 11 `P.M10611` Layer 3/4 arithmetic witness modules:
- `P.M02211` (lines 1–336): homogenizing weighted bivariate polynomials into `DepthTwoPoly`
  (`eval_homogenizeWeightedBivariate` / `w044560`,
  `isWeightedHomogeneous_homogenizeWeightedBivariate` / `w811418`,
  `X_zero_zero_pow_dvd_homogenizeWeightedBivariate` / `w339813`), dehomogenization
  commutation with derivatives (`dehomogenizeForm_pderivPoly_one` / `w138310`,
  `dehomogenizeForm_derivative` / `w873025`), weighted homogeneous bivariate forms
  (`IsWeightedHomogeneousBivariateForm` / `w288981`), three-variable homogenization and
  partial derivative identities (`homogenizeToThreeVars_isWeightedHomogeneous` / `w000760`,
  `pderiv_one_homogenizeToThreeVars` / `w636325`, `pderiv_two_homogenizeToThreeVars` /
  `w578474`, `map_homogenizeToThreeVars` / `w973925`), and the characteristic-`p` Euler
  identity (`depthTwo_euler_p_identity` / `w403090`).
- `P.M26163` (lines 1–333): proof of `DepthTwoNonvanishingProp` (`depthTwoNonvanishing_holds` /
  `w902490`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial Module
open RationalAbcReading.Certificates (PrimeFieldClosure)

/-! ### Homogenization, Partial Derivatives, and Euler Identity (`P.M02211`) -/

section HomogenizationAndEuler

variable {K : Type} [Field K]

-- Project 11 · P.M02211 · lines 13–80

/-- Two multivariate polynomials agreeing whenever coordinate `i` is nonzero are equal over an
infinite field. (`w439190`) -/
theorem mvPoly_eq_of_eval_ne_zero [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') :
    F = F' := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (MvPolynomial.funext fun ξ => ?_)
  by_cases hξ : ξ i = 0
  · simp [hξ]
  · simp [h ξ hξ]

-- w699805
private theorem eval_weightedScaled {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ n := by
    rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.prod,
      Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

/-- Evaluating `homogenizeWeightedBivariate a e u` at `ξ` with `ξ (0, 0) ≠ 0` recovers
`ξ (0, 0) ^ e * evalBivariate u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)`. (`w044560`) -/
theorem eval_homogenizeWeightedBivariate {a e : ℕ} {u : K[X][X]} (hu : WeightedDegLe a e u)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (homogenizeWeightedBivariate a e u) =
      ξ (0, 0) ^ e * evalBivariate u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [evalBivariate, eval_eq_sum (p := u), sum_def, eval_finsetSum, homogenizeWeightedBivariate,
    sum_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_def, map_sum, eval_mul, eval_pow, eval_C, eval_eq_sum (p := u.coeff i), sum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have := pow_ne_zero j h0
  have := pow_ne_zero (a * i) h0
  field_simp

/-- `homogenizeWeightedBivariate a e u` is weighted homogeneous of degree `e` with respect to
`depthTwoWeights a p`. (`w811418`) -/
theorem isWeightedHomogeneous_homogenizeWeightedBivariate {a e : ℕ} (p : ℕ) {u : K[X][X]}
    (hu : WeightedDegLe a e u) :
    (homogenizeWeightedBivariate a e u).IsWeightedHomogeneous (depthTwoWeights a p) e := by
  rw [homogenizeWeightedBivariate, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  have hX (v : Fin 3 × Fin 2) (k : ℕ) :=
    (MvPolynomial.isWeightedHomogeneous_X K (depthTwoWeights a p) v).pow k
  convert (((MvPolynomial.isWeightedHomogeneous_C (depthTwoWeights a p)
    ((u.coeff i).coeff j)).mul (hX (0, 0) (e - j - a * i))).mul (hX (2, 0) j)).mul
    (hX (1, 0) i) using 1
  simp only [depthTwoWeights, threeVarWeights]
  simp
  have := Nat.mul_comm i a
  omega

/-- Excess weighted-degree slack `n + m ≤ e` yields divisibility of
`homogenizeWeightedBivariate a e u` by `X (0, 0) ^ m`. (`w339813`) -/
theorem X_zero_zero_pow_dvd_homogenizeWeightedBivariate {a e : ℕ} {n : ℤ} {u : K[X][X]}
    (hu : WeightedDegLe a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : DepthTwoPoly K) ^ m ∣
      homogenizeWeightedBivariate a e u := by
  rw [homogenizeWeightedBivariate, sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  exact ((Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _).mul_right _).mul_right _

-- Project 11 · P.M02211 · lines 82–153

-- w305915
private theorem evalBivariate_dehomogenizeThreeVar (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    evalBivariate (dehomogenizeThreeVar F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeThreeVar, evalBivariate]
  | add f g hf hg =>
    simp only [dehomogenizeThreeVar, map_add, evalBivariate, eval_add] at *
    rw [hf, hg]
  | mul_X f i hf =>
    simp only [dehomogenizeThreeVar, map_mul, evalBivariate, eval_mul, MvPolynomial.aeval_X,
      MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

-- w338481
private theorem eval_dehomogenizeBivariate (c : BivariatePoly K) (t0 : K) :
    (dehomogenizeBivariate c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeBivariate]
  | add f g hf hg => simp only [dehomogenizeBivariate, map_add, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [dehomogenizeBivariate, map_mul, eval_mul, MvPolynomial.aeval_X,
      MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

-- w262661
private theorem dehomogenizeBivariate_pderiv_one (c : BivariatePoly K) :
    dehomogenizeBivariate (MvPolynomial.pderiv 1 c) = derivative (dehomogenizeBivariate c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeBivariate]
  | add f g hf hg => simp only [dehomogenizeBivariate, map_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [dehomogenizeBivariate, map_mul, Derivation.leibniz, MvPolynomial.aeval_X,
      derivative_mul, smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

/-- Dehomogenizing `pderivPoly 1 G` commutes with `coeffDeriv`. (`w138310`) -/
theorem dehomogenizeForm_pderivPoly_one (G : (BivariatePoly K)[X]) :
    dehomogenizeForm (pderivPoly 1 G) = coeffDeriv (dehomogenizeForm G) := by
  ext1 n
  rw [coeff_coeffDeriv, dehomogenizeForm, dehomogenizeForm, coeff_map, coeff_map, coeff_pderivPoly]
  exact dehomogenizeBivariate_pderiv_one _

/-- Dehomogenizing `derivative G` commutes with `derivative`. (`w873025`) -/
theorem dehomogenizeForm_derivative (G : (BivariatePoly K)[X]) :
    dehomogenizeForm (derivative G) = derivative (dehomogenizeForm G) :=
  (derivative_map G _).symm

-- w278586
private theorem isWeightedHomogeneous_rename_zero_two {a d : ℕ} {c : BivariatePoly K}
    (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (threeVarWeights a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hc (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun (i : Fin 3) (k : ℕ) => k • threeVarWeights a i)
      (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [threeVarWeights]

-- Project 11 · P.M02211 · lines 155–269

/-- Weighted homogeneity of total weight `w` for `H : (BivariatePoly K)[X]`, where `X` has weight
`a` and bivariate variables have weight `1`. (`w288981`) -/
def IsWeightedHomogeneousBivariateForm (a w : ℕ) (H : (BivariatePoly K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

-- w288981.w548430
private theorem IsWeightedHomogeneousBivariateForm.mul_le_of_mem_support {a w : ℕ}
    {H : (BivariatePoly K)[X]} (hH : IsWeightedHomogeneousBivariateForm a w H)
    {i : ℕ} (hi : i ∈ H.support) : a * i ≤ w :=
  not_lt.mp fun h => mem_support_iff.mp hi (hH.2 i h)

/-- `homogenizeToThreeVars H` is weighted homogeneous of degree `w` for `threeVarWeights a`.
(`w000760`) -/
theorem homogenizeToThreeVars_isWeightedHomogeneous {a w : ℕ} {H : (BivariatePoly K)[X]}
    (hH : IsWeightedHomogeneousBivariateForm a w H) :
    (homogenizeToThreeVars H).IsWeightedHomogeneous (threeVarWeights a) w := by
  rw [homogenizeToThreeVars, eval₂_eq_sum, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle := hH.mul_le_of_mem_support hi
  convert (isWeightedHomogeneous_rename_zero_two (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (threeVarWeights a) (1 : Fin 3)).pow i) using 1
  simp [threeVarWeights]
  have := Nat.mul_comm i a
  omega

/-- Evaluating `liftThreeVarToDepthTwo K (homogenizeToThreeVars H)` at `ξ` with `ξ (0, 0) ≠ 0`
recovers `ξ (0, 0) ^ w * evalBivariate (dehomogenizeForm H) (ξ (2, 0) / ξ (0, 0))
(ξ (1, 0) / ξ (0, 0) ^ a)`. (`w508266`) -/
theorem eval_liftThreeVarToDepthTwo_homogenizeToThreeVars {a w : ℕ} {H : (BivariatePoly K)[X]}
    (hH : IsWeightedHomogeneousBivariateForm a w H) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (liftThreeVarToDepthTwo K (homogenizeToThreeVars H)) =
      ξ (0, 0) ^ w *
        evalBivariate (dehomogenizeForm H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [liftThreeVarToDepthTwo, MvPolynomial.eval_rename, homogenizeToThreeVars, hom_eval₂,
    eval₂_eq_sum, sum_def, evalBivariate, dehomogenizeForm, eval_map, eval₂_eq_sum, sum_def,
    eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := hH.mul_le_of_mem_support hi
  have hscale :
      (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
        ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have heval := eval_weightedScaled (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [hscale] at heval
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := eval_dehomogenizeBivariate (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [dehomogenizeBivariate] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, eval_mul, eval_pow, eval_C] at *
  rw [hcomp, heval, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have := pow_ne_zero (a * i) h0
  field_simp

/-- `IsWeightedHomogeneousBivariateForm` shifts weight by `-a` under `derivative`. (`w288981.v367928`) -/
theorem IsWeightedHomogeneousBivariateForm.derivative {a w : ℕ} {H : (BivariatePoly K)[X]}
    (hH : IsWeightedHomogeneousBivariateForm a w H) :
    IsWeightedHomogeneousBivariateForm a (w - a) (Polynomial.derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

/-- `IsWeightedHomogeneousBivariateForm` shifts weight by `-1` under `pderivPoly 1`. (`w288981.w813908`) -/
theorem IsWeightedHomogeneousBivariateForm.pderivPoly_one {a w : ℕ} {H : (BivariatePoly K)[X]}
    (hH : IsWeightedHomogeneousBivariateForm a w H) :
    IsWeightedHomogeneousBivariateForm a (w - 1) (pderivPoly 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_pderivPoly, show w - 1 - a * i = w - a * i - 1 by omega]
    exact (hH.1 i).pderiv
  · rw [coeff_pderivPoly]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by
        simpa [show w - a * i = 0 by omega] using hH.1 i
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc), MvPolynomial.pderiv_C]

-- w016574
private theorem homogenizeToThreeVars_add (G H : (BivariatePoly K)[X]) :
    homogenizeToThreeVars (G + H) = homogenizeToThreeVars G + homogenizeToThreeVars H :=
  eval₂_add _ _

/-- `pderiv 1 (homogenizeToThreeVars H) = homogenizeToThreeVars (derivative H)`. (`w636325`) -/
theorem pderiv_one_homogenizeToThreeVars (H : (BivariatePoly K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (homogenizeToThreeVars H) =
      homogenizeToThreeVars (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, homogenizeToThreeVars_add, homogenizeToThreeVars_add, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [homogenizeToThreeVars, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
    ring

/-- `pderiv 2 (homogenizeToThreeVars H) = homogenizeToThreeVars (pderivPoly 1 H)`. (`w578474`) -/
theorem pderiv_two_homogenizeToThreeVars (H : (BivariatePoly K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (homogenizeToThreeVars H) =
      homogenizeToThreeVars (pderivPoly 1 H) := by
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : pderivPoly 1 (p + q) = pderivPoly 1 p + pderivPoly 1 q := by
      ext1 n
      simp only [coeff_pderivPoly, coeff_add, map_add]
    rw [hadd, homogenizeToThreeVars_add, homogenizeToThreeVars_add, map_add, hp, hq]
  | monomial n c =>
    have hmono : pderivPoly 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := by
      ext1 m
      rw [coeff_pderivPoly, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hr
    rw [hmono]
    simp only [homogenizeToThreeVars, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp
    ring

-- Project 11 · P.M02211 · lines 271–336

/-- `homogenizeToThreeVars` commutes with coefficient ring homomorphisms. (`w973925`) -/
theorem map_homogenizeToThreeVars {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (homogenizeToThreeVars G) =
      homogenizeToThreeVars (G.map (MvPolynomial.map f)) := by
  rw [homogenizeToThreeVars, homogenizeToThreeVars, hom_eval₂, eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

/-- For a form of weighted degree `e`, take the `p`th powers in the weighted Euler
identity and collect terms using `wittDet01 p a` and `wittDet02 p`. (`w403090`) -/
theorem depthTwo_euler_p_identity {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ}
    {W : MvPolynomial (Fin 3) K} (C0 : MvPolynomial (Fin 3) K)
    (hW : W.IsWeightedHomogeneous (threeVarWeights a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, liftThreeVarToDepthTwo K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) +
          liftThreeVarToDepthTwo K C0) -
      liftThreeVarToDepthTwo K (MvPolynomial.pderiv 1 W) ^ p * wittDet01 p a -
      liftThreeVarToDepthTwo K (MvPolynomial.pderiv 2 W) ^ p * wittDet02 p -
      MvPolynomial.X (0, 0) ^ p * liftThreeVarToDepthTwo K C0 =
      (e : DepthTwoPoly K) * MvPolynomial.X (0, 1) * liftThreeVarToDepthTwo K W ^ p := by
  have hnat (n : ℕ) : (n : DepthTwoPoly K) ^ p = n := by rw [← frobenius_def, map_natCast]
  have hE := congrArg (liftThreeVarToDepthTwo K) hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, threeVarWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nsmul_eq_mul, map_add, map_mul,
    map_natCast, liftThreeVarToDepthTwo, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, hnat] at hP
  simp only [map_pow, Fin.sum_univ_three, wittDet01, wittDet02, liftThreeVarToDepthTwo]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

/-- `evalBivariate` preserves subtraction. (`w964777`) -/
theorem evalBivariate_sub (u v : K[X][X]) (t0 s0 : K) :
    evalBivariate (u - v) t0 s0 = evalBivariate u t0 s0 - evalBivariate v t0 s0 := by
  simp [evalBivariate]

/-- `evalBivariate` preserves multiplication. (`w165609`) -/
theorem evalBivariate_mul (u v : K[X][X]) (t0 s0 : K) :
    evalBivariate (u * v) t0 s0 = evalBivariate u t0 s0 * evalBivariate v t0 s0 := by
  simp [evalBivariate]

/-- `evalBivariate` preserves powers. (`w217427`) -/
theorem evalBivariate_pow (u : K[X][X]) (n : ℕ) (t0 s0 : K) :
    evalBivariate (u ^ n) t0 s0 = evalBivariate u t0 s0 ^ n := by
  simp [evalBivariate]

/-- `evalBivariate` on `C h` evaluates `h` at `t0`. (`w435152`) -/
theorem evalBivariate_C (h : K[X]) (t0 s0 : K) : evalBivariate (C h) t0 s0 = h.eval t0 := by
  simp [evalBivariate]

/-- Evaluating `liftThreeVarToDepthTwo K F` for a weighted homogeneous three-variable polynomial
`F`. (`w638059`) -/
theorem eval_liftThreeVarToDepthTwo {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (threeVarWeights a) e) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (liftThreeVarToDepthTwo K F) =
      ξ (0, 0) ^ e *
        evalBivariate (dehomogenizeThreeVar F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have hscale : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ threeVarWeights a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [threeVarWeights, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [evalBivariate_dehomogenizeThreeVar, liftThreeVarToDepthTwo, MvPolynomial.eval_rename,
    hscale, eval_weightedScaled hF]

/-- Evaluating `liftThreeVarToDepthTwo K (rename ![0, 2] r)` for a homogeneous bivariate polynomial
`r`. (`w705807`) -/
theorem eval_liftThreeVarToDepthTwo_rename_zero_two {d : ℕ} {r : BivariatePoly K}
    (hr : r.IsHomogeneous d) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (liftThreeVarToDepthTwo K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (dehomogenizeBivariate r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have hscale : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [liftThreeVarToDepthTwo, MvPolynomial.eval_rename, MvPolynomial.eval_rename,
    eval_dehomogenizeBivariate, hscale, eval_weightedScaled hr]

end HomogenizationAndEuler

/-! ### Depth-Two Nonvanishing Verification (`P.M26163`) -/

section DepthTwoNonvanishing

-- Project 11 · P.M26163 · lines 12–35

-- w210095
private theorem weight_b_mul_deriv_G {a N : ℕ} (hN : 1 ≤ N) :
    a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

-- w786404
private theorem weight_b_pow_mul_c_mul_qs {p a N : ℕ} (hN : 1 ≤ N)
    (hD : (a + 1) * p ≤ targetWeight p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (targetWeight p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + targetWeight p a N := by
  zify [hN, hD]
  simp only [targetWeight]
  push_cast
  ring

-- w549393
private theorem weight_b_pow_mul_qs_mul_Gt {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N)
    (hD : (a + 1) * p ≤ targetWeight p a N)
    (h2 : 2 * p ≤ p * (a * N * (N - 1)) + targetWeight p a N) :
    p * (a * (N - 1) * (N - 1)) + (targetWeight p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + targetWeight p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [targetWeight]
  push_cast
  ring

-- Project 11 · P.M26163 · lines 37–331

/-- Verification of `DepthTwoNonvanishingProp`: any solution `(q, qs, qt)` of `WittLiftCongruence`
with `RemainderWeightBound` and nonvanishing remainder linear combination lifts to a weighted
homogeneous polynomial in `DepthTwoPoly K` satisfying the ideal membership and nonvanishing
conditions. (`w902490`) -/
theorem depthTwoNonvanishing_holds : DepthTwoNonvanishingProp := by
  intro p _ K _ _ _ a N G₀ C0 b hL hp hA q qs qt R R' hcong hrem hq hqs hqt
  obtain ⟨α, β, lam, hmodel⟩ := hL.modelData
  have hform := hmodel.form
  obtain ⟨ha1, hN2, hmonic, hdegG, hwG, -, -, hdegΔ, hwb, hdisc, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, haddsub, hmono, hdt, hds, hmoddiv, hCmul, -⟩ := weightedDegCalculus_holds K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have haN1 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have haLe : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have hapLeD : (a + 1) * p ≤ targetWeight p a N := by simp only [targetWeight]; nlinarith
  have h2pLeD : 2 * p ≤ targetWeight p a N := by simp only [targetWeight]; nlinarith
  have haNLeδ : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hwt1 := weight_b_pow_mul_c_mul_qs hN1 hapLeD
  have h2pLePδD : 2 * p ≤ p * (a * N * (N - 1)) + targetWeight p a N := by omega
  have hwt2 := weight_b_pow_mul_qs_mul_Gt hN1 haN1 hapLeD h2pLePδD
  have hwt0 := weight_b_mul_deriv_G (a := a) hN1
  simp only [depthTwoLiftFormula]
  unfold RemainderWeightBound at hrem
  generalize hGred : G₀.map (MvPolynomial.map (wittConstCoeff (p := p) (K := K))) = Gred at *
  generalize hG : dehomogenizeForm Gred = G at *
  generalize hc : dehomogenizeThreeVar C0 = c at *
  generalize hΔ : dehomogenizeBivariate (resultantNorm Gred (derivative Gred)) = Δ at *
  generalize hD : targetWeight p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize hwb_exp : a * (N - 1) * (N - 1) = wb at *
  generalize hk : poleExcess p N = k at *
  have haNLeSub : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans haNLeδ (Nat.le_mul_of_pos_left δ hp1)
    omega
  have hwEq : ∀ {n m : ℤ} {u : K[X][X]}, n = m → WeightedDegLe a n u → WeightedDegLe a m u :=
    fun h hu => h ▸ hu
  have hwMono : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → WeightedDegLe a n u → WeightedDegLe a m u :=
    fun h hu => hmono _ _ _ h hu
  have hwMul : ∀ {n m : ℕ} {u v : K[X][X]}, WeightedDegLe a n u → WeightedDegLe a m v →
      WeightedDegLe a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu hv => hwEq (by push_cast; ring) (hmul _ _ _ _ hu hv)
  have hwSub : ∀ {n : ℕ} {u v : K[X][X]}, WeightedDegLe a n u → WeightedDegLe a n v →
      WeightedDegLe a n (u - v) :=
    fun hu hv => (haddsub _ _ _ hu hv).2
  have hwOne : WeightedDegLe a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have hwPow : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), WeightedDegLe a n u →
      WeightedDegLe a ((m * n : ℕ) : ℤ) (u ^ m) := by
    intro n u m hu
    induction m with
    | zero => simpa using hwOne
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact hwMul ih hu
  have hqs' : WeightedDegLe a ((D - (a + 1) * p : ℕ) : ℤ) qs :=
    hwEq (by push_cast [Nat.cast_sub hapLeD]; ring) hqs
  have hqt' : WeightedDegLe a ((D - 2 * p : ℕ) : ℤ) qt :=
    hwEq (by push_cast [Nat.cast_sub h2pLeD]; ring) hqt
  have hwb' : WeightedDegLe a (wb : ℕ) b :=
    hwEq (by rw [← hwb_exp]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have hwc' : WeightedDegLe a ((p * (a * N) : ℕ) : ℤ) c :=
    hwEq (by push_cast; ring) hwc
  have hwG' : WeightedDegLe a ((a * N : ℕ) : ℤ) G :=
    hwEq (by push_cast; ring) hwG
  have hwGs : WeightedDegLe a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    hwEq (by push_cast [Nat.cast_sub haLe]; ring) (hds _ _ hwG')
  have hwGt : WeightedDegLe a ((a * N - 1 : ℕ) : ℤ) (coeffDeriv G) :=
    hwEq (by push_cast [Nat.cast_sub haN1]; ring) (hdt _ _ hwG')
  have hΔne : Δ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hdegΔ
    omega
  have hwCΔ : WeightedDegLe a (δ : ℕ) (C Δ) := by
    have h' := (hCmul ((0 : ℕ) : ℤ) Δ 1 hΔne).2 hwOne
    rw [mul_one, hdegΔ] at h'
    exact hwEq (by simp) h'
  have hwR : WeightedDegLe a ((p * δ + D : ℕ) : ℤ) R := by
    refine hwMono ?_ hrem.1
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have hwR' : WeightedDegLe a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine hwMono ?_ hrem.2
    push_cast [Nat.cast_sub h2pLePδD]
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  obtain ⟨hb1, hdisc_eq⟩ := hdisc
  have hwhb1 : WeightedDegLe a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : WeightedDegLe a (δ : ℕ) (C Δ - b * derivative G) :=
      hwSub hwCΔ (hwEq (by rw [hwt0]) (hwMul hwb' hwGs))
    have h' := (hmoddiv N _ G _ hmonic hdegG hwG hnum).2
    rw [hdisc_eq, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hwEq (by push_cast [Nat.cast_sub haNLeδ]; ring) h'
  obtain ⟨h1, hcong1⟩ := hcong.1
  have hwh1 : WeightedDegLe a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : WeightedDegLe a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact hwMul (hwPow p hwCΔ) hq
    have t2 : WeightedDegLe a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      hwMono (by rw [← hwt1]; push_cast; linarith)
        (hwMul (hwMul (hwPow p hwb') hwc') hqs')
    have h' := (hmoddiv N _ G _ hmonic hdegG hwG (hwSub (hwSub t1 t2) hwR)).2
    rw [hcong1, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hwEq (by push_cast [Nat.cast_sub (le_trans haNLeSub (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, hcong2⟩ := hcong.2
  have hwh2 : WeightedDegLe a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : WeightedDegLe a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * qt) := by
      rw [C_pow]
      exact hwEq (by congr 1; omega) (hwMul (hwPow p hwCΔ) hqt')
    have t2 : WeightedDegLe a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * coeffDeriv G ^ p * qs) :=
      hwEq (by rw [← hwt2]; push_cast; ring)
        (hwMul (hwMul (hwPow p hwb') (hwPow p hwGt)) hqs')
    have h' := (hmoddiv N _ G _ hmonic hdegG hwG (hwSub (hwSub t1 t2) hwR')).2
    rw [hcong2, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hwEq (by push_cast [Nat.cast_sub haNLeSub]; ring) h'
  have hCF : IsWeightedHomogeneousBivariateForm a (a * N) Gred := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hform.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact hform.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [hform.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have hCF_deriv := hCF.derivative
  have hres_hom : (resultantNorm Gred (derivative Gred)).IsHomogeneous δ := by
    have h' := resultantNorm_isHomogeneous hform hCF_deriv.1 hCF_deriv.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [haLe, hN1]; ring] at h'
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (liftThreeVarToDepthTwo K (homogenizeToThreeVars Gred)) =
        ξ (0, 0) ^ (a * N) * evalBivariate G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ
          (liftThreeVarToDepthTwo K (MvPolynomial.pderiv 1 (homogenizeToThreeVars Gred))) =
        ξ (0, 0) ^ (a * N - a) *
          evalBivariate (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ
          (liftThreeVarToDepthTwo K (MvPolynomial.pderiv 2 (homogenizeToThreeVars Gred))) =
        ξ (0, 0) ^ (a * N - 1) *
          evalBivariate (coeffDeriv G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (liftThreeVarToDepthTwo K C0) =
        ξ (0, 0) ^ (p * (a * N)) * evalBivariate c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ
          (liftThreeVarToDepthTwo K
            (MvPolynomial.rename ![(0 : Fin 3), 2] (resultantNorm Gred (derivative Gred)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_liftThreeVarToDepthTwo_homogenizeToThreeVars hCF ξ hx, hG]
    · rw [pderiv_one_homogenizeToThreeVars,
        eval_liftThreeVarToDepthTwo_homogenizeToThreeVars hCF_deriv ξ hx,
        dehomogenizeForm_derivative, hG]
    · rw [pderiv_two_homogenizeToThreeVars,
        eval_liftThreeVarToDepthTwo_homogenizeToThreeVars hCF.pderivPoly_one ξ hx,
        dehomogenizeForm_pderivPoly_one, hG]
    · rw [eval_liftThreeVarToDepthTwo hL.c0Hom ξ hx, hc]
    · rw [eval_liftThreeVarToDepthTwo_rename_zero_two hres_hom ξ hx, hΔ]
  have hwitt1 := hL.wittCoeffOne
  rw [map_homogenizeToThreeVars, hGred] at hwitt1
  have heuler := depthTwo_euler_p_identity C0 (homogenizeToThreeVars_isWeightedHomogeneous hCF)
  rw [← hwitt1] at heuler
  set wG := (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (depthTwoWittVars p K)
    (homogenizeToThreeVars G₀)).coeff 1
  set PΔ := liftThreeVarToDepthTwo K
    (MvPolynomial.rename ![(0 : Fin 3), 2] (resultantNorm Gred (derivative Gred)))
  set PG := liftThreeVarToDepthTwo K (homogenizeToThreeVars Gred)
  set PGs := liftThreeVarToDepthTwo K (MvPolynomial.pderiv 1 (homogenizeToThreeVars Gred))
  set PGt := liftThreeVarToDepthTwo K (MvPolynomial.pderiv 2 (homogenizeToThreeVars Gred))
  set x0 : DepthTwoPoly K := MvPolynomial.X ((0 : Fin 3), (0 : Fin 2))
  have hlift_disc :
      PΔ - homogenizeWeightedBivariate a wb b * PGs =
        PG * homogenizeWeightedBivariate a (δ - a * N) hb1 := by
    refine mvPoly_eq_of_eval_ne_zero ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, eGs, -, -, eΔ⟩ := ev ξ hx
    have hev := congrArg (fun u => evalBivariate u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a))
      hdisc_eq
    simp only [evalBivariate_sub, evalBivariate_mul, evalBivariate_C] at hev
    rw [map_sub, map_mul, map_mul, eΔ, eGs, e0, eval_homogenizeWeightedBivariate hwb' ξ hx,
      eval_homogenizeWeightedBivariate hwhb1 ξ hx]
    set x := ξ (0, 0)
    have hx1 : x ^ wb * x ^ (a * N - a) = x ^ δ := by rw [← pow_add, hwt0]
    have hx2 : x ^ (a * N) * x ^ (δ - a * N) = x ^ δ := by
      rw [← pow_add, Nat.add_sub_cancel' haNLeδ]
    linear_combination x ^ δ * hev -
      (evalBivariate b _ _ * evalBivariate (derivative G) _ _) * hx1 -
      (evalBivariate G _ _ * evalBivariate hb1 _ _) * hx2
  have hB1 :
      PΔ ^ p * homogenizeWeightedBivariate a D q -
        x0 ^ p * homogenizeWeightedBivariate a wb b ^ p *
          homogenizeWeightedBivariate a (D - (a + 1) * p) qs * liftThreeVarToDepthTwo K C0 -
        homogenizeWeightedBivariate a (p * δ + D) R =
      PG * homogenizeWeightedBivariate a (p * δ + D - a * N) h1 := by
    refine mvPoly_eq_of_eval_ne_zero ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, -, ec, eΔ⟩ := ev ξ hx
    have hev := congrArg (fun u => evalBivariate u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a))
      hcong1
    simp only [evalBivariate_sub, evalBivariate_mul, evalBivariate_pow, evalBivariate_C,
      Polynomial.eval_pow] at hev
    simp only [x0, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [eΔ, e0, ec, eval_homogenizeWeightedBivariate hq ξ hx,
      eval_homogenizeWeightedBivariate hwb' ξ hx, eval_homogenizeWeightedBivariate hqs' ξ hx,
      eval_homogenizeWeightedBivariate hwR ξ hx, eval_homogenizeWeightedBivariate hwh1 ξ hx]
    set x := ξ (0, 0)
    have hx1 : (x ^ δ) ^ p * x ^ D = x ^ (p * δ + D) := by rw [← pow_mul, ← pow_add, mul_comm δ p]
    have hx2 : x ^ p * (x ^ wb) ^ p * x ^ (D - (a + 1) * p) * x ^ (p * (a * N)) =
        x ^ (p * δ + D) := by
      rw [← hwt1]
      ring
    have hx3 : x ^ (a * N) * x ^ (p * δ + D - a * N) = x ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D) * hev +
      (Δ.eval _ ^ p * evalBivariate q _ _) * hx1 -
      (evalBivariate b _ _ ^ p * evalBivariate qs _ _ * evalBivariate c _ _) * hx2 -
      (evalBivariate G _ _ * evalBivariate h1 _ _) * hx3
  have hB2 :
      PΔ ^ p * homogenizeWeightedBivariate a (D - 2 * p) qt -
        homogenizeWeightedBivariate a wb b ^ p *
          homogenizeWeightedBivariate a (D - (a + 1) * p) qs * PGt ^ p -
        homogenizeWeightedBivariate a (p * δ + D - 2 * p) R' =
      PG * homogenizeWeightedBivariate a (p * δ + D - 2 * p - a * N) h2 := by
    refine mvPoly_eq_of_eval_ne_zero ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, eGt, -, eΔ⟩ := ev ξ hx
    have hev := congrArg (fun u => evalBivariate u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a))
      hcong2
    simp only [evalBivariate_sub, evalBivariate_mul, evalBivariate_pow, evalBivariate_C,
      Polynomial.eval_pow] at hev
    simp only [map_sub, map_mul, map_pow]
    rw [eΔ, e0, eGt, eval_homogenizeWeightedBivariate hqt' ξ hx,
      eval_homogenizeWeightedBivariate hwb' ξ hx, eval_homogenizeWeightedBivariate hqs' ξ hx,
      eval_homogenizeWeightedBivariate hwR' ξ hx, eval_homogenizeWeightedBivariate hwh2 ξ hx]
    set x := ξ (0, 0)
    have hx1 : (x ^ δ) ^ p * x ^ (D - 2 * p) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have hx2 : (x ^ wb) ^ p * x ^ (D - (a + 1) * p) * (x ^ (a * N - 1)) ^ p =
        x ^ (p * δ + D - 2 * p) := by
      rw [← hwt2]
      ring
    have hx3 : x ^ (a * N) * x ^ (p * δ + D - 2 * p - a * N) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D - 2 * p) * hev +
      (Δ.eval _ ^ p * evalBivariate qt _ _) * hx1 -
      (evalBivariate b _ _ ^ p * evalBivariate qs _ _ * evalBivariate (coeffDeriv G) _ _ ^ p) *
        hx2 -
      (evalBivariate G _ _ * evalBivariate h2 _ _) * hx3
  have hPΔ_pow :
      PΔ ^ p =
        homogenizeWeightedBivariate a wb b ^ p * PGs ^ p +
          PG ^ p * homogenizeWeightedBivariate a (δ - a * N) hb1 ^ p := by
    rw [show PΔ = homogenizeWeightedBivariate a wb b * PGs +
          PG * homogenizeWeightedBivariate a (δ - a * N) hb1 by linear_combination hlift_disc,
      add_pow_char, mul_pow, mul_pow]
  have key :
      PΔ ^ p *
          (homogenizeWeightedBivariate a D q +
            homogenizeWeightedBivariate a (D - (a + 1) * p) qs * wittDet01 p a +
            homogenizeWeightedBivariate a (D - 2 * p) qt * wittDet02 p) =
        homogenizeWeightedBivariate a (p * δ + D) R +
          homogenizeWeightedBivariate a (p * δ + D - 2 * p) R' * wittDet02 p +
          PG * (homogenizeWeightedBivariate a (p * δ + D - a * N) h1 +
            homogenizeWeightedBivariate a (p * δ + D - 2 * p - a * N) h2 * wittDet02 p) +
          PG ^ p * (homogenizeWeightedBivariate a (δ - a * N) hb1 ^ p *
              homogenizeWeightedBivariate a (D - (a + 1) * p) qs * wittDet01 p a -
            ((a * N : ℕ) : DepthTwoPoly K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) *
              homogenizeWeightedBivariate a wb b ^ p *
              homogenizeWeightedBivariate a (D - (a + 1) * p) qs) +
          wG * (x0 ^ p * homogenizeWeightedBivariate a wb b ^ p *
            homogenizeWeightedBivariate a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + wittDet02 p * hB2 +
      (homogenizeWeightedBivariate a (D - (a + 1) * p) qs * wittDet01 p a) * hPΔ_pow -
      (homogenizeWeightedBivariate a wb b ^ p *
        homogenizeWeightedBivariate a (D - (a + 1) * p) qs) * heuler
  refine ⟨?_, ?_, ?_⟩
  · have wt : ∀ {φ : DepthTwoPoly K} {m n : ℕ}, m = n →
        φ.IsWeightedHomogeneous (depthTwoWeights a p) m →
        φ.IsWeightedHomogeneous (depthTwoWeights a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : DepthTwoPoly K) ^ n).IsWeightedHomogeneous (depthTwoWeights a p)
          (n * depthTwoWeights a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (depthTwoWeights a p) v).pow n
    have hX1 : ∀ v : Fin 3 × Fin 2,
        (MvPolynomial.X v : DepthTwoPoly K).IsWeightedHomogeneous (depthTwoWeights a p)
          (depthTwoWeights a p v) :=
      MvPolynomial.isWeightedHomogeneous_X K (depthTwoWeights a p)
    have hcastA : (MvPolynomial.C (a : K) : DepthTwoPoly K) = (a : DepthTwoPoly K) :=
      map_natCast _ _
    have hS1 : (wittDet01 p a : DepthTwoPoly K).IsWeightedHomogeneous (depthTwoWeights a p)
        (p + p * a) := by
      rw [wittDet01, ← hcastA]
      exact (wt (by simp [depthTwoWeights, threeVarWeights]) ((hX (0, 0) p).mul (hX1 (1, 1)))).sub
        (wt (by simp [depthTwoWeights, threeVarWeights]; ring)
          (((MvPolynomial.isWeightedHomogeneous_C (depthTwoWeights a p) (a : K)).mul
            (hX (1, 0) p)).mul (hX1 (0, 1))))
    have hS2 : (wittDet02 p : DepthTwoPoly K).IsWeightedHomogeneous (depthTwoWeights a p)
        (2 * p) := by
      rw [wittDet02]
      exact (wt (by simp [depthTwoWeights, threeVarWeights]; ring)
          ((hX (0, 0) p).mul (hX1 (2, 1)))).sub
        (wt (by simp [depthTwoWeights, threeVarWeights]; ring) ((hX (2, 0) p).mul (hX1 (0, 1))))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega)
      ((isWeightedHomogeneous_homogenizeWeightedBivariate p hqs').mul hS1)
    have e3 := wt (n := D) (by omega)
      ((isWeightedHomogeneous_homogenizeWeightedBivariate p hqt').mul hS2)
    exact ((isWeightedHomogeneous_homogenizeWeightedBivariate p hq).add e2).add e3
  · obtain ⟨A1, hA1⟩ := X_zero_zero_pow_dvd_homogenizeWeightedBivariate hrem.1 (D + k)
      (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := X_zero_zero_pow_dvd_homogenizeWeightedBivariate hrem.2 (D + k)
      (e := p * δ + D - 2 * p) (by push_cast [Nat.cast_sub h2pLePδD]; linarith)
    rw [key, hA1, hA2]
    have m0 : x0 ^ (D + k) ∈ Ideal.span {x0 ^ (D + k), PG, wG} := Ideal.subset_span (by simp)
    have mG : PG ∈ Ideal.span {x0 ^ (D + k), PG, wG} := Ideal.subset_span (by simp)
    have mW : wG ∈ Ideal.span {x0 ^ (D + k), PG, wG} := Ideal.subset_span (by simp)
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ mG))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ mG p hp1))) (Ideal.mul_mem_right _ _ mW)
  · intro ξ hPG0 hwG0 hx _ hRne hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, hPG0, hwG0, mul_zero, zero_mul, add_zero,
      zero_pow (Nat.pos_iff_ne_zero.mp hp1)] at hk'
    rw [eval_homogenizeWeightedBivariate hwR ξ hx,
      eval_homogenizeWeightedBivariate hwR' ξ hx] at hk'
    apply hRne
    set x := ξ (0, 0)
    set t0 := ξ (2, 0) / x
    set s0 := ξ (1, 0) / x ^ a
    have hxpow : x ^ (p * δ + D) = x ^ (p * δ + D - 2 * p) * x ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hxpow] at hk'
    have h5 : x ^ (p * δ + D - 2 * p) *
        (x ^ (2 * p) * evalBivariate R t0 s0 +
          evalBivariate R' t0 s0 * MvPolynomial.eval ξ (wittDet02 p)) = 0 := by
      linear_combination -hk'
    have h6 := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hx)
    field_simp
    linear_combination h6

end DepthTwoNonvanishing

end MordellPlaneCurvesReading.Arith
