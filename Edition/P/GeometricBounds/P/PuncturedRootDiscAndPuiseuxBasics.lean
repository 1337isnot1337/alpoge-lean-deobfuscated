/- Reading edition
Establishes filter neighborhood and basis properties of punctured root discs at zero,
differentiability and nonvanishing derivatives of Puiseux coordinates away from zero, and
meromorphicity of univariate polynomials composed with Puiseux coordinates at zero.
-/

import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CurveData3
open Hyperbolic2 (ComplexVec normSq2)

theorem const_apply_zero_eq (s : ComplexVec 1) : (fun _ => s 0) = s :=
  funext fun i => congrArg s (Subsingleton.elim 0 i)

theorem sum_norm_sq_fin_one (s : ComplexVec 1) : normSq2 s = ‖s 0‖ ^ 2 := by
  simp [normSq2]

theorem exists_univariate_polynomial_eval_eq (Q : MvPolynomial (Fin 1) ℂ) : ∃ P : Polynomial ℂ, (Q ≠ 0 → P ≠ 0) ∧
    P.natDegree ≤ Q.totalDegree ∧ ∀ z : ℂ, MvPolynomial.eval (fun _ => z) Q = P.eval z := by
  refine ⟨MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) Q, (EmbeddingLike.map_ne_zero_iff).2, ?_, fun z => ?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
    have hNNeZero : N ≠ 0 := by omega
    simpa [Finsupp.support_single _ hNNeZero] using hN
  · induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, Subsingleton.elim i default]

theorem finite_univariate_zero_set {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) :
    {z : ℂ | MvPolynomial.eval (fun _ => z) Q = 0}.Finite := by
  obtain ⟨P, hP, -, h⟩ := exists_univariate_polynomial_eval_eq Q
  simp only [h]
  exact Polynomial.finite_setOfPred_isRoot (hP hQ)

theorem is_open_punctured_power_disk (e : ℕ) (r : ℝ) : IsOpen (puncturedRootDisc e r) :=
  isOpen_ne.inter (isOpen_lt (continuous_norm.pow e) continuous_const)

theorem punctured_power_disk_mono (e : ℕ) {ρ r : ℝ} (h : ρ ≤ r) : puncturedRootDisc e ρ ⊆ puncturedRootDisc e r :=
  fun _ hs => ⟨hs.1, hs.2.trans_le h⟩

theorem punctured_root_disc_mem_nhds_ne_zero {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) : puncturedRootDisc e r ∈ 𝓝[≠] (0 : ℂ) := by
  have h : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [he.ne'] using hr)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with s hs hs' using ⟨hs, hs'⟩

theorem eventually_punctured_root_disc_subset {e : ℕ} (he : 0 < e) {A : Set ℂ} (hA : A ∈ 𝓝[≠] (0 : ℂ)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), puncturedRootDisc e ρ ⊆ A := by
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hA
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hη e)] with ρ hρ s hs
  exact hsub ⟨mem_ball_zero_iff.2 ((pow_lt_pow_iff_left₀ (norm_nonneg s) hη.le he.ne').1 (hs.2.trans hρ.2)), hs.1⟩

theorem differentiable_at_branch_map (β : Option ℂ) (e : ℕ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (puiseuxCoord β e) s := by
  cases β with
  | none => exact (differentiableAt_id.pow e).inv (pow_ne_zero e hs)
  | some b => exact (differentiableAt_id.pow e).const_add b

theorem deriv_branch_map_ne_zero (β : Option ℂ) {e : ℕ} (he : 0 < e) {s : ℂ} (hs : s ≠ 0) :
    deriv (puiseuxCoord β e) s ≠ 0 := by
  have h : (e : ℂ) * s ^ (e - 1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 he.ne') (pow_ne_zero _ hs)
  cases β with
  | none =>
    have hd : HasDerivAt (puiseuxCoord none e) _ s := (hasDerivAt_pow e s).inv (pow_ne_zero e hs)
    rw [hd.deriv]
    exact div_ne_zero (neg_ne_zero.2 h) (pow_ne_zero _ (pow_ne_zero e hs))
  | some b =>
    have hd : HasDerivAt (puiseuxCoord (some b) e) _ s := (hasDerivAt_pow e s).const_add b
    rwa [hd.deriv]

theorem meromorphic_at_eval_puiseux_coord (Q : MvPolynomial (Fin 1) ℂ) (β : Option ℂ) (e : ℕ) :
    MeromorphicAt (fun s => MvPolynomial.eval (fun _ => puiseuxCoord β e s) Q) 0 := by
  have h : MeromorphicAt (puiseuxCoord β e) 0 := by
    cases β with
    | none => exact ((MeromorphicAt.id 0).pow e).inv
    | some b => exact (MeromorphicAt.const b 0).add ((MeromorphicAt.id 0).pow e)
  induction Q using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using MeromorphicAt.const a 0
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul h

end ArithmeticCore.MilnorWood2.ChartCover2.CurveData3
