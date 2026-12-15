/- Reading edition
Uses finite polynomial families and determinant criteria to obtain uniform graph relation
degrees for continuous linear evaluations and dominated analytic functions constant on
fibers.
-/

import P.SpecialSubvarieties.A.AnalyticityFromSlicesAndDomainCharts

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ShimuraComponentBounds.HasBoundedDenominator
open MvPolynomial Set Filter Topology BoundedContinuousFunction
variable {E Ω m ι : Type}

theorem exists_kernel_iff_det_zero [Fintype ι] [DecidableEq ι] (f : Ω → ι → ℂ) :
    (∃ c ≠ 0, ∀ v, f v ⬝ᵥ c = 0) ↔ ∀ w : ι → Ω, (Matrix.of fun i => f (w i)).det = 0 := by
  refine ⟨fun ⟨c, c0, h⟩ w => Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, c0, funext fun i => h _⟩, fun h => by_contra fun n => ?_⟩
  have sp : Submodule.span ℂ (range f) = ⊤ := by_contra fun t => by
    obtain ⟨l, hlNe, e⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 t)
    refine n ⟨fun i => l (Pi.basisFun ℂ ι i), fun z => hlNe ((Pi.basisFun ℂ ι).ext (congrFun z)), fun v => ?_⟩
    rw [← show l (f v) = 0 from e (Submodule.subset_span ⟨v, rfl⟩), ← congrArg l ((Pi.basisFun ℂ ι).sum_repr (f v)), map_sum]
    simp [dotProduct]
  obtain ⟨b, hTermBound10, hSpanEq, hLinIndep⟩ := exists_linearIndependent ℂ (range f)
  let e := (Pi.basisFun ℂ ι).indexEquiv (.mk hLinIndep (by rw [Subtype.range_coe, hSpanEq, sp]))
  choose w hw using fun i => hTermBound10 (e i).2
  refine ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero (h w)
  exact (funext hw : (fun i => f (w i)) = _) ▸ hLinIndep.comp e e.injective
def optionVector2 (x : Ω → m → ℂ) (φ : Ω → ℂ) (v : Ω) (o : Option m) : ℂ := o.elim (φ v) (x v)
def HasBoundedRelation4 (x : Ω → m → ℂ) (φ : Ω → ℂ) (N : ℕ) : Prop := ∃ R : MvPolynomial (Option m) ℂ, R.totalDegree ≤ N ∧
  (∀ v, aeval (optionVector2 x φ v) R = 0) ∧ ∃ t v, aeval (optionVector2 x (fun _ => t) v) R ≠ 0
variable [Fintype m] (x : Ω → m → ℂ)
theorem exists_finite_relation_basis (N : ℕ) : ∃ (n : ℕ) (b : Fin n → MvPolynomial (Option m) ℂ), ∀ φ,
    HasBoundedRelation4 x φ N ↔ ∃ c ≠ 0, ∀ v, (fun i => aeval (optionVector2 x φ v) (b i)) ⬝ᵥ c = 0 := by
  let ev : restrictTotalDegree (Option m) ℂ N →ₗ[ℂ] ℂ × Ω → ℂ :=
    (LinearMap.pi fun p => (aeval (optionVector2 x (fun _ => p.1) p.2)).toLinearMap) ∘ₗ Submodule.subtype _
  let β := Module.finBasis ℂ ev.range
  choose b hb using fun i => (β i).2
  have e : ∀ c, ev (∑ i, c i • b i) = β.equivFun.symm c := fun c => by simp [hb]
  have e' : ∀ φ v c, (fun i => aeval (optionVector2 x φ v) (b i).1) ⬝ᵥ c = ev (∑ i, c i • b i) (φ v, v) := fun φ v c => by
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; rfl
  refine ⟨_, fun i => b i, fun φ => ⟨fun ⟨R, d, z, t, v, n⟩ => ⟨β.equivFun ⟨_, ⟨R, (mem_restrictTotalDegree _ _ _).2 d⟩, rfl⟩,
    fun u => n (congrFun (congrArg Subtype.val (β.equivFun.map_eq_zero_iff.1 u)) (t, v)), fun v => ?_⟩, fun ⟨c, n, z⟩ => ?_⟩⟩
  · rw [e', e, LinearEquiv.symm_apply_apply]; exact z v
  simp only [e'] at z
  replace e := e c
  generalize ∑ i, c i • b i = R at z e
  exact ⟨R, (mem_restrictTotalDegree _ _ _).1 R.2, z, by_contra fun u => n (β.equivFun.symm.map_eq_zero_iff.1
    (Subtype.ext (e.symm.trans (funext fun p => not_not.1 fun y => u ⟨p.1, p.2, y⟩))))⟩
theorem uniform_relation_degree_of_linear [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (L : Ω → E →L[ℂ] ℂ) (h : ∀ a, ∃ N, HasBoundedRelation4 x (L · a) N) :
    ∃ N, ∀ a, HasBoundedRelation4 x (L · a) N := by
  choose n b e using exists_finite_relation_basis x
  simp only [e, exists_kernel_iff_det_zero] at h ⊢
  have d : ∀ N (w : _ → Ω), AnalyticOnNhd ℂ (fun a => (Matrix.of fun j i => aeval (optionVector2 x (L · a) (w j)) (b N i)).det) univ := fun N w => by
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun i _ =>
      .aeval_mvPolynomial (Option.rec ((L _).analyticOnNhd _) fun _ => analyticOnNhd_const) _)
  obtain ⟨N, a, i⟩ := nonempty_interior_of_iUnion_of_closed (fun N => isClosed_iInter fun w => isClosed_eq
    (continuousOn_univ.1 (d N w).continuousOn) (continuous_const (y := 0))) (eq_univ_of_forall fun a => mem_iUnion.2 ((h a).imp fun _ => mem_iInter.2))
  exact ⟨N, fun _ w => (d N w).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ a)
    (mem_of_superset (mem_interior_iff_mem_nhds.1 i) fun _ u => mem_iInter.1 u w) trivial⟩
omit [Fintype m] in
theorem le_of_coeff_not_mem {P Q : Ideal (MvPolynomial (Option m) ℂ)} [Q.IsPrime] (le : Q ≤ P) (h : ∀ a, rename some a ∈ P → rename some a ∈ Q)
    {R} (r : R ∈ Q) {i} (n : rename some ((optionEquivLeft ℂ m R).coeff i) ∉ Q) : P ≤ Q := fun s u => by_contra fun v => by
  let j := (rename (R := ℂ) (some : m → _)).toRingHom
  letI := (Ideal.quotientMap Q j le_rfl).toAlgebra
  have e : ∀ R, Polynomial.aeval (Ideal.Quotient.mk Q (X none)) ((optionEquivLeft ℂ m R).map (Ideal.Quotient.mk (Q.comap j))) =
      Ideal.Quotient.mk Q R := fun R => by
    induction R using MvPolynomial.induction_on with
    | C a => rw [optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]; exact congrArg (Ideal.Quotient.mk Q) (rename_C _ _)
    | add p q a b => rw [map_add, Polynomial.map_add, map_add, a, b, map_add]
    | mul_X p o a =>
      rw [map_mul, Polynomial.map_mul, map_mul, a, map_mul]
      cases o
      · rw [optionEquivLeft_X_none, Polynomial.map_X, Polynomial.aeval_X]
      · rw [optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C]
        exact congrArg (_ * Ideal.Quotient.mk Q ·) (rename_X _ _)
  have t : Ideal.Quotient.mk Q (X none) ∈ Subalgebra.algebraicClosure (_ ⧸ Q.comap j) _ := ⟨_, fun z => n (Ideal.Quotient.eq_zero_iff_mem.1
    ((Polynomial.coeff_map _ i).symm.trans (congrArg (·.coeff i) z)) :), (e R).trans (Ideal.Quotient.eq_zero_iff_mem.2 r)⟩
  refine Ideal.under_ne_bot_of_algebraic_mem (mt Ideal.Quotient.eq_zero_iff_mem.1 v) (Ideal.mem_map_of_mem _ u)
    (e s ▸ Algebra.adjoin_le (singleton_subset_iff.2 t) (Polynomial.aeval_mem_adjoin_singleton _ _) :) (eq_bot_iff.2 fun a w => ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.2 (h a ((Ideal.mem_quotient_iff_mem le).1 w))
variable [Fintype ι] {O : Set (ι → ℂ)}
theorem analytic_at_tsum_of_summable_bound {f : ℕ → (ι → ℂ) → ℂ} {a} (h : ∀ i, DifferentiableOn ℂ (f i) O) (o : O ∈ 𝓝 a) {u : ℕ → ℝ} (hu : Summable u)
    (b : ∀ i, ∀ y ∈ O, ‖f i y‖ ≤ u i) : AnalyticAt ℂ (fun y => ∑' i, f i y) a := by
  let e := (LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin ι)).toContinuousLinearEquiv
  obtain ⟨a, rfl⟩ := e.surjective a
  simpa [Function.comp_def] using (HermitianTransfer.DomainAnalyticity.analytic_at_tsum_of_summable_bound (fun i => (h i).comp e.differentiableOn (mapsTo_preimage e O))
    (e.continuous.continuousAt o) hu fun i y => b i _).comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply a)
def UniformResiduesBelowDepth (O : Set (ι → ℂ)) (y : (ι → ℂ) → m → ℂ) (Ψ φ : (ι → ℂ) → ℂ) : Prop := AnalyticOnNhd ℂ φ O ∧
  (∀ v ∈ O, ∀ v' ∈ O, y v = y v' → φ v' = φ v) ∧ ∃ C : ℝ, ∀ v ∈ O, ‖φ v‖ ≤ C * ‖Ψ v‖
theorem wittVariables (o : IsOpen O) {y : (ι → ℂ) → m → ℂ} {Ψ} (h : ∀ φ, UniformResiduesBelowDepth O y Ψ φ → ∃ N, HasBoundedRelation4 (O.domRestrict y) (O.domRestrict φ) N) :
    ∃ N, ∀ φ, UniformResiduesBelowDepth O y Ψ φ → HasBoundedRelation4 (O.domRestrict y) (O.domRestrict φ) N := by_contra fun n => by
  push Not at n
  choose φ p n using n
  choose C c using fun N => (p N).2.2
  have := o.locallyCompactSpace
  let K := CompactExhaustion.choice O
  choose s hs using fun N j => (K.isCompact j).exists_bound_of_continuousOn (p N).1.continuousOn.domRestrict.continuousOn
  obtain ⟨ε, ε0, e1, e2⟩ : ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ (∀ N, ε N * C N ≤ (1 / 2) ^ N) ∧ ∀ N, ε N * s N N ≤ (1 / 2) ^ N := by
    refine ⟨fun N => (1 / 2) ^ N / (|C N| + |s N N| + 1), fun N => by positivity, fun N => ?_, fun N => ?_⟩ <;>
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      gcongr
      linarith [le_abs_self (C N), le_abs_self (s N N), abs_nonneg (C N), abs_nonneg (s N N)]
  have hNormBound : ∀ (a : ℕ →ᵇ ℂ) N v t, ‖φ N v‖ ≤ t → ‖ε N * φ N v * a N‖ ≤ ε N * t * ‖a‖ := fun a N v t u => by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (ε0 N).le]
    gcongr
    exacts [mul_nonneg (ε0 N).le ((norm_nonneg _).trans u), (ε0 N).le, a.norm_coe_le_norm N]
  have hTermBound10 : ∀ (a : ℕ →ᵇ ℂ) N, ∀ v ∈ O, ‖ε N * φ N v * a N‖ ≤ (1 / 2) ^ N * ‖Ψ v‖ * ‖a‖ := fun a N v u =>
    (hNormBound a N v _ (c N v u)).trans (by rw [← mul_assoc]; gcongr; exact e1 N)
  have L : ∀ v : O, ∃ L : (ℕ →ᵇ ℂ) →L[ℂ] ℂ, ∀ a, L a = ∑' N, ε N * φ N v * a N := fun v => ⟨_, fun a =>
    ((Summable.of_norm_bounded (f := fun N => (ε N * φ N v) • evalCLM ℂ N) (summable_geometric_two.mul_right ‖Ψ v‖) fun N =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => hTermBound10 a N v v.2).hasSum.mapL (.apply ℂ ℂ a)).tsum_eq.symm⟩
  choose L l using L
  obtain ⟨N, r⟩ := uniform_relation_degree_of_linear (O.domRestrict y) L fun a => by
    simp only [l]
    refine h (fun v => ∑' N, ε N * φ N v * a N) ⟨fun v u => ?_, fun v u v' u' e => tsum_congr fun N => by rw [(p N).2.1 v u v' u' e],
      2 * ‖a‖, fun v u => (tsum_of_norm_bounded ((hasSum_geometric_two.mul_right _).mul_right _) fun N => hTermBound10 a N v u).trans_eq
        (mul_right_comm _ _ _)⟩
    obtain ⟨j, k⟩ := K.exists_mem_nhds ⟨v, u⟩
    refine analytic_at_tsum_of_summable_bound (fun N => (((p N).1.differentiableOn.mono (Subtype.coe_image_subset O (K j))).const_mul _).mul_const _)
      (o.isOpenMap_subtype_val.image_mem_nhds k) (u := fun N => (if N < j then ε N * s N j else (1 / 2) ^ N) * ‖a‖)
      ((summable_geometric_two.congr_atTop ((eventually_ge_atTop j).mono fun N w => (if_neg w.not_gt).symm)).mul_right _) ?_
    rintro N _ ⟨z, w, rfl⟩
    split_ifs with t
    exacts [hNormBound a N z _ (hs N j z w), (hNormBound a N z _ (hs N N z (K.subset (not_lt.1 t) w))).trans
      (mul_le_mul_of_nonneg_right (e2 N) (norm_nonneg _))]
  refine n N (Eq.mp (congrArg (HasBoundedRelation4 _ · N) (funext fun v => ?_)) (r (ofNormedAddCommGroupDiscrete (Pi.single N (ε N : ℂ)⁻¹) ‖(ε N : ℂ)⁻¹‖
    fun j => by by_cases e : j = N <;> simp [e])))
  rw [l, tsum_eq_single N fun j e => by simp [e]]
  rw [mul_right_comm]
  simp [(ε0 N).ne']
end ShimuraComponentBounds.HasBoundedDenominator
