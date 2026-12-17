/- Reading edition
`homogeneous_eval_iff_sum_products` writes a homogeneous polynomial evaluation as a sum
of products, `eval_component_zero_of_smul_zero2` extracts one homogeneous component from
vanishing on a complex line, and `exists_relation_of_dimension_bound` builds a nonzero
polynomial relation, with a degree bound, from a bound on linearly independent evaluations.
For an analytic map `f` with injective derivative, `locally_surjective_onto_zero_set` lifts
nearby points of a zero set back to the image of `U`, and
`exists_principal_open_in_image` gives a nonzero `D` whose nonvanishing, together with
vanishing on the ideal `I`, forces a point into that image. Under the stated openness,
preconnectedness, analyticity, injective-derivative, dimension-relation, and closure
hypotheses, `mem_closure_of_vanishing_ideal` puts every point annihilated by all
polynomials vanishing on the image into the topological closure of the image.
Warning: `vanishing4` is injectivity of the derivative of `f`, not vanishing.
Warning: `hInCone4` binds, in different places, vanishing on `I`, membership in the
image, or membership in its closure; no cone membership is stated.
Warning: `hMulVec8` binds coordinate or evaluation equalities and a nonvanishing
statement, not a matrix-vector product.
Warning: `hNotMemRange` is membership of the second coordinate in a neighbourhood set,
not nonmembership in a range.
Warning: `hBounded36` is monicity of `Q`, or of each `Q g` in its second binding, not a
boundedness statement.
Warning: `hLimit10` is a root-lifting existence statement, not a limit statement.
-/

import P.ExplicitBounds.T.TranscendenceDegreeAndSpecialization
import P.ExplicitBounds.A.AnalyticConeFamiliesAndVanishing
import P.ExplicitBounds.P.PreconnectedRegularZeroLoci

section

namespace ArithBounds.IsDecidableDiophantine

open NumberField Matrix Complex

theorem homogeneous_eval_iff_sum_products {ι : Type} [Fintype ι] {α : Type} (g : α → ι →
    ℂ) (F : α → ℂ) (k : ℕ) :
    (∃ P : MvPolynomial ι ℂ, P.IsHomogeneous k ∧ ∀ u, F u = MvPolynomial.eval (g u) P) ↔
      ∃ x : (Fin k → ι) → ℂ, ∀ u, F u = ∑ i, x i * ∏ j, g u (i j) := by
  constructor
  · rintro ⟨P, h, e⟩
    rw [← MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.homogeneousSubmodule_one_pow,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at h
    have : P ∈ Submodule.span ℂ (Set.range fun i : Fin k → ι =>
        ∏ j, (MvPolynomial.X (i j) : MvPolynomial ι ℂ)) := by
      refine Submodule.span_mono (fun a ha => ?_) h
      obtain ⟨f, f1, rfl⟩ := Set.mem_pow_iff_prod.1 ha
      choose i hi using f1
      exact ⟨i, Finset.prod_congr rfl fun j _ => hi j⟩
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨x, fun u => by simp [e]⟩
  · rintro ⟨x, e⟩
    refine ⟨∑ i, MvPolynomial.C (x i) * ∏ j, MvPolynomial.X (i j),
      .sum _ _ _ fun i _ => .C_mul ?_ _, fun u => by simp [e]⟩
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun j => (MvPolynomial.X (i j) : MvPolynomial ι ℂ)) (fun _ => 1)
      fun j _ => MvPolynomial.isHomogeneous_X _ _

end ArithBounds.IsDecidableDiophantine

namespace ArithBounds.IsDecidableDiophantine

open MvPolynomial Matrix
variable {κ : Type} {D : ℕ}

theorem eval_component_zero_of_smul_zero2 {f : MvPolynomial κ ℂ} {x : κ →
    ℂ} (h : ∀ c : ℂ, eval (c • x) f = 0) (k : ℕ) :
    eval x (homogeneousComponent k f) = 0 := by
  have e : ∑ k ∈ Finset.range (f.totalDegree + 1),
    Polynomial.monomial k (eval x (homogeneousComponent k f)) = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h c]
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_smul_of_homogeneous17 (homogeneousComponent_isHomogeneous k f),
        Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · k) e
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range,
    Polynomial.coeff_zero] at this
  split_ifs at this with o
  · exact this
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

variable [Fintype κ]

theorem exists_relation_of_dimension_bound {A : Type} {n s : ℕ} (g : A → κ → ℂ)
    (h : ∀ (k r : ℕ) (P : Fin r → MvPolynomial κ ℂ), (∀ a, (P a).totalDegree ≤ k) →
      LinearIndependent ℂ (fun a u => eval (g u) (P a)) → r ≤ (n * (k + 1)) ^ s) (L : Fin (s + 1) →
        κ → ℂ) :
    ∃ Q : MvPolynomial (Fin (s + 1)) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ (s + 1) * ((n * (s + 2)) ^ s + 1) ∧
      ∀ u, eval (fun j => L j ⬝ᵥ g u) Q = 0 := by
  classical
  by_contra! z
  obtain ⟨N, hN⟩ : ∃ N, N = (n * (s + 2)) ^ s + 1 := ⟨_, rfl⟩
  rw [← hN] at z
  let ex (a : Fin (s + 1) → Fin N) : Fin (s + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => a j
  let P (a : Fin (s + 1) → Fin N) : MvPolynomial κ ℂ := ∏ j, (∑ i, C (L j i) * X i) ^ (a j : ℕ)
  have b (a : Fin (s + 1) → Fin N) : ∑ j, (a j : ℕ) ≤ (s + 1) * N := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (a j : ℕ)) N fun j _ => (a j).2.le
  have li : LinearIndependent ℂ fun a u => eval (g u) (P a) :=
    Fintype.linearIndependent_iff.2 fun c e a => by
    have : ∑ a, monomial (ex a) (c a) = 0 := by_contra fun q => by
      obtain ⟨u, k⟩ :=
        z _ q (totalDegree_finsetSum_le fun a _ => (totalDegree_monomial_le _ _).trans (by
        simpa [ex, Finsupp.sum_fintype] using b a))
      refine k (.trans ?_ (congrFun e u))
      simp [P, ex, eval_monomial, Finsupp.prod_fintype, dotProduct]
    have := congrArg (fun q : MvPolynomial _ _ => q.coeff (ex a)) this
    rwa [coeff_sum, Finset.sum_eq_single a (fun a' _ y => by
      rw [coeff_monomial, ite_eq_right fun w =>
        y (funext fun j => Fin.ext (DFunLike.congr_fun w j))]) (by
        simp),
      coeff_monomial, ite_eq_left rfl] at this
  have := h ((s + 1) * N) _ (P ∘ (Fintype.equivFin _).symm) (fun a =>
    (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ =>
      (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (totalDegree_finsetSum_le
      fun i _ => (totalDegree_mul _ _).trans (by
        simp)))).trans (b _))) (li.comp _ (Equiv.injective _))
  have p : 0 < N := by omega
  have k : (n * ((s + 1) * N + 1)) ^ s ≤ (n * (s + 2)) ^ s * N ^ s := by
    rw [← mul_pow, mul_assoc]
    gcongr
    nlinarith
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at this
  have := Nat.le_of_mul_le_mul_right (this.trans k) (pow_pos p s)
  omega

end ArithBounds.IsDecidableDiophantine

end

section

open MvPolynomial Filter Topology
namespace ArithBounds.IsDecidableDiophantine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι κ : Type}
  [Fintype ι] [Fintype κ] {U : Set E} {f : E → ι → ℂ}

theorem locally_surjective_onto_zero_set (hκ : Fintype.card κ ≤ Module.finrank ℂ E) {u : E}
    (hEventuallyMemU : ∀ᶠ w in 𝓝 u, w ∈ U) (hfAnalyticAt : AnalyticAt ℂ f u)
    (vanishing4 : Function.Injective (fderiv ℂ f u))
    {Ψ : (ι → ℂ) → (κ → ℂ) × ℂ} (hΨ : AnalyticAt ℂ Ψ (f u)) {q : (κ → ℂ) × ℂ → ℂ}
    (hq : AnalyticAt ℂ q (Ψ (f u))) (hq' : fderiv ℂ q (Ψ (f u)) (0, 1) ≠ 0)
    {Φ : (κ → ℂ) × ℂ → ι → ℂ} (hΦ : DifferentiableAt ℂ Φ (Ψ (f u)))
    (h₁ : ∀ z ∈ f '' U, q (Ψ z) = 0) (h₂ : ∀ᶠ z in 𝓝 (f u), z ∈ f '' U → Φ (Ψ z) = z) :
    ∀ᶠ p in 𝓝 (Ψ (f u)), q p = 0 → ∃ z ∈ f '' U, Ψ z = p := by
  have := FiniteDimensional.complete ℂ E
  have hAnalytic : AnalyticAt ℂ (fun w => Ψ (f w)) u := hΨ.comp hfAnalyticAt
  have hStrictDeriv := hAnalytic.hasStrictFDerivAt
  generalize fderiv ℂ (fun w => Ψ (f w)) u = Γ' at hStrictDeriv
  have sq := hq.hasStrictFDerivAt
  generalize fderiv ℂ q (Ψ (f u)) = q' at sq hq'
  have lin : ∀ η : ℂ, q' (0, η) = η * q' (0, 1) := fun η => by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have e1 : q'.comp Γ' = 0 := (sq.hasFDerivAt.comp u hStrictDeriv.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) u).congr_of_eventuallyEq (hEventuallyMemU.mono fun w hw => h₁ _ ⟨_, hw, rfl⟩))
  have e2 := (hΦ.hasFDerivAt.comp u hStrictDeriv.hasFDerivAt).unique
    (hfAnalyticAt.differentiableAt.hasFDerivAt.congr_of_eventuallyEq (by
    filter_upwards [hEventuallyMemU, hfAnalyticAt.continuousAt.eventually h₂] with w a b
    exact b ⟨_, a, rfl⟩))
  have inj : Function.Injective ((ContinuousLinearMap.fst ℂ _ _).comp Γ').toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro t e
    have k : Γ' t = (0, (Γ' t).2) := Prod.ext e rfl
    have hEval65 := DFunLike.congr_fun e1 t
    rw [ContinuousLinearMap.comp_apply, k, lin] at hEval65
    rw [(mul_eq_zero.1 hEval65).resolve_right hq'] at k
    have hApply := DFunLike.congr_fun e2 t
    rw [ContinuousLinearMap.comp_apply, k, Prod.mk_zero_zero, map_zero] at hApply
    exact vanishing4 (hApply.symm.trans (map_zero _).symm)
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective inj) (by simpa using hκ))).1 inj
  have op := ((ContinuousLinearMap.fst ℂ _ _).hasStrictFDerivAt.comp u hStrictDeriv).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 sj)
  have lo := sq.isLittleO.def (half_pos (norm_pos_iff.2 hq'))
  rw [nhds_prod_eq, eventually_prod_iff] at lo
  obtain ⟨pa, a, pb, b, lo⟩ := lo
  have W := image_mem_map (m := fun w => (Ψ (f w)).1) (hEventuallyMemU.and (hAnalytic.continuousAt.eventually b))
  filter_upwards [a, continuousAt_fst.eventually (op.ge W)] with p p1 ⟨w, ⟨hWSpec19, hNotMemRange⟩, e⟩ p0
  refine ⟨_, ⟨_, hWSpec19, rfl⟩, ?_⟩
  have k := lo p1 hNotMemRange
  have z := h₁ _ ⟨_, hWSpec19, rfl⟩
  generalize Ψ (f w) = p' at k e z
  have hEval65 : p - p' = (0, p.2 - p'.2) := Prod.ext (sub_eq_zero.2 e.symm) rfl
  simp only [p0, z, hEval65] at k
  rw [lin, sub_self, zero_sub, norm_neg, norm_mul, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at k
  refine Prod.ext e (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
  nlinarith [norm_pos_iff.2 hq', norm_nonneg (p.2 - p'.2)]

theorem exists_principal_open_in_image (o : IsOpen U) (hAnalytic2 : AnalyticOnNhd ℂ f U)
    (vanishing4 : ∀ u ∈ U, Function.Injective (fderiv ℂ f u)) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ f '' U, eval z P = 0) {x : MvPolynomial ι ℂ} (x₀ : x ∉ I)
    (hc : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {s : ℕ}
    (hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E)
    {y : Fin s → MvPolynomial ι ℂ} (hy : isNoetherNormalization I y) :
      ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ f '' U := by
  obtain ⟨d1, d2, ⟨g, d3⟩, hyProp⟩ := hy
  have hVanish52 : ∀ z ∈ f '' U, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, hBounded36, hQDeg, hRootOf, hLimit10⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := exists_discriminant_separable_specialization hBounded36 hQDeg
  obtain ⟨D₂, D2, hD2Spec⟩ := hyProp x x₀
  choose D₃ G hDNeZero9 hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have hDNeZero7 : D ≠ 0 :=
    hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => hDNeZero9 i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have hPsiAnalytic : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => analyticAt_eval_mvPolynomial (y j) z).prod
      (analyticAt_eval_mvPolynomial g z)
  have hEvalAnalytic : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (analyticAt_eval_mvPolynomial D _).comp analyticAt_fst
  have hPhiAnalytic : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (analyticAt_eval_polynomial_pair (G i) p).div (hEvalAnalytic _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_regular_zero_locus hBounded36 hQDeg (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ f '' U} := by
    have hContinuous18 : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (hPhiAnalytic p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨isClosed_of_closure_subset ?_, isOpen_iff_mem_nhds.2 ?_⟩
    · rintro ⟨p, p1, p2⟩ hp
      refine hc _ (hContinuous18.closure_preimage_subset (f '' U) hp) fun e => ?_
      obtain ⟨z, hInCone4, hMulVec8, hSecondEq4⟩ := hLimit10 _ _ p2
      obtain rfl : Ψ z = p := Prod.ext hMulVec8 hSecondEq4
      exact (fac _ p1).2.1 (hD2Spec z hInCone4 (inv z hInCone4 p1 ▸ e))
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, hInCone4, hMulVec8, hSecondEq4⟩ := hLimit10 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext hMulVec8 hSecondEq4
    obtain ⟨u, hu, rfl⟩ : z ∈ f '' U := inv z hInCone4 p1 ▸ hp
    have := locally_surjective_onto_zero_set hs (o.mem_nhds hu) (hAnalytic2 u hu) (vanishing4 u hu) (hPsiAnalytic _)
      (analyticAt_eval_polynomial_pair Q _) (by
      rw [fderiv_eval_vertical_eq_derivative]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (hPhiAnalytic _ p1).differentiableAt
      (fun z hz => hRootOf z (hVanish52 z hz)) (by
        filter_upwards [((hEvalAnalytic D _).comp (hPsiAnalytic _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (hVanish52 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, hInCone4, hMulVec8⟩ := hp p.2.2
    show Φ p.1 ∈ f '' U
    rwa [← hMulVec8, inv z (hVanish52 z hInCone4) (hMulVec8 ▸ p.2.1)]
  refine ⟨D, hDNeZero7, fun z hz e => ?_⟩
  have ne : ∃ z ∈ f '' U, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact hDNeZero7 (d1 D ((hI _).2 fun z hz => (eval_aeval_eq_eval_comp7 y z D).trans (c z hz)))
  obtain ⟨z₀, hInCone4, hMulVec8⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, hMulVec8, hRootOf z₀ (hVanish52 z₀ hInCone4)⟩, by
    show Φ (Ψ z₀) ∈ f '' U
    rwa [inv z₀ (hVanish52 z₀ hInCone4) hMulVec8]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, hRootOf z hz⟩

theorem mem_closure_of_vanishing_ideal (o : IsOpen U) (c : IsPreconnected U)
    (hAnalytic2 : AnalyticOnNhd ℂ f U)
    (vanishing4 : ∀ u ∈ U, Function.Injective (fderiv ℂ f u))
    (dim : ∀ y : Fin (Module.finrank ℂ E + 1) → ι, ∃ P, P ≠ 0 ∧ ∀ u ∈ U,
      eval (f u) (rename y P) = 0)
    {x : MvPolynomial ι ℂ} (x₀ : ∃ u ∈ U, eval (f u) x ≠ 0)
    (cl : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {v : ι → ℂ}
    (h : ∀ P, (∀ u ∈ U, eval (f u) P = 0) → eval v P = 0) : v ∈ closure (f '' U) := by
  classical
  obtain ⟨u₀, hu0Mem, x₁⟩ := x₀
  obtain ⟨I, hIPrime, hI⟩ := exists_prime_ideal_of_analytic o c ⟨u₀, hu0Mem⟩ hAnalytic2
  have hEvalZero : ∀ P ∈ I, eval v P = 0 := fun P hP => h P ((hI P).1 hP)
  have hVanish52 : ∀ z ∈ closure (f '' U), ∀ P ∈ I, eval z P = 0 := fun z hz P hP =>
    closure_minimal (t := {z | eval z P = 0}) (Set.forall_mem_image.2 ((hI P).1 hP))
      (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const) hz
  obtain ⟨s, y, hy⟩ := exists_noether_normalization2 I
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E := by
    obtain ⟨s', y', -, a, b⟩ := exists_noether_variables hIPrime
    rw [Fintype.card_fin]
    refine le_trans (b := s') (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
    · obtain ⟨Q, q₀, q⟩ := b fun j => y (Fin.castLE l j)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((hy.1 _ ?_).trans (map_zero _).symm))
      rwa [aeval_rename]
    · obtain ⟨Q, q₀, q⟩ := dim (y' ∘ Fin.castLE l)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((a _ ?_).trans (map_zero _).symm))
      rw [rename_rename]
      exact (hI _).2 q
  obtain ⟨D, hDNeZero7, hD⟩ := exists_principal_open_in_image o hAnalytic2 vanishing4 (fun P => (hI P).trans (by simp))
    (fun e => x₁ ((hI x).1 e u₀ hu0Mem)) cl hs hy
  clear c
  obtain ⟨evalVec, hη⟩ : ∃ evalVec, evalVec = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q hBounded36 _ hRootOf hLimit10 using hy.2.1
  have hEvalCont : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (closure (f '' U) ∩ {z | (fun j =>
    eval z (y j)) ∈ Metric.closedBall evalVec 1}) := by
    choose C hC using fun i => exists_root_bound_monic_near (hBounded36 (X i)) evalVec
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      (isClosed_closure.inter (Metric.isClosed_closedBall.preimage hEvalCont)) fun z hz i _ => ?_
    have := hRootOf (X i) z (hVanish52 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ closure (f '' U), (fun j => eval z (y j)) = evalVec ∧ eval z g = eval v g :=
    fun g => by
    obtain ⟨z, hz, e⟩ :=
      (cp.image (hEvalCont.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (evalVec, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have hContinuous18 : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) evalVec :=
          ((analyticAt_eval_polynomial_pair (Q g) (evalVec, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((frequently_eval_ne_zero2 hDNeZero7 evalVec).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 evalVec, η ∈ Metric.ball evalVec (min ε 1) from Metric.ball_mem_nhds evalVec δ0)
            (hContinuous18.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, hRootOf g v hEvalZero, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ :=
          exists_root_near_of_small_value ((hBounded36 g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (hBounded36 g).natDegree_map])
        obtain ⟨z, hInCone4, rfl, rfl⟩ := hLimit10 g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨subset_closure (hD z hInCone4 a),
          (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm evalVec, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ closure (f '' U) | (fun j => eval z (y j)) = evalVec}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval evalVec)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := hRootOf (X i) z (hVanish52 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((hBounded36 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ closure (f '' U))
  choose i hi using ne
  obtain ⟨z, hInCone4, hMulVec8, hSecondEq4⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨hInCone4, hMulVec8⟩⟩)
    (by simp)] at hSecondEq4
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) hSecondEq4.symm

end ArithBounds.IsDecidableDiophantine

end
