/- Reading edition
Uses countability of algebraic numbers and polynomials with Baire category to show
residual sets of points avoid all theta relations, and relates generic points, evaluation
homomorphisms and theta ideal membership.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.M.MultiGradedHomogenization
public import P.AbelianHeights.T.ThetaFunctionFieldEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.ForGenericSequence
open MvPolynomial Filter Topology

theorem eq_zero_of_vanish_on_open {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {f : X → ℂ}
    (hf : Differentiable ℂ f) {V : Set X} (hV : IsOpen V) (hNonzero : V.Nonempty) (h0 : ∀ z ∈ V, f z = 0)
    (z : X) : f z = 0 := by
  obtain ⟨z₀, hz₀⟩ := hNonzero
  set φ : ℂ → ℂ := fun t => f (z₀ + t • (z - z₀)) with hφ
  have hd : Differentiable ℂ φ := hf.comp (by fun_prop)
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have homogeneousEvaluation : φ =ᶠ[𝓝 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) homogeneousEvaluation
    (Set.mem_univ 1)
  simpa [hφ] using this

theorem generic_nonvanishing_residual {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Countable κ]
    (f : κ → X → ℂ) (hf : ∀ k, Differentiable ℂ (f k)) :
    ∀ᶠ z in residual X, ∀ k, (∀ w, f k w = 0) ∨ f k z ≠ 0 := by
  refine eventually_countable_forall.2 fun k => ?_
  by_cases h : ∀ w, f k w = 0
  · exact Eventually.of_forall fun _ => Or.inl h
  refine Filter.mem_of_superset (residual_of_dense_open (s := {z | f k z ≠ 0}) ?_ ?_) fun z hz => Or.inr hz
  · exact isOpen_ne_fun (hf k).continuous continuous_const
  · rw [dense_iff_inter_open]
    intro U hU hNonzero
    by_contra hc
    exact h (eq_zero_of_vanish_on_open (hf k) hU hNonzero fun z hz => by
      by_contra hz'
      exact hc ⟨z, hz, hz'⟩)

variable [Algebra AlgebraicNumbers3 ℂ]

theorem differentiable_aeval_comp {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : ι → X → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (Q : MvPolynomial ι AlgebraicNumbers3) :
    Differentiable ℂ fun w => aeval (fun i => f i w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hf i)

omit [Algebra AlgebraicNumbers3 ℂ]

theorem algebraic_closure_countable : Countable AlgebraicNumbers3 :=
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers3).trans (by simp))

theorem mv_polynomial_countable {σ : Type} [Countable σ] : Countable (MvPolynomial σ AlgebraicNumbers3) := by
  haveI := algebraic_closure_countable
  exact Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem exists_eq_aeval_div_aeval_of_adjoin_eq_top {E σ : Type} [Field E] [Algebra AlgebraicNumbers3 E] (x : σ → E)
    (hx : IntermediateField.adjoin AlgebraicNumbers3 (Set.range x) = ⊤) (y : E) :
    ∃ P Q : MvPolynomial σ AlgebraicNumbers3, y = aeval x P / aeval x Q := by
  have hy : y ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range x) := hx ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  exact ⟨P, Q, rfl⟩

theorem exists_ratio_of_mem_adjoin {σ : Type} [Algebra AlgebraicNumbers3 ℂ] (φ : MvPolynomial σ AlgebraicNumbers3 →ₐ[AlgebraicNumbers3] ℂ) {b : ℂ}
    (hb : b ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range φ)) : ∃ A B, b = φ A / φ B := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hb
  rw [← AlgHom.coe_range, Algebra.adjoin_eq] at hr hs
  obtain ⟨A, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := hs
  exact ⟨A, B, rfl⟩

theorem countable_of_adjoin {E σ : Type} [Field E] [Algebra AlgebraicNumbers3 E] [Finite σ] (x : σ → E)
    (hx : IntermediateField.adjoin AlgebraicNumbers3 (Set.range x) = ⊤) : Countable E := by
  haveI : Countable (MvPolynomial σ AlgebraicNumbers3) := mv_polynomial_countable
  refine Function.Surjective.countable
    (f := fun numDenPair : MvPolynomial σ AlgebraicNumbers3 × MvPolynomial σ AlgebraicNumbers3 => aeval x numDenPair.1 / aeval x numDenPair.2) fun y => ?_
  obtain ⟨P, Q, rfl⟩ := exists_eq_aeval_div_aeval_of_adjoin_eq_top x hx y
  exact ⟨(P, Q), rfl⟩

theorem exists_eval_hom_of_same_kernel [Algebra AlgebraicNumbers3 ℂ] {E σ : Type} [Field E] [Algebra AlgebraicNumbers3 E] (x : σ → E)
    (hx : IntermediateField.adjoin AlgebraicNumbers3 (Set.range x) = ⊤) (φ : MvPolynomial σ AlgebraicNumbers3 →ₐ[AlgebraicNumbers3] ℂ)
    (h : ∀ P, aeval x P = 0 ↔ φ P = 0) : ∃ ev : E →ₐ[AlgebraicNumbers3] ℂ, ∀ P, ev (aeval x P) = φ P := by
  set I := RingHom.ker (aeval x : MvPolynomial σ AlgebraicNumbers3 →ₐ[AlgebraicNumbers3] E)
  let e : MvPolynomial σ AlgebraicNumbers3 ⧸ I →+* E := Ideal.Quotient.lift I (aeval x).toRingHom fun a ha => ha
  let f : MvPolynomial σ AlgebraicNumbers3 ⧸ I →+* ℂ := Ideal.Quotient.lift I φ.toRingHom fun a ha => (h a).1 ha
  have he : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ha)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h P).2 ha))
  letI : Algebra (MvPolynomial σ AlgebraicNumbers3 ⧸ I) E := e.toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ AlgebraicNumbers3 ⧸ I) E := (faithfulSMul_iff_algebraMap_injective _ _).2 he
  haveI : IsFractionRing (MvPolynomial σ AlgebraicNumbers3 ⧸ I) E := IsFractionRing.of_field (R := _) (K := E) fun y => by
    obtain ⟨P, Q, rfl⟩ := exists_eq_aeval_div_aeval_of_adjoin_eq_top x hx y
    exact ⟨Ideal.Quotient.mk I P, Ideal.Quotient.mk I Q, rfl⟩
  let ev : E →+* ℂ := IsFractionRing.lift hf
  have homogeneousEvaluation : ∀ P, ev (aeval x P) = φ P := fun P =>
    IsFractionRing.lift_algebraMap (K := E) hf (Ideal.Quotient.mk I P)
  refine ⟨⟨ev, fun a => ?_⟩, homogeneousEvaluation⟩
  have := homogeneousEvaluation (MvPolynomial.C a)
  rw [aeval_C, show φ (C a) = algebraMap AlgebraicNumbers3 ℂ a from φ.commutes a] at this
  exact this

theorem group_degree_le_total_degree {ι B R : Type} [Fintype ι] [DecidableEq B] [CommSemiring R] (β : ι → B)
    (b : B) {P : MvPolynomial ι R} {m : ι →₀ ℕ} (hm : m ∈ P.support) : groupDegree β b m ≤ P.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

variable [Algebra AlgebraicNumbers3 ℂ] {g M : ℕ}

def thetaCoordinates2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (w : J → Fin g → ℂ)
    (p : J × ThetaCharacteristic g M) : ℂ :=
  thetaSeries M τ (w p.1) p.2

def isThetaGeneric (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (z : J → Fin g → ℂ) : Prop :=
  ∀ Q : MvPolynomial (J × ThetaCharacteristic g M) AlgebraicNumbers3, (∀ w, aeval (thetaCoordinates2 M τ w) Q = 0) ∨
    aeval (thetaCoordinates2 M τ z) Q ≠ 0

def thetaRatio2 (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : ThetaCharacteristic g M) : ℂ :=
  thetaSeries M τ w c / thetaSeries M τ w (zeroCharacteristic hM)

theorem theta_generic_residual {J : Type} [Fintype J] (τ : Matrix (Fin g) (Fin g) ℂ)
    (hd : ∀ c : ThetaCharacteristic g M, Differentiable ℂ fun z => thetaSeries M τ z c) :
    ∀ᶠ z in residual (J → Fin g → ℂ), isThetaGeneric M τ z := by
  haveI : Countable (MvPolynomial (J × ThetaCharacteristic g M) AlgebraicNumbers3) := mv_polynomial_countable
  have hp : ∀ p : J × ThetaCharacteristic g M, Differentiable ℂ fun w : J → Fin g → ℂ => thetaCoordinates2 M τ w p :=
    fun p => by
      have h1 : Differentiable ℂ fun w : J → Fin g → ℂ => w p.1 := differentiable_apply p.1
      exact (hd p.2).comp h1
  exact generic_nonvanishing_residual (fun Q w => aeval (thetaCoordinates2 M τ w) Q) fun Q =>
    differentiable_aeval_comp (X := J → Fin g → ℂ) (fun p w => thetaCoordinates2 M τ w p) hp Q

theorem isThetaGeneric.theta_ne_zero_at_point {τ : Matrix (Fin g) (Fin g) ℂ} {J : Type} {z : J → Fin g → ℂ}
    (hz : isThetaGeneric M τ z) {c : ThetaCharacteristic g M} (hc : ∃ w, thetaSeries M τ w c ≠ 0) (j : J) :
    thetaSeries M τ (z j) c ≠ 0 := by
  rcases hz (X (j, c)) with h | h
  · obtain ⟨w, hw⟩ := hc
    exact absurd (by simpa [thetaCoordinates2] using h fun _ => w) hw
  · simpa [thetaCoordinates2] using h

theorem mem_theta_relations_iff {τ : Matrix (Fin g) (Fin g) ℂ} (P : MvPolynomial (ThetaCharacteristic g M) AlgebraicNumbers3) :
    P ∈ thetaRelationIdeal AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 ℂ) τ M ↔ ∀ w, aeval (fun c => thetaSeries M τ w c) P = 0 := by
  rw [mem_theta_ideal_iff]
  simp only [eval_map, aeval_def]

end ArithmeticCore.AbelianHeights2.Dual.ForGenericSequence
