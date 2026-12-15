/- Reading edition
Encodes chart transitions as polynomial congruences and descends fibrewise pluricanonical
solutions to bounded numerators with simultaneous nonvanishing at prescribed finite sets
of places.
-/

module
public import P.Arithmetic.L.LinearDescentForPolynomialCongruences
public import P.Arithmetic.P.PluricanonicalNumeratorsAndAtlasRelations
public import P.Arithmetic.S.SmallIntegerCombinationsAvoidSubspaces

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, hasGraphSizeBound (k o) (K o)] {σ : RectangleRepresentation}

namespace RectangleRepresentation

section Defs

variable (σ) (ev : ∀ o, B →+* k o) (ξ υ : ∀ o, K o) (G : σ.Γ → B[X][Y])

def FibrewiseAtlas (N : σ.coefficientSpace → B[X][Y]) : Prop :=
  ∀ o, σ.IsPlaneAtlas (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) fun s => (N s).map (mapRingHom (ev o))

abbrev fibreSection (o : Ω) (w : ℕ) (u : B[X][Y]) : K o :=
  σ.baseSectionEval (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w (u.map (mapRingHom (ev o)))

def IsGlobalNumerator (w : ℕ) (u : B[X][Y]) : Prop :=
  TotalDegreeLE (w * σ.chartDegree2 ^ 2) u ∧ ∀ o, σ.fibreSection ev ξ υ G o w u ∈ pluricanonicalSpace (k o) (ξ o) w

end Defs

variable [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.coefficientSpace → B[X][Y]}

private def transitionLeftFactor {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (N (σ.s c 0) ^ (σ.chartDegree2 + 2) * σ.homogenizedDerivative G N c ^ σ.chartDegree2) ^ w

private def transitionRightFactor {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (σ.chartTransitionOperator G N c * derivative (G σ.baseChart) ^ (σ.chartDegree2 - 1)) ^ w

private theorem map_transition_left_factor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.coefficientSpace → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (transitionLeftFactor G N c w).map (mapRingHom f) =
      transitionLeftFactor (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [transitionLeftFactor, Polynomial.map_pow, Polynomial.map_mul, homogenizedDerivative_map]

private theorem map_transition_right_factor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.coefficientSpace → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (transitionRightFactor G N c w).map (mapRingHom f) =
      transitionRightFactor (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [transitionRightFactor, Polynomial.map_pow, Polynomial.map_mul, chartTransitionOperator_map, Polynomial.derivative_map]

private theorem transition_iff_dvd_difference {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y])
    (c : σ.Γ) (w : ℕ) (u u' : R[X][Y]) : σ.IsChartTransition G N c w u u' ↔
      G σ.baseChart ∣ u * transitionLeftFactor G N c w - σ.evalHomogenizedNumerator N c (w * σ.chartDegree2 ^ 2) u' * transitionRightFactor G N c w :=
  Iff.rfl

private def scaledHomogeneousEval {R : Type} [CommRing R] (N : σ.coefficientSpace → R[X][Y]) (c : σ.Γ) (d : ℕ) (r : R[X][Y]) :
    R[X][Y] →ₗ[R] R[X][Y] where
  toFun q := σ.evalHomogenizedNumerator N c d q * r
  map_add' q q' := by
    have := homogeneous_eval_sum_smul (S := R[X][Y]) Finset.univ d (fun _ : Fin 2 => (1 : R)) ![q, q']
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Fin.sum_univ_two, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [evalHomogenizedNumerator, this, add_mul]
  map_smul' b q := by
    have := homogeneous_eval_sum_smul (S := R[X][Y]) {()} d (fun _ => b) (fun _ => q)
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Finset.sum_singleton] at this
    simp only [evalHomogenizedNumerator, this, RingHom.id_apply, smul_mul_assoc]

private theorem map_scaled_homogeneous_eval {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : σ.coefficientSpace → R[X][Y])
    (c : σ.Γ) (d : ℕ) (r q : R[X][Y]) :
    (scaledHomogeneousEval N c d r q).map (mapRingHom f) =
      scaledHomogeneousEval (fun s => (N s).map (mapRingHom f)) c d (r.map (mapRingHom f)) (q.map (mapRingHom f)) := by
  change (σ.evalHomogenizedNumerator N c d q * r).map (mapRingHom f) =
    σ.evalHomogenizedNumerator (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) * r.map (mapRingHom f)
  rw [Polynomial.map_mul, chartHomogenization_map]

private theorem scaled_homogeneous_eval_apply {R : Type} [CommRing R] (N : σ.coefficientSpace → R[X][Y]) (c : σ.Γ) (d : ℕ)
    (r q : R[X][Y]) : scaledHomogeneousEval N c d r q = σ.evalHomogenizedNumerator N c d q * r :=
  rfl

private theorem map_chart_transition2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G : σ.Γ → R[X][Y]}
    {N : σ.coefficientSpace → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.IsChartTransition G N c w u u') :
    σ.IsChartTransition (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  rw [transition_iff_dvd_difference] at hT ⊢
  have := Polynomial.map_dvd (mapRingHom f) hT
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_transition_left_factor, map_transition_right_factor, ← chartHomogenization_map] at this

private abbrev NumeratorCoeffIndex {J : Type} (w : J → ℕ) (n : ℕ) : Type := Σ j, Bool × BivariateCoeffIndex (w j * n ^ 2)

private def numeratorOfCoeffs {R : Type} [CommRing R] {J : Type} {w : J → ℕ} {n : ℕ} (t : NumeratorCoeffIndex w n → R) (j : J)
    (b : Bool) : R[X][Y] :=
  bivariateOfCoeffs2 fun q => t ⟨j, b, q⟩

private def congruenceColumn {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y]) {J : Type} [DecidableEq J]
    (w : J → ℕ) (m : J → R[X][Y]) : Option J → NumeratorCoeffIndex w σ.chartDegree2 → R[X][Y]
  | none, ⟨j, false, q⟩ => m j * monomial q.1.2.val (monomial q.1.1.val 1)
  | none, ⟨_, true, _⟩ => 0
  | some j, ⟨j', false, q⟩ =>
    if j' = j then monomial q.1.2.val (monomial q.1.1.val 1) * transitionLeftFactor G N (σ.base 1) (w j') else 0
  | some j, ⟨j', true, q⟩ => if j' = j then
      -scaledHomogeneousEval N (σ.base 1) (w j' * σ.chartDegree2 ^ 2) (transitionRightFactor G N (σ.base 1) (w j'))
        (monomial q.1.2.val (monomial q.1.1.val 1)) else 0

private theorem map_congruence_column {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.coefficientSpace → R[X][Y]) {J : Type} [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (e : Option J)
    (l : NumeratorCoeffIndex w σ.chartDegree2) :
    (congruenceColumn G N w m e l).map (mapRingHom f) = congruenceColumn (fun c => (G c).map (mapRingHom f))
      (fun s => (N s).map (mapRingHom f)) w (fun j => (m j).map (mapRingHom f)) e l := by
  obtain ⟨j', b, q⟩ := l
  cases e <;> cases b <;> simp only [congruenceColumn] <;> (try split_ifs) <;>
    simp [map_transition_left_factor, map_transition_right_factor, map_scaled_homogeneous_eval, Polynomial.map_mul, Polynomial.map_neg]

private theorem sum_main_congruence_columns {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : NumeratorCoeffIndex w σ.chartDegree2 → R) :
    ∑ l, t l • congruenceColumn G N w m none l = ∑ j, m j * numeratorOfCoeffs t j false := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, numeratorOfCoeffs, bivariate_of_coeffs_eq_sum_smul, Finset.mul_sum]
  simp [congruenceColumn]

private theorem sum_transition_congruence_columns {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : NumeratorCoeffIndex w σ.chartDegree2 → R) (j : J) :
    ∑ l, t l • congruenceColumn G N w m (some j) l = numeratorOfCoeffs t j false * transitionLeftFactor G N (σ.base 1) (w j) -
      scaledHomogeneousEval N (σ.base 1) (w j * σ.chartDegree2 ^ 2) (transitionRightFactor G N (σ.base 1) (w j)) (numeratorOfCoeffs t j true) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, numeratorOfCoeffs, numeratorOfCoeffs, bivariate_of_coeffs_eq_sum_smul, bivariate_of_coeffs_eq_sum_smul,
      map_sum, Finset.sum_mul]
    simp [congruenceColumn, Finset.sum_neg_distrib]
    abel
  · intro j' _ hj
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [congruenceColumn, hj]
  · simp

private theorem transition_iff_dvd_column_sum {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y])
    {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : NumeratorCoeffIndex w σ.chartDegree2 → R)
    (j : J) :
    σ.IsChartTransition G N (σ.base 1) (w j) (numeratorOfCoeffs t j false) (numeratorOfCoeffs t j true) ↔
      G σ.baseChart ∣ ∑ l, t l • congruenceColumn G N w m (some j) l := by
  rw [sum_transition_congruence_columns, transition_iff_dvd_difference, scaled_homogeneous_eval_apply]

section Field

variable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀] {x y : K₀} {G₀ : σ.Γ → k₀[X][Y]}
  {N₀ : σ.coefficientSpace → k₀[X][Y]}

private def valuationBoundSubmodule (Q : Place2 k₀ K₀) (a : ℤ) : Submodule k₀ K₀ where
  carrier := {f | Q.1 f ≤ WithZero.exp a}
  add_mem' {f g} ha hb := show Q.1 (f + g) ≤ WithZero.exp a from Q.1.map_add_le ha hb
  zero_mem' := by simp
  smul_mem' c f hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, Q.2.2 c hc] using hf

private theorem mem_valuation_submodule_iff {Q : Place2 k₀ K₀} {a : ℤ} {f : K₀} : f ∈ valuationBoundSubmodule Q a ↔ Q.1 f ≤ WithZero.exp a :=
  Iff.rfl

private def numeratorEvalLinearMap {J : Type} {w : J → ℕ} {n : ℕ} (e : ∀ j, BivariateCoeffIndex (w j * n ^ 2) → K₀) (j₀ : J) :
    (NumeratorCoeffIndex w n → k₀) →ₗ[k₀] K₀ :=
  ∑ q, (LinearMap.proj (R := k₀) (φ := fun _ : NumeratorCoeffIndex w n => k₀) ⟨j₀, false, q⟩).smulRight (e j₀ q)

private theorem numerator_eval_linear_map_apply {J : Type} {w : J → ℕ} (j₀ : J) (t : NumeratorCoeffIndex w σ.chartDegree2 → k₀) :
    numeratorEvalLinearMap (fun j q => σ.baseSectionEval x y G₀ (w j) (monomial q.1.2.val (monomial q.1.1.val 1))) j₀ t =
      σ.baseSectionEval x y G₀ (w j₀) (numeratorOfCoeffs t j₀ false) := by
  rw [numeratorOfCoeffs, bivariate_of_coeffs_eq_sum_smul, baseSectionEval, weightedQuotient_sum]
  simp [numeratorEvalLinearMap]

private theorem eq_exp_of_le_of_not_le_pred {v : ℤᵐ⁰} {a : ℤ} (h1 : v ≤ WithZero.exp a) (h2 : ¬v ≤ WithZero.exp (a - 1)) :
    v = WithZero.exp a := by
  have hVNeZero : v ≠ 0 := by
    rintro rfl
    exact h2 zero_le
  rw [← WithZero.exp_log hVNeZero] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  omega

variable [IsAlgClosed k₀] [CharZero k₀] [hasGraphSizeBound k₀ K₀]

private theorem IsPlaneAtlas.exists_transition_coeffs (h : σ.IsPlaneAtlas x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (hw : ∀ j, 0 < w j) (m : J → k₀[X][Y]) {s : J → K₀} (hs : ∀ j, s j ∈ pluricanonicalSpace k₀ x (w j)) :
    ∃ t : NumeratorCoeffIndex w σ.chartDegree2 → k₀, (∀ j, σ.baseSectionEval x y G₀ (w j) (numeratorOfCoeffs t j false) = s j) ∧
      ∀ j, G₀ σ.baseChart ∣ ∑ l, t l • congruenceColumn G₀ N₀ w m (some j) l := by
  have hp := h.to_chart_system
  have hk := nonzeroNatCasts_of_charZero k₀ σ.chartDegree2
  choose q₀ hq₀ e₀ using fun j => hp.exists_bounded_chart_numerator hk σ.baseChart (hw j) (hs j)
  choose q₁ hq₁ e₁ using fun j => hp.exists_bounded_chart_numerator hk (σ.base 1) (hw j) (hs j)
  let t : NumeratorCoeffIndex w σ.chartDegree2 → k₀ := fun l =>
    bivariateCoeff3 (w l.1 * σ.chartDegree2 ^ 2) (cond l.2.1 (q₁ l.1) (q₀ l.1)) l.2.2
  have t₀ : ∀ j, numeratorOfCoeffs t j false = q₀ j := fun j => by
    change bivariateOfCoeffs2 (bivariateCoeff3 (w j * σ.chartDegree2 ^ 2) (q₀ j)) = q₀ j
    exact bivariate_of_coeffs_reconstruct (hq₀ j)
  have t₁ : ∀ j, numeratorOfCoeffs t j true = q₁ j := fun j => by
    change bivariateOfCoeffs2 (bivariateCoeff3 (w j * σ.chartDegree2 ^ 2) (q₁ j)) = q₁ j
    exact bivariate_of_coeffs_reconstruct (hq₁ j)
  refine ⟨t, fun j => ?_, fun j => ?_⟩
  · rw [t₀, e₀ j, hp.transition_base_eq]
  · rw [← transition_iff_dvd_column_sum, t₀, t₁, hp.numerator_relation_iff (σ.base 1) _ (hq₁ j), ← hp.transition_base_eq, ← e₀ j,
      e₁ j]

omit [IsAlgClosed k₀] [hasGraphSizeBound k₀ K₀] [CharZero k₀] in
private theorem IsPlaneAtlas.main_congruence_of_eval_eq (h : σ.IsPlaneAtlas x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (m : J → k₀[X][Y]) {s : J → K₀} (t : NumeratorCoeffIndex w σ.chartDegree2 → k₀)
    (hEvalEq72 : ∀ j, σ.baseSectionEval x y G₀ (w j) (numeratorOfCoeffs t j false) = s j) (c : k₀[X][Y])
    (hc : aevalAeval x y c = ∑ j, aevalAeval x y (m j) *
      (s j * aevalAeval x y (derivative (G₀ σ.baseChart)) ^ (w j * σ.chartDegree2))) :
    G₀ σ.baseChart ∣ c - ∑ l, t l • congruenceColumn G₀ N₀ w m none l := by
  obtain ⟨hp, -, hy⟩ := h.to_chart_system.base_chart_properties
  rw [← hp.aeval_aeval_eq_zero_iff_dvd, sum_main_congruence_columns, map_sub, hc, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hEvalEq72 j, baseSectionEval, normalizedEval, div_mul_cancel₀ _ (pow_ne_zero _ hy), map_mul]

end Field

omit [∀ o, CharZero (k o)] in
private theorem FibrewiseAtlas.global_numerator_of_transition (h : σ.FibrewiseAtlas ev ξ υ G N) {J : Type} {w : J → ℕ}
    (t : NumeratorCoeffIndex w σ.chartDegree2 → B) (j : J)
    (hT : σ.IsChartTransition G N (σ.base 1) (w j) (numeratorOfCoeffs t j false) (numeratorOfCoeffs t j true)) :
    σ.IsGlobalNumerator ev ξ υ G (w j) (numeratorOfCoeffs t j false) := by
  refine ⟨total_degree_le_bivariate_of_coeffs _, fun o => ?_⟩
  have hp := (h o).to_chart_system
  have hT' := map_chart_transition2 (ev o) hT
  simp only [numeratorOfCoeffs, ← bivariate_of_coeffs_map] at hT'
  have := hp.mem_pluricanonical_of_cover (h o).cover ((hp.numerator_relation_iff (σ.base 1) _ (total_degree_le_bivariate_of_coeffs _)).1 hT')
  rwa [bivariate_of_coeffs_map] at this

omit [∀ o, IsAlgClosed (k o)] [∀ o, hasGraphSizeBound (k o) (K o)] [∀ o, CharZero (k o)] in
theorem FibrewiseAtlas.monic3 (h : σ.FibrewiseAtlas ev ξ υ G N) (hB : LinearDescent ev) (c : σ.Γ) :
    (G c).Monic ∧ (G c).coeff σ.chartDegree2 = 1 ∧ TotalDegreeLE σ.chartDegree2 (G c) ∧ TotalDegreeLE (G c).natDegree (G c) := by
  obtain ⟨hm, hc, hn⟩ := hB.monic3 (fun o => (h o).to_chart_system.monic c) fun o => (h o).natDegree_eq c
  refine ⟨hm, hc, hB.total_degree_le fun o => (h o).to_chart_system.isDeg c, ?_⟩
  rcases subsingleton_or_nontrivial B with hs | hs
  · intro i j hij
    exact absurd (Subsingleton.elim _ _) hij
  · have : σ.chartDegree2 ≤ (G c).natDegree := le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
    have e := le_antisymm hn this
    rw [e]
    exact hB.total_degree_le fun o => (h o).to_chart_system.isDeg c

theorem FibrewiseAtlas.exists_chart_transition_coeffs (h : σ.FibrewiseAtlas ev ξ υ G N) (hB : LinearDescent ev) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {u : B[X][Y]} (hu : σ.IsGlobalNumerator ev ξ υ G w u) :
    ∃ A : BivariateCoeffIndex (w * σ.chartDegree2 ^ 2) → B, σ.IsChartTransition G N c w u (bivariateOfCoeffs2 A) := by
  let T' o := scaledHomogeneousEval (fun s => (N s).map (mapRingHom (ev o))) c (w * σ.chartDegree2 ^ 2)
    (transitionRightFactor (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) c w)
  have key : ∀ o, ∃ q : (k o)[X][Y], TotalDegreeLE (w * σ.chartDegree2 ^ 2) q ∧
      (G σ.baseChart).map (mapRingHom (ev o)) ∣ (u * transitionLeftFactor G N c w).map (mapRingHom (ev o)) - T' o q := by
    intro o
    have hp := (h o).to_chart_system
    obtain ⟨q, hq, e⟩ := hp.exists_bounded_chart_numerator (nonzeroNatCasts_of_charZero _ _) c hw (hu.2 o)
    refine ⟨q, hq, ?_⟩
    have := (transition_iff_dvd_difference _ _ c w _ q).1 ((hp.numerator_relation_iff c _ hq).2 e)
    rwa [Polynomial.map_mul, map_transition_left_factor]
  exact hB.exists_bounded_linear_congruence (h.monic3 hB σ.baseChart).1 (scaledHomogeneousEval N c (w * σ.chartDegree2 ^ 2) (transitionRightFactor G N c w))
    T' (fun o q => by rw [map_scaled_homogeneous_eval, map_transition_right_factor]) key

theorem FibrewiseAtlas.exists_global_numerators_of_fibrewise_solve (h : σ.FibrewiseAtlas ev ξ υ G N) (hB : LinearDescent ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (c : B[X][Y]) (m : J → B[X][Y])
    (hSections11 : ∀ o, ∃ s : J → K o, (∀ j, s j ∈ pluricanonicalSpace (k o) (ξ o) (w j)) ∧
      aevalAeval (ξ o) (υ o) (c.map (mapRingHom (ev o))) =
        ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ (w j * σ.chartDegree2))) :
    ∃ u : J → B[X][Y], (∀ j, σ.IsGlobalNumerator ev ξ υ G (w j) (u j)) ∧ G σ.baseChart ∣ c - ∑ j, m j * u j := by
  classical
  have key : ∀ o, ∃ t : NumeratorCoeffIndex w σ.chartDegree2 → k o, ∀ e : Option J,
      (G σ.baseChart).map (mapRingHom (ev o)) ∣ (e.elim c fun _ => 0).map (mapRingHom (ev o)) -
        ∑ l, t l • (congruenceColumn G N w m e l).map (mapRingHom (ev o)) := by
    intro o
    obtain ⟨s, hs, hc⟩ := hSections11 o
    obtain ⟨t, hEvalEq72, hDvd45⟩ := (h o).exists_transition_coeffs hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, fun e => ?_⟩
    simp only [map_congruence_column]
    cases e with
    | none => exact (h o).main_congruence_of_eval_eq _ t hEvalEq72 _ hc
    | some j => simpa only [Option.elim, Polynomial.map_zero, zero_sub, dvd_neg] using hDvd45 j
  obtain ⟨t, ht⟩ := hB.exists_simultaneous_linear_congruences (fun _ => (h.monic3 hB σ.baseChart).1) (congruenceColumn G N w m) key
  have hT : ∀ j, σ.IsChartTransition G N (σ.base 1) (w j) (numeratorOfCoeffs t j false) (numeratorOfCoeffs t j true) := fun j =>
    (transition_iff_dvd_column_sum G N w m t j).2 (by simpa only [Option.elim, zero_sub, dvd_neg] using ht (some j))
  refine ⟨fun j => numeratorOfCoeffs t j false, fun j => h.global_numerator_of_transition t j (hT j), ?_⟩
  simpa only [Option.elim, sum_main_congruence_columns] using ht none

theorem FibrewiseAtlas.exists_relation_nonvanishing (h : σ.FibrewiseAtlas ev ξ υ G N) (hB : LinearDescent ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (m : J → B[X][Y]) (j₀ : J) (c : ℕ) (Z : ∀ o, Set (Place2 (k o) (K o)))
    (hDataZ : ∀ o, Finite (Z o) ∧ Nat.card (Z o) ≤ c)
    (hSections11 : ∀ o, ∀ Q ∈ Z o, ∃ s : J → K o, (∀ j, s j ∈ pluricanonicalSpace (k o) (ξ o) (w j)) ∧
      ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ (w j * σ.chartDegree2)) = 0 ∧
      AttainsDivisorBound ((w j₀ : ℤ) • differentialDivisor (k o) (ξ o)) (s j₀) Q) :
    ∃ u : J → B[X][Y], (∀ j, σ.IsGlobalNumerator ev ξ υ G (w j) (u j)) ∧ G σ.baseChart ∣ ∑ j, m j * u j ∧
      ∀ o, ∀ Q ∈ Z o, AttainsDivisorBound ((w j₀ : ℤ) • differentialDivisor (k o) (ξ o)) (σ.fibreSection ev ξ υ G o (w j₀) (u j₀)) Q := by
  classical
  have : ∀ o, Finite (Z o) := fun o => (hDataZ o).1
  let e o : ∀ j, BivariateCoeffIndex (w j * σ.chartDegree2 ^ 2) → K o := fun j q =>
    σ.baseSectionEval (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (w j)
      (monomial q.1.2.val (monomial q.1.1.val 1))
  let U : ∀ o, Z o → Submodule (k o) (NumeratorCoeffIndex w σ.chartDegree2 → k o) := fun o Q =>
    (valuationBoundSubmodule Q.1 (((w j₀ : ℤ) • differentialDivisor (k o) (ξ o)) Q.1 - 1)).comap (numeratorEvalLinearMap (e o) j₀)
  have key : ∀ o (Q : Z o), ∃ t : NumeratorCoeffIndex w σ.chartDegree2 → k o, t ∉ U o Q ∧ ∀ e : Option J,
      (G σ.baseChart).map (mapRingHom (ev o)) ∣ ∑ l, t l • (congruenceColumn G N w m e l).map (mapRingHom (ev o)) := by
    intro o Q
    obtain ⟨s, hs, hc, hex⟩ := hSections11 o Q.1 Q.2
    obtain ⟨t, hEvalEq72, hDvd45⟩ := (h o).exists_transition_coeffs hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, ?_, fun e => ?_⟩
    · rw [Submodule.mem_comap, mem_valuation_submodule_iff, numerator_eval_linear_map_apply, hEvalEq72, hex, WithZero.exp_le_exp]
      omega
    · simp only [map_congruence_column]
      cases e with
      | none =>
        have := (h o).main_congruence_of_eval_eq _ t hEvalEq72 0 (by rw [map_zero, hc])
        simpa only [zero_sub, dvd_neg] using this
      | some j => exact hDvd45 j
  obtain ⟨t, ht, hU⟩ := hB.exists_congruence_solution_avoiding (fun _ => (h.monic3 hB σ.baseChart).1) (congruenceColumn G N w m) c
    (fun o => Z o) (fun o => (hDataZ o).2) U key
  have hT : ∀ j, σ.IsChartTransition G N (σ.base 1) (w j) (numeratorOfCoeffs t j false) (numeratorOfCoeffs t j true) := fun j =>
    (transition_iff_dvd_column_sum G N w m t j).2 (ht (some j))
  have hreg : ∀ j, σ.IsGlobalNumerator ev ξ υ G (w j) (numeratorOfCoeffs t j false) := fun j =>
    h.global_numerator_of_transition t j (hT j)
  refine ⟨fun j => numeratorOfCoeffs t j false, hreg, by simpa only [sum_main_congruence_columns] using ht none, fun o Q hQ => ?_⟩
  have hn := hU o ⟨Q, hQ⟩
  rw [Submodule.mem_comap, mem_valuation_submodule_iff, numerator_eval_linear_map_apply] at hn
  simp only [numeratorOfCoeffs, bivariate_of_coeffs_map] at hn
  exact eq_exp_of_le_of_not_le_pred ((mem_riemann_roch_iff_valuation_le.1 ((hreg j₀).2 o)) Q) hn

end RectangleRepresentation

end ArithmeticCore.FrobeniusProjectiveFiltration
