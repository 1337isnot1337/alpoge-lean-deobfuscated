/- Reading edition
Develops algebraic closure of subsets via the algebraic matroid, conjugation of polynomial
coefficients by field automorphisms, base change of endomorphisms, and genericity of
points under homogeneous maps.
-/

import P.AdditionalResults.D.DynamicalPrimeReductionStatements
import P.AdditionalResults.P.PlaneCurvePointsAndBezoutBounds
import P.AdditionalResults.P.PullbackSquarefreenessAndJacobianDivisors
import P.AdditionalResults.B.BoundedHeightSequenceRings
import P.AdditionalResults.V.ValuationsFieldDegreesAndSpecialization
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.W
open MvPolynomial IntermediateField ArithmeticBackground SupplementaryConditions.TraceForms
open BoundContext (embed2 translateWitt defectIdeal)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

abbrev algClosureSet (κ : Type) [Field κ] [Algebra κ Ω] (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid κ Ω).closure s
theorem mem_closure_iff_is_algebraic_adjoin {s : Set Ω} {a : Ω} : a ∈ algClosureSet κ s ↔ IsAlgebraic (adjoin κ s) a := by
  rw [isAlgebraic_adjoin_iff, algClosureSet, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem closure_subset_closure_of_subset2 {s t : Set Ω} (h : s ⊆ algClosureSet κ t) : algClosureSet κ s ⊆ algClosureSet κ t := Matroid.closure_subset_closure_of_subset_closure h
theorem mem_closure_of_mem_adjoin6 {s : Set Ω} {a : Ω} (h : a ∈ adjoin κ s) : a ∈ algClosureSet κ s := mem_closure_iff_is_algebraic_adjoin.2 (isAlgebraic_algebraMap (⟨a, h⟩ : adjoin κ s))
theorem subset_closure3 (s : Set Ω) : s ⊆ algClosureSet κ s := fun _ h => mem_closure_of_mem_adjoin6 (subset_adjoin _ _ h)
theorem mem_closure_empty_iff {a : Ω} : a ∈ algClosureSet κ ∅ ↔ IsAlgebraic κ a := by
  rw [mem_closure_iff_is_algebraic_adjoin, adjoin_empty]
  exact ⟨fun h => h.restrictScalars κ, fun h => h.tower_top _⟩
theorem eq_zero_of_zsmul_eq_zero {a b c d e : Ω} (hc : c ∉ algClosureSet κ ∅) (hd : d ∉ algClosureSet κ {c}) (h : {e, d, c} ⊆ algClosureSet κ {a, b}) : e ∈ algClosureSet κ {d, c} :=
  by_contra fun n => by
    have := ((Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)).trans ((Matroid.eRk_le_encard _ _).trans
      (Set.encard_insert_le _ _))
    rw [Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, n⟩, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hd⟩,
      ← insert_empty_eq c, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hc⟩, Matroid.eRk_empty, Set.encard_singleton] at this
    exact absurd this (by decide)
theorem trdeg_eq_one_iff {s : Set Ω} : translateWitt κ s = 1 ↔ ∃ u ∈ adjoin κ s, Transcendental κ u ∧ s ⊆ algClosureSet κ {u} := by
  have k : ∀ u a : adjoin κ s, IsAlgebraic (Algebra.adjoin κ (Set.range fun _ : Unit => u)) a ↔ a.1 ∈ algClosureSet κ {u.1} := fun u a => by
    have e := (Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective
    rw [mem_closure_iff_is_algebraic_adjoin, isAlgebraic_adjoin_iff, Set.range_const, show Algebra.adjoin κ {u.1} = (Algebra.adjoin κ {u}).map (adjoin κ s).val by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl]
    exact (isAlgebraic_ringHom_iff_of_comp_eq ((Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective)
      (adjoin κ s).val Subtype.val_injective (by ext; rfl)).symm
  have t : ∀ u : adjoin κ s, AlgebraicIndependent κ (fun _ : Unit => u) ↔ Transcendental κ u.1 := fun u =>
    algebraicIndependent_unique_type_iff.trans (transcendental_algebraMap_iff (A := Ω) Subtype.val_injective).symm
  constructor
  · intro h
    obtain ⟨ι, v, hWitness⟩ := exists_isTranscendenceBasis' κ (adjoin κ s)
    obtain ⟨e⟩ := Cardinal.eq.1 ((hWitness.cardinalMk_eq_trdeg.trans h).trans Cardinal.mk_unit.symm)
    have w := (isTranscendenceBasis_equiv e.symm).2 hWitness
    exact ⟨_, (v (e.symm ())).2, (t _).1 w.1, fun a ha => (k _ ⟨a, subset_adjoin _ _ ha⟩).1 (w.isAlgebraic.isAlgebraic _)⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ((((t ⟨u, hu⟩).2 h1).isTranscendenceBasis_iff_isAlgebraic.2
      ⟨fun a => (k _ a).2 (closure_subset_closure_of_subset2 h2 (mem_closure_of_mem_adjoin6 a.2))⟩).cardinalMk_eq_trdeg).symm.trans Cardinal.mk_unit

theorem conj [IsAlgClosed Ω] {a b : Ω} (h : ∀ p : Polynomial κ, Polynomial.aeval a p = 0 ↔ Polynomial.aeval b p = 0) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ a = b := by
  have e : ∀ (c : Ω) (P : MvPolynomial Unit κ), aeval (fun _ => c) P = Polynomial.aeval c (aeval (fun _ => Polynomial.X) P) :=
    fun c P => by rw [comp_aeval_apply]; simp
  exact (BoundContext.D.isAut_unipotent_real (y := fun _ : Unit => a) (y' := fun _ => b) (Ideal.ext fun P => by
    simp only [defectIdeal, RingHom.mem_ker, e, h])).imp fun σ h => congrFun h ()
theorem isAlgebraic_of_finite_orbit [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : (Set.range fun σ : Ω ≃ₐ[κ] Ω => σ a).Finite) : IsAlgebraic κ a :=
  by_contra fun n => Set.infinite_range_of_injective (f := fun c : κ => a + algebraMap κ Ω c)
    (fun _ _ e => (algebraMap κ Ω).injective (add_left_cancel e)) (h.subset (by
      rintro _ ⟨c, rfl⟩
      have m : Transcendental κ (a + algebraMap κ Ω c) := fun e => n (by simpa using e.sub (isAlgebraic_algebraMap c))
      exact conj fun p => ⟨fun e => by simp [_root_.transcendental_iff.1 n p e], fun e => by simp [_root_.transcendental_iff.1 m p e]⟩))
theorem mem_range_of_fixed [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : ∀ σ : Ω ≃ₐ[κ] Ω, σ a = a) : a ∈ (algebraMap κ Ω).range := by
  classical
  have i := (isAlgebraic_of_finite_orbit ((Set.finite_singleton a).subset (by rintro _ ⟨σ, rfl⟩; exact h σ))).isIntegral
  refine minpoly.natDegree_eq_one_iff.1 (le_antisymm ?_ (minpoly.natDegree_pos i))
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Ω) (minpoly.irreducible i).separable (IsAlgClosed.splits _)]
  have k : ∀ b : (minpoly κ a).rootSet Ω, b.1 = a := fun b => by
    have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) (Polynomial.aeval_eq_zero_of_mem_rootSet b.2) (minpoly.monic i)
    obtain ⟨σ, hσ⟩ := conj (κ := κ) (a := a) (b := b) fun p => by rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← e]
    exact hσ.symm.trans (h σ)
  exact Fintype.card_le_one_iff.2 fun b c => Subtype.ext ((k b).trans (k c).symm)

variable (κ) in
def IsGenericPoint6 (x : Fin 3 → Ω) : Prop := ∀ A : ArithmeticCompatibleForms κ 2, CoordDual A → aeval x A ≠ 0
variable {x y : Fin 3 → Ω} {f : HomogeneousSelfMap κ 2} {q q' A : ArithmeticCompatibleForms Ω 2} {b : ℕ}
theorem IsGenericPoint6.of_algebraicIndependent (h : AlgebraicIndependent κ x) : IsGenericPoint6 κ x := fun _ a => (map_ne_zero_iff _ h).2 a.1
theorem IsGenericPoint6.ne_zero11 (h : IsGenericPoint6 κ x) (i) : x i ≠ 0 := by simpa using h _ (CoordDual.of_homogeneous_ne_zero (isHomogeneous_X κ i) (X_ne_zero i)).1
theorem IsGenericPoint6.smul (h : IsGenericPoint6 κ x) {c : Ω} (hc : c ≠ 0) : IsGenericPoint6 κ (c • x) := fun A a => by
  rw [aeval_smul_of_is_homogeneous a.2]; exact mul_ne_zero (pow_ne_zero _ hc) (h A a)
theorem coords_subset_closure_ratios (h : x 0 ≠ 0) : embed2 x ⊆ algClosureSet κ {x 1 / x 0, x 2 / x 0} := by
  have m : ∀ i, x i / x 0 ∈ adjoin κ {x 1 / x 0, x 2 / x 0} := fun i => by
    fin_cases i
    · exact (div_self h).symm ▸ one_mem _
    · exact subset_adjoin _ _ (.inl rfl)
    · exact subset_adjoin _ _ (.inr rfl)
  rintro _ ⟨i, j, rfl⟩
  exact mem_closure_of_mem_adjoin6 (div_div_div_cancel_right₀ h (x i) (x j) ▸ div_mem (m i) (m j))
theorem IsGenericPoint6.not_coords_subset_closure_singleton (h : IsGenericPoint6 κ x) (u : Ω) : ¬ embed2 x ⊆ algClosureSet κ {u} := fun c => by
  have ind : AlgebraicIndependent κ fun i : Fin 2 => x i.succ / x 0 := algebraicIndependent_iff.2 fun P e => by
    obtain ⟨G, g1, g2⟩ := exists_homogenization2 (rename Fin.succ P) 0 le_rfl
    have hGZero : G = 0 := by_contra fun n => h.smul (inv_ne_zero (h.ne_zero11 0)) G (CoordDual.of_homogeneous_ne_zero g1 n).1 (by
      rw [g2 _ _ (inv_mul_cancel₀ (h.ne_zero11 0)), aeval_rename, ← e]
      exact congrArg (aeval · P) (funext fun i => (div_eq_inv_mul _ _).symm))
    have := g2 _ (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) rfl
    rwa [hGZero, map_zero, aeval_rename, show (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) ∘ Fin.succ = X from rfl,
      aeval_X_left_apply, eq_comm] at this
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range
    (by rintro _ ⟨i, rfl⟩; exact c ⟨_, _, rfl⟩)).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [ind.injective.encard_range, Set.encard_singleton] at this
  simp at this
theorem map_form_and_totalDegree {Ω' σ : Type} [Field Ω'] (j : Ω →+* Ω') {A : MvPolynomial σ Ω} (h : CoordDual A) :
    CoordDual (MvPolynomial.map j A) ∧ (MvPolynomial.map j A).totalDegree = A.totalDegree :=
  CoordDual.of_homogeneous_ne_zero (h.2.map j) ((map_ne_zero_iff _ (map_injective j j.injective)).2 h.1)
abbrev coeffMap5 (σ : Ω →ₐ[κ] Ω) : ArithmeticCompatibleForms Ω 2 →+* ArithmeticCompatibleForms Ω 2 := MvPolynomial.map (σ : Ω →+* Ω)
theorem mapAut_up_comm (σ : Ω →ₐ[κ] Ω) (f : HomogeneousSelfMap κ 2) (r : ArithmeticCompatibleForms Ω 2) : coeffMap5 σ (up Ω f r) = up Ω f (coeffMap5 σ r) := by
  simp only [up, map_bind₁, MvPolynomial.map_map, AlgHom.comp_algebraMap]
theorem prime_mapAut {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : Prime q) : Prime (coeffMap5 σ q) :=
  (MulEquiv.prime_iff (mapEquiv _ (RingEquiv.ofBijective (σ : Ω →+* Ω) hσ))).2 h
theorem isMember_mapAut {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : IsMember2 f b q) : IsMember2 f b (coeffMap5 σ q) :=
  ⟨prime_mapAut hσ h.1, (map_form_and_totalDegree _ h.2.1).1, fun i => (h.2.2 i).elim fun r ⟨a, c, d⟩ =>
    ⟨_, (map_form_and_totalDegree _ a).1, (map_form_and_totalDegree _ a).2.trans_le c, mapAut_up_comm σ _ r ▸ _root_.map_dvd (coeffMap5 σ) d⟩⟩
theorem coeff_ratio_eq_of_associated (h : Associated q q') (α β) : q'.coeff α / q'.coeff β = q.coeff α / q.coeff β := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [e, mul_comm, coeff_C_mul, coeff_C_mul, mul_div_mul_left _ _ hc.ne_zero]
theorem mapAut_eq_C_mul_of_fixes_coeffs (σ : Ω →ₐ[κ] Ω) (h0 : q ≠ 0) (h : ∀ c ∈ conjugationEndomorphism q, σ c = c) : ∃ c, c ≠ 0 ∧ coeffMap5 σ q = C c * q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h0
  have n := (_root_.map_ne_zero σ).2 hβ
  refine ⟨σ (q.coeff β) / q.coeff β, div_ne_zero n hβ, MvPolynomial.ext _ _ fun α => ?_⟩
  have := h _ ⟨α, β, rfl⟩
  rw [map_div₀, div_eq_iff n] at this
  rw [coeff_map, coeff_C_mul]
  exact this.trans (by ring)
variable (κ) in
def IsStableUpToScalar (s : Set Ω) (A : ArithmeticCompatibleForms Ω 2) : Prop := ∀ σ : Ω →ₐ[κ] Ω, (∀ a ∈ s, σ a = a) → ∃ c, c ≠ 0 ∧ coeffMap5 σ A = C c * A
theorem scalar_invariant_of_coeffs_subset {s : Set Ω} (h0 : q ≠ 0) (h : conjugationEndomorphism q ⊆ s) : IsStableUpToScalar κ s q := fun σ e => mapAut_eq_C_mul_of_fixes_coeffs σ h0 fun c hc => e c (h hc)
theorem eval_comp_mapAut (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → Ω) (q : ArithmeticCompatibleForms Ω 2) : eval (σ ∘ y) (coeffMap5 σ q) = σ (eval y q) :=
  (map_eval (σ : Ω →+* Ω) y q).symm

variable [IsAlgClosed κ]
variable (Ω) in
def baseChange11 {N : ℕ} (f : HomogeneousSelfMap κ N) : HomogeneousSelfMap Ω N where
  F i := MvPolynomial.map (algebraMap κ Ω) (f.F i)
  d := f.d
  d_pos := f.d_pos
  hom i := (f.hom i).map (algebraMap κ Ω)
  hSolutions y h := by_contra fun c => f.eval_ne_zero c (funext fun i => by rw [HomogeneousSelfMap.map_mem2, aeval_def, ← eval_map, h, Pi.zero_apply])
theorem baseChange_map_eq (f : HomogeneousSelfMap κ 2) (y : Fin 3 → Ω) : (baseChange11 Ω f).map_mem2 y = f.map_mem2 y := funext fun i => aeval_map_algebraMap Ω y (f.F i)
theorem baseChange_jacobianDet (f : HomogeneousSelfMap κ 2) : (baseChange11 Ω f).base_scale_input = MvPolynomial.map (algebraMap κ Ω) f.base_scale_input := by
  rw [HomogeneousSelfMap.base_scale_input, HomogeneousSelfMap.base_scale_input, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem eval_pullback (f : HomogeneousSelfMap κ 2) (y : Fin 3 → Ω) (r : ArithmeticCompatibleForms Ω 2) : eval y (up Ω f r) = eval (f.map_mem2 y) r :=
  ((baseChange11 Ω f).aeval_pull y r).trans (by rw [baseChange_map_eq]; rfl)
theorem up_comp (f g : HomogeneousSelfMap κ 2) (r : ArithmeticCompatibleForms Ω 2) : up Ω (f.comp2 g) r = up Ω f (up Ω g r) :=
  (congrArg (bind₁ · r) (funext fun _ => map_bind₁ _ _ _)).trans ((baseChange11 Ω f).comp_pull (baseChange11 Ω g) r)
omit [IsAlgClosed κ] in
theorem pullback_pow_zero (f : HomogeneousSelfMap κ 2) (r : ArithmeticCompatibleForms Ω 2) : up Ω (f.pow 0) r = r := by simp [up, HomogeneousSelfMap.pow, HomogeneousSelfMap.one2]
theorem IsGenericPoint6.map_mem2 (h : IsGenericPoint6 κ x) (f : HomogeneousSelfMap κ 2) : IsGenericPoint6 κ (f.map_mem2 x) := fun A a => f.aeval_pull x A ▸ h _ (f.pull_form_and_total_degree a).1
theorem IsGenericPoint6.generic_of_map (h : IsGenericPoint6 κ (f.map_mem2 x)) : IsGenericPoint6 κ x := fun A a e => by
  obtain ⟨U, u, V, d⟩ := f.exists_coord_dual_dvd_pull a
  exact h U u (by rw [← f.aeval_pull, d, map_mul, e, zero_mul])
variable [CharZero κ]
theorem IsGenericPoint6.base_scale_input (h : IsGenericPoint6 κ x) (f : HomogeneousSelfMap κ 2) : eval x (baseChange11 Ω f).base_scale_input ≠ 0 := by
  rw [baseChange_jacobianDet, eval_map]
  exact h _ (CoordDual.of_homogeneous_ne_zero f.jacobian_det_is_homogeneous f.jacobian_det_ne_zero2).1
variable [IsAlgClosed Ω]
omit [IsAlgClosed κ] in
theorem coords_subset_closure_of_coprime_zeros (s : Set Ω) (h : CoordDual q) (hA : CoordDual A) (c : IsRelPrime q A) (hs : IsStableUpToScalar κ s q) (hs' : IsStableUpToScalar κ s A)
    (e : eval y q = 0) (e' : eval y A = 0) : embed2 y ⊆ algClosureSet κ s := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  rintro _ ⟨i, j, rfl⟩
  by_cases n : y j = 0
  · exact mem_closure_of_mem_adjoin6 (by rw [n, div_zero]; exact zero_mem _)
  refine mem_closure_iff_is_algebraic_adjoin.2 (isAlgebraic_of_finite_orbit (((finite_common_zeros_on_affine_chart h hA c j).image (· i)).subset ?_))
  rintro _ ⟨σ, rfl⟩
  have k : ∀ G : ArithmeticCompatibleForms Ω 2, CoordDual G → IsStableUpToScalar κ s G → eval y G = 0 →
      eval ((σ.restrictScalars κ).toAlgHom ∘ ((y j)⁻¹ • y)) G = 0 := fun G g a e => by
    obtain ⟨c, c0, d⟩ := a (σ.restrictScalars κ).toAlgHom fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
    have := eval_comp_mapAut (σ.restrictScalars κ).toAlgHom ((y j)⁻¹ • y) G
    rw [d, map_mul, eval_C, show eval ((y j)⁻¹ • y) G = 0 from (aeval_smul_of_is_homogeneous g.2 _ _).trans (mul_eq_zero_of_right _ e),
      map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  exact ⟨_, ⟨by simp [n], k q h hs e, k A hA hs' e'⟩,
    by simp [div_eq_inv_mul]⟩

theorem exists_common_multiple_of_curves (d2 : 2 ≤ f.d) (b : ℕ) (h : IsGenericPoint6 κ x) : ∃ G : ArithmeticCompatibleForms Ω 2, G ≠ 0 ∧ ∀ q, IsMember2 f b q → eval x q = 0 → q ∣ G := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨g, hg⟩ : ∃ g, g = f.pow (b * b * b) := ⟨_, rfl⟩
  have fin : {z : Fin 3 → Ω | g.map_mem2 z = g.map_mem2 x}.Finite := by
    choose p p1 p2 using fun i => g.pull_is_integral (X i)
    refine (Set.Finite.pi' fun i => ((p i).map (aeval (g.map_mem2 x)).toRingHom).roots.finite_toSet).subset fun z hz i =>
      (Polynomial.mem_roots ((p1 i).map _).ne_zero).2 ?_
    have := congrArg (aeval z).toRingHom (p2 i)
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, ← this]
    congr 1
    · exact RingHom.ext fun A => (g.aeval_pull z A).symm
    · exact (aeval_X _ _).symm
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3 → Ω), ∀ z, z ∈ S ↔ ∃ w, g.map_mem2 w = g.map_mem2 x ∧ (w 0)⁻¹ • w = z :=
    ⟨(fin.image _).toFinset, fun z => Set.Finite.mem_toFinset _⟩
  have hFibreEq : ∀ w, g.map_mem2 w = g.map_mem2 x → IsGenericPoint6 κ w := fun w e => .generic_of_map (f := g) (e ▸ h.map_mem2 g)
  have key : ∀ q, IsMember2 f b q → eval x q = 0 → ∀ q', IsMember2 f b q' → (∀ z ∈ S, eval z q = 0 → eval z q' = 0) → q ∣ q' := by
    intro q m e q' m' sub
    have dg : ∀ q : ArithmeticCompatibleForms Ω 2, IsMember2 f b q → q.totalDegree ≤ b := fun q m => (m.2.2 0).elim fun r ⟨a, c, d⟩ =>
      (totalDegree_le_of_dvd_of_isDomain (pullback_pow_zero f r ▸ d) a.1).trans c
    obtain ⟨P', a'⟩ := C.exists_associated_of_prime m.2.1 m.1
    obtain ⟨r, r1, r2, hrSpec⟩ := m.2.2 (b * b * b)
    obtain ⟨H, h1, h2, h3⟩ := exists_prime_factor_vanishing ((baseChange11 Ω g).map_mem2 P'.y) r r1.1 (((baseChange11 Ω g).aeval_pull _ _).symm.trans
      ((P'.homogeneous_aeval_eq_zero_iff ((baseChange11 Ω g).pull_is_homogeneous r1.2)).2 (a'.dvd.trans (hg ▸ hrSpec))))
    obtain ⟨P, a⟩ := C.exists_associated_of_prime (r1.of_dvd3 h2) h1
    obtain ⟨o⟩ := C.nonempty_over_of_dvd_pull (baseChange11 Ω g) (P' := P') (P := P) (((P'.homogeneous_aeval_eq_zero_iff ((baseChange11 Ω g).pull_is_homogeneous
      (r1.of_dvd3 h2).2)).1 (((baseChange11 Ω g).aeval_pull _ _).trans h3)).trans (_root_.map_dvd _ a.symm.dvd))
    have z0 : ∀ {G G' : ArithmeticCompatibleForms Ω 2} {z}, G ∣ G' → eval z G = 0 → eval z G' = 0 := fun d e =>
      zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval _) d)
    obtain ⟨v, hWitness⟩ := P'.exists_place (fun c => h.ne_zero11 0 (congrFun c 0)) (z0 a'.symm.dvd e)
    have le := o.growth_rate_le_card_of_fiber_cover (upper_companion o.φ v) (S.filter fun z => eval z q = 0) fun w hw => by
      obtain ⟨z, hz⟩ := w.exists_lift_of_ne_zero P'.coords_ne_zero2
      obtain ⟨c, hc⟩ := (hw ▸ o.orthogonal_core_map hz).unique2 (o.orthogonal_core_map hWitness)
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c g.d_pos
      rw [baseChange_map_eq, baseChange_map_eq, ← g.eval_smul2] at hc
      have p := hFibreEq _ hc.symm
      have n := inv_ne_zero (p.ne_zero11 0)
      have ce : w.orthogonalCore P'.y (((t • z) 0)⁻¹ • t • z) := by
        obtain ⟨-, c, hc⟩ := hz
        refine ⟨fun e => (p.smul n).ne_zero11 0 (congrFun e 0), (((t • z) 0)⁻¹ * t) • c, fun i => ?_⟩
        convert (hc i).smul (((t • z) 0)⁻¹ * t) using 1
        simp [Algebra.smul_def, mul_sub, mul_assoc]
      refine ⟨_, Finset.mem_filter.2 ⟨(hS _).2 ⟨_, hc.symm, rfl⟩, (ce.vanishes_iff_zero_or_le_order m.2.1.2).1 ((IndexSet.vanishes_iff_zero_or_le_order m.2.1.2).2 ?_)⟩, ce,
        (p.smul n).base_scale_input g⟩
      rw [(P'.homogeneous_aeval_eq_zero_iff m.2.1.2).2 a'.dvd]
      exact w.order_ge_zero_left _
    have e1 := o.growth_rate_mul_degree_eq_degree_mul_degree
    have e2 : P.e ≤ b := (totalDegree_le_of_dvd_of_isDomain (a.dvd.trans h2) r1.1).trans r2
    have hELeB : P'.e ≤ b := (totalDegree_le_of_dvd_of_isDomain a'.dvd m.1.ne_zero).trans (dg q m)
    have hCubeLtD : b * b * b < (baseChange11 Ω g).d := by rw [hg]; exact (Nat.lt_pow_self d2).trans_eq (f.pow_degree _).symm
    have one : ∀ z : S.filter fun z => eval z q = 0, z.1 0 = 1 := fun z => by
      obtain ⟨w, a, c⟩ := (hS _).1 (Finset.mem_filter.1 z.2).1
      exact c ▸ inv_mul_cancel₀ ((hFibreEq w a).ne_zero11 0)
    refine a'.symm.dvd.trans (P'.curveEq_dvd_of_many_zeros m'.2.1.2 Finset.univ (fun z : S.filter fun z => eval z q = 0 => z.1) ?_
      (fun z c => one_ne_zero ((one z).symm.trans (congrFun c 0))) (fun i j n c e => n (Subtype.ext ?_))
      (fun z _ => z0 a'.symm.dvd (Finset.mem_filter.1 z.2).2) fun z _ => (Finset.mem_filter.1 z.2).elim (sub _))
    · rw [Finset.card_univ, Fintype.card_coe]
      refine (Nat.mul_le_mul (dg q' m') hELeB).trans_lt (lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (a := b) ?_) le)
      exact hCubeLtD.trans_le ((Nat.le_mul_of_pos_right _ P'.degree_pos4).trans (e1.ge.trans (Nat.mul_le_mul_left _ e2)))
    · rw [e, show c = 1 by simpa [one] using (congrFun e 0).symm, one_smul]
  have ch : ∀ Z : Finset (Fin 3 → Ω), ∃ G : ArithmeticCompatibleForms Ω 2, G ≠ 0 ∧ ∀ q, IsMember2 f b q → eval x q = 0 →
      (S.filter fun z => eval z q = 0) = Z → q ∣ G := fun Z => by
    by_cases e : ∃ q', IsMember2 f b q' ∧ (S.filter fun z => eval z q' = 0) = Z
    · obtain ⟨q', m', e⟩ := e
      exact ⟨q', m'.1.ne_zero, fun q m a c => key q m a q' m' fun z hz d =>
        (Finset.mem_filter.1 ((c.trans e.symm).subset (Finset.mem_filter.2 ⟨hz, d⟩))).2⟩
    · exact ⟨1, one_ne_zero, fun q m _ c => absurd ⟨q, m, c⟩ e⟩
  choose G g1 g2 using ch
  exact ⟨∏ Z ∈ S.powerset, G Z, Finset.prod_ne_zero_iff.2 fun Z _ => g1 Z, fun q m a => (g2 _ q m a rfl).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powerset.2 (Finset.filter_subset _ _)))⟩

theorem bounded_members_divide_common : CommonMultipleExists2 := fun _ _ _ _ _ _ _ _ _ d b _ h => exists_common_multiple_of_curves d b (.of_algebraicIndependent h)

end
end SupplementaryConditions.W
