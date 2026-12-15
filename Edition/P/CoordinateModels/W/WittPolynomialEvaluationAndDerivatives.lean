/- Reading edition
Proves truncation invariance and Taylor expansion for evaluating Witt coordinate
polynomials at Witt vector families, then develops product, composition, commutativity,
translation, and partial-derivative expansion laws for the associated differential
operators.
-/

module
public import P.CoordinateModels.W.WittPolynomialCoreDefinitions
import P.CoordinateModels.S.SlotDegreeGradingFiltration
import P.CoordinateModels.A.AdditionPullbackCorrectionTerm

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem ev_X (z : CoordinateFamily p ι S) (v : CoordIndex dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
theorem ev_eq_of_truncate_eq {z z' : CoordinateFamily p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' :=
  algHom_ext fun v => by rw [ev_X, ev_X]; exact AdditionPullback.truncate_eq_iff_coeff.1 (h _) _ v.2
theorem ev_map_eq (φ : S →ₐ[K] S') (z : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    φ (ev K dep z Q) = ev K dep (CoordinateFamily.map (φ : S →+* S') z) Q := by
  rw [← AlgHom.comp_apply]; congr 1; ext v; simp [ev_X, CoordinateFamily.map]
theorem CoordinateFamily.map_add2 (f : S →+* S') (x y : CoordinateFamily p ι S) :
    CoordinateFamily.map f (x + y) = CoordinateFamily.map f x + CoordinateFamily.map f y :=
  _root_.funext fun _ => _root_.map_add (WittVector.map f) _ _
theorem CoordinateFamily.map_integer_family (f : S →+* S') (z : ι → ℤ) : CoordinateFamily.map f (integerWittPoint p S z) = integerWittPoint p S' z :=
  _root_.funext fun _ => _root_.map_intCast (WittVector.map f) _
theorem truncate_map_ev_genericWitt (z : CoordinateFamily p ι S) (l : ι) :
    WittVector.truncate (dep l) (CoordinateFamily.map (ev K dep z : CoordPolynomial K dep →+* S) (wittVariables p dep K) l) =
      WittVector.truncate (dep l) (z l) :=
  AdditionPullback.truncate_eq_iff_coeff.2 fun j h => by
    simp [CoordinateFamily.map, AdditionPullback.wittVariables_coeff h, AdditionPullback.mkCoord]; exact ev_X _ _
theorem ev_witt_variables (Q : CoordPolynomial K dep) : ev K dep (wittVariables p dep K) Q = Q := by
  simp [ev, AdditionPullback.witt_variable_coeff_of_lt]
theorem ev_zero4 (Q : CoordPolynomial K dep) : ev K dep (0 : CoordinateFamily p ι K) Q = constantCoeff Q := by
  simp [ev]
theorem truncate_integer_family_of_mod_eq [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ}
    (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (integerWittPoint p S z l) = WittVector.truncate n (integerWittPoint p S z' l) := by
  have := TruncatedWittVector.charP_zmod p n
  have e : WittVector.truncate n (z l : WittVector p (ZMod p)) =
      WittVector.truncate n (z' l : WittVector p (ZMod p)) := by
    rw [_root_.map_intCast, _root_.map_intCast, CharP.intCast_eq_intCast _ (p ^ n)]
    exact_mod_cast h
  simp only [integerWittPoint, ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z l),
    ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z' l)]
  exact AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => by
    simp only [WittVector.map_coeff, AdditionPullback.truncate_eq_iff_coeff.1 e j hj]
theorem integerWittPoint_coeff_zero (z : ι → ℤ) (l : ι) : (integerWittPoint p S z l).coeff 0 = (z l : S) :=
  _root_.map_intCast (WittVector.constantCoeff (p := p)) (z l)
theorem diff_eq_coeff_addition_pullback (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) : D p K I Q = (wittAdditionPullback p dep K Q).coeff I := rfl
private theorem CoordinateFamily.map_map2 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E)
    (f : A →+* B) (z : CoordinateFamily p ι A) : CoordinateFamily.map g (CoordinateFamily.map f z) = CoordinateFamily.map (g.comp f) z := rfl
private theorem CoordinateFamily.map_zero5 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    CoordinateFamily.map f (0 : CoordinateFamily p ι A) = 0 :=
  _root_.funext fun _ => _root_.map_zero (WittVector.map f)
private theorem map_witt_variables_of_map_X {A B : Type} [CommRing A] [CommRing B] (f : CoordPolynomial A dep →+* CoordPolynomial B dep)
    (hf : ∀ v, f (X v) = X v) : CoordinateFamily.map f (wittVariables p dep A) = wittVariables p dep B := by
  refine _root_.funext fun l => WittVector.ext fun j => ?_
  simp only [CoordinateFamily.map, wittVariables, WittVector.map_coeff, WittVector.coeff_mk]
  split_ifs
  exacts [hf _, _root_.map_zero f]
omit [Fact p.Prime] in
private theorem ev_witt_variables_eq_map (Q : CoordPolynomial K dep) :
    ev K dep (wittVariables p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  induction Q using MvPolynomial.induction_on <;>
    simp_all [ev_X, AdditionPullback.witt_variable_coeff_of_lt, MvPolynomial.algebraMap_apply]
private theorem ev_map_C (y : CoordinateFamily p ι S) (R : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map (C : S →+* CoordPolynomial S dep) y) R = C (ev K dep y R) := by
  induction R using MvPolynomial.induction_on <;>
    simp_all [ev_X, CoordinateFamily.map, MvPolynomial.algebraMap_apply]
omit [Fact p.Prime] in
private theorem alg_hom_comp_C (φ : CoordPolynomial K dep →ₐ[K] S) : (φ : CoordPolynomial K dep →+* S).comp C = algebraMap K S :=
  RingHom.ext (algHom_C φ)
variable (K dep) in
private def pair2 (x η : CoordinateFamily p ι S) : CoordPolynomial (CoordPolynomial K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem pair_addition_pullback (x η : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    pair2 dep K x η (wittAdditionPullback p dep K Q) = ev K dep (x + η) Q := by
  rw [wittAdditionPullback, ev_map_eq, CoordinateFamily.map_add2, CoordinateFamily.map_map2, show ((pair2 dep K x η : CoordPolynomial (CoordPolynomial K dep) dep →+* S).comp C)
    = (ev K dep x : CoordPolynomial K dep →+* S) from RingHom.ext fun q => by simp [pair2]]
  refine congr($(ev_eq_of_truncate_eq fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, truncate_map_ev_genericWitt]
  exact congrArg _ (AdditionPullback.truncate_eq_iff_coeff.2 fun j h => by
    simp only [CoordinateFamily.map, WittVector.map_coeff, AdditionPullback.wittVariables_coeff h]
    exact aevalTower_X _ _ _)
omit [Fact p.Prime] in
private theorem pair_monomial (x η : CoordinateFamily p ι S) (I : WittMultiIndex dep) (R : CoordPolynomial K dep) :
    pair2 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [show monomial I R = C R * monomial I 1 by rw [C_mul_monomial, mul_one], _root_.map_mul]
  congr 1
  · exact aevalTower_C _ _ _
  · show eval₂ _ _ _ = aeval _ _
    rw [eval₂_monomial, aeval_monomial, _root_.map_one, _root_.map_one]
omit [Fact p.Prime] in
private theorem pair_eq_sum_of_support_subset (x η : CoordinateFamily p ι S) {G : CoordPolynomial (CoordPolynomial K dep) dep} {s : Finset (WittMultiIndex dep)}
    (hs : G.support ⊆ s) :
    pair2 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  simp only [_root_.map_sum, pair_monomial]
  exact Finset.sum_subset hs fun I _ h => by simp only [mem_support_iff, not_not] at h; simp [h]
theorem ev_add_taylor (x η : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) {s : Finset (WittMultiIndex dep)}
    (hs : (wittAdditionPullback p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← pair_addition_pullback, pair_eq_sum_of_support_subset _ _ hs]; rfl
private theorem coeff_ev_add_variables_eq_ev_diff (x : CoordinateFamily p ι S) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    (ev K dep (CoordinateFamily.map (C : S →+* CoordPolynomial S dep) x + wittVariables p dep S) Q).coeff I =
      ev K dep x (D p K I Q) := by
  classical
  rw [ev_add_taylor _ _ Q (Finset.subset_insert I _)]
  simp [ev_map_C, ev_witt_variables_eq_map, coeff_sum, coeff_monomial]
theorem D_zero : D p K (0 : WittMultiIndex dep) = 1 := by
  classical
  refine LinearMap.ext fun Q => ?_
  have := ev_add_taylor (wittVariables p dep K) 0 Q (Finset.subset_insert 0 (wittAdditionPullback p dep K Q).support)
  simp only [add_zero, ev_witt_variables] at this
  simp only [ev, Pi.zero_apply, WittVector.zero_coeff, aeval_zero',
    constantCoeff_monomial] at this
  simpa using this.symm
theorem constant_coeff_diff (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← ev_zero4 (p := p), ← coeff_ev_add_variables_eq_ev_diff, CoordinateFamily.map_zero5, zero_add, ev_witt_variables]
theorem diff_mul [DecidableEq ι] (I : WittMultiIndex dep) (Q R : CoordPolynomial K dep) :
    D p K I (Q * R) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  simp only [diff_eq_coeff_addition_pullback, _root_.map_mul, coeff_mul]
theorem slot_degree_of_mem_diff_support [DecidableEq ι] {I a : WittMultiIndex dep} {Q : CoordPolynomial K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, slotDegree p b = slotDegree p a + slotDegree p I :=
  AdditionPullback.exists_support_slotDegree_split ha
theorem finite_slotDegree_bounded_indices [Finite ι] [DecidableEq ι] (w : ι → ℕ) :
    {a : WittMultiIndex dep | slotDegree p a = w}.Finite :=
  (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun v : CoordIndex dep => w v.1.1)).subset
    fun a ha => ⟨zero_le, fun v => by
      show a v ≤ w v.1.1
      rw [← show slotDegree p a = w from ha]
      exact Finsupp.le_weight _ (by simp [(Fact.out : p.Prime).ne_zero]) a⟩
private theorem diff_diff_eq_sum_of_support_subset (I J : WittMultiIndex dep) (Q : CoordPolynomial K dep) {s : Finset (WittMultiIndex dep)}
    (hs : (wittAdditionPullback p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  rw [← ev_witt_variables (p := p) (D p K I (D p K J Q)), ← coeff_ev_add_variables_eq_ev_diff, ← coeff_ev_add_variables_eq_ev_diff, CoordinateFamily.map_add2,
    add_assoc, ev_add_taylor _ _ Q hs]
  simp [coeff_sum, ev_map_C, ev_witt_variables, coeff_ev_add_variables_eq_ev_diff, ev_witt_variables_eq_map, coeff_map, smul_eq_C_mul,
    mul_comm]
private theorem coeff_diff_symm (I J : WittMultiIndex dep) (R : CoordPolynomial K dep) :
    (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  conv_lhs => rw [diff_eq_coeff_addition_pullback, wittAdditionPullback, add_comm, ev_add_taylor _ _ R (Finset.subset_insert I _)]
  simp [ev_map_C, ev_witt_variables, ev_witt_variables_eq_map, coeff_sum, coeff_map, coeff_monomial, mul_comm _ (C _)]
theorem diff_mul_diff_eq_sum [Finite ι] [DecidableEq ι] (I J : WittMultiIndex dep) :
    D p K I * D p K J =
      ∑ L ∈ (finite_slotDegree_bounded_indices (p := p) (slotDegree p I + slotDegree p J)).toFinset,
        (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    diff_diff_eq_sum_of_support_subset I J Q (Finset.subset_union_right
      (s₁ := (finite_slotDegree_bounded_indices (p := p) (dep := dep) (slotDegree p I + slotDegree p J)).toFinset))]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  by_cases h : (D p K J (monomial L 1)).coeff I = 0
  · simp [h]
  obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support (mem_support_iff.2 h)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  exact (hL (by simpa using e)).elim
theorem diff_commute (I J : WittMultiIndex dep) : Commute (D p K I) (D p K J) :=
  LinearMap.ext fun Q => by simp only [Module.End.mul_apply, diff_diff_eq_sum_of_support_subset _ _ Q subset_rfl, coeff_diff_symm I J]
theorem diff_map {A : Type} [CommRing A] (f : K →+* A) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  have hMapComp : CoordinateFamily.map (MvPolynomial.map (MvPolynomial.map f))
      (CoordinateFamily.map C (wittVariables p dep K) + wittVariables p dep (CoordPolynomial K dep)) =
        CoordinateFamily.map C (wittVariables p dep A) + wittVariables p dep (CoordPolynomial A dep) := by
    rw [CoordinateFamily.map_add2, CoordinateFamily.map_map2, map_comp_C, ← CoordinateFamily.map_map2, map_witt_variables_of_map_X _ fun _ => map_X _ _,
      map_witt_variables_of_map_X _ fun _ => map_X _ _]
  rw [diff_eq_coeff_addition_pullback, diff_eq_coeff_addition_pullback, ← coeff_map]
  refine congrArg (fun P : CoordPolynomial (CoordPolynomial A dep) dep => P.coeff I) ?_
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add Q R hQ hR => simp [hQ, hR]
  | mul_X Q v ih =>
    rw [_root_.map_mul, _root_.map_mul, map_X, _root_.map_mul, ih, wittAdditionPullback, wittAdditionPullback, ev_X, ev_X, ← hMapComp,
      _root_.map_mul]; rfl
theorem ev_translate_witt (y : CoordinateFamily p ι K) (x : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    ev K dep x (translateWitt dep K y Q) = ev K dep (CoordinateFamily.map (algebraMap K S) y + x) Q := by
  rw [translateWitt, ev_map_eq, CoordinateFamily.map_add2, CoordinateFamily.map_map2, alg_hom_comp_C]
  refine congr($(ev_eq_of_truncate_eq fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, truncate_map_ev_genericWitt]
theorem translate_witt_zero : translateWitt dep K (0 : CoordinateFamily p ι K) = AlgHom.id K _ :=
  AlgHom.ext fun Q => by simp [translateWitt, CoordinateFamily.map_zero5, ev_witt_variables]
theorem translate_witt_add (y y' : CoordinateFamily p ι K) (Q : CoordPolynomial K dep) :
    translateWitt dep K (y + y') Q = translateWitt dep K y (translateWitt dep K y' Q) := by
  simp only [translateWitt]
  rw [ev_map_eq, CoordinateFamily.map_add2, CoordinateFamily.map_add2, CoordinateFamily.map_map2, alg_hom_comp_C, algebraMap_eq]
  refine congr($(ev_eq_of_truncate_eq fun l => ?_) Q)
  simp only [Pi.add_apply, _root_.map_add, truncate_map_ev_genericWitt]; abel
theorem translate_witt_eq_of_truncate_eq {y y' : CoordinateFamily p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translateWitt dep K y = translateWitt dep K y' :=
  ev_eq_of_truncate_eq fun l => by
    simp only [Pi.add_apply, _root_.map_add]
    congr 1
    exact AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => by
      simp only [CoordinateFamily.map, WittVector.map_coeff, AdditionPullback.truncate_eq_iff_coeff.1 (h l) j hj]
theorem coeff_translate_witt (y : CoordinateFamily p ι K) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    (translateWitt dep K y Q).coeff I = ev K dep y (D p K I Q) :=
  coeff_ev_add_variables_eq_ev_diff y I Q
theorem translate_witt_diff (y : CoordinateFamily p ι K) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    translateWitt dep K y (D p K I Q) = D p K I (translateWitt dep K y Q) := by
  rw [← ev_witt_variables (p := p) (translateWitt dep K y (D p K I Q)), ← ev_witt_variables (p := p) (D p K I (translateWitt dep K y Q)), ev_translate_witt,
    ← coeff_ev_add_variables_eq_ev_diff, ← coeff_ev_add_variables_eq_ev_diff, ev_translate_witt]
  simp only [CoordinateFamily.map_add2, CoordinateFamily.map_map2, IsScalarTower.algebraMap_eq K (CoordPolynomial K dep) (CoordPolynomial (CoordPolynomial K dep) dep),
    algebraMap_eq, add_assoc]
theorem slot_degree_of_mem_translate_support [DecidableEq ι] {y : CoordinateFamily p ι K} {a : WittMultiIndex dep} {Q : CoordPolynomial K dep}
    (ha : a ∈ (translateWitt dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, slotDegree p a l ≤ slotDegree p b l) ∧ ∀ l, y l = 0 → slotDegree p a l = slotDegree p b l := by
  rw [mem_support_iff, coeff_translate_witt, ev, aeval_def, eval₂_eq] at ha
  obtain ⟨c, hc, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support hc
  refine ⟨b, hb, fun l => by simp [e], fun l hl => ?_⟩
  suffices slotDegree p c l = 0 by simp [e, this]
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v hWitness => ?_
  split_ifs with h
  · exact (hNonzero (by rw [Finset.prod_eq_zero hWitness (by simp [h, hl, Finsupp.mem_support_iff.1 hWitness]),
      mul_zero])).elim
  · simp
theorem diff_single_X_triangular [DecidableEq ι] (v u : CoordIndex dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈
      supported K {t : CoordIndex dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [diff_eq_coeff_addition_pullback, AdditionPullback.additionPullback_linear_coeff]
  refine ⟨fun h => ?_, fun h => ?_, add_mem ?_ (AdditionPullback.carryTerm_coeff_supported u _)⟩
  · subst h; rw [if_pos rfl, AdditionPullback.carryTerm_linear_coeff_zero (by simp [AdditionPullback.le_ack_five_factorial_add]), add_zero]
  · rw [if_neg (by rintro rfl; simp at h), zero_add,
      AdditionPullback.carryTerm_linear_coeff_zero (by
        rintro ⟨h1, h2⟩; rcases h with h | h; exacts [h h1.symm, by omega])]
  · split_ifs
    exacts [one_mem _, zero_mem _]
private theorem diff_single_mul [DecidableEq ι] (v : CoordIndex dep) (Q R : CoordPolynomial K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [diff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
  simp [D_zero, add_comm]
theorem diff_single_eq_sum_pderiv [Finite ι] [DecidableEq ι] (v : CoordIndex dep) (Q : CoordPolynomial K dep) :
    D p K (Finsupp.single v 1) Q =
      ∑ u : CoordIndex dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [diff_eq_coeff_addition_pullback, MvPolynomial.algebraMap_apply, coeff_C, eq_comm (a := (0 : WittMultiIndex dep))]
  | add Q R hQ hR => simp [hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q w h =>
    rw [diff_single_mul, h]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, add_comm]
theorem pderiv_eq_zero_of_slot_diff_eq_zero [Finite ι] [DecidableEq ι] {l : ι} {Q : CoordPolynomial K dep}
    (h : ∀ v : CoordIndex dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : CoordIndex dep)
    (hWitness : v.1.1 = l) : pderiv v Q = 0 := by
  suffices ∀ k, ∀ v : CoordIndex dep, v.1.1 = l → dep l - v.1.2 = k → pderiv v Q = 0 from
    this _ v hWitness rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hWitness hk
    have key : ∑ u : CoordIndex dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q =
        D p K (Finsupp.single v 1) (X v) * pderiv v Q := by
      refine Finset.sum_eq_single v (fun u _ huv => ?_) (by simp)
      by_cases hb : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(diff_single_X_triangular v u).2.1 hb, zero_mul]
      push_neg at hb
      have hNonzero : v.1.2 ≠ u.1.2 := fun e => huv (AdditionPullback.coord_ext hb.1 e.symm)
      have hu := u.2
      rw [hb.1, hWitness] at hu
      rw [ih _ (by omega) u (hb.1.trans hWitness) rfl, mul_zero]
    have := h v hWitness
    rwa [diff_single_eq_sum_pderiv, key, (diff_single_X_triangular v v).1 rfl, one_mul] at this
end AuxiliaryTheory.CoordinateModels.WittPolynomials
