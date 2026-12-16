/- Reading edition
Establishes basic properties of absolute logarithmic heights over algebraic numbers and
studies spaces of bidegree bounded functions on point pairs, constructing height
controlled spanning sets and interpolation sets.
-/

import P.AdditionalResults.H.HomogeneousInterpolationAndPointDetermination
import P.AdditionalResults.A.AdelicHeightDistanceFramework
import P.AdditionalResults.H.HeightUnderFieldExtension
import P.AdditionalResults.P.PlaceOrdersOfProjectivePointsAndCurves
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.X
open MvPolynomial Module Finset
open NumberField Height SupplementaryConditions.K
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal)
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ}

theorem absHeight_of_numberField {L : Type} [Field L] [NumberField L] (j : L →+* Qbar) (x : ι → L) : absLogHeight2 (j ∘ x) = logHeight x / finrank ℚ L := by
  have le : IntermediateField.adjoin ℚ (Set.range (j ∘ x)) ≤ j.toRatAlgHom.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := TwoEmbeddingInterpolation.M.logHeight_base_change_scaling _ L ι ((AlgEquiv.ofInjectiveField j.toRatAlgHom).symm.toAlgHom.toRingHom.comp
    (IntermediateField.inclusion le).toRingHom) fun i => ⟨(j ∘ x) i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  rw [absLogHeight2, div_eq_div_iff (by exact_mod_cast finrank_pos.ne') (by exact_mod_cast finrank_pos.ne'), mul_comm, ← this, mul_comm]
  congr 2
  exact funext fun i => (AlgEquiv.ofInjectiveField j.toRatAlgHom).symm_apply_apply (x i)
theorem exists_common_numberField (x : ι → Qbar) (y : κ → Qbar) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* Qbar)
    (x' : ι → L) (y' : κ → L), x = j ∘ x' ∧ y = j ∘ y' :=
  ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), _, binaryEquiv _, algebraMap _ _,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩, fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩,
    rfl, rfl⟩
theorem absHeight_nonneg (x : ι → Qbar) : 0 ≤ absLogHeight2 x := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem absHeight_mul_le (x y : ι → Qbar) : absLogHeight2 (x * y) ≤ absLogHeight2 x + absLogHeight2 y := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := exists_common_numberField x y
  rw [show j ∘ x * j ∘ y = j ∘ (x * y) from funext fun i => (map_mul j _ _).symm, absHeight_of_numberField, absHeight_of_numberField, absHeight_of_numberField, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight_mul_le x y) (Nat.cast_nonneg _)
theorem absHeight_comp_le (f : κ → ι) (x : ι → Qbar) : absLogHeight2 (x ∘ f) ≤ absLogHeight2 x := by
  obtain ⟨L, _, _, j, x, -, rfl, -⟩ := exists_common_numberField x x
  rw [Function.comp_assoc, absHeight_of_numberField, absHeight_of_numberField]
  exact div_le_div_of_nonneg_right (logHeight_comp_le f x) (Nat.cast_nonneg _)
theorem absHeight_smul (x : ι → Qbar) {c : Qbar} (h : c ≠ 0) : absLogHeight2 (c • x) = absLogHeight2 x := by
  obtain ⟨L, _, _, j, x, y, rfl, e⟩ := exists_common_numberField x fun _ : Unit => c
  obtain rfl : c = j (y ()) := congrFun e ()
  rw [show j (y ()) • j ∘ x = j ∘ (y () • x) from funext fun i => (map_mul j _ _).symm, absHeight_of_numberField, absHeight_of_numberField,
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 h)]
theorem absHeight_monomials_le (y : κ → Qbar) (a : ℕ) (α : ι → κ →₀ ℕ) (h : ∀ i, (α i).degree = a) :
    absLogHeight2 (fun i => eval y (monomial (α i) 1)) ≤ a * absLogHeight2 y := by
  obtain ⟨L, _, _, j, y, -, rfl, -⟩ := exists_common_numberField y y
  rw [show (fun i => eval (j ∘ y) (monomial (α i) 1)) = j ∘ fun i => eval y (monomial (α i) 1) from
    funext fun i => by simp [eval_monomial, map_finsuppProd], absHeight_of_numberField, absHeight_of_numberField, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (logHeight_monomials_le2 y a α h) (Nat.cast_nonneg _)
theorem height_algebraMap_eq2 {L : Type} [Field L] [NumberField L] (j : L →+* Qbar) (u : L) : logHeightOne (j u) = logHeight₁ u / finrank ℚ L := by
  rw [logHeight₁_eq_logHeight, ← absHeight_of_numberField j, logHeightOne]
  congr 1
  funext i
  fin_cases i <;> simp
theorem height_pow4 (u : Qbar) (m : ℕ) : logHeightOne (u ^ m) = m * logHeightOne u := by
  obtain ⟨L, _, _, j, -, y, -, e⟩ := exists_common_numberField (fun _ : Unit => u) fun _ : Unit => u
  obtain rfl : u = j (y ()) := congrFun e ()
  rw [← map_pow, height_algebraMap_eq2, height_algebraMap_eq2, logHeight₁_pow, mul_div_assoc]
theorem coord_height_le (a : Fin N → Qbar) (l) : logHeightOne (a l) ≤ projLogHeight a :=
  le_of_eq_of_le (congrArg absLogHeight2 (funext fun i => by fin_cases i <;> rfl)) (absHeight_comp_le ![l.succ, 0] (consOne a))
theorem affine_height_le_sum (a : Fin N → Qbar) {H : ℝ} (h : ∀ l, logHeightOne (a l) ≤ H) : projLogHeight a ≤ N * H := by
  classical
  have key : ∀ s : Finset (Fin N), absLogHeight2 (∏ l ∈ s, ![a l, 1] ∘ fun i : Fin (N + 1) => if i = l.succ then 0 else 1) ≤ s.card * H := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.one_def] using absHeight_monomials_le (ι := Fin (N + 1)) a 0 0 fun _ => rfl
    | insert l s hl ih =>
      rw [prod_insert hl, card_insert_of_notMem hl, Nat.cast_succ, add_one_mul, add_comm _ H]
      exact (absHeight_mul_le _ _).trans (add_le_add ((absHeight_comp_le _ _).trans (h l)) ih)
  refine le_of_eq_of_le (congrArg absLogHeight2 (funext fun i => ?_)) ((key univ).trans_eq (by simp))
  simp only [Finset.prod_apply, Function.comp, apply_ite ![_, (1 : Qbar)]]
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [consOne, (Fin.succ_ne_zero _).symm]
theorem height_axioms_hold : HeightAxioms2 := by
  refine ⟨fun L ι _ _ _ => absHeight_of_numberField, fun N a => ⟨absHeight_nonneg _, coord_height_le a, fun _ => affine_height_le_sum a⟩, fun ι s u t H hu ht => ?_⟩
  have add : ∀ a b c : Qbar, logHeightOne (a - b + c) ≤ logHeightOne a + logHeightOne b + logHeightOne c + 2 := fun a b c => by
    obtain ⟨L, _, _, j, y, -, e, -⟩ := exists_common_numberField ![a, b, c] ![a]
    obtain rfl : a = j (y 0) := congrFun e 0
    obtain rfl : b = j (y 1) := congrFun e 1
    obtain rfl : c = j (y 2) := congrFun e 2
    have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    rw [← map_sub, ← map_add, height_algebraMap_eq2, height_algebraMap_eq2, height_algebraMap_eq2, height_algebraMap_eq2, ← add_div, ← add_div, div_add' _ _ _ d.ne']
    have e1 := logHeight₁_add_le (y 0 - y 1) (y 2)
    have e2 := logHeight₁_sub_le (y 0) (y 1)
    rw [totalWeight_eq_finrank] at e1 e2
    exact div_le_div_of_nonneg_right (by nlinarith [Real.log_two_lt_d9]) d.le
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (height_algebraMap_eq2 (Rat.castHom Qbar) 0).le
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    linarith [add u (t i) (∑ i ∈ s, (u - t i)), ih fun i h => ht i (mem_insert_of_mem h), ht i (mem_insert_self _ _)]

abbrev pairConsistencyIndicator (N : ℕ) := (Fin N → Qbar) × (Fin N → Qbar)
def evalPairs : BinaryPolynomial2 N →ₐ[Qbar] pairConsistencyIndicator N → Qbar := Pi.algHom _ _ fun z => aeval (Sum.elim z.1 z.2)
def bidegreeSpan2 (N p q : ℕ) : Submodule Qbar (BinaryPolynomial2 N) := Submodule.span Qbar
  {G | ∃ A B : hMulBound6 N, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ G = rename .inl A * rename .inr B}
abbrev evaluatedBidegreeSpan (N p q : ℕ) : Submodule Qbar (pairConsistencyIndicator N → Qbar) := (bidegreeSpan2 N p q).map evalPairs.toLinearMap
variable {p q p' q' : ℕ}
theorem bidegreeSpan_mono (h : p ≤ p') (h' : q ≤ q') : bidegreeSpan2 N p q ≤ bidegreeSpan2 N p' q' :=
  Submodule.span_mono fun _ ⟨A, B, a, b, e⟩ => ⟨A, B, a.trans h, b.trans h', e⟩
theorem totalDegree_le_of_mem {G} (h : G ∈ bidegreeSpan2 N p q) : G.totalDegree ≤ p + q :=
  (mem_restrictTotalDegree _ _ _).1 ((Submodule.span_le.2 (by
    rintro _ ⟨A, B, a, b, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans a)
      ((totalDegree_rename_le _ _).trans b)))) : _ ≤ restrictTotalDegree _ _ (p + q)) h)
instance : FiniteDimensional Qbar (bidegreeSpan2 N p q) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree _ _ (p + q)) fun _ h => (mem_restrictTotalDegree _ _ _).2 (totalDegree_le_of_mem h)
theorem mul_mem_bidegree {φ ψ} (h : φ ∈ evaluatedBidegreeSpan N p q) (h' : ψ ∈ evaluatedBidegreeSpan N p' q') : φ * ψ ∈ evaluatedBidegreeSpan N (p + p') (q + q') := by
  obtain ⟨G, h, rfl⟩ := h
  obtain ⟨G', h', rfl⟩ := h'
  refine ⟨_, (?_ : _ ≤ bidegreeSpan2 N _ _) (Submodule.mul_mem_mul h h'), map_mul evalPairs _ _⟩
  rw [bidegreeSpan2, bidegreeSpan2, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨A, B, a, b, rfl⟩, _, ⟨A', B', a', b', rfl⟩, rfl⟩
  exact ⟨A * A', B * B', (totalDegree_mul _ _).trans (add_le_add a a'), (totalDegree_mul _ _).trans (add_le_add b b'), by
    simp only [map_mul]; ring⟩
theorem product_eval_mem {A B : hMulBound6 N} (a : A.totalDegree ≤ p) (b : B.totalDegree ≤ q) :
    (fun z => eval z.1 A * eval z.2 B) ∈ evaluatedBidegreeSpan N p q :=
  ⟨_, Submodule.subset_span ⟨A, B, a, b, rfl⟩, funext fun z => by simp [evalPairs, eval_rename, Function.comp_def]⟩
theorem pow_mem_bidegree {φ} (h : φ ∈ evaluatedBidegreeSpan N p q) (e : ℕ) : φ ^ e ∈ evaluatedBidegreeSpan N (e * p) (e * q) := by
  induction e with
  | zero => simpa [Pi.one_def] using product_eval_mem (N := N) (A := 1) (B := 1) (p := 0) (q := 0) (by simp) (by simp)
  | succ e ih => rw [pow_succ, add_one_mul, add_one_mul]; exact mul_mem_bidegree ih h

theorem totalDegree_dehomogenize_le4 {G : ProjPolynomial Qbar N} (h : G.IsHomogeneous p) : (aeval (consOne X) G : hMulBound6 N).totalDegree ≤ p := by
  rw [eq_sum_monomials_of_homogeneous h, map_sum]
  refine totalDegree_finsetSum_le fun α _ => le_of_le_of_eq ?_ (ProjectiveSelfMap.indexWeight.1 α.2)
  rw [aeval_monomial, Finsupp.prod_pow, Finsupp.degree_eq_sum]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_C _).le ((totalDegree_finsetProd _ _).trans
    (sum_le_sum fun l _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)))).trans_eq (zero_add _))
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [consOne]
theorem eval_homogenize3 (x : Fin N → Qbar) (G : ProjPolynomial Qbar N) : eval x (aeval (consOne X) G : hMulBound6 N) = eval (consOne x) G :=
  (comp_aeval_apply _ (aeval x) G).trans (congrArg (aeval · G) (funext (Fin.cases (map_one _) fun l => aeval_X _ _)))
theorem exists_monomial_basis_height_bound (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (a b : ℕ) (h : a = 0 ∨ hMeasB N Φ.d ≤ b) :
    ∃ g : ProjectiveSelfMap (Fin (N + 1)) a × ProjectiveSelfMap (Fin (N + 1)) b → hMulBound6 N, (∀ i, (g i).totalDegree ≤ Φ.d * a + b) ∧
      (∀ A : hMulBound6 N, A.totalDegree ≤ Φ.d * a + b → A ∈ Submodule.span Qbar (Set.range g)) ∧
      ∀ x, den Φ x ≠ 0 → absLogHeight2 (fun i => eval x (g i)) ≤ a * projLogHeight (act2 Φ x) + b * projLogHeight x := by
  let Ψ : HomogeneousSelfMap Qbar N Φ.d := ⟨Φ.F, Φ.hom, fun x h => by_contra fun c => Φ.eval_ne_zero c (funext h)⟩
  have sp := span_gen_eq_homogeneousSubmodule Ψ Φ.d_pos a h
  refine ⟨fun i => aeval (consOne X) (gen Ψ a b i), fun i => ?_, fun A hA => ?_, fun x hx => ?_⟩
  · exact totalDegree_dehomogenize_le4 (sp.le (Submodule.subset_span ⟨i, rfl⟩))
  · obtain ⟨G, g1, g2⟩ := ArithmeticBackground.exists_homogenization2 (rename Fin.succ A) 0 ((totalDegree_rename_le _ _).trans hA)
    have := Submodule.mem_map_of_mem (f := (aeval (consOne X) : _ →ₐ[Qbar] hMulBound6 N).toLinearMap) (sp.ge g1)
    rwa [Submodule.map_span, ← Set.range_comp, AlgHom.toLinearMap_apply, g2 _ _ rfl, aeval_rename,
      show consOne X ∘ Fin.succ = (X : _ → hMulBound6 N) from rfl, aeval_X_left_apply] at this
  · skip
    have e1 : Ψ.act2 (consOne x) = den Φ x • consOne (act2 Φ x) :=
      funext (Fin.cases (mul_one _).symm fun l => (mul_div_cancel₀ _ hx).symm)
    simp only [eval_homogenize3, eval_gen2]
    refine (absHeight_mul_le _ _).trans (add_le_add ((absHeight_monomials_le _ _ _ fun i : _ × _ => ProjectiveSelfMap.indexWeight.1 i.1.2).trans_eq ?_)
      (absHeight_monomials_le _ _ _ fun i : _ × _ => ProjectiveSelfMap.indexWeight.1 i.2.2))
    rw [e1, absHeight_smul _ hx, projLogHeight]

theorem exists_interpolation_height_bound (Φ Φ' : ArithmeticBackground.HomogeneousSelfMap Qbar N) (a b a' b' : ℕ) (h : a = 0 ∨ hMeasB N Φ.d ≤ b) (h' : a' = 0 ∨ hMeasB N Φ'.d ≤ b') :
    ∃ g : (ProjectiveSelfMap (Fin (N + 1)) a × ProjectiveSelfMap (Fin (N + 1)) b) × ProjectiveSelfMap (Fin (N + 1)) a' × ProjectiveSelfMap (Fin (N + 1)) b' → pairConsistencyIndicator N → Qbar,
      Submodule.span Qbar (Set.range g) = evaluatedBidegreeSpan N (Φ.d * a + b) (Φ'.d * a' + b') ∧ ∀ z : pairConsistencyIndicator N, den Φ z.1 ≠ 0 → den Φ' z.2 ≠ 0 →
        absLogHeight2 (fun i => g i z) ≤ a * projLogHeight (act2 Φ z.1) + b * projLogHeight z.1 + (a' * projLogHeight (act2 Φ' z.2) + b' * projLogHeight z.2) := by
  obtain ⟨g, g1, g2, hgBound⟩ := exists_monomial_basis_height_bound Φ a b h
  obtain ⟨f, f1, f2, hfBound⟩ := exists_monomial_basis_height_bound Φ' a' b' h'
  refine ⟨fun i z => eval z.1 (g i.1) * eval z.2 (f i.2), le_antisymm (Submodule.span_le.2 ?_) ?_, fun z x y =>
    (absHeight_mul_le _ _).trans (add_le_add ((absHeight_comp_le Prod.fst _).trans (hgBound _ x)) ((absHeight_comp_le Prod.snd _).trans (hfBound _ y)))⟩
  · rintro _ ⟨i, rfl⟩
    exact product_eval_mem (g1 _) (f1 _)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, B, hA, hB, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (g2 A hA)
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (f2 B hB)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => c i.1 * c' i.2, funext fun z => ?_⟩
  rw [Fintype.sum_prod_type]
  clear * -
  simp [evalPairs, eval_rename, Function.comp_def, sum_mul_sum, mul_assoc, mul_left_comm, -univ_eq_attach]

variable {Ω : Type} [Field Ω] [Algebra Qbar Ω] {ξ η : Fin N → Ω}
def IsDeterminingSet2 (ξ η : Fin N → Ω) (p q : ℕ) (Z : Finset (pairConsistencyIndicator N)) : Prop :=
  ∀ G ∈ bidegreeSpan2 N p q, (∀ z ∈ Z, evalPairs G z = 0) ↔ aeval (Sum.elim ξ η) G = 0
theorem IsDeterminingSet2.le {Z} (h : IsDeterminingSet2 ξ η p' q' Z) (a : p ≤ p') (b : q ≤ q') : IsDeterminingSet2 ξ η p q Z := fun G g => h G (bidegreeSpan_mono a b g)
theorem IsDeterminingSet2.vanishes_iff {Z Z'} (h : IsDeterminingSet2 ξ η p q Z) (h' : IsDeterminingSet2 ξ η p q Z') : ∀ φ ∈ evaluatedBidegreeSpan N p q, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0 := by
  rintro _ ⟨G, g, rfl⟩
  exact (h G g).trans (h' G g).symm
theorem exists_interpolation_set2 {k : ℕ} {P} (h : denseSpecializations ξ η k P) {Q : BinaryPolynomial2 N} (hQ : aeval (Sum.elim ξ η) Q ≠ 0) (hk : p + q + Q.totalDegree ≤ k) :
    ∃ Z, IsDeterminingSet2 ξ η p q Z ∧ ∀ z ∈ Z, P z.1 z.2 ∧ evalPairs Q z ≠ 0 := by
  obtain ⟨Z, a, b⟩ := exists_finite_determining_set (bidegreeSpan2 N p q) evalPairs.toLinearMap
    {z | (P z.1 z.2 ∧ evalPairs Q z ≠ 0) ∧ defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim z.1 z.2)}
  refine ⟨Z, fun G g => ⟨fun c => by_contra fun n => ?_, fun c z hz => (a hz).2 c⟩, fun z hz => (a hz).1⟩
  obtain ⟨x, y, e1, e2, hEvalNeZero⟩ := h (G * Q) ((totalDegree_mul _ _).trans ((add_le_add (totalDegree_le_of_mem g) le_rfl).trans hk))
    (map_mul (aeval (Sum.elim ξ η)) G Q ▸ mul_ne_zero n hQ)
  rw [map_mul, mul_ne_zero_iff] at hEvalNeZero
  exact hEvalNeZero.1 (b G g c (x, y) ⟨⟨e1, hEvalNeZero.2⟩, e2⟩)
theorem IsDeterminingSet2.growthRate {Z} (h : IsDeterminingSet2 ξ η p q Z) : TwoEmbeddingInterpolation.growthRate (evaluatedBidegreeSpan N p q) Z = finrank Qbar (bidegreeSpan Qbar ξ η p q) := by
  have e : bidegreeSpan Qbar ξ η p q = (bidegreeSpan2 N p q).map (aeval (Sum.elim ξ η)).toLinearMap := by
    rw [bidegreeSpan2, Submodule.map_span, bidegreeSpan]
    congr 1
    ext u
    exact ⟨fun ⟨A, B, a, b, e⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, by simp [e, aeval_rename]⟩,
      fun ⟨_, ⟨A, B, a, b, e⟩, f⟩ => ⟨A, B, a, b, by simp [← f, e, aeval_rename]⟩⟩
  rw [e, TwoEmbeddingInterpolation.growthRate, ← Submodule.map_comp, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact (LinearMap.quotKerEquivRange _).finrank_eq.symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext fun G : bidegreeSpan2 N p q => by exact (funext_iff.trans Subtype.forall).trans (h G G.2))).finrank_eq.trans
      (LinearMap.quotKerEquivRange _).finrank_eq)

end
end SupplementaryConditions.X
