/- Reading edition
Proves composition rules for iterated plane maps, homogeneity of linear combinations,
degree equalities for consistent chart triples, divisor-sum degree bounds along chains,
and tower-index bounds controlling iteration lengths.
-/

import P.AdditionalResults.P.ProjectivePlaneDynamicsReductionStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.C
open MvPolynomial Module Matrix SupplementaryConditions.TraceForms
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open BoundContext (algebraicTupleLogHeight)
noncomputable section
variable {f : ProjectiveSelfMap 2} {R n J m : ℕ} {ι : Fin 3 → AlgebraicForms 1} {q : AlgebraicForms 2} {A : Fin 2 → AlgebraicForms 2}

theorem LiftConsistency {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := le_T_of_le_T (T_comp_le h) hn le_rfl
theorem tower_add_le_of_le {j k x y : ℕ} (h : T k x ≤ y) : T (j + k) x ≤ T j y :=
  (slotDegree_comp j k _).symm.trans_le (tower_mono_base _ (h.trans (Nat.le_add_right _ _)))
theorem composeLeft : ChainCompositionLaw := fun f R c j k => by
  induction k with
  | zero => exact fun _ => ⟨by rw [pow_zero]; rfl, 1, one_ne_zero, fun i => (ArithmeticBackground.HomogeneousSelfMap.one_pull _).trans
      (by rw [map_one, one_mul]; exact (bind₁_X_right _ i).symm)⟩
  | succ k ih =>
    intro h
    obtain ⟨d1, a, a0, e⟩ := ih (by omega)
    obtain ⟨d2, -, x, x0, e'⟩ := c.step (j + k) (by omega)
    refine ⟨?_, x * a ^ f.d, mul_ne_zero x0 (pow_ne_zero _ a0), fun i => ?_⟩
    · rw [SupplementaryConditions.TraceForms.comp, ArithmeticBackground.HomogeneousSelfMap.comp_degree, mul_assoc, ← add_assoc, d2, mul_left_comm, d1]; ring
    · rw [SupplementaryConditions.TraceForms.comp, ArithmeticBackground.HomogeneousSelfMap.comp_pull, ← add_assoc, e', map_mul, algHom_C, algebraMap_eq, map_mul, mul_assoc, map_pow]
      refine congrArg _ ((bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · (f.F i)) (funext e)).trans
        (ArithmeticBackground.aeval_smul_of_is_homogeneous (f.hom i) (C a) _)).trans (congrArg _ (bind₁_bind₁ _ _ _).symm)))
theorem pow_pow2 (f : ProjectiveSelfMap 2) (l k : ℕ) : (f.pow l).pow k = f.pow (l * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, f.pow_add2, ← ih]; rfl
theorem eval_pointToModel_eq_bind (ι : Fin 3 → AlgebraicForms 1) (t : ProjCoords 1) (G : AlgebraicForms 2) : eval (point2 ι t) G = eval t (bind₁ ι G) := (SupplementaryConditions.eval_compose _ _ _).symm
theorem bind_eq_zero_iff_dvd (h : pairConsistencyIndicator m ι q) {G : AlgebraicForms 2} {e : ℕ} (g : G.IsHomogeneous e) : bind₁ ι G = 0 ↔ q ∣ G := by
  rcases eq_or_ne G 0 with rfl | n
  · simp
  · exact (ratio_mem_adjoin Qbar m ι q h).1 G (CoordDual.of_homogeneous_ne_zero g n).1
theorem isHomogeneous_linear_combination {e : ℕ} (a : IsHomogeneousPair e A) (c : Fin 2 → Qbar) : (∑ i, c i • A i).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun i _ => (homogeneousSubmodule _ Qbar e).smul_mem _ (a i)
theorem extendedDegree_zero_iff_dvd_combination (h : pairConsistencyIndicator m ι q) {e : ℕ} (a : IsHomogeneousPair e A) : extendedDegree 0 ι A ↔ DividesLinearCombination A q := by
  have k : ∀ c : Fin 2 → Qbar, bind₁ ι (∑ i, c i • A i) = ∑ i, C (c i) * bind₁ ι (A i) := fun c => by
    simp only [map_sum, smul_eq_C_mul, map_mul, bind₁_C_right]
  refine ⟨fun ⟨k', x, hDegLe, x0, x1, hEvalZero⟩ => ?_, fun ⟨c, c0, d⟩ => ⟨0, fun i => C (c i), le_rfl, fun z => c0 (funext fun i =>
    C_eq_zero.1 (congrFun z i)), fun i => isHomogeneous_C _ _, (k c).symm.trans ((bind_eq_zero_iff_dvd h (isHomogeneous_linear_combination a c)).2 d)⟩⟩
  have e : ∀ i, x i = C ((x i).coeff 0) := fun i =>
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((x1 i).totalDegree_le.trans hDegLe))
  exact ⟨fun i => (x i).coeff 0, fun z => x0 (funext fun i => (e i).trans (C_eq_zero.2 (congrFun z i))),
    (bind_eq_zero_iff_dvd h (isHomogeneous_linear_combination a _)).1 ((k _).trans (by simpa only [← e] using hEvalZero))⟩
theorem totalDegree_eq_of_consistent (h : pairConsistencyIndicator m ι q) : q.totalDegree = m := h.hom.2.totalDegree h.prime.ne_zero
theorem extendedDegree.le (h : pairConsistencyIndicator m ι q) {e : ℕ} (a : IsHomogeneousPair e A) (i : LinearIndependent Qbar A) (d : extendedDegree 0 ι A) : m ≤ e :=
  let ⟨c, c0, d⟩ := (extendedDegree_zero_iff_dvd_combination h a).1 d
  ((totalDegree_eq_of_consistent h).ge.trans (totalDegree_le_of_dvd_of_isDomain d fun z => c0 (funext (Fintype.linearIndependent_iff.1 i c z)))).trans
    (isHomogeneous_linear_combination a c).totalDegree_le
theorem PullbackChain.val_sum_le_log_card (c : PullbackChain f R) {S : Finset ℕ} {G : AlgebraicForms 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R ∧ c.q j ∣ G) :
    ∑ j ∈ S, c.m j ≤ G.totalDegree := by
  have d := Finset.prod_dvd_of_isRelPrime (t := S) (s := c.q) (fun i a j b e => (c.pr i).prime.irreducible.isRelPrime_iff_not_dvd.2
    fun x => e (c.ne i (h i a).1 j (h j b).1 x)) fun j a => (h j a).2
  exact ((IsHomogeneous.prod S c.q c.m fun j _ => (c.pr j).hom.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun j _ => (c.pr j).prime.ne_zero)).ge.trans (totalDegree_le_of_dvd_of_isDomain d g)
theorem PullbackChain.card_le_sum_slots (c : PullbackChain f R) (S : Finset ℕ) : S.card ≤ ∑ j ∈ S, c.m j :=
  (Finset.card_eq_sum_ones S).trans_le (Finset.sum_le_sum fun j _ => (c.pr j).scaled_adjoint_product_nonneg)
theorem PullbackChain.card_avoiding_permutations_bound (c : PullbackChain f R) {S : Finset ℕ} {G : AlgebraicForms 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R) (l : G.totalDegree < S.card) :
    ∃ j ∈ S, ¬ c.q j ∣ G := by
  by_contra! k
  exact l.not_ge ((c.card_le_sum_slots S).trans (c.val_sum_le_log_card g fun j a => ⟨h j a, k j a⟩))
theorem squareSite.D_pos (c : squareSite f n J) : 0 < c.D := (c.pr 0).scaled_adjoint_product_nonneg.trans_le (c.le 0 (Nat.zero_le _))
theorem squareSite.level2 (c : squareSite f n J) {x : ℕ} (h : f.d ^ x ≤ n) : x ≤ J := (Nat.pow_le_pow_iff_right c.scaleChain.1).1
  (h.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos c.D_pos)).trans c.hundred_le_lam))
theorem squareSite.index_le_of_tower_bound (c : squareSite f n J) {x k y : ℕ} (h : x ≤ T k y) (d : f.d ≤ T k y) (l : T (k + 2) y ≤ n) : x ≤ J :=
  c.level2 ((boostedConfig 2 k ((Le.pairSub d).pow (Le.pairSub h))).trans l)
theorem exists_iterate_root_of_pow_root (f : ProjectiveSelfMap 2) {k : ℕ} {y : ProjCoords 2} (h : eval y (f.pow k).base_scale_input = 0) : ∃ s, eval (f.map_mem2^[s] y) f.base_scale_input = 0 := by
  rw [f.pow_jacobian_det, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨s, -, h⟩ := h
  exact ⟨s, f.pow_eval_eq_iterate s y ▸ ((f.pow s).aeval_pull y _).symm.trans h⟩

end
end SupplementaryConsequences.C
