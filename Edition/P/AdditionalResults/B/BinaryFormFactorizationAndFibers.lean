/- Reading edition
Factors binary forms into linear factors, counts zeros, and analyzes fibers of the induced
projective map, including the scalar relation between representatives of image points.
-/

import P.AdditionalResults.S.SingularZerosOfBinaryForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
open Projectivization (mk)
theorem split {G : ArithmeticCompatibleForms Qbar 1} {d : ℕ} (h : G.IsHomogeneous (1 + d)) :
    ∃ t ≠ 0, ∃ G' : ArithmeticCompatibleForms Qbar 1, G'.IsHomogeneous d ∧ G = ratio_scalar_descends t * G' := by
  have e := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have l := aeval_natDegree_le G h.totalDegree_le ![Polynomial.X, 1] (n := 1) fun i => by fin_cases i <;> simp
  generalize aeval (![Polynomial.X, 1] : Fin 2 → Polynomial Qbar) G = p at e l
  by_cases k : p.natDegree ≤ d
  · refine ⟨![-1, 0], by simp, _, p.isHomogeneous_homogenize, ?_⟩
    rw [← e, ← one_mul p, Polynomial.homogenize_mul _ _ (by simp) k, one_mul]; simp [ratio_scalar_descends]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    have q0 : q ≠ 0 := by rintro rfl; simp at k
    rw [(Polynomial.monic_X_sub_C r).natDegree_mul' q0, Polynomial.natDegree_X_sub_C] at l
    refine ⟨![r, 1], by simp, _, q.isHomogeneous_homogenize, ?_⟩
    rw [← e, Polynomial.homogenize_mul _ _ (by simp) (by omega)]; simp [ratio_scalar_descends]
theorem exists_root_set (d : ℕ) : ∀ {G : ArithmeticCompatibleForms Qbar 1}, G.IsHomogeneous d → G ≠ 0 → ∃ T : Finset hMulBound6, (∀ a, a ∈ T ↔ eval a.rep G = 0) ∧
    T.card ≤ d ∧ (0 < d → T.Nonempty) ∧ ((∀ a ∈ T, ¬ IsSingularPoint G a.rep) → T.card = d) := by
  induction d with
  | zero =>
    intro G h n
    obtain ⟨c, rfl⟩ : ∃ c, G = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (h.totalDegree n)⟩
    exact ⟨∅, fun a => by simpa using n, le_rfl, fun h => h.false.elim, fun _ => rfl⟩
  | succ d ih =>
    intro G h n
    obtain ⟨t, t0, G', h', rfl⟩ := split (add_comm d 1 ▸ h)
    obtain ⟨T, a, b, -, c⟩ := ih h' (right_ne_zero_of_mul n)
    have e : ∀ x : hMulBound6, eval x.rep (ratio_scalar_descends t) = 0 ↔ x = mk Qbar t t0 := fun x => by rw [eval_line_eq_zero_iff t0 x.rep_nonzero, x.mk_rep]
    refine ⟨insert (mk Qbar t t0) T, fun x => by rw [Finset.mem_insert, map_mul, mul_eq_zero, a, e],
      (Finset.card_insert_le _ _).trans (by omega), fun _ => Finset.insert_nonempty _ _, fun k => ?_⟩
    rw [Finset.card_insert_of_notMem fun m => k _ (Finset.mem_insert_self _ _) (mul_iff2.2 (.inr (.inr ⟨(e _).2 rfl, (a _).1 m⟩))),
      c fun x m y => k x (Finset.mem_insert_of_mem m) (mul_iff2.2 (.inr (.inl y)))]
variable {e : ℕ} (Ψ : SupplementaryConditions.HomogeneousSelfMap Qbar 1 e)
def applyMap (a : hMulBound6) : hMulBound6 := mk Qbar _ (Ψ.arithmeticAction_ne_zero a.rep_nonzero)
theorem exists_scalar_rep_map (a : hMulBound6) : ∃ c : Qbar, c ≠ 0 ∧ (applyMap Ψ a).rep = c • Ψ.act2 a.rep :=
  let ⟨c, h⟩ := Projectivization.exists_smul_eq_mk_rep Qbar _ (Ψ.arithmeticAction_ne_zero a.rep_nonzero)
  ⟨c, c.ne_zero, h.symm⟩
structure FiberStructure (g : hMulBound6 → hMulBound6) (e : ℕ) (baseSet6 : Finset hMulBound6) (fiberSet : hMulBound6 → Finset hMulBound6) : Prop where
  cr : baseSet6.card ≤ 2 * e
  mem : ∀ a b, a ∈ fiberSet b ↔ g a = b
  le : ∀ b, (fiberSet b).card ≤ e
  ne : ∀ b, (fiberSet b).Nonempty
  eq : ∀ b ∉ baseSet6.image g, (fiberSet b).card = e
theorem joinedRays (e0 : 0 < e) : ∃ baseSet6 fiberSet, FiberStructure (applyMap Ψ) e baseSet6 fiberSet ∧ ∀ (G : ArithmeticCompatibleForms Qbar 1) d, G.IsHomogeneous d → ∀ a,
    (IsSingularPoint G (applyMap Ψ a).rep → IsSingularPoint (bind₁ Ψ.F G) a.rep) ∧ (a ∉ baseSet6 → IsSingularPoint (bind₁ Ψ.F G) a.rep → IsSingularPoint G (applyMap Ψ a).rep) := by
  obtain ⟨baseSet6, c1, c2, -⟩ := exists_root_set _ (toD Ψ e0).jacobian_det_is_homogeneous (toD Ψ e0).jacobian_det_ne_zero2
  have k : ∀ (G : ArithmeticCompatibleForms Qbar 1) d, G.IsHomogeneous d → ∀ a,
      (IsSingularPoint G (applyMap Ψ a).rep → IsSingularPoint (bind₁ Ψ.F G) a.rep) ∧ (a ∉ baseSet6 → IsSingularPoint (bind₁ Ψ.F G) a.rep → IsSingularPoint G (applyMap Ψ a).rep) := by
    intro G d h a
    obtain ⟨c, c0, e⟩ := exists_scalar_rep_map Ψ a
    have p : ∀ j, eval a.rep (pderiv j (bind₁ Ψ.F G)) =
        ∑ i, eval (Ψ.act2 a.rep) (pderiv i G) * eval a.rep (pderiv j (Ψ.F i)) := fun j => by
      refine (congrArg _ ((toD Ψ e0).pderiv_pull G j)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg (· * _) (Ψ.eval_bind_eq_eval_arithmeticAction _ _))
    rw [e, smul_iff2 h c0]
    simp only [IsSingularPoint, p, Ψ.eval_bind_eq_eval_arithmeticAction]
    refine ⟨fun x => ⟨x.1, fun j => by simp [x.2]⟩, fun n x => ⟨x.1, congrFun (eq_zero_of_vecMul_eq_zero
      (M := of fun i j => eval a.rep (pderiv j (Ψ.F i))) (fun z => n ((c1 a).2 (.trans ?_ z))) (funext x.2))⟩⟩
    exact RingHom.map_det _ _
  choose fiberSet f1 f2 hCombined3 liftWitness3 using fun b : hMulBound6 => exists_root_set _ ((line_isHomogeneous b.rep).aeval _ Ψ.hom) (Ψ.bind_ne_zero_of_pos_degree e0 fun z =>
    linearForm_not_singular (u := 0) b.rep_nonzero (by simp [z, IsSingularPoint]))
  have m : ∀ a b, a ∈ fiberSet b ↔ applyMap Ψ a = b := fun a b => (f1 b a).trans (by
    rw [show eval a.rep (aeval Ψ.F (ratio_scalar_descends b.rep)) = _ from Ψ.eval_bind_eq_eval_arithmeticAction _ _, eval_line_eq_zero_iff b.rep_nonzero (Ψ.arithmeticAction_ne_zero a.rep_nonzero), b.mk_rep]; rfl)
  exact ⟨baseSet6, fiberSet, ⟨c2.trans (by simp [toD]), m, fun b => (f2 b).trans_eq (mul_one e), fun b => hCombined3 b (by omega),
    fun b n => (liftWitness3 b fun a x y => linearForm_not_singular b.rep_nonzero ((k _ _ (line_isHomogeneous _) a).2
      (fun z => n (Finset.mem_image.2 ⟨a, z, (m a b).1 x⟩)) y)).trans (mul_one e)⟩, k⟩
theorem FiberStructure.card_preimage_bound {g e baseSet6 fiberSet} (h : FiberStructure g e baseSet6 fiberSet) (T : Finset hMulBound6) : ∃ T' : Finset hMulBound6, e * T'.card ≤ T.card + e * (2 * e) ∧
    ∀ b, (∀ a, g a = b → a ∈ T) → b ∈ T' := by
  refine ⟨(T.image g).filter (fun b => b ∉ baseSet6.image g ∧ fiberSet b ⊆ T) ∪ baseSet6.image g, (Nat.mul_le_mul_left _
    (Finset.card_union_le _ _)).trans ((mul_add _ _ _).trans_le (add_le_add ?_
      (Nat.mul_le_mul_left _ (Finset.card_image_le.trans h.cr)))), fun b k => ?_⟩
  · refine le_trans ?_ (Finset.card_le_card (s := ((T.image g).filter fun b => b ∉ baseSet6.image g ∧ fiberSet b ⊆ T).biUnion fiberSet)
      (Finset.biUnion_subset.2 fun b m => (Finset.mem_filter.1 m).2.2))
    rw [Finset.card_biUnion fun a _ b _ n => Finset.disjoint_left.2 fun x y z => n (((h.mem _ _).1 y).symm.trans ((h.mem _ _).1 z)),
      Finset.sum_const_nat fun b m => h.eq b (Finset.mem_filter.1 m).2.1, mul_comm]
  · obtain ⟨a, m⟩ := h.ne b
    rw [h.mem] at m
    exact Finset.mem_union.2 (or_iff_not_imp_right.2 fun n => Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨a, k a m, m⟩, n, fun x y => k x ((h.mem _ _).1 y)⟩)

end SupplementaryConditions.TraceForms.U
