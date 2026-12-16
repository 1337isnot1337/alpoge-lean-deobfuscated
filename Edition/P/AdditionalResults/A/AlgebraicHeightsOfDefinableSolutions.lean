/- Reading edition
Combines certificate growth bounds, bounded polynomial specialization and root height
estimates to prove that algebraic solutions of bounded definable predicates over algebraic
parameters lie in a small set of controlled height.
-/

import P.AdditionalResults.D.DefinableFamiliesAndAlgebraicHeightStatements
import P.AdditionalResults.S.SpecializationPolynomialHeightEstimates
set_option autoImplicit false

namespace SupplementaryConsequences.C
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.HeightGrowth firstRadius Height
open ArithmeticBackground (Qbar)
open BoundContext (algebraicTupleLogHeight HeightElimination affineHeight_comp_embedding)
open Fintype (card)
noncomputable section
variable {γ : Type} {g : ℕ}

theorem le_certificateBound_step {j R a : ℕ} (h : Le j R (a + 3)) : Le (j + 4) R (certificateBound a a) :=
  (((h.add h).mono (Nat.le_succ _)).pow ((h.mul h).mul ((Le.discriminant_estimates_le_bound (a := 4)).mul h))).of_le2
    ((Nat.pow_le_pow_left (show a + a + 3 ≤ a + 3 + (a + 3) by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show a + 2 ≤ a + 3 by omega) 3)).trans_eq (by ring))))
theorem bounded_mono13 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 a p) (l : a ≤ b) : Bounded2 b p :=
  ⟨h.1.trans l, h.2.trans (Nat.pow_le_pow_right two_pos l)⟩
theorem bounded_rename_of_injective30 {σ τ : Type} {f : σ → τ} (i : Function.Injective f) {p : MvPolynomial σ ℤ} (h : Bounded2 g p) :
    Bounded2 g (rename f p) := ⟨(totalDegree_rename_le f p).trans h.1, (sum_natAbs_coeff_rename2 i p).trans_le h.2⟩
theorem charZero_of_algebra2 (Ω : Type) [Field Ω] [Algebra Qbar Ω] : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Qbar Ω).injective
theorem gen {P : FieldPredicate2 (Option γ)} (h : Definable3 g P) (c : γ → Qbar) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra Qbar Ω] {a : Ω}
    (t : ¬IsAlgebraic Qbar a) : ∃ μ, Bounded2 (certificateBound g g) μ ∧ linearCombo c μ ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra Qbar Ω'] (b : Ω'), Polynomial.aeval b (linearCombo c μ) ≠ 0 →
        (P Ω' (fun o => o.elim b fun j => algebraMap Qbar Ω' (c j)) ↔ P Ω fun o => o.elim a fun j => algebraMap Qbar Ω (c j)) := by
  obtain ⟨ι, κ, _, _, Y, one_le_y, y2, hSpec72⟩ := h
  have := charZero_of_algebra2 Ω
  obtain ⟨μ, R, r1, r2, hBasis20, hRankLe13⟩ := SupplementaryConsequences.exists_basis_rank_le_card_sq _ ι κ Ω g g Y (fun o : Option γ => o.elim a fun j => algebraMap Qbar Ω (c j)) one_le_y y2
  refine ⟨μ, bounded_mono13 r1 (Nat.sub_le _ _), fun z => r2 ((aeval_linearCombo a).symm.trans (by rw [z, map_zero])), fun Ω' _ _ _ b n => ?_⟩
  have := charZero_of_algebra2 Ω'
  rw [hSpec72, hSpec72]
  exact hRankLe13 Ω' _ (fun z => n ((aeval_linearCombo b).trans z)) fun r m => (aeval_linearCombo b).symm.trans (by
    rw [show linearCombo c r = 0 from by_contra fun z => t ⟨_, z, (aeval_linearCombo a).trans (hBasis20 r m).2⟩, map_zero])
theorem definable_aeval_ne_zero (d : DefinabilityClosure2) {μ : MvPolynomial γ ℤ} (h : Bounded2 g μ) : Definable3 (g + 2) fun Ω _ (c : γ → Ω) => aeval c μ ≠ 0 := by
  have a : Place2 (τ := Empty) g fun Ω _ (c : γ → Ω) => C (aeval c μ) :=
    ⟨_, bounded_rename_of_injective30 Sum.inr_injective h, fun Ω _ c => C_aeval_eq_aeval_rename c μ⟩
  have b := d.ne a
  rw [Fintype.card_eq_zero, add_zero] at b
  exact d.iff (fun Ω _ c => by simp only [eval_C, exists_const]) b
theorem definable_zeroLocus {R : Finset (MvPolynomial γ ℤ)} (h : ∀ r ∈ R, Bounded2 g r) :
    Definable3 g fun Ω _ (c : γ → Ω) => ∀ r ∈ R, aeval c r = 0 :=
  ⟨Empty, R, inferInstance, inferInstance, fun r => rename Sum.inl r.1, Fintype.card_eq_zero.trans_le g.zero_le,
    fun r => bounded_rename_of_injective30 Sum.inl_injective (h _ r.2), fun Ω _ c => by
      simp only [HasCommonZeroAt, aeval_rename, Sum.elim_comp_inl, exists_const, Subtype.forall]⟩
theorem neg2 (d : DefinabilityClosure2) {P : FieldPredicate2 γ} (h : Definable3 g P) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {c : γ → F} (n : ¬P F c) :
    ∃ N : FieldPredicate2 γ, Definable3 (2 * certificateBound g g + 2) N ∧ N F c ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (c' : γ → Ω), N Ω c' → ¬P Ω c' := by
  obtain ⟨ι, κ, _, _, Y, one_le_y, y2, hSpec72⟩ := h
  obtain ⟨μ, R, r1, r2, hBasis20, hRankLe13⟩ := SupplementaryConsequences.exists_basis_rank_le_card_sq _ ι κ F g g Y c one_le_y y2
  have a := d.and (definable_aeval_ne_zero d (bounded_mono13 r1 (Nat.sub_le _ _))) (definable_zeroLocus fun r m => (hBasis20 r m).1)
  rw [add_right_comm, ← two_mul] at a
  exact ⟨_, a, ⟨r2, fun r m => (hBasis20 r m).2⟩, fun Ω _ _ _ c' u p => n ((hSpec72 F c).2 ((hRankLe13 Ω c' u.1 u.2).1 ((hSpec72 Ω c').1 p)))⟩
theorem logHeight_one_eq_finrank_mul_affineHeight (K : HeightElimination) (x : K.F) : logHeight ![1, x] = Module.finrank ℚ K.F * algebraicTupleLogHeight ![1, (x : Qbar)] := by
  rw [show ![1, (x : Qbar)] = fun i => ((![1, x] i : K.F) : Qbar) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), affineHeight_comp_embedding,
    mul_div_cancel₀ _ (SupplementaryConditions.finrank_rat_pos K.F).ne']
theorem height_natCast_le (n : ℕ) : algebraicTupleLogHeight ![1, (n : Qbar)] ≤ n + 1 := by
  have := logHeight_natCast_le6 (K := (HeightElimination.gen ![0]).F) n
  rw [logHeight_one_eq_finrank_mul_affineHeight] at this
  exact le_of_mul_le_mul_left this (SupplementaryConditions.finrank_rat_pos _)
theorem height_root_le [Fintype γ] {μ : MvPolynomial (Option γ) ℤ} (b : Bounded2 g μ) {c : γ → Qbar} (n : linearCombo c μ ≠ 0) {a : Qbar}
    (h : (linearCombo c μ).eval a = 0) : algebraicTupleLogHeight ![1, a] ≤ g + (2 ^ g : ℕ) + g * ∑ j, algebraicTupleLogHeight ![1, c j] := by
  obtain ⟨K, a, c, rfl, rfl⟩ : ∃ (K : HeightElimination) (a' : K.F) (c' : γ → K.F), a = algebraMap K.F Qbar a' ∧ c = algebraMap K.F Qbar ∘ c' :=
    ⟨.gen fun o : Option γ => o.elim a c, ⟨_, HeightElimination.mem_gen2 _ none⟩, fun j => ⟨_, HeightElimination.mem_gen2 _ (some j)⟩, rfl, rfl⟩
  rw [← map_linearCombo] at n h
  have := exists_root_of_pow_eq b.1 b.2 (fun z => n (by rw [z, Polynomial.map_zero])) ((algebraMap K.F Qbar).injective
    ((Polynomial.eval_map_apply _ _).symm.trans (h.trans (map_zero _).symm)))
  simp only [logHeight_one_eq_finrank_mul_affineHeight] at this
  rw [← Finset.mul_sum, mul_left_comm, ← mul_add] at this
  exact le_of_mul_le_mul_left this (SupplementaryConditions.finrank_rat_pos _)

theorem first_joint_of_inputs : BoundedDefinableSolutions := fun γ _ g P c H l d H1 hc al => by
  classical
  obtain ⟨t, ht⟩ : ∃ t : AlgebraicClosure (RatFunc Qbar), ¬IsAlgebraic Qbar t :=
    ⟨algebraMap (RatFunc Qbar) _ RatFunc.X, (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X⟩
  obtain ⟨μ, m1, hm2, hm3⟩ := gen d c ht
  have e := le_certificateBound_step (Le.pairSub (j := 0) (show g + 3 ≤ T 0 g from Nat.add_le_add_left (by norm_num) g))
  generalize certificateBound g g = n at m1 e
  have b : 2 ^ n + n * (g + 1) ≤ T 6 g := boostedConfig 6 0 (Le.add (fun r => Nat.pow_le_pow_right two_pos (e r))
    (e.mul (Le.pairSub (Nat.add_le_add_left (by norm_num) g))))
  refine ⟨(linearCombo c μ).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (natDegree_linearCombo_le.trans (m1.1.trans (boostedConfig 4 0 e)))), fun a m => ?_, fun a p => Multiset.mem_toFinset.2 ((Polynomial.mem_roots hm2).2
      (by_contra fun z => ht (al _ t ((hm3 Qbar a (by rwa [Polynomial.coe_aeval_eq_eval])).1 p))))⟩
  have s : ∑ j, algebraicTupleLogHeight ![1, c j] ≤ g * H := (Finset.sum_le_card_nsmul _ _ H fun j _ => hc j).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by linarith))
  refine ((height_root_le m1 hm2 ((Polynomial.mem_roots hm2).1 (Multiset.mem_toFinset.1 m))).trans ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left s n.cast_nonneg, mul_le_mul_of_nonneg_left H1 n.cast_nonneg,
    mul_le_mul_of_nonneg_left H1 (2 ^ n : ℕ).cast_nonneg]

end
end SupplementaryConsequences.C
