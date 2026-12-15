/- Reading edition
Bounds Killing matrix entries and determinants via structure constants, defines bounded
representations of subfields of ℂ, and shows the Gaussian field ℚ(i) is boundedly
represented.
-/

import P.PureShimura.A.ArithmeticPointBoundInputs
import P.SpecialPoints.E.EffectiveBoundTrackingCalculus

set_option autoImplicit false
namespace PureShimuraBounds2.X
open PureShimura2 T Matrix Finset IntermediateField Module

class hzPrimeBound [HasSizeBound Datum2] : Prop where
  le : ∀ (D : Datum2) R, (Condition D).p R → D.n ≤ R ∧ ∀ i j k, |D.L.c i j k| ≤ R
def genericFiberMap (D : Datum2) : ℕ := univ.sup fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
theorem abs_le_bound (D : Datum2) (i j k) : |D.L.c i j k| ≤ genericFiberMap D := by
  rw [← Int.natCast_natAbs, Nat.cast_le]; exact le_sup (f := fun p : _ × _ × _ => (D.L.c p.1 p.2.1 p.2.2).natAbs) (mem_univ (i, j, k))
theorem abs_sum_fin_le {n : ℕ} {f : Fin n → ℤ} {b : ℕ} (h : ∀ i, |f i| ≤ b) : |∑ i, f i| ≤ (n * b : ℕ) :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp))
theorem abs_killing_matrix_entry_le (D : Datum2) (i j : Fin D.n) : |killingMatrix2 D.L ℤ i j| ≤ (D.n * (D.n * (genericFiberMap D * genericFiberMap D)) : ℕ) := abs_sum_fin_le fun a => abs_sum_fin_le fun b => by
  rw [abs_mul, Nat.cast_mul]; exact mul_le_mul (abs_le_bound D _ _ _) (abs_le_bound D _ _ _) (abs_nonneg _) (Nat.cast_nonneg _)
section
variable [Sc] {S : KernelTestBounds} {i : ℕ} (D : Datum2)
theorem isLinearApproach_of_le {a b : ℕ} (h : a ≤ b) [Control S (Condition b) i] : Control S (Condition a) i := .of_imp (T := Condition b) fun _ => h.trans
instance [HasSizeBound Datum2] [hzPrimeBound] [Control S (Condition D) i] : Control S (Condition D.n) i := .of_imp (T := Condition D) fun R h => (hzPrimeBound.le D R h).1
instance [HasSizeBound Datum2] [hzPrimeBound] [Control S (Condition D) i] : Control S (Condition (genericFiberMap D)) i := .of_imp (T := Condition D) fun R h => Finset.sup_le fun _ _ =>
  Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le ((hzPrimeBound.le D R h).2 _ _ _))
instance (a b) [Control S (Condition (D.n * (D.n * (genericFiberMap D * genericFiberMap D)))) i] : Control S (Condition (killingMatrix2 D.L ℤ a b).natAbs) i :=
  isLinearApproach_of_le (Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le (abs_killing_matrix_entry_le D a b)))
instance [Control S (Condition (D.n.factorial * (D.n * (D.n * (genericFiberMap D * genericFiberMap D))) ^ D.n)) i] : Control S (Condition (killingMatrix2 D.L ℤ).det.natAbs) i :=
  isLinearApproach_of_le (b := D.n.factorial * (D.n * (D.n * (genericFiberMap D * genericFiberMap D))) ^ D.n) (by
    have := det_le (abv := AbsoluteValue.abs) (abs_killing_matrix_entry_le D)
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]; simpa using this)
instance (n : ℕ) [Control S (Condition (n * n)) i] : Control S (Condition (finrank ℂ (SquareMatrix n ℂ))) i := isLinearApproach_of_le (b := n * n) (by simp [finrank_matrix])
instance [Fintype (ZMod 8 × Prop × Prop → Prop)] [Control S (Condition (2 ^ 32)) i] : Control S (Condition (Fintype.card (ZMod 8 × Prop × Prop → Prop))) i :=
  isLinearApproach_of_le (b := 2 ^ 32) (by rw [← Nat.card_eq_fintype_card, Nat.card_fun]; simp)
end
def BoundedRepresentation (H : ℕ) (F : E.ComplexSubfield) : Prop := finrank ℚ F ≤ H ∧ F ≤ adjoin ℚ {z ∈ F | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H}
theorem growthRate {d : ℕ} (S : Finset ℂ) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ d) :
    finrank ℚ (adjoin ℚ (S : Set ℂ)) ≤ d ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty]; simp
  | insert a S m p =>
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem m, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h a (mem_insert_self _ _)).1).trans_le (h a (mem_insert_self _ _)).2)
      (p fun z w => h z (mem_insert_of_mem w)))
theorem hNormSmul {d a H : ℕ} {S : Set ℂ} (f : S.encard ≤ a) (h : ∀ z ∈ S, IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) :
    BoundedRepresentation ((d + 1) ^ a + H) (adjoin ℚ S) := by
  lift S to Finset ℂ using Set.finite_of_encard_le_coe f
  exact ⟨((growthRate S fun z m => ⟨(h z m).1.tower_top, (h z m).2.1.trans d.le_succ⟩).trans (Nat.pow_le_pow_right d.succ_pos
    (by simpa using f))).trans (Nat.le_add_right _ _), adjoin.mono _ _ _ fun z m => ⟨subset_adjoin _ _ m, (h z m).1,
      fun σ => ((h z m).2.2 σ).trans (Nat.cast_le.2 (Nat.le_add_left _ _))⟩⟩
theorem BoundedRepresentation.sup2 {H H' : ℕ} {F F' : E.ComplexSubfield} (a : BoundedRepresentation H F) (b : BoundedRepresentation H' F') : BoundedRepresentation (H * H' + (H + H')) (F ⊔ F') :=
  ⟨((finrank_sup_le _ _).trans (Nat.mul_le_mul a.1 b.1)).trans (Nat.le_add_right _ _), sup_le
    (a.2.trans (adjoin.mono _ _ _ fun _ m => ⟨le_sup_left (a := F) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩))
    (b.2.trans (adjoin.mono _ _ _ fun _ m => ⟨le_sup_right (a := F) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩))⟩
theorem integral_degree_norm_of_sq_eq_int {z : ℂ} {p : ℤ} {H : ℕ} (h : z * z = p) (l : |p| ≤ H) :
    IsIntegral ℤ z ∧ (minpoly ℚ z).natDegree ≤ 2 ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ (H + 1 : ℕ) :=
  ⟨.of_pow two_pos (by rw [pow_two, h]; exact isIntegral_intCast _), (Polynomial.natDegree_le_natDegree (minpoly.min ℚ z
    (Polynomial.monic_X_pow_sub_C (p : ℚ) two_ne_zero) (by simp [pow_two, h]))).trans_eq Polynomial.natDegree_X_pow_sub_C, fun σ => by
    have := congrArg (‖σ ·‖) h
    simp only [map_mul, norm_mul, map_intCast, Complex.norm_intCast] at this
    have l : |(p : ℝ)| ≤ H := by exact_mod_cast l
    push_cast; nlinarith [sq_nonneg (‖σ z‖ - 1), abs_nonneg (p : ℝ)]⟩
theorem boundedRepresentation_gaussian : BoundedRepresentation 5 ℚ⟮Complex.I⟯ := hNormSmul (d := 2) (a := 1) (H := 2) (by simp) fun z m => m ▸ integral_degree_norm_of_sq_eq_int (p := -1) (H := 1) (by simp) (by simp)
theorem exists_finset_primes_le_two_pow (m : ℕ) : ∃ P : Finset ℕ, ↑P ⊆ {p : ℕ | p.Prime} ∧ P.card = m ∧ ∀ p ∈ P, p ≤ 2 ^ m := by
  induction m with
  | zero => exact ⟨∅, by simp⟩
  | succ m h =>
    obtain ⟨P, a, b, c⟩ := h
    obtain ⟨p, d, e, f⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m) (by positivity)
    exact ⟨insert p P, by rw [coe_insert]; exact Set.insert_subset d a, by rw [card_insert_of_notMem fun w => (c p w).not_gt e, b],
      forall_mem_insert _ _ _ |>.2 ⟨by omega, fun q w => by have := c q w; omega⟩⟩
theorem exists_bounded_int_generators_ker {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℤ) {b : ℕ} (h : ∀ i j, |A i j| ≤ b) :
    ∃ y : κ → κ → ℤ, (∀ j i, |y j i| ≤ ((Fintype.card κ).factorial * (Fintype.card ι * (b * b) + 1) ^ Fintype.card κ : ℕ)) ∧
      Submodule.span ℚ (Set.range fun j i => (y j i : ℚ)) = LinearMap.ker (A.map (↑)).mulVecLin := by
  classical
  obtain ⟨s, -, -, sp, li⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℚ (A.map ((↑) : ℤ → ℚ)).col) (Set.empty_subset Set.univ)
  let M : Matrix κ κ ℤ := of fun i => if i ∈ s then (Aᵀ * A) i else Pi.single i 1
  have m : ∀ (x : κ → ℚ) i, (M.map (↑) *ᵥ x) i = if i ∈ s then (A.map (↑)).col i ⬝ᵥ A.map (↑) *ᵥ x else x i := fun x i => by
    split_ifs with w
    · simp only [M, mulVec, dotProduct, map_apply, of_apply, if_pos w, mul_apply, transpose_apply, col_apply, Int.cast_sum, Int.cast_mul,
        sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    · simp [M, mulVec, dotProduct, w, Pi.single_apply]
  have c : ∀ x : κ → ℚ, A.map (↑) *ᵥ x = ∑ i, x i • (A.map (↑)).col i := fun x => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  have k : ∀ x : κ → ℚ, (∀ i ∈ s, (M.map (↑) *ᵥ x) i = 0) → A.map (↑) *ᵥ x = 0 := fun x a => by
    have : Submodule.span ℚ ((A.map ((↑) : ℤ → ℚ)).col '' s) ≤ LinearMap.ker (dotProductBilin ℚ ℚ (A.map (↑) *ᵥ x)) :=
      Submodule.span_le.2 (Set.image_subset_iff.2 fun i w => (dotProduct_comm _ _).trans ((if_pos w).symm.trans ((m x i).symm.trans (a i w))))
    exact dotProduct_self_eq_zero.1 (this (by rw [c]; exact sum_mem fun i _ => Submodule.smul_mem _ _ (sp ⟨i, trivial, rfl⟩)))
  have d : (M.map ((↑) : ℤ → ℚ)).det ≠ 0 := fun z => by
    obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    have o : ∀ i ∉ s, x i = 0 := fun i w => (if_neg w).symm.trans ((m x i).symm.trans (congrFun e i))
    refine x0 (funext fun i => by_contra fun w => w (linearIndepOn_iff'.1 li s.toFinset x (by simp) ?_ i (by simpa using not_not.1 (mt (o i) w))))
    rw [← k x fun i _ => congrFun e i, c]
    exact sum_subset (subset_univ _) fun i _ w => by rw [o i (by simpa using w), zero_smul]
  have a : M.adjugate.map ((↑) : ℤ → ℚ) = (M.map (↑)).adjugate := (Int.castRingHom ℚ).map_adjugate M
  refine ⟨fun j i => if j ∈ s then 0 else M.adjugate i j, fun j i => ?_, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2
    fun j => k _ fun i w => ?_)) fun x e => ?_⟩
  · have o : ∀ i j : κ, |Pi.single (M := fun _ => ℤ) i 1 j| ≤ (Fintype.card ι * (b * b) + 1 : ℕ) := fun i j => by
      rw [Pi.single_apply]; split_ifs <;> simp <;> positivity
    beta_reduce
    split_ifs
    · simp; positivity
    rw [adjugate_apply]
    refine (det_le (abv := AbsoluteValue.abs) (x := ((Fintype.card ι * (b * b) + 1 : ℕ) : ℤ)) fun p q => ?_).trans_eq (by simp)
    simp only [updateRow_apply, M, of_apply, AbsoluteValue.abs_apply]
    split_ifs
    exacts [o _ _, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (b * b : ℤ) fun r _ => (abs_mul _ _).trans_le
      (mul_le_mul (h r p) (h r q) (abs_nonneg _) b.cast_nonneg)).trans (by simp)), o _ _]
  · by_cases t : j ∈ s
    · simp [t, mulVec, dotProduct]
    · simp only [if_neg t]
      have := congrFun₂ (mul_adjugate (M.map ((↑) : ℤ → ℚ))) i j
      rw [← a, Matrix.smul_apply, one_apply_ne (fun z : i = j => t (z ▸ w)), smul_zero] at this
      exact this
  · refine (Submodule.smul_mem_iff _ d).1 ((Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨x, funext fun i => ?_⟩)
    rw [← one_mulVec x, ← smul_mulVec, ← adjugate_mul, ← mulVec_mulVec, one_mulVec, ← a, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by
      rw [m, show A.map (↑) *ᵥ x = 0 from e]; by_cases t : j ∈ s <;> simp [t, mul_comm]
theorem ev {n b : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (h : ∀ i j, |A i j| ≤ b) :
    (spectrum ℂ (A.map ((↑) : ℚ → ℂ))).encard ≤ n ∧ ∀ z ∈ spectrum ℂ (A.map ((↑) : ℚ → ℂ)), (minpoly ℚ z).natDegree ≤ n ∧ ‖z‖ ≤ (n * b : ℕ) := by
  have e : spectrum ℂ (A.map ((↑) : ℚ → ℂ)) = A.charpoly.rootSet ℂ := Set.ext fun z => by
    rw [mem_spectrum_iff_isRoot_charpoly, A.charpoly_monic.mem_rootSet, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← charpoly_map]; rfl
  have d : A.charpoly.natDegree = n := by simp
  refine ⟨by rw [e, ← (Polynomial.rootSet_finite _ _).cast_ncard_eq, Nat.cast_le]; exact (Polynomial.ncard_rootSet_le _ _).trans_eq d,
    fun z m => ⟨(Polynomial.natDegree_le_natDegree (minpoly.min ℚ z A.charpoly_monic (A.charpoly_monic.mem_rootSet.1 (e ▸ m)))).trans_eq d, ?_⟩⟩
  obtain ⟨k, w⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_iff_mem_spectrum.2 ((spectrum_toLin' _).ge m))
  refine (norm_le_of_mem_closedBall w).trans ((add_sum_erase _ (fun j => ‖A.map ((↑) : ℚ → ℂ) k j‖) (mem_univ k)).trans_le
    ((sum_le_card_nsmul _ _ (b : ℝ) fun j _ => ?_).trans_eq (by simp)))
  rw [map_apply, Complex.norm_ratCast]; exact_mod_cast h k j
open Polynomial in
theorem exists_int_scaled_pochhammer_deriv (k n : ℕ) (h : k < n + 2) : ∃ w : ℤ, w.natAbs ≤ (n + 1).factorial ∧
    (w : ℚ) = ((n + 1).factorial : ℤ) * (C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k).derivative.eval 0 := by
  rcases k with _ | k
  · exact ⟨0, by simp⟩
  obtain ⟨a, e⟩ := Nat.dvd_factorial k.succ_pos (show k + 1 ≤ n + 1 by omega)
  have := ascPochhammer_eval_neg_eq_descPochhammer ℚ (-1) k
  rw [neg_neg, ascPochhammer_eval_one] at this
  refine ⟨(-1) ^ k * a, by simp [Int.natAbs_mul, Int.natAbs_pow, e, Nat.le_mul_of_pos_left], ?_⟩
  have p : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have q : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [e, descPochhammer_succ_left, Nat.factorial_succ]
  simp
  field_simp
  linear_combination (-1) ^ k * a * this + a * eval (-1) (descPochhammer ℚ k) * p
end PureShimuraBounds2.X
