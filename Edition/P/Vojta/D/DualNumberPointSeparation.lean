/- Reading edition
Constructs a polynomial with controlled coordinate degrees that separates one underlying
point of a finite dual number family from all distinct underlying points.
-/

module
public import P.Vojta.H.HasseResultantsAndApproximationCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly

open MvPolynomial

private theorem sq_eq_zero_of_fst_eq_zero {R : Type} [CommRing R] {x : DualNumber R}
    (h : x.fst = 0) : x ^ 2 = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [pow_two, h]

private theorem fst_aeval_eq_aeval_fst {R σ : Type} [CommRing R] (z : σ → DualNumber R)
    (P : MvPolynomial σ R) : (aeval z P).fst = aeval (fun j => (z j).fst) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private theorem degreeOf_sq_linear_prod_le {R : Type} [CommRing R] [Nontrivial R] {c : ℕ}
    (W : Finset R) (j : Fin (c + 1)) :
    (∏ w ∈ W, (X 0 - C w) ^ 2 : MvPolynomial (Fin (c + 1)) R).degreeOf j ≤
      if j = 0 then 2 * W.card else 0 := by
  refine (degreeOf_prod_le _ _ _).trans ?_
  have h1 : ∀ w, ((X 0 - C w) ^ 2 : MvPolynomial (Fin (c + 1)) R).degreeOf j ≤
      if j = 0 then 2 else 0 := by
    intro w
    refine (degreeOf_pow_le _ _ _).trans ?_
    have h := degreeOf_sub_le j (X 0 : MvPolynomial (Fin (c + 1)) R) (C w)
    rw [degreeOf_X, degreeOf_C] at h
    split_ifs at h ⊢ <;> omega
  calc ∑ w ∈ W, ((X 0 - C w) ^ 2 : MvPolynomial (Fin (c + 1)) R).degreeOf j
      ≤ ∑ _w ∈ W, (if j = 0 then 2 else 0) := Finset.sum_le_sum fun w _ => h1 w
    _ = if j = 0 then 2 * W.card else 0 := by split_ifs <;> simp [mul_comm]

private theorem degreeOf_rename_succ_zero {R : Type} [CommRing R] {c : ℕ}
    (P : MvPolynomial (Fin c) R) : (rename Fin.succ P).degreeOf 0 = 0 := by
  rw [degreeOf_def, degrees_rename_of_injective (Fin.succ_injective c), Multiset.count_eq_zero]
  simp [Fin.succ_ne_zero]

private theorem degreeOf_rename_succ_succ {R : Type} [CommRing R] {c : ℕ}
    (P : MvPolynomial (Fin c) R) (j : Fin c) :
    (rename Fin.succ P).degreeOf j.succ = P.degreeOf j :=
  degreeOf_rename_of_injective (Fin.succ_injective c) j

private theorem exists_separating_poly_degree_bound (R ι : Type) [CommRing R] [IsDomain R] (c : ℕ) :
    ∀ (S : Finset ι) (z : ι → Fin c → DualNumber R), S.Nonempty → ∃ i ∈ S,
      ∃ (ν : Fin c → ℕ) (P : MvPolynomial (Fin c) R), ∏ j, ν j ≤ S.card ∧
        (∀ j, P.degreeOf j + 2 ≤ 2 * ν j) ∧ (aeval (z i) P).fst ≠ 0 ∧
          ∀ k ∈ S, (∀ j, (z k j).fst = (z i j).fst) ∨ aeval (z k) P = 0 := by
  classical
  induction c with
  | zero =>
    intro S z hS
    obtain ⟨i, hi⟩ := hS
    refine ⟨i, hi, fun _ => 0, 1, ?_, fun j => j.elim0, ?_, fun k _ => Or.inl fun j => j.elim0⟩
    · simpa using Finset.card_pos.mpr ⟨i, hi⟩
    · simp
  | succ c ih =>
    intro S z hS
    set V := S.image fun k => (z k 0).fst
    obtain ⟨v, hvMemV, hvMin⟩ :=
      V.exists_min_image (fun w => (S.filter fun k => (z k 0).fst = w).card) (hS.image _)
    set T := S.filter fun k => (z k 0).fst = v
    have hTNonempty : T.Nonempty := by
      obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp hvMemV
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkv⟩⟩
    obtain ⟨i, hiMem, ν, P, hν, hIndexWeightEq, hfst, hiso⟩ := ih T (fun k j => z k j.succ) hTNonempty
    have hiS := (Finset.mem_filter.mp hiMem).1
    have hFstEq : (z i 0).fst = v := (Finset.mem_filter.mp hiMem).2
    have hCardPos : 0 < V.card := Finset.card_pos.mpr ⟨v, hvMemV⟩
    have hW : (V.erase v).card = V.card - 1 := Finset.card_erase_of_mem hvMemV
    set Q : MvPolynomial (Fin (c + 1)) R := ∏ w ∈ V.erase v, (X 0 - C w) ^ 2 with hQ
    have hAevalQ : ∀ k, aeval (z k) Q = ∏ w ∈ V.erase v, (z k 0 - algebraMap R _ w) ^ 2 := by
      intro k
      simp [hQ, map_prod]
    have hRenameEval : ∀ k, aeval (z k) (rename Fin.succ P) = aeval (fun j => z k j.succ) P := by
      intro k
      rw [aeval_rename]
      rfl
    refine ⟨i, hiS, Fin.cons V.card ν, Q * rename Fin.succ P, ?_, ?_, ?_, ?_⟩
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc V.card * ∏ j, ν j ≤ V.card * T.card := Nat.mul_le_mul_left _ hν
        _ = ∑ _w ∈ V, T.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ V, (S.filter fun k => (z k 0).fst = w).card :=
          Finset.sum_le_sum fun w hw => hvMin w hw
        _ = S.card := (Finset.card_eq_sum_card_image _ _).symm
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · have := degreeOf_sq_linear_prod_le (c := c) (V.erase v) 0
        rw [← hQ] at this
        have h0 := degreeOf_mul_le (0 : Fin (c + 1)) Q (rename Fin.succ P)
        rw [degreeOf_rename_succ_zero] at h0
        simp only [↓reduceIte, hW] at this
        simp only [Fin.cons_zero]
        omega
      · have := degreeOf_sq_linear_prod_le (c := c) (V.erase v) j'.succ
        rw [← hQ] at this
        simp only [Fin.succ_ne_zero, ↓reduceIte] at this
        have h0 := degreeOf_mul_le j'.succ Q (rename Fin.succ P)
        rw [degreeOf_rename_succ_succ] at h0
        simp only [Fin.cons_succ]
        have := hIndexWeightEq j'
        omega
    · rw [fst_aeval_eq_aeval_fst, map_mul, ← fst_aeval_eq_aeval_fst, ← fst_aeval_eq_aeval_fst, hAevalQ, hRenameEval]
      refine mul_ne_zero ?_ hfst
      rw [show ∀ (s : Finset R) (f : R → DualNumber R),
          (∏ w ∈ s, f w).fst = ∏ w ∈ s, (f w).fst
        from fun s f => map_prod (TrivSqZeroExt.fstHom R R R) f s]
      refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
      simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_sub, hFstEq,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]
      exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm)
    · intro k hk
      rw [map_mul, hAevalQ, hRenameEval]
      by_cases hkv : (z k 0).fst = v
      · rcases hiso k (Finset.mem_filter.mpr ⟨hk, hkv⟩) with h | h
        · left
          intro j
          refine Fin.cases ?_ (fun j' => h j') j
          rw [hkv, hFstEq]
        · right
          rw [h, mul_zero]
      · right
        have hw : (z k 0).fst ∈ V.erase v :=
          Finset.mem_erase.mpr ⟨hkv, Finset.mem_image_of_mem _ hk⟩
        rw [Finset.prod_eq_zero hw, zero_mul]
        apply sq_eq_zero_of_fst_eq_zero
        simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem dual_number_point_separation : DualNumberPointSeparation := by
  intro R ι _ _ c S z hS
  obtain ⟨i, hi, ν, P, hν, hIndexWeightEq, hfst, hiso⟩ := exists_separating_poly_degree_bound R ι c S z hS
  exact ⟨i, hi, ν, P, hν,
    fun a ha j => (Nat.add_le_add_right (monomial_le_degreeOf j ha) 2).trans (hIndexWeightEq j), hfst, hiso⟩

end ArithmeticCore.V.AtlasAssembly
