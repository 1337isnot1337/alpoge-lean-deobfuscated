/- Reading edition
Defines an extension preorder on Jacobian charts preserving coordinates and
valuation-subring integrality, and iteratively adjoins polynomial values to represent any
finite family of field elements as coordinate quotients.
-/

module

public import P.Vojta.P.PolynomialEncodingAndValuationCover

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2.CertificateExistence

open MvPolynomial Encodable ArithmeticCore.V.Vojta

section Extend

variable {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}

abbrev chartIdxCastSucc (s : ℕ) : Fin a ⊕ Fin n ⊕ Fin s → Fin a ⊕ Fin n ⊕ Fin (s + 1) :=
  Sum.map id (Sum.map id Fin.castSucc)

omit [CharZero K] in
lemma chart_idx_cast_succ_injective (s : ℕ) : Function.Injective (chartIdxCastSucc (a := a) (n := n) s) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.map_injective.2
    ⟨Function.injective_id, Fin.castSucc_injective s⟩⟩

lemma exists_chart_adjoin_poly (C : JacobianChart y n) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ)
    (hf : aeval (Sum.elim y C.x) f ≠ 0) :
    ∃ C' : JacobianChart y n, (∀ i, ∃ i', C'.x i' = C.x i) ∧
      (∃ i', C'.x i' = aeval (Sum.elim y C.x) f) ∧
      ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, C.x i ∈ O) → ∀ i, C'.x i ∈ O := by
  classical
  set e := chartIdxCastSucc (a := a) (n := n) C.s
  set v := aeval (Sum.elim y C.x) f
  let x' : Fin n ⊕ Fin (C.s + 1) → K :=
    Sum.elim (C.x ∘ Sum.inl) (Fin.lastCases v (C.x ∘ Sum.inr))
  have hx' : Sum.elim y x' ∘ e = Sum.elim y C.x := by
    funext i
    rcases i with i | i | i <;> simp [e, x']
  have hRealization : ∀ p : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      aeval (Sum.elim y x') (rename e p) = aeval (Sum.elim y C.x) p := fun p => by
    rw [aeval_rename, hx']
  let ρ' : Fin (C.s + 1) → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (C.s + 1)) ℤ :=
    Fin.lastCases (X (Sum.inr (Sum.inr (Fin.last C.s))) - rename e f) fun i => rename e (C.ρ i)
  have hPolynomialAux2 : ∀ p : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      pderiv (Sum.inr (Sum.inr (Fin.last C.s))) (rename e p) = 0 := by
    intro p
    refine pderiv_eq_zero_of_notMem_vars fun h => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename e p h)
    rcases i with i | i | i <;> simp [e] at hi
  have hDetAux4 : (Matrix.of fun i j : Fin (C.s + 1) => pderiv (Sum.inr (Sum.inr j)) (ρ' i)).det =
      rename e (Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).det := by
    rw [Matrix.det_succ_column _ (Fin.last C.s), Fin.sum_univ_castSucc]
    simp only [Matrix.of_apply, ρ', Fin.lastCases_castSucc, Fin.lastCases_last, hPolynomialAux2,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, map_sub, pderiv_X, Pi.single_eq_same,
      sub_zero, mul_one, Fin.succAbove_last]
    rw [show ((Fin.last C.s : ℕ) + (Fin.last C.s : ℕ)) = 2 * C.s by simp; ring, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      AlgHom.mapMatrix_apply, Matrix.map_apply]
    exact pderiv_rename (R := ℤ) (chart_idx_cast_succ_injective (a := a) (n := n) C.s)
      (Sum.inr (Sum.inr j)) (C.ρ i)
  refine ⟨⟨C.s + 1, x', ρ', rename e C.inv, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rcases i with i | i
    · exact C.ne (Sum.inl i)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [x'] using hf
      · simpa [x'] using C.ne (Sum.inr i)
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ρ', Fin.lastCases_last, map_sub, aeval_X, hRealization]
      simp [x', v]
    · simp only [ρ', Fin.lastCases_castSucc, hRealization]
      exact C.root i
  · rw [hDetAux4, ← map_mul, hRealization]
    exact C.unit
  · rw [eq_top_iff, ← C.top]
    refine IntermediateField.adjoin.mono ℚ _ _ ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨e i, congrFun hx' i⟩
  · intro i
    rcases i with i | i
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i.castSucc, by simp [x']⟩
  · exact ⟨Sum.inr (Fin.last C.s), by simp [x', v]⟩
  · intro O hO hC i
    rcases i with i | i
    · exact hC (Sum.inl i)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · have imported_bound_spec : ∀ i, Sum.elim y C.x i ∈ O := by
          rintro (i | i)
          · exact hO _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
          · exact hC i
        have key : ∀ p : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
            aeval (Sum.elim y C.x) p ∈ O := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C z => simp [intCast_mem]
          | add p q hp hq => rw [map_add]; exact add_mem hp hq
          | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (imported_bound_spec i)
        simpa [x', v] using key f
      · simpa [x'] using hC (Sum.inr i)

end Extend

section Bounds18

variable {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}

def ChartExtends (C C' : JacobianChart y n) : Prop :=
  (∀ i, ∃ i', C'.x i' = C.x i) ∧
    ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, C.x i ∈ O) → ∀ i, C'.x i ∈ O

lemma chart_extends_refl (C : JacobianChart y n) : ChartExtends C C :=
  ⟨fun i => ⟨i, rfl⟩, fun _ _ h => h⟩

lemma ChartExtends.trans {C₁ C₂ C₃ : JacobianChart y n} (h₁ : ChartExtends C₁ C₂)
    (h₂ : ChartExtends C₂ C₃) : ChartExtends C₁ C₃ := by
  refine ⟨fun i => ?_, fun O hO h => h₂.2 O hO (h₁.2 O hO h)⟩
  obtain ⟨i', hi'⟩ := h₁.1 i
  obtain ⟨i'', hi''⟩ := h₂.1 i'
  exact ⟨i'', hi''.trans hi'⟩

lemma ChartExtends.exists_aeval_eq {C C' : JacobianChart y n} (h : ChartExtends C C')
    (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ) :
    ∃ f' : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C'.s) ℤ,
      aeval (Sum.elim y C'.x) f' = aeval (Sum.elim y C.x) f := by
  choose σ hσ using h.1
  refine ⟨rename (Sum.map id σ) f, ?_⟩
  have : Sum.elim y C'.x ∘ Sum.map id σ = Sum.elim y C.x := by
    funext i
    rcases i with i | i
    · rfl
    · exact hσ i
  rw [aeval_rename, this]

lemma exists_extend_adjoin_poly (C : JacobianChart y n) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ)
    (hf : aeval (Sum.elim y C.x) f ≠ 0) :
    ∃ C' : JacobianChart y n, ChartExtends C C' ∧ ∃ i', C'.x i' = aeval (Sum.elim y C.x) f := by
  obtain ⟨C', h1, h2, h3⟩ := exists_chart_adjoin_poly C f hf
  exact ⟨C', ⟨h1, h3⟩, h2⟩

lemma exists_extend_represent_elem (C : JacobianChart y n) (ω : K) :
    ∃ C' : JacobianChart y n, ChartExtends C C' ∧ ∃ i j k, C'.x j * ω = C'.x i - C'.x k := by
  have hω : ω ∈ gen (Sum.elim y C.x) := C.top ▸ IntermediateField.mem_top
  obtain ⟨s, r, hs, hsr⟩ := exists_int_matrix_multiple (Sum.elim y C.x) hω
  obtain ⟨c, hc, hrcCast⟩ : ∃ c : ℤ, (c : K) ≠ 0 ∧ aeval (Sum.elim y C.x) r + c ≠ 0 := by
    by_cases h : aeval (Sum.elim y C.x) r + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => ?_⟩
      have : (2 : K) = 1 := by
        push_cast at h2
        linear_combination h2 - h
      norm_num at this
    · exact ⟨1, by norm_num, by push_cast; exact h⟩
  have hrc : aeval (Sum.elim y C.x) (r + MvPolynomial.C c) ≠ 0 := by simpa using hrcCast
  obtain ⟨C₁, h₁, i₁, hi₁⟩ := exists_extend_adjoin_poly C s hs
  obtain ⟨f₂, hf₂⟩ := h₁.exists_aeval_eq (r + MvPolynomial.C c)
  obtain ⟨C₂, h₂, i₂, hi₂⟩ := exists_extend_adjoin_poly C₁ f₂ (by rw [hf₂]; exact hrc)
  obtain ⟨C₃, h₃, i₃, hi₃⟩ := exists_extend_adjoin_poly C₂ (MvPolynomial.C c) (by simpa using hc)
  obtain ⟨j, hj⟩ := (h₂.trans h₃).1 i₁
  obtain ⟨i, hi⟩ := h₃.1 i₂
  refine ⟨C₃, h₁.trans (h₂.trans h₃), i, j, i₃, ?_⟩
  rw [hj, hi, hi₁, hi₂, hi₃, hf₂, hsr]
  simp

lemma exists_extend_represent_family (C : JacobianChart y n) {T : ℕ} (w : Fin T → K) :
    ∃ C' : JacobianChart y n, ChartExtends C C' ∧
      ∀ t, ∃ i j k, C'.x j * w t = C'.x i - C'.x k := by
  induction T with
  | zero => exact ⟨C, chart_extends_refl C, fun t => t.elim0⟩
  | succ T ih =>
    obtain ⟨C₁, h₁, ht₁⟩ := ih (w ∘ Fin.castSucc)
    obtain ⟨C₂, h₂, i, j, k, hIndicesSpec⟩ := exists_extend_represent_elem C₁ (w (Fin.last T))
    refine ⟨C₂, h₁.trans h₂, fun t => ?_⟩
    refine Fin.lastCases ⟨i, j, k, hIndicesSpec⟩ (fun t => ?_) t
    obtain ⟨i₀, j₀, k₀, h₀⟩ := ht₁ t
    obtain ⟨i', hi'⟩ := h₂.1 i₀
    obtain ⟨j', hj'⟩ := h₂.1 j₀
    obtain ⟨k', hk'⟩ := h₂.1 k₀
    exact ⟨i', j', k', by rw [hi', hj', hk']; exact h₀⟩

end Bounds18

end ArithmeticCore.V.SchemeSetting2.CertificateExistence
