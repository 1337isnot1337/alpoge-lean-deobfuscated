/- Reading edition
Clears denominators of polynomials over a generated subring, applies a chain rule for
partial derivatives of evaluated polynomials, and deduces integrality of chart coordinates
when the inverse Jacobian determinant lies in a valuation ring.
-/

module

public import P.Vojta.J.JacobianAtlasExistenceReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial ArithmeticCore.V.Vojta

private lemma aeval_int_mem_gen {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K)
    (P : MvPolynomial (Fin a) ℤ) : aeval y P ∈ gen y := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp =>
    simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)

private lemma exists_denominator_mul_mem {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) {c : K}
    (hc : c ∈ gen y) :
    ∃ P D : MvPolynomial (Fin a) ℤ, aeval y D ≠ 0 ∧ aeval y P = aeval y D * c := by
  change c ∈ IntermediateField.adjoin ℚ (Set.range y) at hc
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, by simp, by simp⟩
  | algebraMap q =>
    have hd : ((q.den : ℤ) : K) ≠ 0 := by exact_mod_cast q.den_nz
    refine ⟨C q.num, C (q.den : ℤ), by simp, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast at hd ⊢
    field_simp
  | add x z hx hz ihx ihz =>
    obtain ⟨P₁, D₁, h₁, e₁⟩ := ihx
    obtain ⟨P₂, D₂, h₂, e₂⟩ := ihz
    refine ⟨P₁ * D₂ + P₂ * D₁, D₁ * D₂, by simp [h₁, h₂], ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | inv x hx ih =>
    obtain ⟨P, D, h, e⟩ := ih
    by_cases hx0 : x = 0
    · exact ⟨0, 1, by simp, by simp [hx0]⟩
    · refine ⟨D, P, ?_, ?_⟩
      · rw [e]
        exact mul_ne_zero h hx0
      · rw [e]
        field_simp
  | mul x z hx hz ihx ihz =>
    obtain ⟨P₁, D₁, h₁, e₁⟩ := ihx
    obtain ⟨P₂, D₂, h₂, e₂⟩ := ihz
    refine ⟨P₁ * P₂, D₁ * D₂, by simp [h₁, h₂], ?_⟩
    simp only [map_mul, e₁, e₂]
    ring

private lemma exists_cleared_denominator_poly {K : Type} [Field K] [CharZero K] {a N : ℕ} (y : Fin a → K)
    (p : MvPolynomial (Fin N) (gen y)) :
    ∃ (D : MvPolynomial (Fin a) ℤ) (G : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ)),
      aeval y D ≠ 0 ∧
        map (aeval y).toRingHom G = C (aeval y D) * map (algebraMap (gen y) K) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    obtain ⟨P, D, hD, e⟩ := exists_denominator_mul_mem y c.2
    refine ⟨D, monomial u P, hD, ?_⟩
    rw [map_monomial, map_monomial, C_mul_monomial]
    exact congrArg _ e
  | add p q hp hq =>
    obtain ⟨D₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨D₂, G₂, h₂, e₂⟩ := hq
    refine ⟨D₁ * D₂, C D₂ * G₁ + C D₁ * G₂, by simp [h₁, h₂], ?_⟩
    simp only [map_add, map_mul, map_C, e₁, e₂]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

private lemma pderiv_eval2Hom_chain {R V ι : Type} [CommRing R] [Fintype ι]
    (f : R →+* MvPolynomial V ℤ) (ξ : ι → MvPolynomial V ℤ) (z : V)
    (hz : ∀ r, pderiv z (f r) = 0) (p : MvPolynomial ι R) :
    pderiv z (eval₂Hom f ξ p) = ∑ j, eval₂Hom f ξ (pderiv j p) * pderiv z (ξ j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [hz]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h1 : ∀ i, pderiv i (p * X j) =
        p * Pi.single (M := fun _ => MvPolynomial ι R) i 1 j + X j * pderiv i p := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
    simp only [h1, map_mul, map_add, eval₂Hom_X', Derivation.leibniz, smul_eq_mul, hp, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, apply_ite (eval₂Hom f ξ), map_zero,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.mul_sum]
    ring_nf

private lemma pderiv_rename_inl_inr {α β : Type} (z : β) (r : MvPolynomial α ℤ) :
    pderiv (Sum.inr z) (rename (Sum.inl : α → α ⊕ β) r) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename Sum.inl r h
  simp at this

theorem jacobian_inverse_integral : JacobianChartOfNonzeroMinor := by
  classical
  intro K _ _ a n N y x htop g e hg hΔ
  choose D G hD hG using fun i => exists_cleared_denominator_poly y (g i)
  set φ : MvPolynomial (Fin a) ℤ →+* K := (aeval y).toRingHom with hφ
  set ψ : (gen y) →+* K := algebraMap (gen y) K with hψ
  set Dc : MvPolynomial (Fin a) ℤ := ∏ i, D i with hDAux2
  have hMapDcNeZero : φ Dc ≠ 0 := by
    rw [hDAux2, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hD i
  set Gc : Fin (N - n) → MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) :=
    fun k => C (∏ j ∈ Finset.univ.erase k, D j) * G k with hMapDef6
  have hGAux : ∀ k, map φ (Gc k) = C (φ Dc) * map ψ (g k) := by
    intro k
    simp only [hMapDef6, map_mul, map_C]
    rw [hG k, ← mul_assoc, ← C_mul]
    congr 2
    rw [hDAux2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), map_mul]
    rfl
  set ev : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) →+* K := eval₂Hom φ x with hXDoublePrimeDef
  have hRealization : ∀ q, ev q = eval x (map φ q) := fun q => (eval_map _ _ _).symm
  have haevalEq : ∀ q : MvPolynomial (Fin N) (gen y), aeval x q = eval x (map ψ q) := by
    intro q
    rw [aeval_def, eval_map]
  have hentry : ∀ k l, ev (pderiv (e l) (Gc k)) = φ Dc * aeval x (pderiv (e l) (g k)) := by
    intro k l
    rw [hRealization, ← pderiv_map, hGAux, pderiv_C_mul, pderiv_map, map_mul, eval_C, haevalEq]
  have hVal2 : ∀ k, ev (Gc k) = 0 := by
    intro k
    rw [hRealization, hGAux, map_mul, eval_C, ← haevalEq, hg k, mul_zero]
  set derivativePoly := (Matrix.of fun k l => pderiv (e l) (Gc k)).det with hFormAux
  set δ := ev derivativePoly with hDeltaDef
  have hδ : δ = φ Dc ^ (N - n) * aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det := by
    rw [hDeltaDef, hFormAux, RingHom.map_det, AlgHom.map_det]
    have : ev.mapMatrix (Matrix.of fun k l => pderiv (e l) (Gc k)) =
        φ Dc • (aeval x).mapMatrix (Matrix.of fun i j => pderiv (e j) (g i)) := by
      ext k l
      simp [hentry]
    rw [this, Matrix.det_smul, Fintype.card_fin]
  have hDeltaNonneg : δ ≠ 0 := by
    rw [hδ]
    exact mul_ne_zero (pow_ne_zero _ hMapDcNeZero) hΔ
  set matrixCentralizer : Fin N → ℤ := fun j => if x j = 0 then 1 else 0 with hcz
  set x' : Fin N → K := fun j => x j + matrixCentralizer j with hXPrimeEq
  have hxPrimePos : ∀ j, x' j ≠ 0 := by
    intro j
    by_cases h : x j = 0 <;> simp [hXPrimeEq, hcz, h]
  have hcard : Fintype.card {j : Fin N // j ∉ Set.range e} ≤ n := by
    have hinj : Function.Injective
        (Sum.elim (fun j : {j : Fin N // j ∉ Set.range e} => j.1) e) :=
      Function.Injective.sumElim Subtype.val_injective e.injective
        (fun j l h => j.2 ⟨l, h.symm⟩)
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (hcard.trans (Fintype.card_fin n).symm.le)
  set ξ : Fin N → Fin n ⊕ Fin (N - n + 1) := fun j =>
    if h : j ∈ Set.range e then Sum.inr (Fin.succ (Classical.choose h)) else Sum.inl (ι ⟨j, h⟩)
    with hXiDef
  have hXi11 : ∀ l, ξ (e l) = Sum.inr l.succ := by
    intro l
    have h : e l ∈ Set.range e := ⟨l, rfl⟩
    simp only [hXiDef, h, ↓reduceDIte, Sum.inr.injEq, Fin.succ_inj]
    exact e.injective (Classical.choose_spec h)
  have hξ : ∀ j l, ξ j = Sum.inr l.succ → j = e l := by
    intro j l hj
    by_cases h : j ∈ Set.range e
    · simp only [hXiDef, h, ↓reduceDIte, Sum.inr.injEq, Fin.succ_inj] at hj
      rw [← hj]
      exact (Classical.choose_spec h).symm
    · simp only [hXiDef, h, ↓reduceDIte, reduceCtorEq] at hj
  have hXiNeZero : ∀ j, ξ j ≠ Sum.inr 0 := by
    intro j
    by_cases h : j ∈ Set.range e
    · simp only [hXiDef, h, ↓reduceDIte, ne_eq, Sum.inr.injEq]
      exact Fin.succ_ne_zero _
    · simp only [hXiDef, h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]
  set u : Fin n → K := Function.extend (fun j : {j : Fin N // j ∉ Set.range e} => ι j)
    (fun j => x' j.1) (fun _ => 1) with huEq
  set X'' : Fin n ⊕ Fin (N - n + 1) → K :=
    Sum.elim u (Fin.cons δ⁻¹ (fun l => x' (e l)) : Fin (N - n + 1) → K) with hInvDeltaDef
  have hXRep2 : ∀ j, X'' (ξ j) = x' j := by
    intro j
    by_cases h : j ∈ Set.range e
    · obtain ⟨l, rfl⟩ := h
      rw [hXi11]
      simp [hInvDeltaDef]
    · simp only [hXiDef, h, ↓reduceDIte, hInvDeltaDef, Sum.elim_inl, huEq]
      exact ι.injective.extend_apply _ _ ⟨j, h⟩
  set Ψ : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) →+*
      MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (N - n + 1)) ℤ :=
    eval₂Hom (rename Sum.inl).toRingHom (fun j => X (Sum.inr (ξ j)) - C (matrixCentralizer j)) with hPsiDef2
  set v : Fin a ⊕ Fin n ⊕ Fin (N - n + 1) → K := Sum.elim y X'' with hvDef
  have hEvalAux24 : ∀ q, aeval v (Ψ q) = ev q := by
    intro q
    have : (aeval v).toRingHom.comp Ψ = ev := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [hPsiDef2, hXDoublePrimeDef, hφ, aeval_rename, hvDef]
      · intro j
        simp [hPsiDef2, hXDoublePrimeDef, hvDef, hXRep2, hXPrimeEq]
    exact RingHom.congr_fun this q
  have hPsiRegular : ∀ (z : Fin (N - n + 1)) q, pderiv (Sum.inr (Sum.inr z)) (Ψ q) =
      ∑ j, Ψ (pderiv j q) * (if ξ j = Sum.inr z then 1 else 0) := by
    intro z q
    rw [hPsiDef2, pderiv_eval2Hom_chain _ _ _ (fun r => pderiv_rename_inl_inr _ r)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp [pderiv_X, Pi.single_apply]
  have hPsiPderivZero : ∀ q, pderiv (Sum.inr (Sum.inr 0)) (Ψ q) = 0 := by
    intro q
    rw [hPsiRegular]
    simp [hXiNeZero]
  have hPsiPderivSucc : ∀ l q, pderiv (Sum.inr (Sum.inr l.succ)) (Ψ q) = Ψ (pderiv (e l) q) := by
    intro l q
    rw [hPsiRegular, Finset.sum_eq_single (e l)]
    · simp [hXi11]
    · intro j _ hj
      have hNonzero : ¬ ξ j = Sum.inr l.succ := fun h => hj (hξ j l h)
      simp [hNonzero]
    · simp
  set ρ : Fin (N - n + 1) → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (N - n + 1)) ℤ :=
    Fin.cons (X (Sum.inr (Sum.inr 0)) * Ψ derivativePoly - 1) (fun k => Ψ (Gc k)) with hRhoDef
  have hvw : v (Sum.inr (Sum.inr 0)) = δ⁻¹ := by simp [hvDef, hInvDeltaDef]
  have hRoot5 : ∀ i, aeval v (ρ i) = 0 := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [hRhoDef, Fin.cons_zero, map_sub, map_mul, aeval_X, map_one, hEvalAux24, hvw]
      rw [← hDeltaDef, inv_mul_cancel₀ hDeltaNonneg, sub_self]
    · simp only [hRhoDef, Fin.cons_succ, hEvalAux24, hVal2]
  set M := Matrix.of fun i j : Fin (N - n + 1) => pderiv (Sum.inr (Sum.inr j)) (ρ i) with hM
  have hDetAux4 : aeval v M.det = δ * δ := by
    rw [AlgHom.map_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol : ∀ k : Fin (N - n), (aeval v).mapMatrix M k.succ 0 = 0 := by
      intro k
      simp [hM, hRhoDef, hPsiPderivZero]
    have hZeroAux : (aeval v).mapMatrix M 0 0 = δ := by
      simp [hM, hRhoDef, Derivation.leibniz, hPsiPderivZero, hEvalAux24, hDeltaDef]
    have hDet3 : (((aeval v).mapMatrix M).submatrix (Fin.succAbove 0) Fin.succ).det = δ := by
      rw [hDeltaDef, hFormAux, RingHom.map_det]
      congr 1
      ext k l
      simp [hM, hRhoDef, hPsiPderivSucc, hEvalAux24]
    simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hZeroAux, hDet3,
      Fin.val_zero, pow_zero, one_mul]
  have hunit : aeval v (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 0)) * M.det) = 1 := by
    rw [map_mul, hDetAux4, map_mul, aeval_X, hvw]
    field_simp
  have hWeightSpan : gen (Sum.elim y X'') = ⊤ := by
    rw [eq_top_iff, ← htop]
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨i, rfl⟩
    rcases i with i | j
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · have h1 : X'' (ξ j) ∈ gen (Sum.elim y X'') :=
        IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr (ξ j), rfl⟩
      rw [hXRep2] at h1
      have h2 := sub_mem h1 (intCast_mem (gen (Sum.elim y X'')) (matrixCentralizer j))
      simpa [hXPrimeEq] using h2
  have hNonzero : ∀ i, X'' i ≠ 0 := by
    rintro (i | z)
    · simp only [hInvDeltaDef, Sum.elim_inl, huEq]
      by_cases h : ∃ j, ι j = i
      · obtain ⟨j, rfl⟩ := h
        rw [ι.injective.extend_apply]
        exact hxPrimePos _
      · rw [Function.extend_apply' _ _ _ h]
        exact one_ne_zero
    · refine Fin.cases ?_ (fun l => ?_) z
      · simp [hInvDeltaDef, hDeltaNonneg]
      · simp [hInvDeltaDef, hxPrimePos]
  refine ⟨⟨N - n + 1, X'', ρ, X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 0)), hNonzero, hRoot5,
    hunit, hWeightSpan⟩, ?_⟩
  intro O hY5 hXIntegral hDeltaEval3 i
  change X'' i ∈ O
  have hXPrimeMem6 : ∀ j, x' j ∈ O := fun j => add_mem (hXIntegral j) (intCast_mem O _)
  have hDelta19 : δ⁻¹ ∈ O := by
    rw [hδ, mul_inv, ← inv_pow]
    exact mul_mem (pow_mem (hY5 _ (inv_mem (aeval_int_mem_gen y Dc))) _) hDeltaEval3
  rcases i with i | z
  · simp only [hInvDeltaDef, Sum.elim_inl, huEq]
    by_cases h : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := h
      rw [ι.injective.extend_apply]
      exact hXPrimeMem6 _
    · rw [Function.extend_apply' _ _ _ h]
      exact one_mem O
  · refine Fin.cases ?_ (fun l => ?_) z
    · simpa [hInvDeltaDef] using hDelta19
    · simpa [hInvDeltaDef] using hXPrimeMem6 (e l)

end ArithmeticCore.V.SchemeSetting2
