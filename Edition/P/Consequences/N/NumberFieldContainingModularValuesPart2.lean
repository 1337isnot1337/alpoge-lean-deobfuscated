/- Reading edition
Builds a number field extension containing a p-th root of unity, j-values at CM points
fixed by a degree-l matrix, and scaled Fricke function values, using algebraicity and
SL2(ℤ) reduction identities.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma exists_number_field_containing_algebraics {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (S : Finset ℂ) (hS : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ ∀ s ∈ S, ∃ x : M, ιM x = s := by
  classical
  set P : Polynomial ℚ := ∏ s ∈ S, minpoly ℚ s with hPEq
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s hs => minpoly.ne_zero (hS s hs).isIntegral
  set q : Polynomial L := P.map (algebraMap ℚ L) with hqDef2
  let : Algebra L ℂ := ι.toAlgebra
  have : NumberField q.SplittingField := NumberField.of_module_finite L q.SplittingField
  have : Algebra.IsAlgebraic L q.SplittingField := Algebra.IsAlgebraic.of_finite _ _
  let f : q.SplittingField →ₐ[L] ℂ := IsAlgClosed.lift
  refine ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, f.toRingHom, ?_,
    fun s hs => ?_⟩
  · ext x
    exact f.commutes x
  · have hNonzero : q.map (algebraMap L q.SplittingField) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.map_ne_zero hP)
    obtain ⟨x, hx⟩ := (Polynomial.SplittingField.splits q).mem_range_of_isRoot hNonzero (i := f.toRingHom)
      (x := s) (by
        have key : (f.toRingHom.comp (algebraMap L q.SplittingField)).comp (algebraMap ℚ L) =
            algebraMap ℚ ℂ := RingHom.ext_rat _ _
        change Polynomial.eval s (Polynomial.map f.toRingHom (Polynomial.map
          (algebraMap L q.SplittingField) (P.map (algebraMap ℚ L)))) = 0
        rw [Polynomial.map_map, Polynomial.map_map, key, Polynomial.eval_map,
          ← Polynomial.aeval_def, hPEq, map_prod]
        exact Finset.prod_eq_zero hs (minpoly.aeval ℚ s))
    exact ⟨x, hx⟩

private lemma rootOfUnity_isAlgebraic (p : ℕ) [Fact p.Prime] : IsAlgebraic ℚ (rootOfUnity p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private lemma cyclotomic_integers_algebraic (p : ℕ) [Fact p.Prime] :
    ∀ x ∈ cyclotomicIntegers p, x ∈ algebraicClosure ℚ ℂ := by
  intro x hx
  have hζ : IsAlgebraic ℚ ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) := rootOfUnity_isAlgebraic p
  have hle : cyclotomicIntegers p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [cyclotomicIntegers, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 hζ
  exact hle hx

private lemma sl2_reduction_mulVec_mul {p : ℕ} (g h : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec v) =
      ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  have := (Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))).symm
  simpa using this

private lemma sl2_reduction_mulVec_inv_right {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : g.1 * (g⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, g.2, one_smul]
  rw [sl2_reduction_mulVec_mul]
  change ((g.1 * (g⁻¹).1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma sl2_reduction_mulVec_inv_left {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : (g⁻¹).1 * g.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, g.2, one_smul]
  rw [sl2_reduction_mulVec_mul]
  change (((g⁻¹).1 * g.1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma scaled_fricke_value_algebraic (hT : KroneckerFrickeInputs) (p : ℕ) [Fact p.Prime] (k : Fin 3)
    (v : Fin 2 → ZMod p) (hWitness : v ≠ 0) (τ : ℍ) (hj : IsAlgebraic ℚ (modularJ τ)) :
    IsAlgebraic ℚ ((frickeScale k p : ℂ) * frickeFunction k p v τ) := by
  classical
  set E := algebraicClosure ℚ ℂ
  let ι' := {w : Fin 2 → ZMod p // w ≠ 0}
  let F : ι' → ℍ → ℂ := fun i σ => (frickeScale k p : ℂ) * frickeFunction k p i.1 σ
  have hExp := fun i : ι' => hT.frickeExpansion k p i.1 i.2
  choose β hBetaMem10 hFamily22 using hExp
  let c : ι' → ℕ → E := fun i n => ⟨β i n, cyclotomic_integers_algebraic p _ (hBetaMem10 i n)⟩
  have hact : ∀ (g : SL(2, ℤ)) (w : Fin 2 → ZMod p), w ≠ 0 →
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec w ≠ 0 := by
    intro g w hw h0
    apply hw
    rw [← sl2_reduction_mulVec_inv_left g w, h0, Matrix.mulVec_zero]
  have hRewrite2 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι', ∀ i (σ : ℍ), F i (γ • σ) = F (e i) σ := by
    intro γ
    refine ⟨⟨fun i => ⟨((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩,
      fun i => ⟨(γ.1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩, fun i => ?_,
      fun i => ?_⟩, fun i σ => ?_⟩
    · ext1
      exact sl2_reduction_mulVec_inv_right γ i.1
    · ext1
      exact sl2_reduction_mulVec_inv_left γ i.1
    · simp only [F, Equiv.coe_fn_mk]
      rw [← hT.frickeInvariant k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1) σ,
        sl2_reduction_mulVec_inv_right]
  have hsum : ∀ i (σ : ℍ), HasSum (fun n => algebraMap E ℂ (c i n) *
      Function.Periodic.qParam p σ ^ n) (Function.Periodic.qParam p σ ^ p * F i σ) :=
    fun i σ => (hFamily22 i).2 σ
  have hesymm : ∀ n, (Finset.univ.val.map fun i => F i τ).esymm n ∈ E := by
    intro n
    obtain ⟨P, -, -, hP⟩ := hT.symmetricFunctions E ⊤ ι' F p p c (Fact.out : p.Prime).pos hRewrite2
      (fun _ _ => Submodule.mem_top) hsum n
    rw [hP τ]
    have hjBound : modularJ τ = algebraMap E ℂ ⟨modularJ τ, mem_algebraicClosure_iff.2 hj⟩ := rfl
    rw [hjBound, Polynomial.aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  set s := Finset.univ.val.map fun i => F i τ
  set Q := (s.map fun t => Polynomial.X - Polynomial.C t).prod
  have hQLifts : Q ∈ Polynomial.lifts (algebraMap E ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hn]
      exact ⟨⟨(-1) ^ (Multiset.card s - n) * s.esymm (Multiset.card s - n),
        mul_mem (pow_mem (neg_mem (one_mem E)) (Multiset.card s - n)) (hesymm _)⟩, rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q', hQ'⟩ := Polynomial.mem_lifts Q |>.1 hQLifts
  have hy : F ⟨v, hWitness⟩ τ ∈ Q.roots := by
    rw [Polynomial.roots_multiset_prod_X_sub_C]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  obtain ⟨hQNonneg, hRoot5⟩ := Polynomial.mem_roots'.1 hy
  have halg : IsAlgebraic E (F ⟨v, hWitness⟩ τ) := by
    refine ⟨Q', fun h => hQNonneg ?_, ?_⟩
    · rw [← hQ', h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ']
      exact hRoot5
  exact halg.restrictScalars ℚ

private lemma exists_hecke_rep_of_fixed_point {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ} {l : ℕ}
    (hl : 0 < l) (hDetAux4 : A.det = l) (hA : IsMobiusTransform A τ₀ τ₀) :
    ∃ x ∈ heckeRepresentatives l, ∃ g : SL(2, ℤ),
      ((g • τ₀ : ℍ) : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
  obtain ⟨-, hfix⟩ := hA
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdet' : a * d - b * c = l := by rw [← hDetAux4, Matrix.det_fin_two]
  set hStepAux5 : ℤ := (Int.gcd a c : ℤ) with hg0
  have hGcdNeZero : hStepAux5 ≠ 0 := by
    intro h
    have h' : Int.gcd a c = 0 := by omega
    obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.1 h'
    rw [ha, hc] at hdet'
    simp at hdet'
    omega
  have hGcdPos : 0 < hStepAux5 := lt_of_le_of_ne (by positivity) (Ne.symm hGcdNeZero)
  obtain ⟨α, hα⟩ : hStepAux5 ∣ a := Int.gcd_dvd_left ..
  obtain ⟨gamma10, hγ⟩ : hStepAux5 ∣ c := Int.gcd_dvd_right ..
  set s := Int.gcdA a c
  set t' := Int.gcdB a c
  have hBezout : hStepAux5 = a * s + c * t' := Int.gcd_eq_gcd_ab a c
  have hunit : α * s + gamma10 * t' = 1 := by
    apply mul_left_cancel₀ hGcdNeZero
    linear_combination -hBezout - s * hα - t' * hγ
  set e := α * d - b * gamma10
  have hle : (l : ℤ) = hStepAux5 * e := by rw [← hdet', hα, hγ]; ring
  have hePos : 0 < e := by
    have : (0 : ℤ) < hStepAux5 * e := by rw [← hle]; exact_mod_cast hl
    exact pos_of_mul_pos_right this hGcdPos.le
  set m := s * b + t' * d
  set t := -(m / e)
  set r := m % e
  have hr : r = m + t * e := by rw [show r = m % e from rfl, Int.emod_def]; ring
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hePos.ne'
  have hTailBound : r < e := Int.emod_lt_of_pos _ hePos
  let g : SL(2, ℤ) := ⟨!![s - t * gamma10, t' + t * α; -gamma10, α], by
    rw [Matrix.det_fin_two_of]; linear_combination hunit⟩
  have heN : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg hePos.le
  have hrN : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmul : Int.gcd a c * e.toNat = l := by
    have : ((Int.gcd a c * e.toNat : ℕ) : ℤ) = l := by
      push_cast
      rw [heN, hle]
    exact_mod_cast this
  refine ⟨(Int.gcd a c, r.toNat, e.toNat), ?_, g, ?_⟩
  · have h1 : Int.gcd a c ≤ l := Nat.le_of_dvd hl ⟨_, hmul.symm⟩
    have h2 : e.toNat ≤ l := Nat.le_of_dvd hl ⟨_, by rw [mul_comm] at hmul; exact hmul.symm⟩
    have h3 : r.toNat < e.toNat := by omega
    simp only [heckeRepresentatives, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hmul, h3⟩
  · rw [coe_specialLinearGroup_apply]
    have hAlphaEq5 : (a : ℂ) = hStepAux5 * α := by exact_mod_cast hα
    have hGammaCast2 : (c : ℂ) = hStepAux5 * gamma10 := by exact_mod_cast hγ
    have hBezoutCast : (hStepAux5 : ℂ) = a * s + c * t' := by exact_mod_cast hBezout
    have hRankAux3 : (r : ℂ) = (s * b + t' * d : ℤ) + t * (α * d - b * gamma10 : ℤ) := by exact_mod_cast hr
    have hUnitCast2 : (α : ℂ) * s + gamma10 * t' = 1 := by exact_mod_cast hunit
    have heC : ((e.toNat : ℕ) : ℂ) = (α * d - b * gamma10 : ℤ) := by
      rw [← Int.cast_natCast, heN]
    have hNatCast3 : ((r.toNat : ℕ) : ℂ) = (r : ℂ) := by rw [← Int.cast_natCast, hrN]
    have hgAux6 : ((Int.gcd a c : ℕ) : ℂ) = (hStepAux5 : ℂ) := by rw [hg0, Int.cast_natCast]
    have hFixedEq2 : (a : ℂ) * τ₀ + b = (c * τ₀ + d) * τ₀ := hfix
    simp only [g, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [heC, hNatCast3, hgAux6, hRankAux3]
    push_cast
    have hDetFactor : ((α : ℂ) * d - b * gamma10) = (c * τ₀ + d) * (-gamma10 * τ₀ + α) := by
      linear_combination (-(gamma10 : ℂ)) * hFixedEq2 + (τ₀ : ℂ) * gamma10 * hAlphaEq5 - (τ₀ : ℂ) * α * hGammaCast2
    have heCast : (e : ℂ) = α * d - b * gamma10 := by simp only [e]; push_cast; ring
    have heBound2 : (e : ℂ) ≠ 0 := by exact_mod_cast hePos.ne'
    have hden : (-(gamma10 : ℂ)) * τ₀ + α ≠ 0 := by
      intro h0
      apply heBound2
      rw [heCast, hDetFactor, h0, mul_zero]
    have hDetNeZero14 : ((α : ℂ) * d - b * gamma10) ≠ 0 := by rw [← heCast]; exact heBound2
    rw [div_eq_div_iff hden hDetNeZero14]
    have hProductEq8 : (hStepAux5 : ℂ) * τ₀ + ((s * b + t' * d) + t * (α * d - b * gamma10)) =
        (c * τ₀ + d) * ((s - t * gamma10) * τ₀ + (t' + t * α)) := by
      linear_combination (s - t * (gamma10 : ℂ)) * hFixedEq2 + (τ₀ : ℂ) * hBezoutCast + t * τ₀ * gamma10 * hAlphaEq5
        - t * τ₀ * α * hGammaCast2
    linear_combination ((s - t * (gamma10 : ℂ)) * τ₀ + (t' + t * α)) * hDetFactor - (-(gamma10 : ℂ) * τ₀ + α) * hProductEq8

theorem exists_number_field_containing_cm_values (hT : KroneckerFrickeInputs) {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ (∃ z : M, ιM z = rootOfUnity p) ∧
      ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l →
        IsMobiusTransform A τ₀ τ₀ → (∃ x : M, ιM x = modularJ τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
          ∃ x : M, ιM x = frickeScale k p * frickeFunction k p v τ₀ := by
  classical
  obtain ⟨F, -, hDiagBound, -, hDiagSpec⟩ := hT.diagonalPolynomial l hl
  have hF0 : F.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int]
    intro h
    rw [h, Polynomial.leadingCoeff_zero] at hDiagBound
    exact absurd hDiagBound (by norm_num)
  set Frame2 := (F.map (Int.castRingHom ℂ)).roots.toFinset
  have hAlgebraic24 : ∀ z ∈ Frame2, IsAlgebraic ℚ z := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot] at hz
    have hDataZ : IsAlgebraic ℤ z := by
      refine ⟨F, fun h => hF0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]
      exact hz
    exact hDataZ.extendScalars (algebraMap ℤ ℚ).injective_int
  have hj : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → IsMobiusTransform A τ₀ τ₀ →
      modularJ τ₀ ∈ Frame2 := by
    intro τ₀ A hDetAux4 hA
    obtain ⟨x₀, hx₀, g, hg⟩ := exists_hecke_rep_of_fixed_point hl.pos hDetAux4 hA
    let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * τ₀ + x.2.1) / x.2.2)
    have hPoint4 : ∀ x ∈ heckeRepresentatives l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
      intro x hx
      simp only [heckeRepresentatives, Finset.mem_filter] at hx
      have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by
        rw [h, zero_mul] at hx; exact hl.ne_zero hx.2.1.symm
      have hd : 0 < x.2.2 := by omega
      have hMapAux4 : 0 < ((x.1 * τ₀ + x.2.1) / x.2.2 : ℂ).im := by
        rw [Complex.div_natCast_im]
        simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero, coe_im]
        positivity
      simp only [pt, ofComplex_apply_of_im_pos hMapAux4]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot, hDiagSpec τ₀ pt hPoint4]
    refine Finset.prod_eq_zero hx₀ ?_
    have : pt x₀ = g • τ₀ := UpperHalfPlane.ext (by rw [hPoint4 x₀ hx₀, hg])
    rw [this, sub_eq_zero]
    exact (hT.hReduction7.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩
  choose τr hrAux7 using hT.hReduction7.1
  set W : Finset ℂ := ((Frame2 ×ˢ (Finset.univ : Finset (Fin 3 × (Fin 2 → ZMod p)))).filter
    (fun t => t.2.2 ≠ 0)).image
      (fun t => (frickeScale t.2.1 p : ℂ) * frickeFunction t.2.1 p t.2.2 (τr t.1))
  have hGeneratorsAlg : ∀ z ∈ W, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨htLower, hSq⟩ := Finset.mem_filter.1 ht
    refine scaled_fricke_value_algebraic hT p t.2.1 t.2.2 hSq _ ?_
    rw [hrAux7]
    exact hAlgebraic24 _ (Finset.mem_product.1 htLower).1
  obtain ⟨M, hM, hMAux6, hLocAux, ιM, hCardLt, hS⟩ := exists_number_field_containing_algebraics ι
    (insert (rootOfUnity p) (Frame2 ∪ W)) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact rootOfUnity_isAlgebraic p
    rcases Finset.mem_union.1 hz with hz | hz
    · exact hAlgebraic24 z hz
    · exact hGeneratorsAlg z hz)
  refine ⟨M, hM, hMAux6, hLocAux, ιM, hCardLt, hS _ (Finset.mem_insert_self _ _),
    fun τ₀ A hDetAux4 hA => ⟨hS _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (hj τ₀ A hDetAux4 hA))), fun k v hWitness => hS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ ?_))⟩⟩
  obtain ⟨g, hg⟩ := (hT.hReduction7.2 (τr (modularJ τ₀)) τ₀).1 (hrAux7 _)
  have hNonzero : ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
    intro h0
    apply hWitness
    rw [← sl2_reduction_mulVec_inv_right g v, h0, Matrix.mulVec_zero]
  refine Finset.mem_image.2 ⟨(modularJ τ₀, k, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj τ₀ A hDetAux4 hA, Finset.mem_univ _⟩, hNonzero⟩, ?_⟩
  simp only
  rw [← hT.frickeInvariant k p g (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) (τr (modularJ τ₀)),
    sl2_reduction_mulVec_inv_right, hg]

end ArithmeticResults
