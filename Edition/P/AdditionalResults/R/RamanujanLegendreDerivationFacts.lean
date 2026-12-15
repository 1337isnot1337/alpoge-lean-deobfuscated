/- Reading edition
Verifies concrete derivation identities for Ramanujan systems, Legendre frames, the Ω-form
and its bracket identity, frame matrix determinant and derivative formulas, and transfers
Ramanujan data to Legendre form with trdeg bounds.
-/

import Mathlib
import P.AdditionalResults.D.DifferentialFrameDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.S.RamanujanLegendreFacts

open ModularFiniteness.S

noncomputable section

theorem derivation_ofNat_eq_zero {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : A)) = 0 := by
  rw [← Nat.cast_ofNat (R := A) (n := n)]
  exact D.map_natCast _

theorem derivation_legendreJ {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (d : Derivation C K K)
    (l : K) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    d (CyclicIsogenyBounds.a l) = -(2 * l - 1) / (2 * l ^ 2 * (l - 1) ^ 2) * d l := by
  have hLSubNe : l - 1 ≠ 0 := sub_ne_zero.2 h1
  simp only [CyclicIsogenyBounds.a, Derivation.leibniz_div, Derivation.map_one_eq_zero, Derivation.leibniz,
    map_sub, derivation_ofNat_eq_zero, smul_eq_mul]
  field_simp
  ring

theorem derivation_one_half {C K : Type} [Field C] [Field K] [Algebra C K] (d : Derivation C K K) :
    d (1 / 2 : K) = 0 := by
  rw [Derivation.leibniz_div, Derivation.map_one_eq_zero, derivation_ofNat_eq_zero]
  simp

theorem ramanujan_root_derivative_holds : ModularFiniteness.S.RamanujanRootDerivative := by
  intro C F _ _ _ _ D t P Q R e hQR hP hQ hR he
  have hd := congrArg D he
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivation_ofNat_eq_zero, map_zero,
    smul_eq_mul, nsmul_eq_mul, hQ, hR] at hd
  have hSqSubNe : e ^ 2 - Q ≠ 0 := by
    intro h0
    apply hQR
    linear_combination (-(Q ^ 2 + Q * e ^ 2 + e ^ 4)) * h0 - (R + e ^ 3) * (he - 3 * e * h0) / 2
  have key : (e ^ 2 - Q) * (D e - D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)) = 0 := by
    linear_combination hd / 3 - D t * (2 * P + 2 * e) * he
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hSqSubNe
  · exact sub_eq_zero.1 h

theorem omega_vanishes_on_frame_holds : ModularFiniteness.S.OmegaVanishesOnFrame := by
  intro C K _ _ _ _ t l s r δ hs ht hss hr
  ext j
  fin_cases j <;> simp only [omega, ht, hss, hr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] <;> field_simp <;> ring

theorem frame_det_half_holds : ModularFiniteness.S.FrameMatrixDetHalf := by
  intro K _ _ t s r hs
  simp [frameMatrix2, Matrix.det_fin_three]
  field_simp
  ring

theorem frame_quadratic_vector_holds : ModularFiniteness.S.FrameMatrixQuadraticVector := by
  intro K _ _ t s r hs
  ext j
  fin_cases j <;> simp [frameApply, frameMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem omega_linear_holds : ModularFiniteness.S.OmegaLinearInDerivation := by
  intro C K _ _ _ _ t l s r f δ δ'
  ext j
  fin_cases j <;> simp [omega] <;> ring

theorem restrictDerivation_apply2 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) (f : L) : restrictDerivation7 D L lam f = lam (D (f : F)) :=
  rfl

theorem derivation_projection_nonzero_holds : ModularFiniteness.S.DerivationProjectionNonzero := by
  intro C F _ _ _ D hLift27 L ⟨f, hfMem, hf⟩
  constructor
  · obtain ⟨lam, hLamNe⟩ : ∃ lam : Module.Dual L F, lam (D f) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf ((Module.forall_dual_apply_eq_zero_iff L (D f)).1 h)
    refine ⟨lam, fun h0 => hLamNe ?_⟩
    have h1 := congrArg (fun d : Derivation C L L => d ⟨f, hfMem⟩) h0
    simpa [restrictDerivation_apply2] using h1
  · intro g hg
    have hDZero : D (g : F) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff L (D (g : F))).1
      intro lam
      have h1 := hg lam
      rwa [restrictDerivation_apply2] at h1
    obtain ⟨c, hc⟩ := hLift27 g hDZero
    exact ⟨c, Subtype.ext hc⟩

theorem adMatrix_eq {R : Type} [CommRing R] (p : Fin 3 → R) :
    adMatrix p = !![-p 1, p 0, 0; -2 * p 2, 0, 2 * p 0; 0, -p 2, p 1] := by
  ext j m
  fin_cases j <;> fin_cases m <;> simp [adMatrix, monoElt, Pi.single_apply]

theorem omega_bracket_identity_holds : ModularFiniteness.S.OmegaBracketIdentity := by
  intro C K _ _ _ _ t l s r δ δ' hs hNeZero34 hNeOne2
  have hLogProdQ : l - 1 ≠ 0 := sub_ne_zero.2 hNeOne2
  have ha := derivation_legendreJ δ l hNeZero34 hNeOne2
  have ha' := derivation_legendreJ δ' l hNeZero34 hNeOne2
  ext j
  fin_cases j <;> simp [omega, monoElt, Derivation.commutator_apply] <;>
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_ofNat_eq_zero, derivation_one_half,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, ha, ha'] <;>
    simp only [CyclicIsogenyBounds.a] <;> field_simp <;> ring

theorem frame_derivation_formula_holds : ModularFiniteness.S.FrameMatrixDerivationFormula := by
  intro C K _ _ _ _ t l s r δ hs hNeZero34 hNeOne2
  have hLogProdQ : l - 1 ≠ 0 := sub_ne_zero.2 hNeOne2
  rw [adMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameMatrix2, CyclicIsogenyBounds.M.legendreConnectionMatrix, CyclicIsogenyBounds.M.connectionMatrix, omega, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_ofNat_eq_zero, derivation_one_half,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]) <;>
    (try simp only [CyclicIsogenyBounds.a]) <;> (try field_simp) <;> ring

theorem legendre_form_from_ramanujan_holds : ModularFiniteness.S.LegendreFormFromRamanujan := by
  intro C F _ _ _ _ D t P Q R e0 e1 e2 hQR hP hQ hR h0 h1 h2 hRoot1 hRoot2 h12
  have hCubic0 := ramanujan_root_derivative_holds C F D t P Q R e0 hQR hP hQ hR h0
  have hCaseOne := ramanujan_root_derivative_holds C F D t P Q R e1 hQR hP hQ hR h1
  have hCaseTwo := ramanujan_root_derivative_holds C F D t P Q R e2 hQR hP hQ hR h2
  have u0 : e1 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm hRoot1)
  have v0 : e2 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm hRoot2)
  have hSubNe : e2 - e1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have hQuad01 : e0 ^ 2 + e0 * e1 + e1 ^ 2 = 3 * Q := by
    have h3 : (e0 - e1) * (e0 ^ 2 + e0 * e1 + e1 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hRoot1)
    linear_combination h4
  have hQuad02 : e0 ^ 2 + e0 * e2 + e2 ^ 2 = 3 * Q := by
    have h3 : (e0 - e2) * (e0 ^ 2 + e0 * e2 + e2 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hRoot2)
    linear_combination h4
  have hsum : e2 = -e0 - e1 := by
    have h3 : (e1 - e2) * (e0 + e1 + e2) = 0 := by linear_combination hQuad01 - hQuad02
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h12)
    linear_combination h4
  have hQe : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -hQuad01 / 3
  have hREq : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
  have hl : legendreLambda e0 e1 e2 = (e2 - e0) / (e1 - e0) := by unfold legendreLambda rootScale2; ring
  have hNeOne2 : legendreLambda e0 e1 e2 - 1 = (e2 - e1) / (e1 - e0) := by
    rw [hl]; field_simp; ring
  have ha : CyclicIsogenyBounds.a (legendreLambda e0 e1 e2) = (e1 - e0) ^ 2 / (2 * (e2 - e0) * (e2 - e1)) := by
    unfold CyclicIsogenyBounds.a; rw [hNeOne2, hl]; field_simp
  have hr : shiftedQuasiPeriod P e0 e1 e2 = P / (e1 - e0) - (2 * ((e2 - e0) / (e1 - e0)) - 1) / 3 := by
    unfold shiftedQuasiPeriod rootScale2; rw [hl]; ring
  have hs : rootScale2 e0 e1 = 1 / (e1 - e0) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact one_div_ne_zero u0
  · rw [hl]; exact div_ne_zero v0 u0
  · intro h
    have h3 := hNeOne2
    rw [h, sub_self] at h3
    exact div_ne_zero hSubNe u0 h3.symm
  · rw [ha, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_ofNat_eq_zero, derivation_one_half,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hCubic0, hCaseOne, hCaseTwo, hP]
    field_simp
    subst hsum
    subst hREq
    subst hQe
    ring
  · rw [ha, hr, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_ofNat_eq_zero, derivation_one_half,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hCubic0, hCaseOne, hCaseTwo, hP]
    field_simp
    subst hsum
    subst hREq
    subst hQe
    ring
  · rw [ha, hr, hl]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, derivation_ofNat_eq_zero, derivation_one_half,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hCubic0, hCaseOne, hCaseTwo, hP]
    field_simp
    subst hsum
    subst hREq
    subst hQe
    ring
  · have hd : Q ^ 3 - R ^ 2 ≠ 0 := sub_ne_zero.2 hQR
    unfold jInvariantLegendre
    rw [hNeOne2, hl]
    field_simp
    subst hsum
    subst hREq
    subst hQe
    ring

theorem degree_le_of_algebraic {C E : Type} [Field C] [Field E] [Algebra C E] (A B : Set E)
    (h : ∀ a ∈ A, IsAlgebraic (Algebra.adjoin C B) a) : growthRate C A ≤ growthRate C B := by
  unfold growthRate
  calc (AlgebraicIndependent.matroid C E).eRk A
      ≤ (AlgebraicIndependent.matroid C E).eRk ((AlgebraicIndependent.matroid C E).closure B) := by
        apply Matroid.eRk_mono
        intro a ha
        rw [AlgebraicIndependent.matroid_closure_eq]
        exact h a ha
    _ = (AlgebraicIndependent.matroid C E).eRk B := Matroid.eRk_closure_eq _ _

theorem isAlgebraic_of_jInvariant_mem {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E] {l : E}
    (hNeZero34 : l ≠ 0) (hNeOne2 : l ≠ 1) (S : Subalgebra C E) (hx : jInvariantLegendre l ∈ S) : IsAlgebraic S l := by
  have hLogProdQ : l - 1 ≠ 0 := sub_ne_zero.2 hNeOne2
  let adjoinElem : S := ⟨jInvariantLegendre l, hx⟩
  refine ⟨256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
    Polynomial.C adjoinElem * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2, ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero,
      Polynomial.eval_ofNat] at h1
    have h2 := congrArg (fun z : S => (z : E)) h1
    norm_num at h2
  · simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_ofNat]
    show 256 * (l ^ 2 - l + 1) ^ 3 - jInvariantLegendre l * l ^ 2 * (l - 1) ^ 2 = 0
    unfold jInvariantLegendre
    field_simp
    ring

theorem encard_range_le_card {ι F : Type} [Fintype ι] (s : ι → F) :
    (Set.range s).encard ≤ (Fintype.card ι : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

theorem frame_trdeg_bound_holds : ModularFiniteness.S.FrameTrdegBound := by
  intro C F _ _ _ _ ι _ t l s r x hNeZero34 hNeOne2 hx
  have hRangeLe : growthRate C (Set.range l) ≤ growthRate C (Set.range x) := by
    apply degree_le_of_algebraic
    rintro _ ⟨i, rfl⟩
    exact isAlgebraic_of_jInvariant_mem (hNeZero34 i) (hNeOne2 i) _ (by rw [← hx i]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hs : growthRate C (Set.range s) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (encard_range_le_card s)
  have hr : growthRate C (Set.range r) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (encard_range_le_card r)
  unfold growthRate at *
  set M := AlgebraicIndependent.matroid C F
  calc M.eRk (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r)
      ≤ M.eRk (Set.range t ∪ Set.range l ∪ Set.range s) + M.eRk (Set.range r) :=
        Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t ∪ Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range x) + Fintype.card ι + Fintype.card ι := by
        gcongr
    _ = M.eRk (Set.range t) + M.eRk (Set.range x) + 2 * (Fintype.card ι : ℕ∞) := by ring

theorem exists_distinct_cubic_roots {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (Q R : Ω)
    (hQR : Q ^ 3 ≠ R ^ 2) :
    ∃ e0 e1 : Ω, e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 ∧ e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 ∧
      (-e0 - e1) ^ 3 - 3 * Q * (-e0 - e1) + 2 * R = 0 ∧ e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧
      e1 ≠ -e0 - e1 := by
  have hCubicEq : (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R) :
      Polynomial Ω).degree = 3 := by compute_degree!
  obtain ⟨e0, he0⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R))
    (by rw [hCubicEq]; exact ne_of_beq_false rfl)
  have h0 : e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 := by
    have h := he0
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have hQuadEq : (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q) :
      Polynomial Ω).degree = 2 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q))
    (by rw [hQuadEq]; exact ne_of_beq_false rfl)
  have hq : e1 ^ 2 + e0 * e1 + (e0 ^ 2 - 3 * Q) = 0 := by
    have h := he1
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have key : Q ^ 3 - R ^ 2 = (e0 - e1) ^ 2 * (e0 + 2 * e1) ^ 2 * (2 * e0 + e1) ^ 2 / 108 := by
    have hQ : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -hq / 3
    have hR : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
    rw [hR, hQ]
    ring
  refine ⟨e0, e1, h0, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e1 - e0) * hq + h0
  · linear_combination (-e0 - e1 - e0) * hq + h0
  · intro h
    apply hQR
    rw [h] at key
    linear_combination key
  · intro h
    have h' : e1 = -2 * e0 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key
  · intro h
    have h' : e0 = -2 * e1 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key

theorem exists_const_of_isAlgebraic4 {C E : Type} [Field C] [IsAlgClosed C] [Field E] [Algebra C E] (x : E)
    (h : IsAlgebraic C x) : ∃ c : C, algebraMap C E c = x :=
  RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one C x
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h.isIntegral)))

theorem degree_map_algHom (hAlgClosure : ModularFiniteness.S.TrdegInvariantUnderRelations) {C A B : Type} [Field C] [Field A] [Field B] [Algebra C A]
    [Algebra C B] (φ : A →ₐ[C] B) (S : Set A) : growthRate C (φ '' S) = growthRate C S := by
  have h := hAlgClosure C A B A id (fun a => φ a) (fun p => by
    have e : φ (MvPolynomial.aeval id p) = MvPolynomial.aeval (fun i => φ (id i)) p := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [show MvPolynomial.aeval (fun a => φ a) p = MvPolynomial.aeval (fun i => φ (id i)) p from rfl,
      ← e, map_eq_zero_iff φ φ.toRingHom.injective]) S
  simpa [Set.image_id] using h.symm

theorem isAlgebraic_algAdjoin_of_mem_adjoin {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E) (y : E)
    (hy : y ∈ IntermediateField.adjoin C G) : IsAlgebraic (Algebra.adjoin C G) y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  · let sElem : Algebra.adjoin C G := ⟨s, hs⟩
    let rElem : Algebra.adjoin C G := ⟨r, hr⟩
    refine ⟨Polynomial.C sElem * Polynomial.X - Polynomial.C rElem, ?_, ?_⟩
    · intro h
      have hc : (Polynomial.C sElem * Polynomial.X - Polynomial.C rElem).coeff 1 = sElem := by simp
      rw [h, Polynomial.coeff_zero] at hc
      have h2 := congrArg (fun z : Algebra.adjoin C G => (z : E)) hc
      exact h0 (by simpa [sElem] using h2.symm)
    · simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      show s * (r / s) - r = 0
      field_simp
      ring

theorem dual_map_mul_scalar {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (lam : E →ₗ[K] K) (k : K) (y : E) : lam ((k : E) * y) = k * lam y := by
  rw [← smul_eq_mul k (lam y), ← map_smul]
  rfl

theorem coe_legendreCoeff {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E]
    (K : IntermediateField C E) [CharZero K] (x : K) : ((CyclicIsogenyBounds.a x : K) : E) = CyclicIsogenyBounds.a (x : E) := by
  show K.val (CyclicIsogenyBounds.a x) = CyclicIsogenyBounds.a (K.val x)
  simp only [CyclicIsogenyBounds.a, map_div₀, map_mul, map_sub, map_one, map_ofNat]

theorem jInvariant_mem {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (y : E) (hy : y ∈ K) : jInvariantLegendre y ∈ K := by
  have hMem256 : (256 : E) ∈ K := by
    have h := IntermediateField.natCast_mem K 256
    simpa using h
  unfold jInvariantLegendre
  exact div_mem (mul_mem hMem256 (pow_mem (add_mem (sub_mem (pow_mem hy 2) hy) (one_mem _)) 3))
    (mul_mem (pow_mem hy 2) (pow_mem (sub_mem hy (one_mem _)) 2))

theorem adjoin_finite_top_fg {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E)
    (hG : G.Finite) : (⊤ : IntermediateField C (IntermediateField.adjoin C G)).FG := by
  have hT : IntermediateField.adjoin C
      ((IntermediateField.adjoin C G).val ⁻¹' G) = ⊤ := by
    apply le_antisymm le_top
    intro y _
    have h1 : (y : E) ∈ (IntermediateField.adjoin C
        ((IntermediateField.adjoin C G).val ⁻¹' G)).map (IntermediateField.adjoin C G).val := by
      rw [IntermediateField.adjoin_map]
      have h2 : (IntermediateField.adjoin C G).val '' ((IntermediateField.adjoin C G).val ⁻¹' G)
          = G := Set.image_preimage_eq_of_subset (by
            intro g hg; exact ⟨⟨g, IntermediateField.subset_adjoin C G hg⟩, rfl⟩)
      rw [h2]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := h1
    have h3 : z = y := Subtype.ext hzy
    rw [← h3]
    exact hz
  rw [← hT]
  exact IntermediateField.fg_adjoin_of_finite (hG.preimage (fun a _ b _ h => Subtype.ext h))

theorem ramanujan_to_legendre_transfer_holds (hExtension22 : ModularFiniteness.S.ConstantsPreservedFiniteExtension) (hAlgClosure : ModularFiniteness.S.TrdegInvariantUnderRelations) : ModularFiniteness.S.RamanujanToLegendreTransfer := by
  intro C F _ _ _ _ _ D hLift27 ι _ _ t P Q R hRoot hQR hDistinct
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hroots : ∀ i, ∃ e0 e1 : AlgebraicClosure F,
      e0 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e0 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e1 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e1 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      (-e0 - e1) ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * (-e0 - e1) +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧ e1 ≠ -e0 - e1 := fun i =>
    exists_distinct_cubic_roots _ _ (fun h => hQR i ((algebraMap F (AlgebraicClosure F)).injective
      (by simpa only [map_pow] using h)))
  choose e0 e1 he using hroots
  let E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (Set.range e0 ∪ Set.range e1)
  haveI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  obtain ⟨D', hDPrime2, hExtend⟩ := hExtension22 C F E D hLift27
  let φ : F →ₐ[C] E := IsScalarTower.toAlgHom C F E
  have hφ : ∀ f : F, φ f = algebraMap F E f := fun f => rfl
  let tE : ι → E := fun i => algebraMap F E (t i)
  let pE : ι → E := fun i => algebraMap F E (P i)
  let qE : ι → E := fun i => algebraMap F E (Q i)
  let RE : ι → E := fun i => algebraMap F E (R i)
  let rootZero : ι → E := fun i => ⟨e0 i, IntermediateField.subset_adjoin F _ (Or.inl ⟨i, rfl⟩)⟩
  let f1 : ι → E := fun i => ⟨e1 i, IntermediateField.subset_adjoin F _ (Or.inr ⟨i, rfl⟩)⟩
  let f2 : ι → E := fun i => -rootZero i - f1 i
  have hA : ∀ f : F, algebraMap E (AlgebraicClosure F) (algebraMap F E f) =
      algebraMap F (AlgebraicClosure F) f := fun f => (IsScalarTower.algebraMap_apply F E _ f).symm
  have hRootZero : ∀ i, algebraMap E (AlgebraicClosure F) (rootZero i) = e0 i := fun i => rfl
  have hf1 : ∀ i, algebraMap E (AlgebraicClosure F) (f1 i) = e1 i := fun i => rfl
  have hc0 : ∀ i, rootZero i ^ 3 - 3 * qE i * rootZero i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, qE, RE, hA, hRootZero]
    exact (he i).1
  have hc1 : ∀ i, f1 i ^ 3 - 3 * qE i * f1 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, qE, RE, hA, hf1]
    exact (he i).2.1
  have hCubicRoot : ∀ i, f2 i ^ 3 - 3 * qE i * f2 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_neg, qE, RE, hA,
      hRootZero, hf1, f2]
    exact (he i).2.2.1
  have hNe01 : ∀ i, rootZero i ≠ f1 i := fun i h => (he i).2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    rwa [hRootZero, hf1] at h2)
  have hNe02 : ∀ i, rootZero i ≠ f2 i := fun i h => (he i).2.2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, hRootZero, hf1] at h2
    exact h2)
  have hNe12 : ∀ i, f1 i ≠ f2 i := fun i h => (he i).2.2.2.2.2 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, hRootZero, hf1] at h2
    exact h2)
  have hNotSquare : ∀ i, qE i ^ 3 ≠ RE i ^ 2 := fun i h =>
    hQR i ((algebraMap F E).injective (by simpa only [map_pow] using h))
  have hDeriv : ∀ i, D' (pE i) = D' (tE i) * (pE i ^ 2 - qE i) ∧
      D' (qE i) = D' (tE i) * (4 * (pE i * qE i - RE i)) ∧
      D' (RE i) = D' (tE i) * (6 * (pE i * RE i - qE i ^ 2)) := by
    intro i
    simp only [pE, qE, RE, tE, hDPrime2, (hDistinct i).1, (hDistinct i).2.1, (hDistinct i).2.2, map_mul, map_sub,
      map_pow, map_ofNat]
    exact ⟨trivial, trivial, trivial⟩
  have hDNe4 : ∀ i, D' (tE i) ≠ 0 := fun i h => hRoot i ((algebraMap F E).injective (by
    rw [map_zero, ← hDPrime2]; exact h))
  let s : ι → E := fun i => rootScale2 (rootZero i) (f1 i)
  let l : ι → E := fun i => legendreLambda (rootZero i) (f1 i) (f2 i)
  let r : ι → E := fun i => shiftedQuasiPeriod (pE i) (rootZero i) (f1 i) (f2 i)
  have hb := fun i => legendre_form_from_ramanujan_holds C E D' (tE i) (pE i) (qE i) (RE i) (rootZero i) (f1 i) (f2 i) (hNotSquare i)
    (hDeriv i).1 (hDeriv i).2.1 (hDeriv i).2.2 (hc0 i) (hc1 i) (hCubicRoot i) (hNe01 i) (hNe02 i) (hNe12 i)

  let G : Set E := Set.range tE ∪ Set.range l ∪ Set.range s ∪ Set.range r
  let K : IntermediateField C E := IntermediateField.adjoin C G
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have hBaseMem4 : ∀ i, tE i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hLMem3 : ∀ i, l i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have eventually_mem_ring : ∀ i, s i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inr ⟨i, rfl⟩))
  have hRMem4 : ∀ i, r i ∈ K := fun i => IntermediateField.subset_adjoin C G (Or.inr ⟨i, rfl⟩)
  let tK : ι → K := fun i => ⟨tE i, hBaseMem4 i⟩
  let lK : ι → K := fun i => ⟨l i, hLMem3 i⟩
  let sK : ι → K := fun i => ⟨s i, eventually_mem_ring i⟩
  let rK : ι → K := fun i => ⟨r i, hRMem4 i⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hAdjoin := derivation_projection_nonzero_holds C E D' hExtend K ⟨tE i0, hBaseMem4 i0, hDNe4 i0⟩
  have hTranscOfNe : ∀ y : E, D' y ≠ 0 → ¬ IsAlgebraic C y := fun y hy halg => by
    obtain ⟨c, rfl⟩ := exists_const_of_isAlgebraic4 y halg
    exact hy (D'.map_algebraMap c)
  have hDNeZero : ∀ i, D' (l i) ≠ 0 := fun i h => hDNe4 i (by rw [(hb i).2.2.2.1, h, mul_zero])
  have hCoeffEq13 : ∀ i, ((CyclicIsogenyBounds.a (lK i) : K) : E) = CyclicIsogenyBounds.a (l i) := fun i => coe_legendreCoeff K (lK i)
  have hxE : ∀ i, φ (jInvariantFromQR Q R i) = jInvariantLegendre (l i) := fun i => by
    rw [hφ]
    simp only [jInvariantFromQR, map_div₀, map_mul, map_sub, map_pow, map_ofNat]
    exact (hb i).2.2.2.2.2.2
  refine ⟨K, inferInstance, inferInstance, inferInstance, tK, lK, sK, rK,
    Set.range (fun lam : E →ₗ[K] K => restrictDerivation7 D' K lam), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h
      exact (hb i).1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.2.1 (congrArg Subtype.val h)
    · intro i halg
      exact hTranscOfNe (tE i) (hDNe4 i) (halg.algHom K.val)
    · intro i halg
      exact hTranscOfNe (l i) (hDNeZero i) (halg.algHom K.val)
    · exact adjoin_finite_top_fg G ((((Set.finite_range tE).union (Set.finite_range l)).union
        (Set.finite_range s)).union (Set.finite_range r))
    · rintro _ ⟨lam, rfl⟩ i
      refine ⟨?_, ?_, ?_⟩
      · have e1 : D' (tE i) = ((CyclicIsogenyBounds.a (lK i) * sK i : K) : E) * D' (l i) := by
          push_cast [hCoeffEq13]
          exact (hb i).2.2.2.1
        calc restrictDerivation7 D' K lam (tK i) = lam (D' (tE i)) := rfl
          _ = lam (((CyclicIsogenyBounds.a (lK i) * sK i : K) : E) * D' (l i)) := by rw [e1]
          _ = CyclicIsogenyBounds.a (lK i) * sK i * restrictDerivation7 D' K lam (lK i) := dual_map_mul_scalar K lam _ _
      · have e1 : D' (s i) = ((-2 * CyclicIsogenyBounds.a (lK i) * rK i * sK i : K) : E) * D' (l i) := by
          push_cast [hCoeffEq13]
          exact (hb i).2.2.2.2.1
        calc restrictDerivation7 D' K lam (sK i) = lam (D' (s i)) := rfl
          _ = lam (((-2 * CyclicIsogenyBounds.a (lK i) * rK i * sK i : K) : E) * D' (l i)) := by rw [e1]
          _ = -2 * CyclicIsogenyBounds.a (lK i) * rK i * sK i * restrictDerivation7 D' K lam (lK i) := dual_map_mul_scalar K lam _ _
      · have e1 : D' (r i) = ((-(1 / 2 + CyclicIsogenyBounds.a (lK i) * rK i ^ 2) : K) : E) * D' (l i) := by
          push_cast [hCoeffEq13]
          exact (hb i).2.2.2.2.2.1
        calc restrictDerivation7 D' K lam (rK i) = lam (D' (r i)) := rfl
          _ = lam (((-(1 / 2 + CyclicIsogenyBounds.a (lK i) * rK i ^ 2) : K) : E) * D' (l i)) := by rw [e1]
          _ = -(1 / 2 + CyclicIsogenyBounds.a (lK i) * rK i ^ 2) * restrictDerivation7 D' K lam (lK i) := dual_map_mul_scalar K lam _ _
    · obtain ⟨lam, hLamNe⟩ := hAdjoin.1
      exact ⟨_, ⟨lam, rfl⟩, hLamNe⟩
    · intro f hf
      exact hAdjoin.2 f (fun lam => hf _ ⟨lam, rfl⟩)
  · have hIndepFamily := frame_trdeg_bound_holds C E ι tE l s r (fun i => φ (jInvariantFromQR Q R i)) (fun i => (hb i).2.1)
      (fun i => (hb i).2.2.1) hxE
    have h1 : growthRate C (Set.univ : Set K) = growthRate C (K : Set E) := by
      rw [← degree_map_algHom hAlgClosure K.val Set.univ, Set.image_univ]
      congr 1
      ext y
      simp
    have h2 : growthRate C (K : Set E) ≤ growthRate C G :=
      degree_le_of_algebraic _ _ (fun y hy => isAlgebraic_algAdjoin_of_mem_adjoin G y hy)
    have h3 : Set.range tE = φ '' Set.range t := by rw [← Set.range_comp]; rfl
    have h4 : Set.range (fun i => φ (jInvariantFromQR Q R i)) = φ '' Set.range (jInvariantFromQR Q R) := by
      rw [← Set.range_comp]; rfl
    rw [h1]
    calc growthRate C (K : Set E) ≤ growthRate C G := h2
      _ ≤ growthRate C (Set.range tE) + growthRate C (Set.range (fun i => φ (jInvariantFromQR Q R i))) +
          2 * (Fintype.card ι : ℕ∞) := hIndepFamily
      _ = _ := by rw [h3, h4, degree_map_algHom hAlgClosure, degree_map_algHom hAlgClosure]
  · intro i k
    calc growthRate C ({tK i, tK k} : Set K) = growthRate C (K.val '' {tK i, tK k}) := (degree_map_algHom hAlgClosure K.val _).symm
      _ = growthRate C (φ '' {t i, t k}) := by rw [Set.image_pair, Set.image_pair]; rfl
      _ = growthRate C ({t i, t k} : Set F) := degree_map_algHom hAlgClosure φ _
  · intro i k
    calc growthRate C ({jInvariantFromQR Q R i, jInvariantFromQR Q R k} : Set F)
        = growthRate C (φ '' {jInvariantFromQR Q R i, jInvariantFromQR Q R k}) := (degree_map_algHom hAlgClosure φ _).symm
      _ = growthRate C ({jInvariantLegendre (l i), jInvariantLegendre (l k)} : Set E) := by rw [Set.image_pair, hxE, hxE]
      _ ≤ growthRate C ({l i, l k} : Set E) := by
          apply degree_le_of_algebraic
          intro a ha
          apply isAlgebraic_algAdjoin_of_mem_adjoin
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · exact jInvariant_mem _ _ (IntermediateField.subset_adjoin C _ (Set.mem_insert _ _))
          · exact jInvariant_mem _ _ (IntermediateField.subset_adjoin C _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      _ = growthRate C (K.val '' {lK i, lK k}) := by rw [Set.image_pair]; rfl
      _ = growthRate C ({lK i, lK k} : Set K) := degree_map_algHom hAlgClosure K.val _

end

end ModularFiniteness.S.RamanujanLegendreFacts
