/- Reading edition
Develops polynomial specialization at field points and constructs embeddings of curve
function fields by sending a model generator to a root of its minimal polynomial.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial IntermediateField ArithmeticCore.V

namespace CurveModel

section Values
variable {K L : Type} [Field K] [Field L]

theorem val_eq_hom_of_mem5 (z : RationalPoint2 K L) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [RationalPoint2.val, hx]

theorem val_zero2 (z : RationalPoint2 K L) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem5 z (zero_mem _)]
  exact map_zero z.φ

theorem val_one2 (z : RationalPoint2 K L) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem5 z (one_mem _)]
  exact map_one z.φ

def push {F : Type} [Field F] (L : Type) [Field L] [Algebra F L] (z : RationalPoint2 K F) : RationalPoint2 K L :=
  ⟨z.A, (algebraMap F L).comp z.φ⟩

theorem push_val {F : Type} [Field F] [Algebra F L] (z : RationalPoint2 K F) (x : K) :
    (push L z).val x = algebraMap F L (z.val x) := by
  by_cases h : x ∈ z.A
  · simp [RationalPoint2.val, push, h]; rfl
  · simp [RationalPoint2.val, push, h]
end Values

section Spec
variable {k F : Type} [Field k] [Field F]

theorem coeff_specialize (z : RationalPoint2 k F) (B : k[X]) (j : ℕ) : (specializePolynomial z B).coeff j = z.val (B.coeff j) := by
  rw [specializePolynomial, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, val_zero2]

theorem coeff_spec (z : RationalPoint2 k F) (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = specializePolynomial z (G.coeff i) := by
  rw [spec, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    ext j
    rw [coeff_specialize, coeff_zero, coeff_zero, val_zero2]

variable {L : Type} [Field L] [Algebra F L]

theorem specialize_push (z : RationalPoint2 k F) (B : k[X]) : specializePolynomial (push L z) B = (specializePolynomial z B).map (algebraMap F L) := by
  ext j
  rw [coeff_specialize, coeff_map, coeff_specialize, push_val]

theorem spec_push (z : RationalPoint2 k F) (G : k[X][X]) :
    spec (push L z) G = (spec z G).map (mapRingHom (algebraMap F L)) := by
  ext1 i
  rw [coeff_spec, coeff_map, coeff_spec, specialize_push]
  rfl

theorem eval_eval_map_eq_eval_two2 (P : F[X][X]) (a b : L) :
    (P.map (mapRingHom (algebraMap F L))).evalEval a b = P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b := by
  rw [evalEval, eval_map, ← coe_evalRingHom, hom_eval₂]
  congr 1
  · refine ringHom_ext (fun c => ?_) ?_ <;> simp
  · simp

theorem eval_eval_spec_eq_sum (z : RationalPoint2 k L) (P : k[X][X]) (a b : L) :
    (spec z P).evalEval a b = ∑ i ∈ P.support, (specializePolynomial z (P.coeff i)).eval a * b ^ i := by
  simp [spec, evalEval, eval_finsetSum, eval_monomial]
end Spec


section Eval
variable {k E L : Type} [Field k] [Field E] [Algebra k E] [Field L]

theorem aeval_mem_and_val_eq_specialization {z : RationalPoint2 E L} {z₀ : RationalPoint2 k L} (hO : Over z z₀) (B : k[X]) (hB : ∀ j, B.coeff j ∈ z₀.A)
    {u : E} (hu : u ∈ z.A) : aeval u B ∈ z.A ∧ z.val (aeval u B) = (specializePolynomial z₀ B).eval (z.val u) := by
  let s : z.A := ∑ j ∈ B.support, ⟨algebraMap k E (B.coeff j), (hO _ (hB j)).1⟩ * ⟨u, hu⟩ ^ j
  have hs : (s : E) = aeval u B := by
    simp only [s, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  refine ⟨hs ▸ s.2, ?_⟩
  rw [val_eq_hom_of_mem5 z (hs ▸ s.2)]
  have : (⟨aeval u B, hs ▸ s.2⟩ : z.A) = s := Subtype.ext hs.symm
  rw [this, specializePolynomial, eval_finsetSum]
  simp only [s, map_sum, map_mul, map_pow, eval_monomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← val_eq_hom_of_mem5, ← val_eq_hom_of_mem5, (hO _ (hB j)).2]

theorem eval2_aeval_compat {z : RationalPoint2 E L} {z₀ : RationalPoint2 k L} (hO : Over z z₀) (P : k[X][X])
    (hP : ∀ i j, (P.coeff i).coeff j ∈ z₀.A) {t y : E} (ht : t ∈ z.A) (hy : y ∈ z.A) :
    P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ∈ z.A ∧
      z.val (P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y) = (spec z₀ P).evalEval (z.val t) (z.val y) := by
  have hc := fun i => aeval_mem_and_val_eq_specialization hO (P.coeff i) (hP i) ht
  let s : z.A := ∑ i ∈ P.support, ⟨aeval t (P.coeff i), (hc i).1⟩ * ⟨y, hy⟩ ^ i
  have hs : (s : E) = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
    simp only [s, eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  refine ⟨hs ▸ s.2, ?_⟩
  rw [val_eq_hom_of_mem5 z (hs ▸ s.2)]
  have : (⟨_, hs ▸ s.2⟩ : z.A) = s := Subtype.ext hs.symm
  rw [this, eval_eval_spec_eq_sum]
  simp only [s, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← val_eq_hom_of_mem5, ← val_eq_hom_of_mem5, (hc i).2]
end Eval

section Ring
variable {K L : Type} [Field K] [Field L]

theorem mem_and_val_mul (z : RationalPoint2 K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem5 z ha, val_eq_hom_of_mem5 z hb, val_eq_hom_of_mem5 z (mul_mem ha hb), ← map_mul]
  rfl

theorem val_ne_zero_of_inv_mem (z : RationalPoint2 K L) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := mem_and_val_mul z hx hx'
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at this
  exact one_ne_zero this

theorem val_eq_div_of_eq_div (z : RationalPoint2 K L) {x p q : K} (hx : x ∈ z.A) (hq : q ∈ z.A) (hq' : q⁻¹ ∈ z.A) (h0 : q ≠ 0)
    (h : x = p / q) : z.val x = z.val (p) / z.val q := by
  have hp : p = x * q := by rw [h, div_mul_cancel₀ _ h0]
  rw [hp, mem_and_val_mul z hx hq, mul_div_cancel_right₀ _ (val_ne_zero_of_inv_mem z hq hq' h0)]
end Ring

section Adjoin
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem exists_eval2_of_mem_adjoin_pair {t y x : E} (hx : x ∈ Algebra.adjoin k {t, y}) :
    ∃ P : k[X][X], x = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨C X, by simp⟩
    · exact ⟨X, by simp⟩
  | algebraMap c => exact ⟨C (C c), by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P + Q, by rw [eval₂_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P * Q, by rw [eval₂_mul]⟩

theorem exists_divisor {t y x : E} (hx : x ∈ k⟮t, y⟯) : ∃ P Q : k[X][X],
    Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ≠ 0 ∧
      x = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y / Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.mp hx
  obtain ⟨P, rfl⟩ := exists_eval2_of_mem_adjoin_pair hr
  obtain ⟨Q, rfl⟩ := exists_eval2_of_mem_adjoin_pair hs
  by_cases h : Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [h, div_zero, eval₂_zero, zero_div]
  · exact ⟨P, Q, h, rfl⟩

open Classical in
def bivariateCoeffs2 (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).support.image (P.coeff i).coeff

theorem coeff_mem_of_bivariate_coeffs_subset {S : Subring k} (P : k[X][X]) (h : ∀ c ∈ bivariateCoeffs2 P, c ∈ S) (i j : ℕ) :
    (P.coeff i).coeff j ∈ S := by
  classical
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · refine h _ ?_
      simp only [bivariateCoeffs2, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨i, hi, j, hj, rfl⟩
    · rw [notMem_support_iff.mp hj]
      exact zero_mem S
  · rw [notMem_support_iff.mp hi, coeff_zero]
    exact zero_mem S
end Adjoin

section Derivative
variable {k F : Type} [Field k] [Field F]

theorem specialize_zero (z : RationalPoint2 k F) : specializePolynomial z 0 = 0 := by
  simp [specializePolynomial]

theorem spec_derivative (z : RationalPoint2 k F) (P : k[X][X]) (hP : ∀ i j, (P.coeff i).coeff j ∈ z.A) :
    spec z (derivative P) = derivative (spec z P) := by
  ext i j
  have hn : ∀ (R : Type) [CommRing R] (q : R[X]), (q * ((i : R[X]) + 1)).coeff j = q.coeff j * ((i : R) + 1) :=
    fun R _ q => by rw [show ((i : R[X]) + 1) = C ((i : R) + 1) by simp, coeff_mul_C]
  rw [coeff_spec, coeff_derivative, coeff_derivative, coeff_spec, coeff_specialize, hn, hn, coeff_specialize]
  have hc := hP (i + 1) j
  have hi : ((i : k) + 1) ∈ z.A := add_mem (natCast_mem _ i) (one_mem _)
  rw [mem_and_val_mul z hc hi, val_eq_hom_of_mem5 z hi]
  congr 1
  have : (⟨(i : k) + 1, hi⟩ : z.A) = (i : z.A) + 1 := Subtype.ext (by push_cast; rfl)
  rw [this, map_add, map_natCast, map_one]
end Derivative

section Hom
variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

theorem map_aeval_of_map_algebra_map2 (σ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c) (p : F[X]) (a : K) :
    σ (aeval a p) = aeval (σ a) p := by
  rw [aeval_def, hom_eval₂, aeval_def]
  congr 1
  exact RingHom.ext hσ

theorem map_eval₂ (σ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c) (P : F[X][X]) (a b : K) :
    σ (P.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b) = P.eval₂ (aeval (σ a) : F[X] →ₐ[F] L).toRingHom (σ b) := by
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => map_aeval_of_map_algebra_map2 σ hσ p a

theorem eq_on_adjoin_simple_of_eq_gen (σ τ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c)
    (hτ : ∀ c : F, τ (algebraMap F K c) = algebraMap F L c) {s : K} (hs : σ s = τ s) {x : K} (hx : x ∈ F⟮s⟯) :
    σ x = τ x := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff F x).mp hx
  rw [map_div₀, map_div₀, map_aeval_of_map_algebra_map2 σ hσ, map_aeval_of_map_algebra_map2 σ hσ, map_aeval_of_map_algebra_map2 τ hτ, map_aeval_of_map_algebra_map2 τ hτ, hs]
end Hom

section Algebraic
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem eval₂_mem {S : IntermediateField F L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) (P : F[X][X]) :
    P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b ∈ S := by
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem hb _)
  change aeval a (P.coeff i) ∈ S
  rw [aeval_eq_sum_range]
  exact sum_mem fun j _ => smul_mem _ (pow_mem ha _)

theorem isAlgebraic_of_eval_eq_zero {a b : L} (ha : IsAlgebraic F a) (P : F[X][X])
    (hP : P.map (aeval a : F[X] →ₐ[F] L).toRingHom ≠ 0) (hb : P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b = 0) :
    IsAlgebraic F b := by
  have haS : a ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr ha
  let f : F[X] →+* algebraicClosure F L := (aeval (⟨a, haS⟩ : algebraicClosure F L)).toRingHom
  have hf : (algebraMap (algebraicClosure F L) L).comp f = (aeval a : F[X] →ₐ[F] L).toRingHom :=
    ringHom_ext (fun c => by simp [f]) (by simp [f])
  refine IsAlgebraic.restrictScalars F (S := algebraicClosure F L) ⟨P.map f, fun h => hP ?_, ?_⟩
  · rw [← hf, ← Polynomial.map_map, h, Polynomial.map_zero]
  · rw [aeval_def, eval₂_map, hf]
    exact hb

theorem transcendental_of_eval2_div {a b : L} (P Q R : F[X][X]) (hP : P.map (aeval a : F[X] →ₐ[F] L).toRingHom ≠ 0)
    (hb : P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b = 0)
    (hx : Transcendental F (Q.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b /
      R.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b)) : Transcendental F a := by
  intro ha
  have haS : a ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr ha
  have hUniform : b ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr (isAlgebraic_of_eval_eq_zero ha P hP hb)
  exact hx (mem_algebraicClosure_iff.mp (div_mem (eval₂_mem haS hUniform Q) (eval₂_mem haS hUniform R)))
end Algebraic

section Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def evalAdjoinGen (s : K) : F[X] →+* F⟮s⟯ := (aeval (AdjoinSimple.gen F s)).toRingHom

theorem coe_eval_adjoin_gen (s : K) (g : F[X]) : ((evalAdjoinGen s g : F⟮s⟯) : K) = aeval s g := by
  simp [evalAdjoinGen]

theorem eval_adjoin_gen_injective {s : K} (hs : Transcendental F s) : Function.Injective (evalAdjoinGen (F := F) s) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra hNonzero
  have hg' : aeval s g = 0 := by rw [← coe_eval_adjoin_gen, hg]; rfl
  exact hs ⟨g, hNonzero, hg'⟩

def transcendentalAdjoinEquiv {L : Type} [Field L] [Algebra F L] {s : K} {s' : L} (hs : Transcendental F s)
    (hs' : Transcendental F s') : F⟮s⟯ ≃ₐ[F] F⟮s'⟯ :=
  (RatFunc.algEquivOfTranscendental s hs).symm.trans (RatFunc.algEquivOfTranscendental s' hs')

theorem adjoin_equiv_eval_adjoin_gen {L : Type} [Field L] [Algebra F L] {s : K} {s' : L}
    (hs : Transcendental F s) (hs' : Transcendental F s') (g : F[X]) :
    transcendentalAdjoinEquiv hs hs' (evalAdjoinGen s g) = evalAdjoinGen s' g := by
  simp [transcendentalAdjoinEquiv, evalAdjoinGen, RatFunc.algEquivOfTranscendental_symm_aeval,
    RatFunc.algEquivOfTranscendental_algebraMap]

theorem aeval_map_eval_adjoin_gen (P : F[X][X]) (s w : K) :
    aeval w (P.map (evalAdjoinGen s)) = P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext fun g => coe_eval_adjoin_gen s g

theorem adjoin_simple_eq_top_of_adjoin_pair_eq_top {s w : K} (h : F⟮s, w⟯ = ⊤) : (↥F⟮s⟯)⟮w⟯ = ⊤ := by
  apply restrictScalars_injective F
  rw [adjoin_simple_adjoin_simple, restrictScalars_top]
  exact h

theorem is_integral_adjoin_of_eval_eq_zero {P : F[X][X]} {s w : K} (hP : P.map (evalAdjoinGen s) ≠ 0)
    (hw : P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w = 0) : IsIntegral F⟮s⟯ w :=
  IsAlgebraic.isIntegral ⟨_, hP, by rw [aeval_map_eval_adjoin_gen, hw]⟩

theorem finrank_eq_minpoly_natDegree {s w : K} (h : F⟮s, w⟯ = ⊤) (hw : IsIntegral F⟮s⟯ w) :
    Module.finrank F⟮s⟯ K = (minpoly F⟮s⟯ w).natDegree := by
  rw [← adjoin.finrank hw, adjoin_simple_eq_top_of_adjoin_pair_eq_top h, finrank_top']

theorem minpoly_natDegree_le {P : F[X][X]} {s w : K} (hP : P.map (evalAdjoinGen s) ≠ 0)
    (hw : P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w = 0) : (minpoly F⟮s⟯ w).natDegree ≤ P.natDegree :=
  (natDegree_le_of_dvd (minpoly.dvd _ _ (by rw [aeval_map_eval_adjoin_gen, hw])) hP).trans natDegree_map_le

variable {G : F[X][X]} {t y : K}

theorem finite_dimensional_over_parameter2 (h : importedIsModel G t y) : FiniteDimensional F⟮t⟯ K :=
  Module.finite_of_finrank_pos (h.natDegree_eq ▸ h.natDegree_pos)

theorem generator_integral (h : importedIsModel G t y) : IsIntegral F⟮t⟯ y := by
  have := finite_dimensional_over_parameter2 h
  exact IsIntegral.of_finite _ _

theorem natDegree_map_eval_adjoin_gen (h : importedIsModel G t y) : (G.map (evalAdjoinGen t)).natDegree = G.natDegree := by
  refine natDegree_map_of_leadingCoeff_ne_zero _ ?_
  rw [map_ne_zero_iff _ (eval_adjoin_gen_injective h.transcendental)]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h.natDegree_pos)

theorem map_eq_minpoly_mul_const (h : importedIsModel G t y) :
    ∃ c : F⟮t⟯, c ≠ 0 ∧ G.map (evalAdjoinGen t) = minpoly F⟮t⟯ y * C c := by
  obtain ⟨Q, hQ⟩ := minpoly.dvd F⟮t⟯ y (by rw [aeval_map_eval_adjoin_gen]; exact h.root)
  have hP : G.map (evalAdjoinGen t) ≠ 0 := by
    intro h0
    have hd := natDegree_map_eval_adjoin_gen h
    rw [h0, natDegree_zero] at hd
    have := h.natDegree_pos
    omega
  have hQNeZero : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have hdeg : Q.natDegree = 0 := by
    have hd := congrArg natDegree hQ
    have hm : (minpoly F⟮t⟯ y).natDegree = G.natDegree := by
      rw [h.natDegree_eq, ← finrank_eq_minpoly_natDegree h.adjoin_eq (generator_integral h)]
    rw [natDegree_mul (minpoly.ne_zero (generator_integral h)) hQNeZero, natDegree_map_eval_adjoin_gen h, hm] at hd
    omega
  refine ⟨Q.coeff 0, fun h0 => hQNeZero ?_, ?_⟩
  · rw [eq_C_of_natDegree_eq_zero hdeg, h0, C_0]
  · rw [hQ, ← eq_C_of_natDegree_eq_zero hdeg]

theorem eval_derivative_ne_zero_of_model [CharZero F] (h : importedIsModel G t y) :
    (derivative G).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  obtain ⟨c, hc, hG⟩ := map_eq_minpoly_mul_const h
  have hsep : (minpoly F⟮t⟯ y).Separable := (minpoly.irreducible (generator_integral h)).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ y)
  rw [← aeval_map_eval_adjoin_gen, ← Polynomial.derivative_map, hG, derivative_mul, derivative_C, mul_zero,
    add_zero, map_mul, aeval_C]
  exact mul_ne_zero hd ((_root_.map_ne_zero _).mpr hc)

theorem minpoly_root_of_model_root (h : importedIsModel G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L) (x : L)
    (hx : (G.map (evalAdjoinGen t)).eval₂ φ x = 0) : (minpoly F⟮t⟯ y).eval₂ φ x = 0 := by
  obtain ⟨c, hc, hG⟩ := map_eq_minpoly_mul_const h
  rw [hG, eval₂_mul, eval₂_C] at hx
  exact (mul_eq_zero.mp hx).resolve_right ((_root_.map_ne_zero φ).mpr hc)

def adjoinRootEquiv (h : importedIsModel G t y) : K ≃ₐ[F⟮t⟯] AdjoinRoot (minpoly F⟮t⟯ y) :=
  (topEquiv.symm.trans (equivOfEq (adjoin_simple_eq_top_of_adjoin_pair_eq_top h.adjoin_eq).symm)).trans
    (adjoinRootEquivAdjoin F⟮t⟯ (generator_integral h)).symm

theorem adjoin_root_equiv_generator (h : importedIsModel G t y) : adjoinRootEquiv h y = AdjoinRoot.root (minpoly F⟮t⟯ y) := by
  have hy : equivOfEq (adjoin_simple_eq_top_of_adjoin_pair_eq_top h.adjoin_eq).symm (topEquiv.symm y) = AdjoinSimple.gen F⟮t⟯ y := rfl
  simp only [adjoinRootEquiv, AlgEquiv.trans_apply, hy, adjoinRootEquivAdjoin_symm_apply_gen]

def extend2 (h : importedIsModel G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L) (x : L)
    (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) : K →+* L :=
  (AdjoinRoot.lift φ x hx).comp (adjoinRootEquiv h : K →+* AdjoinRoot (minpoly F⟮t⟯ y))

theorem extend_algebraMap (h : importedIsModel G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L)
    (x : L) (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) (a : F⟮t⟯) :
    extend2 h φ x hx (algebraMap F⟮t⟯ K a) = φ a := by
  have hc : (adjoinRootEquiv h : K →+* AdjoinRoot (minpoly F⟮t⟯ y)) (algebraMap F⟮t⟯ K a) =
      AdjoinRoot.of _ a :=
    (adjoinRootEquiv h).commutes a
  simp only [extend2, RingHom.coe_comp, Function.comp_apply, hc, AdjoinRoot.lift_of]

theorem extend_generator (h : importedIsModel G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L)
    (x : L) (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) : extend2 h φ x hx y = x := by
  simp [extend2, adjoin_root_equiv_generator]
end Model

section Push
variable {k E F L : Type} [Field k] [Field E] [Algebra k E] [Field F] [Field L] [Algebra F L]

theorem mem_and_val_aeval_over_push {z : RationalPoint2 E L} {finiteBlockFiltration : RationalPoint2 k F} (hO : Over z (push L finiteBlockFiltration)) (B : k[X])
    (hB : ∀ j, B.coeff j ∈ finiteBlockFiltration.A) {u : E} (hu : u ∈ z.A) :
    aeval u B ∈ z.A ∧ z.val (aeval u B) = aeval (z.val u) (specializePolynomial finiteBlockFiltration B) := by
  obtain ⟨h1, h2⟩ := aeval_mem_and_val_eq_specialization hO B hB hu
  rw [specialize_push, eval_map, ← aeval_def] at h2
  exact ⟨h1, h2⟩

theorem eval2_aeval_over_push {z : RationalPoint2 E L} {finiteBlockFiltration : RationalPoint2 k F} (hO : Over z (push L finiteBlockFiltration)) (P : k[X][X])
    (hP : ∀ i j, (P.coeff i).coeff j ∈ finiteBlockFiltration.A) {t y : E} (ht : t ∈ z.A) (hy : y ∈ z.A) :
    P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ∈ z.A ∧ z.val (P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y) =
      (spec finiteBlockFiltration P).eval₂ (aeval (z.val t) : F[X] →ₐ[F] L).toRingHom (z.val y) := by
  obtain ⟨h1, h2⟩ := eval2_aeval_compat hO P hP ht hy
  rw [spec_push, eval_eval_map_eq_eval_two2] at h2
  exact ⟨h1, h2⟩
end Push

section Degree
variable {k F L : Type} [Field k] [Field F] [Field L]

theorem specialize_ne_zero_of_monic (z : RationalPoint2 k F) {B : k[X]} (hB : B.Monic) : specializePolynomial z B ≠ 0 := by
  intro h
  have := coeff_specialize z B B.natDegree
  rw [h, coeff_zero, hB.coeff_natDegree, val_one2] at this
  exact zero_ne_one this

theorem natDegree_spec_of_leading_ne_zero (z : RationalPoint2 k F) {G : k[X][X]} (h : specializePolynomial z G.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · rw [coeff_spec, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), specialize_zero]
  · rwa [coeff_spec]

theorem map_spec_ne_zero_of_leading_ne_zero (z : RationalPoint2 k F) {G : k[X][X]} (f : F[X] →+* L) (h : f (specializePolynomial z G.leadingCoeff) ≠ 0) :
    (spec z G).map f ≠ 0 := by
  intro h0
  apply h
  rw [leadingCoeff, ← coeff_spec, ← coeff_map, h0, coeff_zero]

theorem aeval_ne_zero_of_transcendental [Algebra F L] {x : L} (hx : Transcendental F x) {p : F[X]} (hp : p ≠ 0) : aeval x p ≠ 0 :=
  fun h => hx ⟨p, hp, h⟩
end Degree

theorem natDegree_le_of_simple_roots_subset {Ω : Type} [Field Ω] [IsAlgClosed Ω] {g μ : Polynomial Ω} (hg : g ≠ 0) (hμ : μ ≠ 0)
    (h : ∀ x, g.IsRoot x → (derivative g).eval x ≠ 0 ∧ μ.IsRoot x) : g.natDegree ≤ μ.natDegree := by
  classical
  have hnd : g.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x => by
    rw [count_roots]
    by_cases hr : g.IsRoot x
    · exact not_lt.mp fun hlt => (h x hr).1 ((one_lt_rootMultiplicity_iff_isRoot hg).mp hlt).2
    · rw [rootMultiplicity_eq_zero hr]
      exact zero_le_one
  calc g.natDegree = g.roots.card := IsAlgClosed.card_roots_eq_natDegree.symm
    _ = g.roots.toFinset.card := (Multiset.toFinset_card_of_nodup hnd).symm
    _ ≤ μ.roots.toFinset.card := Finset.card_le_card fun x hx => by
        rw [Multiset.mem_toFinset, mem_roots hg] at hx
        rw [Multiset.mem_toFinset, mem_roots hμ]
        exact (h x hx).2
    _ ≤ μ.roots.card := Multiset.toFinset_card_le _
    _ ≤ μ.natDegree := card_roots' _

end CurveModel
end ArithmeticResults.Curves2
