/- Reading edition
Presents the integral closure of O[x] in a quadratic extension y² = a(x) with two
generators and one relation, computes its Jacobian derivation, and derives reducedness and
unramifiedness to prove the nodal chart reduction.
-/

import P.SurfaceInequalities.H.HyperellipticModelReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair

open SmoothCurveData AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace nodal_chart_reduction_holds

section Adjoin
variable {k : Type} [Field k] (A : k[X])

abbrev quadraticRelation2 : k[X][X] := Polynomial.X ^ 2 - C A

lemma hyperellipticPoly_monic : (quadraticRelation2 A).Monic := monic_X_pow_sub_C A (by norm_num)

lemma hyperellipticPoly_natDegree : (quadraticRelation2 A).natDegree = 2 := natDegree_X_pow_sub_C

lemma adjoinRoot_exists_rep (z : AdjoinRoot (quadraticRelation2 A)) :
    ∃ P Q : k[X], z = AdjoinRoot.of _ P + AdjoinRoot.of _ Q * AdjoinRoot.root _ := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective z
  have hd : (h %ₘ quadraticRelation2 A).degree ≤ 1 := by
    have := degree_modByMonic_lt h (hyperellipticPoly_monic A)
    rw [degree_eq_natDegree (hyperellipticPoly_monic A).ne_zero, hyperellipticPoly_natDegree] at this
    exact Order.le_of_lt_succ this
  refine ⟨(h %ₘ quadraticRelation2 A).coeff 0, (h %ₘ quadraticRelation2 A).coeff 1, ?_⟩
  have e1 : AdjoinRoot.mk (quadraticRelation2 A) h = AdjoinRoot.mk (quadraticRelation2 A) (h %ₘ quadraticRelation2 A) := by
    conv_lhs => rw [← modByMonic_add_div h (quadraticRelation2 A)]
    simp [AdjoinRoot.mk_self]
  rw [e1]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hd]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

lemma adjoinRoot_rep_eq_zero {P Q : k[X]}
    (h : AdjoinRoot.of (quadraticRelation2 A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _ = 0) : P = 0 ∧ Q = 0 := by
  have e : AdjoinRoot.mk (quadraticRelation2 A) (C P + C Q * Polynomial.X) = 0 := by
    simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at e
  have h0 : C P + C Q * Polynomial.X = 0 := by
    refine eq_zero_of_dvd_of_degree_lt e ?_
    rw [degree_eq_natDegree (hyperellipticPoly_monic A).ne_zero, hyperellipticPoly_natDegree]
    rw [add_comm]; exact degree_linear_lt
  constructor
  · simpa using congrArg (coeff · 0) h0
  · simpa using congrArg (coeff · 1) h0

lemma adjoinRoot_root_sq : AdjoinRoot.root (quadraticRelation2 A) ^ 2 = AdjoinRoot.of _ A := by
  have := AdjoinRoot.mk_self (f := quadraticRelation2 A)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

lemma adjoinRoot_isReduced (hA : A ≠ 0) (h2 : (2 : k) ≠ 0) : IsReduced (AdjoinRoot (quadraticRelation2 A)) := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro z hz
  obtain ⟨P, Q, rfl⟩ := adjoinRoot_exists_rep A z
  have e : (AdjoinRoot.of (quadraticRelation2 A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _) ^ 2 =
      AdjoinRoot.of (quadraticRelation2 A) (P ^ 2 + Q ^ 2 * A) +
        AdjoinRoot.of _ (2 * P * Q) * AdjoinRoot.root _ := by
    have := adjoinRoot_root_sq A
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (AdjoinRoot.of (quadraticRelation2 A) Q) ^ 2 * this
  rw [e] at hz
  obtain ⟨h1, h2'⟩ := adjoinRoot_rep_eq_zero A hz
  have hTwoNe6 : (2 : k[X]) ≠ 0 := by
    intro h; apply h2; simpa using congrArg (coeff · 0) h
  have hPQ : P = 0 ∨ Q = 0 := by
    rcases mul_eq_zero.mp h2' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hTwoNe6
      · exact Or.inl h
    · exact Or.inr h
  rcases hPQ with rfl | rfl
  · have : Q ^ 2 * A = 0 := by simpa using h1
    rcases mul_eq_zero.mp this with h | h
    · simp [pow_eq_zero_iff two_ne_zero |>.mp h]
    · exact absurd h hA
  · have : P ^ 2 = 0 := by simpa using h1
    simp [pow_eq_zero_iff two_ne_zero |>.mp this]

end Adjoin

end nodal_chart_reduction_holds

namespace nodal_chart_reduction_holds

section Basic
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

lemma aeval_map_subtype (p : O[X]) : aeval x (p.map O.subtype) = aeval x p :=
  aeval_map_algebraMap F x p

lemma aeval_mem_adjoin5 (p : O[X]) : aeval x p ∈ F⟮x⟯ := by
  rw [← aeval_map_subtype]
  exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)

lemma eq_zero_of_aeval_eq_zero_of_transcendental (hx : Transcendental F x) {p : O[X]} (h : aeval x p = 0) : p = 0 := by
  have h0 : p.map O.subtype = 0 := by
    by_contra hNonzero
    exact hx ⟨_, hNonzero, by rw [aeval_map_subtype]; exact h⟩
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h0)

lemma eq_zero_of_aeval_add_aeval_mul_eq_zero (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval x p + aeval x q * y = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (eq_zero_of_aeval_eq_zero_of_transcendental hx h0)
    apply hy
    have : y = -(aeval x p) / aeval x q := by
      field_simp
      linear_combination h
    rw [this]
    exact div_mem (neg_mem (aeval_mem_adjoin5 p)) (aeval_mem_adjoin5 q)
  subst hq
  simp only [map_zero, zero_mul, add_zero] at h
  exact ⟨eq_zero_of_aeval_eq_zero_of_transcendental hx h, rfl⟩

end Basic

end nodal_chart_reduction_holds

namespace nodal_chart_reduction_holds

section GaussianRayAgreement
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

def coordinate13 (hrep : ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    integralClosureAdjoin O x := ⟨x, (hrep x).2 ⟨Polynomial.X, 0, by simp⟩⟩

def genY (hrep : ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    integralClosureAdjoin O x := ⟨y, (hrep y).2 ⟨0, 1, by simp⟩⟩

variable (hrep : ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma coe_aeval_coordinate (p : O[X]) : ((aeval (coordinate13 hrep) p : integralClosureAdjoin O x) : K) = aeval x p :=
  aeval_subalgebra_coe p _ _

lemma rep (b : integralClosureAdjoin O x) :
    ∃ p q : O[X], b = aeval (coordinate13 hrep) p + aeval (coordinate13 hrep) q * genY hrep := by
  obtain ⟨p, q, h⟩ := (hrep b).1 b.2
  exact ⟨p, q, Subtype.ext (by simp [coe_aeval_coordinate, h, genY])⟩

lemma gen_rep_eq_zero (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval (coordinate13 hrep) p + aeval (coordinate13 hrep) q * genY hrep = 0) : p = 0 ∧ q = 0 := by
  refine eq_zero_of_aeval_add_aeval_mul_eq_zero hx hy ?_
  have := congrArg Subtype.val h
  simpa [coe_aeval_coordinate, genY] using this

lemma genY_sq {a : O[X]} (h : y ^ 2 = aeval x (a.map O.subtype)) : genY hrep ^ 2 = aeval (coordinate13 hrep) a := by
  apply Subtype.ext
  simp [coe_aeval_coordinate, genY, h, aeval_map_subtype]

def val : Fin 2 → integralClosureAdjoin O x := ![genY hrep, coordinate13 hrep]

def rel (a : O[X]) : MvPolynomial (Fin 2) O := MvPolynomial.X 0 ^ 2 - aeval (MvPolynomial.X 1) a

lemma aeval_val_aeval_X_one (p : O[X]) :
    MvPolynomial.aeval (val hrep) (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) O) p) =
      aeval (coordinate13 hrep) p := by
  rw [← Polynomial.aeval_algHom_apply]; simp [val]

lemma aeval_surjective : Function.Surjective (MvPolynomial.aeval (R := O) (val hrep)) := by
  intro b
  obtain ⟨p, q, rfl⟩ := rep hrep b
  refine ⟨aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0, ?_⟩
  simp only [map_add, map_mul, aeval_val_aeval_X_one]
  simp [val]

lemma reduce (a : O[X]) (f : MvPolynomial (Fin 2) O) : ∃ p q : O[X],
    f - (aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0) ∈
      Ideal.span {rel a} := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add]; ring
  | mul_X f n hf =>
    obtain ⟨p, q, h⟩ := hf
    fin_cases n
    · refine ⟨q * a, p, ?_⟩
      have hr : rel a ∈ Ideal.span {rel a} := Ideal.subset_span rfl
      convert add_mem (Ideal.mul_mem_right (MvPolynomial.X 0) _ h)
        (Ideal.mul_mem_left _ (aeval (MvPolynomial.X 1) q) hr) using 1
      simp only [rel, map_mul]; simp; ring
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      convert Ideal.mul_mem_right (MvPolynomial.X 1) _ h using 1
      simp only [map_mul]; simp; ring

end GaussianRayAgreement

end nodal_chart_reduction_holds

namespace nodal_chart_reduction_holds

section IntegralOverValuation
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma ker_aeval_eq_span_relation (hx : Transcendental F x) (hy : y ∉ F⟮x⟯)
    (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) = Ideal.span {rel a} := by
  have hrel : MvPolynomial.aeval (val hrep) (rel a) = 0 := by
    simp only [rel, map_sub, map_pow, aeval_val_aeval_X_one]
    simp [val, genY_sq hrep h2]
  apply le_antisymm
  · intro f hf
    obtain ⟨p, q, h⟩ := reduce a f
    have hk : Ideal.span {rel a} ≤ RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel
    have h0 := hk h
    rw [RingHom.mem_ker] at hf h0
    rw [map_sub, hf, zero_sub, neg_eq_zero] at h0
    simp only [map_add, map_mul, aeval_val_aeval_X_one] at h0
    obtain ⟨rfl, rfl⟩ := gen_rep_eq_zero hrep hx hy (by simpa [val] using h0)
    simpa using h
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel

def quadraticPresentation (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    Algebra.Presentation O (integralClosureAdjoin O x) (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective (val hrep) (aeval_surjective hrep)
  relation := fun _ => rel a
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val, Set.range_const]
    exact (ker_aeval_eq_span_relation hrep hx hy h2).symm

lemma base_scale_input (p : MvPolynomial (Fin 2) O) :
    ArithmeticCore.SmoothCurveData.jacobianDet2 (fun _ : Fin 1 => rel a) p =
      -(MvPolynomial.pderiv 0 p * aeval (MvPolynomial.X 1) (derivative a)) -
        MvPolynomial.pderiv 1 p * (2 * MvPolynomial.X 0) := by
  unfold ArithmeticCore.SmoothCurveData.jacobianDet2
  rw [Matrix.det_fin_two]
  simp [rel, Derivation.map_aeval, MvPolynomial.pderiv_X]

end IntegralOverValuation

end nodal_chart_reduction_holds

namespace nodal_chart_reduction_holds

section ValuationFacts
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable {δ : Derivation O (integralClosureAdjoin O x) (integralClosureAdjoin O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (ArithmeticCore.SmoothCurveData.jacobianDet2 (fun _ : Fin 1 => rel a) p))
include hδ

lemma derivation_genY : δ (genY hrep) = -aeval (coordinate13 hrep) (derivative a) := by
  have := hδ (MvPolynomial.X 0)
  rw [base_scale_input, map_sub, map_neg, map_mul, aeval_val_aeval_X_one] at this
  simpa [val, MvPolynomial.pderiv_X] using this

lemma deriv_eq2 : δ (coordinate13 hrep) = -(2 * genY hrep) := by
  have := hδ (MvPolynomial.X 1)
  rw [base_scale_input] at this
  simpa [val, aeval_val_aeval_X_one, MvPolynomial.pderiv_X] using this

lemma derivation_mem_span_pair (b : integralClosureAdjoin O x) : δ b ∈ Ideal.span {genY hrep, aeval (coordinate13 hrep) (derivative a)} := by
  obtain ⟨q, rfl⟩ := aeval_surjective hrep b
  rw [hδ, base_scale_input, Ideal.mem_span_pair]
  refine ⟨-(2 * MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 1 q)),
    -MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 0 q), ?_⟩
  simp only [map_sub, map_neg, map_mul, aeval_val_aeval_X_one, map_ofNat]
  simp only [val, Matrix.cons_val_zero, MvPolynomial.aeval_X]
  ring

lemma span_range_deriv_eq (h2 : IsUnit (2 : O)) :
    Ideal.span (Set.range δ) = Ideal.span {genY hrep, aeval (coordinate13 hrep) (derivative a)} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    exact derivation_mem_span_pair hrep hδ b
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    obtain ⟨u, hu⟩ := h2
    constructor
    · have e : genY hrep = -(algebraMap O (integralClosureAdjoin O x) (u⁻¹ : Oˣ)) * δ (coordinate13 hrep) := by
        rw [deriv_eq2 hrep hδ]
        have : algebraMap O (integralClosureAdjoin O x) (u⁻¹ : Oˣ) * 2 = 1 := by
          rw [← map_ofNat (algebraMap O (integralClosureAdjoin O x)) 2, ← map_mul, ← hu, Units.inv_mul,
            map_one]
        linear_combination (-(genY hrep)) * this
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    · have e : aeval (coordinate13 hrep) (derivative a) = -δ (genY hrep) := by rw [derivation_genY hrep hδ, neg_neg]
      rw [e]
      exact neg_mem (Ideal.subset_span ⟨_, rfl⟩)

end ValuationFacts

end nodal_chart_reduction_holds

namespace nodal_chart_reduction_holds

section ValuationMembership
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
variable (hrep : ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
include hrep

lemma fin : Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) := by
  let boxIndex_finiteType : integralClosure (Algebra.adjoin O {x}) K := ⟨y, (genY hrep).2⟩
  classical
  refine ⟨⟨{1, boxIndex_finiteType}, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨p, q, hz⟩ := (hrep z).1 z.2
  rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
  refine ⟨⟨aeval x p, aeval_mem_adjoin_singleton O x⟩,
    ⟨aeval x q, aeval_mem_adjoin_singleton O x⟩, ?_⟩
  apply Subtype.ext
  simp [Algebra.smul_def, hz, boxIndex_finiteType]

lemma is_fraction_ring_of_adjoin_eq_top2 (hd : adjoin F {x, y} = ⊤) : IsFractionRing (integralClosureAdjoin O x) K := by
  have key : ∀ z : K, z ∈ Subfield.closure (integralClosureAdjoin O x : Set K) := by
    have hF : ∀ f : F, algebraMap F K f ∈ Subfield.closure (integralClosureAdjoin O x : Set K) := by
      intro f
      rcases O.mem_or_inv_mem f with h | h
      · apply Subfield.subset_closure
        exact (integralClosureAdjoin O x).algebraMap_mem (⟨f, h⟩ : O)
      · have : algebraMap F K f = (algebraMap F K f⁻¹)⁻¹ := by simp
        rw [this]
        apply inv_mem
        apply Subfield.subset_closure
        exact (integralClosureAdjoin O x).algebraMap_mem (⟨f⁻¹, h⟩ : O)
    let S := (Subfield.closure (integralClosureAdjoin O x : Set K)).toIntermediateField hF
    have hle : adjoin F {x, y} ≤ S := by
      rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Subfield.subset_closure (coordinate13 hrep).2, Subfield.subset_closure (genY hrep).2⟩
    intro z
    have : z ∈ S := hle (hd ▸ IntermediateField.mem_top)
    exact this
  apply IsFractionRing.of_field
  intro z
  obtain ⟨b, hb, c, hc, e⟩ := Subfield.mem_closure_iff.1 (key z)
  have hB : ∀ w ∈ Subring.closure (integralClosureAdjoin O x : Set K), w ∈ integralClosureAdjoin O x := by
    intro w hw
    exact (Subring.closure_le (t := (integralClosureAdjoin O x).toSubring)).2 (fun _ h => h) hw
  exact ⟨⟨b, hB b hb⟩, ⟨c, hB c hc⟩, e.symm⟩

end ValuationMembership

end nodal_chart_reduction_holds

namespace nodal_chart_reduction_holds

section Lift
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

def liftOfRelation {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) : integralClosureAdjoin O x →ₐ[O] T :=
  (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := O) (val hrep))) φ (by
    intro q hq
    rw [ker_aeval_eq_span_relation hrep hx hy h2] at hq
    have : Ideal.span {rel a} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hφ
    exact this hq)).comp (Ideal.quotientKerAlgEquivOfSurjective (aeval_surjective hrep)).symm.toAlgHom

lemma lift_aeval_val {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) (q : MvPolynomial (Fin 2) O) :
    liftOfRelation hrep hx hy h2 φ hφ (MvPolynomial.aeval (val hrep) q) = φ q := by
  have e : MvPolynomial.aeval (val hrep) q =
      Ideal.quotientKerAlgEquivOfSurjective (aeval_surjective hrep) (Ideal.Quotient.mk _ q) := rfl
  simp only [liftOfRelation, AlgHom.comp_apply, e]
  erw [AlgEquiv.symm_apply_apply]
  rfl

omit hx hy h2 in
lemma algHom_ext_of_gens {T : Type} [CommRing T] [Algebra O T] (f g : integralClosureAdjoin O x →ₐ[O] T)
    (h0 : f (genY hrep) = g (genY hrep)) (h1 : f (coordinate13 hrep) = g (coordinate13 hrep)) : f = g := by
  have e : f.comp (MvPolynomial.aeval (val hrep)) = g.comp (MvPolynomial.aeval (val hrep)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [val, h0, h1]
  ext b
  obtain ⟨q, rfl⟩ := aeval_surjective hrep b
  exact AlgHom.congr_fun e q

omit hx hy h2 in
lemma genY_eq_aeval : genY hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 0) := by simp [val]

omit hx hy h2 in
lemma genX_eq_aeval : coordinate13 hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 1) := by simp [val]

end Lift

end nodal_chart_reduction_holds

namespace nodal_chart_reduction_holds

section Final
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hx hy h2 in
lemma formally_unramified_quotient_of_polynomial (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, derivative a})) :
    Algebra.FormallyUnramified O
      (integralClosureAdjoin O x ⧸ Ideal.span {genY hrep, aeval (coordinate13 hrep) (derivative a)}) := by
  set J := Ideal.span {genY hrep, aeval (coordinate13 hrep) (derivative a)} with hIndexJ
  let φ : O[X] →ₐ[O] integralClosureAdjoin O x ⧸ J := (Ideal.Quotient.mkₐ O J).comp (aeval (coordinate13 hrep))
  have hRootMemJ : genY hrep ∈ J := Ideal.subset_span (by simp)
  have hDerivMemJ : aeval (coordinate13 hrep) (derivative a) ∈ J := Ideal.subset_span (by simp)
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, q, rfl⟩ := rep hrep b
    refine ⟨p, ?_⟩
    have hy0 : Ideal.Quotient.mk J (genY hrep) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hRootMemJ
    simp [φ, hy0]
  have hk : RingHom.ker φ = Ideal.span {a, derivative a} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hm : aeval (coordinate13 hrep) p ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hp
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hm
      obtain ⟨c1, c2, rfl⟩ := rep hrep c
      obtain ⟨d1, d2, rfl⟩ := rep hrep d
      have hsq := genY_sq hrep h2
      obtain ⟨h0, -⟩ := gen_rep_eq_zero hrep hx hy (p := p - c2 * a - d1 * derivative a)
        (q := -(c1 + d2 * derivative a)) (by
          simp only [map_sub, map_mul, map_add, map_neg]
          linear_combination (-1 : integralClosureAdjoin O x) * hcd + aeval (coordinate13 hrep) c2 * hsq)
      rw [Ideal.mem_span_pair]
      exact ⟨c2, d1, by linear_combination -h0⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      constructor
      · show φ a = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [← genY_sq hrep h2]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_of_mem J hRootMemJ 2 (by norm_num))
      · show φ (derivative a) = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.2 hDerivMemJ
  exact Algebra.FormallyUnramified.of_equiv
    ((Ideal.quotientEquivAlgOfEq O hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs))

variable {δ : Derivation O (integralClosureAdjoin O x) (integralClosureAdjoin O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (ArithmeticCore.SmoothCurveData.jacobianDet2 (fun _ : Fin 1 => rel a) p))

include hδ in
lemma point_genY_eq_zero (h2u : IsUnit (2 : O)) {k : Type} [Field k] [Algebra O k] (p : integralClosureAdjoin O x →ₐ[O] k)
    (hp : ∀ b, p (δ b) = 0) : p (genY hrep) = 0 := by
  have := hp (coordinate13 hrep)
  rw [deriv_eq2 hrep hδ, map_neg, map_mul, map_ofNat, neg_eq_zero] at this
  have hTwoNe6 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  exact (mul_eq_zero.1 this).resolve_left hTwoNe6

include hx hy h2 hδ in
lemma nonempty_equiv_deriv_zeros_multiple_roots (h2u : IsUnit (2 : O)) (k : Type) [Field k] [Algebra O k] :
    Nonempty ({p : integralClosureAdjoin O x →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0}) := by
  have hc : ∀ c : {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0},
      (MvPolynomial.aeval ![0, c.1] : MvPolynomial (Fin 2) O →ₐ[O] k) (rel a) = 0 := by
    intro c
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [c.2.1]
  have hcx : ∀ c, liftOfRelation hrep hx hy h2 _ (hc c) (coordinate13 hrep) = c.1 := by
    intro c; rw [genX_eq_aeval hrep, lift_aeval_val]; simp
  have hPairVanish : ∀ c, liftOfRelation hrep hx hy h2 _ (hc c) (genY hrep) = 0 := by
    intro c; rw [genY_eq_aeval hrep, lift_aeval_val]; simp
  refine ⟨{
    toFun := fun p => ⟨p.1 (coordinate13 hrep), ?_, ?_⟩
    invFun := fun c => ⟨liftOfRelation hrep hx hy h2 _ (hc c), ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rw [Polynomial.aeval_algHom_apply, ← genY_sq hrep h2, map_pow, point_genY_eq_zero hrep hδ h2u p.1 p.2,
      zero_pow two_ne_zero]
  · rw [Polynomial.aeval_algHom_apply]
    have := p.2 (genY hrep)
    rwa [derivation_genY hrep hδ, map_neg, neg_eq_zero] at this
  · have hle : Ideal.span {genY hrep, aeval (coordinate13 hrep) (derivative a)} ≤
        RingHom.ker (liftOfRelation hrep hx hy h2 _ (hc c)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨hPairVanish c, ?_⟩
      show _ = _
      rw [← Polynomial.aeval_algHom_apply, hcx c]
      exact c.2.2
    exact fun b => hle (derivation_mem_span_pair hrep hδ b)
  · intro p
    apply Subtype.ext
    apply algHom_ext_of_gens hrep
    · rw [hPairVanish, point_genY_eq_zero hrep hδ h2u p.1 p.2]
    · rw [hcx]
  · intro c
    apply Subtype.ext
    exact hcx c

end Final

end nodal_chart_reduction_holds

namespace nodal_chart_reduction_holds

section Red
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hrep hx hy h2 in
lemma is_reduced_base_change (h2u : IsUnit (2 : O)) (hn : ∃ n, IsUnit (a.coeff n)) (k : Type) [Field k]
    [Algebra O k] :
    _root_.IsReduced (k ⊗[O] integralClosureAdjoin O x) := by
  set A : k[X] := a.map (algebraMap O k) with hADef
  have hA : A ≠ 0 := by
    obtain ⟨n, hn⟩ := hn
    intro h
    have := congrArg (coeff · n) h
    simp only [hADef, coeff_map, coeff_zero] at this
    exact (hn.map (algebraMap O k)).ne_zero this
  have hTwoNe6 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  have := adjoinRoot_isReduced A hA hTwoNe6
  have hBaseChange : ∀ {T : Type} [CommRing T] [Algebra O T] [Algebra k T] [IsScalarTower O k T] (t : T),
      aeval t A = aeval t a := fun t => aeval_map_algebraMap k t a
  have hAevalRoot : aeval (AdjoinRoot.of (quadraticRelation2 A) Polynomial.X) a = AdjoinRoot.of (quadraticRelation2 A) A := by
    rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, ← hBaseChange,
      aeval_X_left_apply]
  have hψ : (MvPolynomial.aeval ![AdjoinRoot.root (quadraticRelation2 A), AdjoinRoot.of (quadraticRelation2 A) Polynomial.X] :
      MvPolynomial (Fin 2) O →ₐ[O] AdjoinRoot (quadraticRelation2 A)) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [hAevalRoot, adjoinRoot_root_sq]
  let hScaledBound10 := liftOfRelation hrep hx hy h2 _ hψ
  let Ψ : k ⊗[O] integralClosureAdjoin O x →ₐ[k] AdjoinRoot (quadraticRelation2 A) :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) hScaledBound10 (fun _ _ => Commute.all _ _)
  have hEvalZero : (quadraticRelation2 A).eval₂
      (aeval ((1 : k) ⊗ₜ[O] coordinate13 hrep) : k[X] →ₐ[k] k ⊗[O] integralClosureAdjoin O x)
      ((1 : k) ⊗ₜ[O] genY hrep) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    simp only [AlgHom.coe_toRingHom]
    rw [hBaseChange,
      show ((1 : k) ⊗ₜ[O] coordinate13 hrep) = Algebra.TensorProduct.includeRight (coordinate13 hrep) from rfl,
      Polynomial.aeval_algHom_apply, ← genY_sq hrep h2, map_pow]
    rfl
  let adjoinRootHom : AdjoinRoot (quadraticRelation2 A) →ₐ[k] k ⊗[O] integralClosureAdjoin O x :=
    AdjoinRoot.liftAlgHom (quadraticRelation2 A) (aeval ((1 : k) ⊗ₜ[O] coordinate13 hrep)) ((1 : k) ⊗ₜ[O] genY hrep)
      hEvalZero
  have e : adjoinRootHom.comp Ψ = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    apply algHom_ext_of_gens hrep
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] genY hrep) = hScaledBound10 (genY hrep) by simp [Ψ]]
      rw [show hScaledBound10 (genY hrep) = AdjoinRoot.root (quadraticRelation2 A) by
        simp only [hScaledBound10]; rw [genY_eq_aeval hrep, lift_aeval_val]; simp]
      simp [adjoinRootHom]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] coordinate13 hrep) = hScaledBound10 (coordinate13 hrep) by simp [Ψ]]
      rw [show hScaledBound10 (coordinate13 hrep) = AdjoinRoot.of (quadraticRelation2 A) Polynomial.X by
        simp only [hScaledBound10]; rw [genX_eq_aeval hrep, lift_aeval_val]; simp]
      simp [adjoinRootHom]
  refine isReduced_of_injective Ψ (fun s t h => ?_)
  have := congrArg adjoinRootHom h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e] at this

end Red

end nodal_chart_reduction_holds

theorem nodal_chart_reduction_holds : NodalChartReduction := by
  intro hIndexJ hRepresent F K _ _ _ O _ x y a h2u hd hsq hn hU
  have hrep := fun z => hRepresent F K O x y a h2u hd hsq z
  obtain ⟨hx, hadj, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := hIndexJ O (integralClosureAdjoin O x) 1 (nodal_chart_reduction_holds.quadraticPresentation hrep hx hy hy2)
  have hDerivAeval : ∀ p, δ (MvPolynomial.aeval (nodal_chart_reduction_holds.val hrep) p) =
      MvPolynomial.aeval (nodal_chart_reduction_holds.val hrep)
        (ArithmeticCore.SmoothCurveData.jacobianDet2 (fun _ : Fin 1 => nodal_chart_reduction_holds.rel a) p) := hδ
  refine ⟨nodal_chart_reduction_holds.fin hrep, nodal_chart_reduction_holds.is_fraction_ring_of_adjoin_eq_top2 hrep hadj,
    fun k _ _ => nodal_chart_reduction_holds.is_reduced_base_change hrep hx hy hy2 h2u hn k, δ, ?_, ⟨1, _, hδ⟩, ?_,
    fun k _ _ => nodal_chart_reduction_holds.nonempty_equiv_deriv_zeros_multiple_roots hrep hx hy hy2 hDerivAeval h2u k⟩
  · intro h
    obtain ⟨u, hu⟩ := h2u
    have h0 : (2 : integralClosureAdjoin O x) * nodal_chart_reduction_holds.genY hrep = 0 := by
      have := nodal_chart_reduction_holds.deriv_eq2 hrep hDerivAeval
      rw [h, Derivation.zero_apply] at this
      simpa using this.symm
    have hinv : algebraMap O (integralClosureAdjoin O x) (u⁻¹ : Oˣ) * 2 = 1 := by
      rw [← map_ofNat (algebraMap O (integralClosureAdjoin O x)) 2, ← map_mul, ← hu, Units.inv_mul, map_one]
    have hz : nodal_chart_reduction_holds.genY hrep = 0 := by
      calc nodal_chart_reduction_holds.genY hrep
          = (algebraMap O (integralClosureAdjoin O x) (u⁻¹ : Oˣ) * 2) * nodal_chart_reduction_holds.genY hrep := by
            rw [hinv, one_mul]
        _ = algebraMap O (integralClosureAdjoin O x) (u⁻¹ : Oˣ) * (2 * nodal_chart_reduction_holds.genY hrep) := by ring
        _ = 0 := by rw [h0, mul_zero]
    apply hy
    have : y = 0 := congrArg Subtype.val hz
    rw [this]
    exact zero_mem _
  · unfold ArithmeticCore.SmoothCurveData.IsNodal2
    rw [nodal_chart_reduction_holds.span_range_deriv_eq hrep hDerivAeval h2u]
    exact nodal_chart_reduction_holds.formally_unramified_quotient_of_polynomial hrep hx hy hy2 hU

end ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair
