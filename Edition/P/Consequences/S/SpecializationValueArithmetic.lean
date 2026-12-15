/- Reading edition
Proves that specialization values respect zero, one, addition, subtraction,
multiplication, finite sums, powers and inverses on the valuation ring, and that
polynomial relations persist after specialization.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Consequences.B.BaseChangeOfCurveModels

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace SpecializationArithmetic
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

section EvaluationTupleBounds
variable {L F : Type} [Field L] [Field F] (z : RationalPoint2 L F)

lemma val_eq_apply {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [RationalPoint2.val, h]

lemma val_mul2 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_apply z (mul_mem ha hb), val_eq_apply z ha, val_eq_apply z hb, ← map_mul]
  rfl

lemma val_add2 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_apply z (add_mem ha hb), val_eq_apply z ha, val_eq_apply z hb, ← map_add]
  rfl

lemma val_sub3 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [val_eq_apply z (sub_mem ha hb), val_eq_apply z ha, val_eq_apply z hb, ← map_sub]
  rfl

lemma val_zero5 : z.val 0 = 0 := by
  rw [val_eq_apply z (zero_mem z.A)]
  exact map_zero z.φ

lemma val_one5 : z.val 1 = 1 := by
  rw [val_eq_apply z (one_mem z.A)]
  exact map_one z.φ

lemma sum_mem_and_val_sum {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_zero5, (zero_mem z.A)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add2 z h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma ne_zero_of_val_ne_zero {a : L} (h : z.val a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, val_zero5])

lemma val_inv4 {a : L} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have h1 : z.val a * z.val a⁻¹ = 1 := by
    rw [← val_mul2 z ha hi, mul_inv_cancel₀ (ne_zero_of_val_ne_zero z h0), val_one5]
  exact eq_inv_of_mul_eq_one_right h1
lemma val_pow4 {a : L} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => simp [val_one5]
  | succ n ih => rw [pow_succ, val_mul2 z (pow_mem ha n) ha, ih, pow_succ]
end EvaluationTupleBounds

section CurveValueSqrtCount
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : points2 F K}
  {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = residueValue O f)
include hφ

lemma value_mul2 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    residueValue O (a * b) = residueValue O a * residueValue O b := by
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

lemma value_add {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    residueValue O (a + b) = residueValue O a + residueValue O b := by
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

lemma value_sub {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    residueValue O (a - b) = residueValue O a - residueValue O b := by
  rw [← hφ ⟨a - b, sub_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_sub]
  rfl

lemma value_zero2 : residueValue O 0 = 0 := by
  rw [← hφ ⟨0, (zero_mem O.1)⟩]
  exact map_zero φ

lemma value_one2 : residueValue O 1 = 1 := by
  rw [← hφ ⟨1, (one_mem O.1)⟩]
  exact map_one φ

lemma sum_mem_and_value_sum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ residueValue O (∑ i ∈ s, f i) = ∑ i ∈ s, residueValue O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [value_zero2 hφ, (zero_mem O.1)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, value_add hφ h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma ne_zero_of_value_ne_zero {a : K} (h : residueValue O a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, value_zero2 hφ])

lemma value_inv {a : K} (ha : a ∈ O.1) (hi : a⁻¹ ∈ O.1) (h0 : residueValue O a ≠ 0) :
    residueValue O a⁻¹ = (residueValue O a)⁻¹ := by
  have h1 : residueValue O a * residueValue O a⁻¹ = 1 := by
    rw [← value_mul2 hφ ha hi, mul_inv_cancel₀ (ne_zero_of_value_ne_zero hφ h0), value_one2 hφ]
  exact eq_inv_of_mul_eq_one_right h1

lemma evalEval_value_eq_zero (hc : ∀ c : F, residueValue O (algebraMap F K c) = c) (G : F[X][X]) {a b : K}
    (ha : a ∈ O.1) (hb : b ∈ O.1) (h : G.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b = 0) :
    G.evalEval (residueValue O a) (residueValue O b) = 0 := by
  let ι : F →+* O.1 :=
    { toFun := fun c => ⟨algebraMap F K c, O.2.1 c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun c d => Subtype.ext (map_mul _ c d)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c d => Subtype.ext (map_add _ c d) }
  let h₁ : F[X] →+* O.1 := eval₂RingHom ι ⟨a, ha⟩
  have hK : O.1.subtype.comp h₁ = (aeval a : F[X] →ₐ[F] K).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp [h₁, ι]
    · simp [h₁]
  have hF : φ.comp h₁ = (aeval (residueValue O a) : F[X] →ₐ[F] F).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hφ]
      exact hc c
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      exact hφ _
  have h0 : G.eval₂ h₁ ⟨b, hb⟩ = 0 := by
    apply Subtype.ext
    have := hom_eval₂ G h₁ O.1.subtype ⟨b, hb⟩
    rw [hK] at this
    simpa using this.trans h
  have := hom_eval₂ G h₁ φ ⟨b, hb⟩
  rw [h0, map_zero, hF, hφ] at this
  rw [CurveBaseChangeProperties.evalEval_eq_eval_aeval]
  exact this.symm
lemma value_pow2 {a : K} (ha : a ∈ O.1) (n : ℕ) : residueValue O (a ^ n) = residueValue O a ^ n := by
  induction n with
  | zero => simp [value_one2 hφ]
  | succ n ih => rw [pow_succ, value_mul2 hφ (pow_mem ha n) ha, ih, pow_succ]
end CurveValueSqrtCount

end SpecializationArithmetic
end ArithmeticResults.Curves2
