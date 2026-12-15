/- Reading edition
Defines a filtration of functions with bounded poles that are integral on a cover, and the
residue vectors of their trace polynomials, proving linearity, monotonicity, shift by X,
and degree bounds.
-/

import P.Arithmetic.H.HomogenizedPolynomialVectorTower
import P.Arithmetic.P.PoleOrderTraceDegreeBounds
import P.Arithmetic.R.ReductionOfPolynomialEvaluations

noncomputable section
namespace ArithmeticCore.Pipeline.PolynomialTraceGeneration
open coordinateData.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (f : L)

def integralRiemannRochSpace (n : ℕ) : Submodule W L where
  carrier := {x | x ∈ combinedStageValue (n • (principalDivisorOfFunction K f)⁻) ∧ ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun V hV => add_mem (ha.2 V hV) (hb.2 V hV)⟩
  zero_mem' := ⟨zero_mem _, fun V _ => zero_mem _⟩
  smul_mem' c x hx := ⟨(combinedStageValue _).smul_mem (c : K) hx.1, fun V hV => by
    change (c : K) • x ∈ V.V
    rw [Algebra.smul_def]; exact mul_mem ((V.above c).2 c.2) (hx.2 V hV)⟩

theorem mem_stable_coords_iff {n : ℕ} {x : L} : x ∈ integralRiemannRochSpace W f n ↔ x ∈ combinedStageValue (n • (principalDivisorOfFunction K f)⁻) ∧ ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V := Iff.rfl

theorem has_trace_add {x y : L} {p q : K[X]} (hp : HasPolynomialTrace f x p) (hq : HasPolynomialTrace f y q) : HasPolynomialTrace f (x + y) (p + q) := by
  rw [HasPolynomialTrace, map_add, IntermediateField.coe_add, hp, hq, map_add]

theorem has_trace_smul {x : L} {p : K[X]} (hp : HasPolynomialTrace f x p) (c : K) : HasPolynomialTrace f (c • x) (c • p) := by
  have e : c • x = (algebraMap K K⟮f⟯ c) • x := (algebraMap_smul K⟮f⟯ c x).symm
  rw [HasPolynomialTrace, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_smul, Algebra.smul_def]
  rfl

theorem has_trace_mul_generator {x : L} {p : K[X]} (hp : HasPolynomialTrace f x p) : HasPolynomialTrace f (f * x) (X * p) := by
  have e : f * x = (AdjoinSimple.gen K f) • x := rfl
  rw [HasPolynomialTrace, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_mul, aeval_X]
  rfl

theorem has_trace_zero : HasPolynomialTrace f (0 : L) (0 : K[X]) := by simp [HasPolynomialTrace]

theorem has_trace_unique (hf : Transcendental K f) {x : L} {p q : K[X]} (hp : HasPolynomialTrace f x p) (hq : HasPolynomialTrace f x q) :
    p = q := by
  have : aeval f (p - q) = 0 := by rw [map_sub, ← hp, ← hq, sub_self]
  by_contra hpq
  exact hf ⟨p - q, sub_ne_zero.2 hpq, this⟩

variable {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)

def T (n : ℕ) : Submodule (ResidueField W) (Fin d → (ResidueField W)[X]) where
  carrier := {v | ∃ x ∈ integralRiemannRochSpace W f n, ∃ P : Fin d → W[X], (∀ a, HasPolynomialTrace f (x * β a) ((P a).map (algebraMap W K))) ∧
    v = fun a => (P a).map (residue W)}
  add_mem' := by
    rintro _ _ ⟨x, hx, P, hP, rfl⟩ ⟨y, hy, Q, hQ, rfl⟩
    refine ⟨x + y, add_mem hx hy, P + Q, fun a => ?_, by funext a; simp⟩
    rw [add_mul, Pi.add_apply, Polynomial.map_add]; exact has_trace_add f (hP a) (hQ a)
  zero_mem' := ⟨0, zero_mem _, 0, fun a => by simpa using has_trace_zero (K := K) f, by funext a; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, P, hP, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨c • x, Submodule.smul_mem _ c hx, c • P, fun a => ?_, by funext a; simp [Polynomial.map_smul]⟩
    have := has_trace_smul f (hP a) (c : K)
    rw [Pi.smul_apply, Polynomial.map_smul]
    change HasPolynomialTrace f (((c : K) • x) * β a) _
    rwa [smul_mul_assoc]

variable [IsAlgClosed K] [hasGraphSizeBound K L]

theorem stable_coords_mono {n : ℕ} (hf : f ≠ 0) : integralRiemannRochSpace W f n ≤ integralRiemannRochSpace W f (n + 1) := fun x hx =>
  ⟨divisor_space_mono (fun P => by
    have := (pole_divisor_spec (k := K) hf).nonneg2 P
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_succ]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    nlinarith) hx.1, hx.2⟩

theorem generator_mem_pole_space (hf : f ≠ 0) : f ∈ combinedStageValue ((principalDivisorOfFunction K f)⁻) := mem_riemann_roch_iff_valuation_le.2 fun P => by
  rw [pole_divisor_spec hf P]; exact le_max_right _ _

theorem generator_mul_mem_succ {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ residualTranscendenceLocus W f, f ∈ V.V) {x : L} (hx : x ∈ integralRiemannRochSpace W f n) :
    f * x ∈ integralRiemannRochSpace W f (n + 1) := by
  refine ⟨?_, fun V hV => mul_mem (hfc V hV) (hx.2 V hV)⟩
  have := mul_mem_combinedStageValue (generator_mem_pole_space f hf) hx.1
  rwa [add_comm, ← succ_nsmul] at this

theorem filtration_le_succ {n : ℕ} (hf : f ≠ 0) : T W f β n ≤ T W f β (n + 1) := by
  rintro _ ⟨x, hx, P, hP, rfl⟩; exact ⟨x, stable_coords_mono W f hf hx, P, hP, rfl⟩

theorem x_smul_mem_trace_module_succ {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ residualTranscendenceLocus W f, f ∈ V.V) {v} (hWitness : v ∈ T W f β n) :
    (X : (ResidueField W)[X]) • v ∈ T W f β (n + 1) := by
  obtain ⟨x, hx, P, hP, rfl⟩ := hWitness
  refine ⟨f * x, generator_mul_mem_succ W f hf hfc hx, fun a => X * P a, fun a => ?_, by funext a; simp⟩
  rw [Polynomial.map_mul, Polynomial.map_X, mul_assoc]; exact has_trace_mul_generator f (hP a)

theorem trace_module_degree_le (hf : Transcendental K f)
    (hIntClosureIff : ∀ x, x ∈ hScaleBound10 (⊤ : Subring K) f⁻¹ ↔ ∀ Q : Place2 K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (hTraceExists : ∀ x ∈ hScaleBound10 (⊤ : Subring K) f⁻¹, ∃ q : K[X], HasPolynomialTrace f⁻¹ x q)
    {C : ℕ} (hC : ∀ a, β a ∈ combinedStageValue (C • (principalDivisorOfFunction K f)⁻)) {n : ℕ} {v} (hWitness : v ∈ T W f β n) (a : Fin d) :
    (v a).natDegree ≤ n + C := by
  obtain ⟨x, hx, P, hP, rfl⟩ := hWitness
  have hm : x * β a ∈ combinedStageValue ((n + C) • (principalDivisorOfFunction K f)⁻) := by
    rw [add_smul]; exact mul_mem_combinedStageValue hx.1 (hC a)
  refine (natDegree_map_le).trans ?_
  rw [← natDegree_map_eq_of_injective (f := algebraMap W K) Subtype.val_injective]
  exact trace_poly_degree_le hf hIntClosureIff hTraceExists hm (hP a)

end ArithmeticCore.Pipeline.PolynomialTraceGeneration
