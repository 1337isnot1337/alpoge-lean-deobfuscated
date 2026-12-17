/- Reading edition
Defines ratRelation, the rational form of each relation, and normalizedRelationIdeal,
the span of the rational relations together with X - 1 at the lead coordinates.
jacobianMatrix3 is the Jacobian block of the relations with respect to the inr
variables only. cramerVectorField and tangentDerivation build, for each inl
coordinate t, the Cramer-rule derivation with jacobianMatrix3.det in coordinate t
and the negative adjugate correction in the inr coordinates;
tangent_derivation_relation_eq_zero shows it kills every ratRelation.
Under S.IsCompatibleLead lead, for t : S.GridBoundary lead,
tangent_derivation_preserves_ideal shows the derivation preserves
normalizedRelationIdeal. aeval_jacobian_det and aeval_rat_relation record that
evaluation commutes with the Jacobian determinant and with ratRelation.
-/

module
public import P.Vojta.B.BlockHeightBoundAssembly
public import P.Vojta.D.DerivationsOnFractionFields

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.IntegralDifferentialLift
open MvPolynomial ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.Derivation

theorem sum_smul_derivation_apply3 {ι A : Type} [CommRing A] [Algebra ℚ A] (s : Finset ι) (g : ι → A)
    (D : ι → Derivation ℚ A A) (y : A) : (∑ j ∈ s, g j • D j) y = ∑ j ∈ s, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

variable (S : System) (lead : S.B → S.σ)

def ratRelation (i : S.ν) : MvPolynomial (S.σ ⊕ S.ν) ℚ := map (algebraMap ℤ ℚ) (S.ρ i)

def normalizedRelationIdeal : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Ideal.span (Set.range (ratRelation S) ∪ Set.range fun s : S.σ => X (.inl (lead (S.β (.inl s)))) - 1)

def jacobianMatrix3 : Matrix S.ν S.ν (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Matrix.of fun i j => pderiv (.inr j) ((ratRelation S) i)

def cramerVectorField (t : S.σ) : S.σ ⊕ S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ :=
  Sum.elim (fun s => if s = t then (jacobianMatrix3 S).det else 0)
    (-(Matrix.mulVec (jacobianMatrix3 S).adjugate fun i => pderiv (.inl t) ((ratRelation S) i)))

def tangentDerivation (t : S.σ) : Derivation ℚ (MvPolynomial (S.σ ⊕ S.ν) ℚ) (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  ∑ l, (cramerVectorField S) t l • pderiv l

theorem tangent_derivation_apply (t : S.σ) (q : MvPolynomial (S.σ ⊕ S.ν) ℚ) :
    (tangentDerivation S) t q = ∑ l, (cramerVectorField S) t l * pderiv l q :=
  sum_smul_derivation_apply3 _ _ _ _

theorem tangent_derivation_X (t : S.σ) (l : S.σ ⊕ S.ν) : (tangentDerivation S) t (X l) = (cramerVectorField S) t l := by
  rw [tangent_derivation_apply]
  simp [pderiv_X, Pi.single_apply]

theorem tangent_derivation_relation_eq_zero (t : S.σ) (i : S.ν) : (tangentDerivation S) t ((ratRelation S) i) = 0 := by
  have h : Matrix.mulVec (jacobianMatrix3 S) (Matrix.mulVec (jacobianMatrix3 S).adjugate fun i => pderiv (.inl t) ((ratRelation S) i)) =
      (jacobianMatrix3 S).det • fun i => pderiv (.inl t) ((ratRelation S) i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : ∀ w : S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ,
      Matrix.mulVec (jacobianMatrix3 S) w = (jacobianMatrix3 S).det • (fun i => pderiv (.inl t) ((ratRelation S) i)) →
      ∑ x, w x * pderiv (.inr x) ((ratRelation S) i) = (jacobianMatrix3 S).det * pderiv (.inl t) ((ratRelation S) i) := by
    intro w hw
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [tangent_derivation_apply, Fintype.sum_sum_type]
  simp only [cramerVectorField, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, Finset.sum_neg_distrib]
  rw [key _ h]
  ring

theorem lead_ne_free_coord (hl : S.IsCompatibleLead lead) (t : S.GridBoundary lead) (s : S.σ) : lead (S.β (.inl s)) ≠ t.1 := by
  intro h
  apply t.2
  have := hl s
  rw [h] at this
  rw [this, h]

theorem tangent_derivation_preserves_ideal (hl : S.IsCompatibleLead lead) (t : S.GridBoundary lead) :
    ∀ a ∈ (normalizedRelationIdeal S) lead, (tangentDerivation S) t.1 a ∈ (normalizedRelationIdeal S) lead := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · rw [tangent_derivation_relation_eq_zero]; exact zero_mem _
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, tangent_derivation_X]
      simp only [cramerVectorField, Sum.elim_inl, if_neg ((lead_ne_free_coord S) lead hl t s)]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

theorem aeval_jacobian_det {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) :
    aeval x (jacobianMatrix3 S).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [jacobianMatrix3, ratRelation, pderiv_map, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [aeval_map_algebraMap]

theorem aeval_rat_relation {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) (i : S.ν) :
    aeval x ((ratRelation S) i) = aeval x (S.ρ i) := by
  rw [ratRelation, aeval_map_algebraMap]

end ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.IntegralDifferentialLift
