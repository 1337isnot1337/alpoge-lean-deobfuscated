/- Reading edition
Defines a Sylvester style block matrix from a vertex product polynomial and coefficient
slots, computes its entries in each block, and splits its action into a multiplication
part plus a slot sum.
-/

module
public import P.AuxiliaryBounds.S.SylvesterCoefficientVectors
public import P.ZeroEstimates.A.AuxiliaryPolynomialSlotMatrix

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
open AuxiliaryTheory Polynomial
open ZeroEstimates.SlotMatrix (blockPoly slotExponent2 slot_exponent_sum_eq natDegree_slot_le reflect_slot_swap coeff_zero_linearPoly_mul coeff_succ_linearPoly_mul natDegree_linearPoly_pow_le natDegree_prod_linearPoly_pow_le reflect_linearPoly reflect_linearPoly_pow reflect_prod_linearPoly_pow linearPoly_coprime_of_det_ne_zero linearPoly_not_dvd_nonzero_const slot_coeffs_eq_zero_of_relation)

section ConeSection
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ} (E : h.ExpansionData k) (s : Fin k → ℕ)
  (e : ℕ)

def vertexRow (v : Fin k) (a : Fin 2) : L × L := (E.g v a 0, E.g v a 1)

def sylvesterBlockMatrix : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) L := fun r c =>
  Sum.elim (fun j : Fin e => (jointLinearProduct E s * X ^ (j : ℕ)).coeff r)
    (fun p => (blockPoly s e (vertexRow E) p).coeff r) c

theorem productPoly_eq_prod : jointLinearProduct E s = ∏ v, linearPoly (vertexRow E v 0) ^ s v := rfl

theorem sylvesterBlock_inl (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    sylvesterBlockMatrix E s e r (Sum.inl j) = LocalModels.multMatrix (jointLinearProduct E s) e (e + ∑ v, s v) r j := rfl

theorem sylvesterBlock_inr (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    sylvesterBlockMatrix E s e r (Sum.inr p) = (blockPoly s e (vertexRow E) p).coeff r := rfl

theorem action_sylvesterBlock_split (x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W) :
    act2 h.W.M.W (sylvesterBlockMatrix E s e) x =
      act2 h.W.M.W (LocalModels.multMatrix (jointLinearProduct E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, coeffVector6 (e + ∑ v, s v) (blockPoly s e (vertexRow E) p) (x (Sum.inr p)) := by
  funext r
  simp only [arithmeticAction_apply, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, coeffVector6, sylvesterBlock_inl, sylvesterBlock_inr]

end ConeSection

end ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
