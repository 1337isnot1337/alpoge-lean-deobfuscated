/- Reading edition
Constructs an asymptotic restriction by taking preimages under a point evaluation map and
requiring membership in its domain subring.
-/

module
public import P.Consequences.S.SpecializationPipelineStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.Curves2

open ArithmeticCore.V

namespace AsymptoticRestrictionPullback

variable {L F : Type} [Field L] [Field F] (z : RationalPoint2 L F)

private theorem val_eq_hom_of_mem4 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem val_add6 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem4 z ha, val_eq_hom_of_mem4 z hb, val_eq_hom_of_mem4 z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem val_mul16 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem4 z ha, val_eq_hom_of_mem4 z hb, val_eq_hom_of_mem4 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_neg2 {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [val_eq_hom_of_mem4 z ha, val_eq_hom_of_mem4 z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem4 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem4 z z.A.one_mem, ← map_one z.φ]
  rfl

end AsymptoticRestrictionPullback

open AsymptoticRestrictionPullback in
theorem exists_asymptotic_restriction_pullback : AsymptoticRestrictionPullback := by
  intro L F M _ _ _ _ N S z hz
  refine ⟨{
    V := fun α ρ l => {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
    mono := fun α ρ ρ' l l' hρ hl a ha => ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
    zero_mem := fun α ρ l => ⟨z.A.zero_mem, by rw [val_zero2]; exact S.zero_mem α ρ l⟩
    one_mem := ⟨z.A.one_mem, by rw [val_one2]; exact S.one_mem⟩
    neg_mem := fun α ρ l a ha => ⟨z.A.neg_mem ha.1, by rw [val_neg2 z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
    add_mem := fun α ρ l a b ha hb =>
      ⟨z.A.add_mem ha.1 hb.1, by rw [val_add6 z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
    mul_mem := fun α β ρ ρ' l l' a b ha hb =>
      ⟨z.A.mul_mem ha.1 hb.1, by rw [val_mul16 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
    inv_mem := fun j hj => by
      have e : algebraMap ℚ L (j : ℚ)⁻¹ = (j : L)⁻¹ := by simp
      refine ⟨e ▸ (hz j hj).1, ?_⟩
      rw [e, (hz j hj).2]
      simpa using S.inv_mem j hj }, fun α ρ l a => Iff.rfl⟩

end ArithmeticResults.Curves2
