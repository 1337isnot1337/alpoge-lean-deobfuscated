/- Reading edition
Shows that two good integral models related by a matrix conjugation force the scaling
factor to be a valuation unit, and derives the rigidity of good models from the form laws.
-/

import P.Varieties.E.EquationAndFormLawImplications

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties2
namespace GoodModelRigidityAux
variable {s N : ℕ} {L : Type} [Field L] {O : ValuationSubring L}

theorem one2 {v : L} {H : MultiForm s N L} (a : IsPrimitive6 O (C 1 * H)) (b : IsPrimitive6 O (C v * H)) : O.valuation v = 1 := by
  rw [C_1, one_mul] at a
  obtain ⟨α, h⟩ := a.2
  obtain ⟨β, h'⟩ := b.2
  have u := (O.valuation_le_one_iff _).2 (b.1 α)
  rw [coeff_C_mul, map_mul, h, mul_one] at u
  rw [coeff_C_mul, map_mul] at h'
  exact u.antisymm (h'.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (a.1 β))))

theorem exists_GL_smul2 (g : GL (Fin N) L) (t : Lˣ) : ∃ g' : GL (Fin N) L, g'.val = (t : L) • g.val ∧ (g'⁻¹).val = (t : L)⁻¹ • (g⁻¹).val :=
  ⟨⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by rw [smul_mul_smul_comm, mul_inv_cancel₀ t.ne_zero, one_smul, g.mul_inv], by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ t.ne_zero, one_smul, g.inv_mul]⟩, rfl, rfl⟩

theorem mem_of_valuation_eq_one_mul_mem {t y : L} (h : O.valuation t = 1) (m : t * y ∈ O) : y ∈ O := by
  rw [← O.valuation_le_one_iff] at m ⊢
  rwa [map_mul, h, one_mul] at m

end GoodModelRigidityAux

open GoodModelRigidityAux in
theorem good_model_rigidity_proof : FormLaws → ScaledIntegralTransformExists → IdealBaseChangeCompat → GoodModelLaws → GoodModelRigidity := by
  intro hMain sep cl fl s N n d a b L _ O _ F u g a0 d0 mu fa ⟨pr, I, hI, hIBound, e, γ, hc⟩
  obtain ⟨-, f2, hF3⟩ := fl s N n d a b L O F mu
  obtain ⟨t, ht⟩ := sep N n d a b e L O I _ γ g a0 hc hIBound fa.2 (fun v f v0 h => by
    rw [Ideal.mem_comap] at h ⊢
    rw [map_mul, map_C] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (((map_ne_zero_iff _ O.subtype_injective).2 v0).isUnit.map C)).1 h) (by
    rw [hI, f2, (cl N L L O O (RingHom.id _) _ fun _ => rfl).1, defectIdeal, (hMain.sat N L _).2.1])
  obtain ⟨g', g1, g2⟩ := exists_GL_smul2 g t
  have hg : ∀ i j, g'.val i j ∈ O ∧ (g'⁻¹).val i j ∈ O := fun i j => by
    rw [g1, g2]
    exact ht i j
  have e1 : C (u : L) * linearSubst4 g.val F = C ((u : L) * ((t : L) ^ ((s + 1) * d))⁻¹) * linearSubst4 g'.val F := by
    rw [g1, ((hMain.linearSubst4 s N L F).2.2.2.1 d mu).2.1, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ (pow_ne_zero _ t.ne_zero)]
  rw [e1] at pr ⊢
  have v := one2 ((hF3 fa).2.1 1 g' (map_one _) hg).1 pr
  refine ⟨(hF3 fa).2.1 _ g' v hg, fun u1 i j => ?_⟩
  rw [u1, Units.val_one, one_mul, map_inv₀, inv_eq_one, map_pow,
    pow_eq_one_iff_of_nonneg zero_le' (mul_ne_zero s.succ_ne_zero d0.ne')] at v
  exact ⟨mem_of_valuation_eq_one_mul_mem v (ht i j).1, mem_of_valuation_eq_one_mul_mem (by rw [map_inv₀, v, inv_one]) (ht i j).2⟩

end ProjectiveVarieties2
