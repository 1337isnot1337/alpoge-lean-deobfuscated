/- Reading edition
Shows the orbit height of a Hecke translate times the squared norm of a nonzero integer
lattice combination equals m·Im τ.
-/

module

public import P.AdditionalResults.O.OrbitHeightAttained
public import P.AdditionalResults.H.HeckeRepresentativeMembership

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

theorem exists_orbitHeight_mul_norm_eq {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ heckeReps m)
    (τ : ℍ) : ∃ c e : ℤ, (c, e) ≠ 0 ∧
      orbitHeight (heckeAct x τ) * ‖(c : ℂ) * (x.1 * τ + x.2.1) + e * x.2.2‖ ^ 2 = m * τ.im := by
  obtain ⟨γ, hγ⟩ := exists_smul_im_eq_orbitHeight (heckeAct x τ)
  obtain ⟨hDep2, hm, -⟩ := mem_heckeReps_iff.mp hx
  have hdNonneg : x.2.2 ≠ 0 := by
    rintro h
    exact hm (by rw [← hDep2, h, mul_zero])
  have hd : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hdNonneg
  have hτ' := coe_heckeAct hx τ
  set w : ℂ := ((γ 1 0 : ℤ) : ℂ) * (x.1 * τ + x.2.1) + ((γ 1 1 : ℤ) : ℂ) * x.2.2 with hw
  have hden : denom γ (heckeAct x τ) = w / x.2.2 := by
    rw [ModularGroup.denom_apply, hτ', hw]
    field_simp
  have hMapAux4 : (heckeAct x τ).im = x.1 * τ.im / x.2.2 := by
    rw [← UpperHalfPlane.coe_im, hτ']
    simp [Complex.div_natCast_im]
  refine ⟨γ 1 0, γ 1 1, ?_, ?_⟩
  · intro h
    have hDetAux4 := γ.det_coe
    rw [Matrix.det_fin_two] at hDetAux4
    simp only [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at hDetAux4
    simp at hDetAux4
  · have hw0 : w ≠ 0 := by
      intro h0
      apply UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) (heckeAct x τ)
      rw [show denom (γ : GL (Fin 2) ℝ) (heckeAct x τ) = denom γ (heckeAct x τ) from rfl,
        hden, h0, zero_div]
    rw [← hγ, ModularGroup.im_smul_eq_div_normSq, hden, hMapAux4, Complex.normSq_div,
      Complex.normSq_natCast, ← Complex.sq_norm, ← hDep2]
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hd' : (x.2.2 : ℝ) ≠ 0 := by exact_mod_cast hdNonneg
    push_cast
    field_simp
    rfl

end ModularInvariant
