/- Reading edition
Uses rational translations and subgroup restriction to realize a residue-class projection
as a weight-two cusp form on Γ1(M) when h² divides M.
-/

module
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions
import P.Consequences.R.ResidueClassFourierProjection

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup
  ModularForm
open scoped MatrixGroups ModularForm Pointwise

private def restrictCuspForm {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hle : Γ' ≤ Γ)
    (f : CuspForm Γ k) : CuspForm Γ' k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (hle hγ)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono hle)

private lemma translate_conj_gamma1_mem_gamma0 {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) (j : ℕ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 M) :
    upperRightHom ((j : ℝ) / h) * mapGL ℝ γ * (upperRightHom ((j : ℝ) / h))⁻¹ ∈
      (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Gamma1_mem] at hγ
  obtain ⟨hGammaZero, hGammaOne, hGammaLower⟩ := hγ
  have hhSqDvdM : ((h : ℤ) ^ 2) ∣ (M : ℤ) := by exact_mod_cast hM
  have hMDvdLower : (M : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hGammaLower
  have hDvdTopLeft : (M : ℤ) ∣ γ 0 0 - 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ _).1 (by simpa using hGammaZero.symm)
  have hMDvdSub : (M : ℤ) ∣ γ 1 1 - 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ _).1 (by simpa using hGammaOne.symm)
  obtain ⟨m, hm⟩ : (h : ℤ) ^ 2 ∣ γ 1 0 := hhSqDvdM.trans hMDvdLower
  obtain ⟨e, he⟩ : (h : ℤ) ∣ γ 1 1 - γ 0 0 := by
    have := (dvd_pow_self (h : ℤ) two_ne_zero).trans hhSqDvdM
    have h2 := this.trans (dvd_sub hMDvdSub hDvdTopLeft)
    simpa using h2
  have hDet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0 + h * m * j, γ 0 1 + e * j - m * j ^ 2;
    γ 1 0, γ 1 1 - h * m * j], by
      rw [Matrix.det_fin_two_of]
      linear_combination hDet + ((h : ℤ) * m * j) * he + (m * (j : ℤ) ^ 2 - e * j) * hm⟩
  refine Subgroup.mem_map.2 ⟨γ', ?_, ?_⟩
  · rw [Gamma0_mem]; simpa [γ'] using hGammaLower
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    have hLowerEq : ((γ 1 0 : ℤ) : ℝ) = (h : ℝ) ^ 2 * m := by exact_mod_cast hm
    have heR : ((γ 1 1 : ℤ) : ℝ) = γ 0 0 + (h : ℝ) * e := by
      rw [← sub_eq_iff_eq_add']; exact_mod_cast he
    ext i k
    rw [show ((mapGL ℝ γ' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i k =
      ((γ' : Matrix (Fin 2) (Fin 2) ℤ) i k : ℝ) from rfl]
    fin_cases i <;> fin_cases k <;>
      simp [γ', Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mapGL_coe_matrix,
        map_apply_coe]
    all_goals try simp only [hLowerEq, heR]
    all_goals field_simp
    all_goals ring

private lemma coe_restrict_cusp_form {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hle : Γ' ≤ Γ)
    (f : CuspForm Γ k) : ⇑(restrictCuspForm hle f) = ⇑f :=
  rfl

theorem residue_class_cusp_form_exists : ResidueClassCuspFormExistence := by
  rintro a M h x hM hxRel ⟨f, hf⟩
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hxRel
    omega
  have : NeZero h := ⟨hh⟩
  have hle : ∀ k : ZMod h, (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (upperRightHom ((k.val : ℝ) / h))⁻¹ •
        (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) := by
    intro k g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
    exact translate_conj_gamma1_mem_gamma0 hh hxRel k.val hγ
  refine ⟨(h : ℂ)⁻¹ • ∑ k : ZMod h, ZMod.stdAddChar (-(k * x)) •
      restrictCuspForm (hle k) (CuspForm.translate f (upperRightHom ((k.val : ℝ) / h))), ?_⟩
  rw [residue_class_series_eq_slash_average M h f a x hM hf]
  have hcoe : ∀ G : ZMod h → CuspForm (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) 2,
      ⇑(∑ k, G k) = ∑ k, ⇑(G k) := fun G ↦
    map_sum (FunLike.coeAddMonoidHom (CuspForm (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) 2) ℍ ℂ) G _
  rw [FunLike.coe_smul, hcoe]
  simp only [FunLike.coe_smul, coe_restrict_cusp_form]
  rfl

end ArithmeticResults
