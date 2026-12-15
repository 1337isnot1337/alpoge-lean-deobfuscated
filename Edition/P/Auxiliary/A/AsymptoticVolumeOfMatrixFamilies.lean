/- Reading edition
Defines asymptotic volume of matrix families over subfamilies and fullness, then shows
reductions with exponential matrix bounds give asymptotic volume inequalities, with
explicit limits for scalar matrix families.
-/

module

public import P.Auxiliary.S.SubFamilyReductionCalculus
public import P.Auxiliary.R.RationalVolumeComparisonEstimates

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ConeMatrices
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} {σ : UltrafilterScale} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : DegreeTheory A)
  {a : ℝ} {X X' : SubFamily A σ} {t : X.MatrixFamily ρ} {t' : X'.MatrixFamily ρ}

def volume3 (X : SubFamily A σ) (t : X.MatrixFamily ρ) (J : ℕ) : ℝ := d.rationalVolume (X.S J) (t J)

def Full2 (X : SubFamily A σ) (t : X.MatrixFamily ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem reducesTo.full2 (h : reducesTo a X' t' X t) (full : Full2 X' t') : Full2 X t := by
  obtain ⟨g, -, hg⟩ := h
  filter_upwards [hg, full] with J hg hIndexJ
  rw [eq_top_iff, ← hIndexJ]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (hg x hx).1, (hg x hx).2.symm⟩
theorem dim_top (A : ArithmeticModel) (ρ : Type) [Fintype ρ] : FiniteRankModel.size2 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FiniteRankModel.dim_top, A.mass, mul_one]
theorem reducesTo.volume_le_with_scale_error (h : reducesTo a X' t' X t) (full : Full2 X' t') :
    AsymptoticLE σ (volume3 d X' t') fun J => volume3 d X t J + Fintype.card ρ * a * σ.u J := by
  obtain ⟨g, hg, hS⟩ := id h
  refine AsymptoticLE.of_const_mul_error (K := Fintype.card ρ + 1) (by positivity) fun ε hε => ?_
  filter_upwards [hS, full, h.full2 full, hg ε hε, (SubFamily.growth_card_sum X X').eventually_error_le_mul_scale (div_pos hε three_pos)]
    with J hS hJ' hIndexJ hShear3 exists_homogenization12
  have := d.degree_le_of_bounded_shear (X.word J) (X'.word J) (Real.exp_pos _) hShear3
    (map_le_iff_le_comap3.2 fun x hx => (hS x hx).1)
    (fun x hx => by simp [arithmeticAction_sub_apply, arithmeticAction_mul_apply, (hS x hx).2]) (hJ'.trans hIndexJ.symm)
  rw [hIndexJ, dim_top, Real.log_exp] at this
  simp only [volume3, Fintype.card_sum] at *
  nlinarith
theorem reducesTo.normalized_volume_limit_le (h : reducesTo a X' t' X t) (full : Full2 X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => volume3 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => volume3 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.volume_le_with_scale_error d full).normalized_volume_limit_le h' <|
    (h''.add (tendsto_mul_scale_div_scale σ _)).congr fun _ => (add_div _ _ _).symm
theorem reducesTo.volume_le_of_zero_error (h : reducesTo 0 X' t' X t) (full : Full2 X' t') :
    AsymptoticLE σ (volume3 d X' t') (volume3 d X t) := by
  simpa using h.volume_le_with_scale_error d full
theorem volume_add_le_upper_block_volume {s : X'.MatrixFamily ρ'} (w : X'.MatrixFamily ρ) (full : Full2 X t) (hFullS : Full2 X' s) :
    AsymptoticLE σ (fun J => volume3 d X t J + volume3 d X' s J)
      (volume3 d (X.append2 X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, hFullS, (SubFamily.growth_card_sum X X').eventually_error_le_mul_scale hε] with J hIndexJ hJ' exists_homogenization12
  have := d.degree_blockSum_ge (X.word J) (X'.word J) (w J) hIndexJ hJ'
  simp only [volume3, Fintype.card_sum] at *
  linarith
theorem height_reindex_eq {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.Generated S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.rationalVolume S' t' = d.rationalVolume S t := by
  classical
  have ha : equivMatrix ℚ e = selectionMatrix ℚ e.symm := by ext; simp [equivMatrix, selectionMatrix, Equiv.eq_symm_apply]
  obtain rfl : t' = t.submatrix id e.symm := by ext k i; simpa using ht k (e.symm i)
  rw [show S' = perm_matrix e S from SubmoduleModel.Sub.ext fun x => by
    simp [hm, ha, -arithmeticAction_selection, arithmeticAction_selection_apply, Equiv.comp_symm_eq]]
  exact d.rationalVolume_reindex e (.refl ρ) hS t

theorem full_scaled_identity (φ : ℝ) : Full2 (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) := by
  classical
  exact .of_forall fun J => SubmoduleModel.Sub.map_top_of_rightInverse (s := (rationalExp (σ.u J) (-φ))⁻¹ • 1)
    (by simp [scalarMatrix, (rational_exp_pos _ _).ne'])
theorem tendsto_scaled_identity_volume (φ : ℝ) :
    Tendsto (fun J => volume3 d (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) J / σ.u J) σ.𝒰
      (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_log_rational_exp_div_scale σ (-φ)).const_mul (Fintype.card ρ : ℝ)).congr fun J => ?_
  rw [volume3, scalarMatrix, d.rationalVolume_smul generated_top _ (rational_exp_pos _ _).ne', d.rationalVolume_one generated_top, SubmoduleModel.Sub.map_one2,
    dim_top, abs_of_pos (by exact_mod_cast rational_exp_pos _ _), zero_add, mul_div_assoc]
omit [Fintype ρ] in
theorem reducesTo.compare_rescaled_matrices (t : X.MatrixFamily ρ) (ϑ outerShift : ℝ) :
    reducesTo (outerShift - ϑ) X (fun J => rationalExp (σ.u J) outerShift • t J) X fun J => rationalExp (σ.u J) ϑ • t J := by
  refine .of_scalar (c := fun J => rationalExp (σ.u J) outerShift * (rationalExp (σ.u J) ϑ)⁻¹)
    (sub_eq_add_neg outerShift ϑ ▸ (scalar_exp_bound_rational_exp σ outerShift).mul (scalar_exp_bound_inv_rational_exp σ ϑ)) fun J => ?_
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ (rational_exp_pos _ _).ne', mul_one]
theorem compare_scaled_identities (φ φ' : ℝ) :
    reducesTo (φ - φ') (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ') (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) := by
  classical
  exact (reducesTo.compare_rescaled_matrices (X := SubFamily.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
theorem MatrixExpBound.compare_scaled_identity_of_bound {c : ℝ} (h : MatrixExpBound σ c t) : reducesTo 0 X t (SubFamily.top A σ ρ) (scalarMatrix σ ρ (-c)) := by
  classical
  refine ⟨fun J => (rationalExp (σ.u J) c)⁻¹ • t J, by simpa using MatrixExpBound.smul (scalar_exp_bound_inv_rational_exp σ c) h, ?_⟩
  exact .of_forall fun J x _ => ⟨mem_top2 _, by
    rw [action_scalarMatrix, neg_neg, arithmeticAction_smul_apply, smul_smul, mul_inv_cancel₀ (rational_exp_pos _ _).ne', one_smul]⟩
theorem tendsto_volume_of_two_comparisons {φ φ' : ℝ} (h : reducesTo 0 (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) X t)
    (h' : reducesTo 0 X t (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ')) :
    Tendsto (fun J => volume3 d X t J / σ.u J) σ.𝒰 (𝓝 (exists_ultrafilter_limit σ.𝒰 fun J => volume3 d X t J / σ.u J)) :=
  tendsto_div_of_asymptotic_bounds (h.volume_le_of_zero_error d (full_scaled_identity φ)) (h'.volume_le_of_zero_error d (h.full2 (full_scaled_identity φ)))
    (tendsto_scaled_identity_volume d φ) (tendsto_scaled_identity_volume d φ')
end ConeMatrices
end AuxiliaryTheory
