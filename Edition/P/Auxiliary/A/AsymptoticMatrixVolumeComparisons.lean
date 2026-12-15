/- Reading edition
Derives normalized volume bounds from comparisons of matrix sequences, computes limits for
scaled identity matrices and establishes convergence under two bounding comparisons.
-/

module

public import P.Auxiliary.A.AsymptoticSubobjectFamilies
public import P.Auxiliary.R.RestrictedHeightEstimates

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace AsymptoticFamilies
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} {σ : UltrafilterScale} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : DegreeTheory A)
  {a : ℝ} {X X' : SubFamily A σ} {t : X.MatrixFamily ρ} {t' : X'.MatrixFamily ρ}

def volume3 (X : SubFamily A σ) (t : X.MatrixFamily ρ) (J : ℕ) : ℝ := d.rationalVolume (X.S J) (t J)

def Full2 (X : SubFamily A σ) (t : X.MatrixFamily ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem reducesTo.intervalModel (h : reducesTo a X' t' X t) (full : Full2 X' t') : Full2 X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem dim_top (A : ArithmeticModel) (ρ : Type) [Fintype ρ] : FiniteRankModel.size2 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FiniteRankModel.dim_top, A.mass, mul_one]

theorem reducesTo.volume_le_with_scale_error (h : reducesTo a X' t' X t) (full : Full2 X' t') :
    AsymptoticLE σ (volume3 d X' t') fun J => volume3 d X t J + Fintype.card ρ * a * σ.u J := by
  have hFullPrime := h.intervalModel full
  obtain ⟨g, n, h⟩ := h
  refine .of_const_mul_error (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, hFullPrime, n ε hε, (X.hCardBound4.add X'.hCardBound4).eventually_error_le_mul_scale hε] with J h full hFullPrime n sizeLogCost
  have := d.degree_le_of_bounded_shear (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (map_le_iff_le_comap3.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2, arithmeticAction_sub_apply, arithmeticAction_mul_apply, (h x hx).2, sub_self])
    (full.trans hFullPrime.symm)
  rw [hFullPrime, dim_top, Real.log_exp] at this
  unfold volume3
  linarith

theorem reducesTo.normalized_volume_limit_le (h : reducesTo a X' t' X t) (full : Full2 X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => volume3 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => volume3 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.volume_le_with_scale_error d full).normalized_volume_limit_le h' (by simpa only [add_div] using h''.add (tendsto_mul_scale_div_scale σ _))

theorem reducesTo.volume_le_of_zero_error (h : reducesTo 0 X' t' X t) (full : Full2 X' t') : AsymptoticLE σ (volume3 d X' t') (volume3 d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.volume_le_with_scale_error d full

theorem volume_add_le_upper_block_volume {s : X'.MatrixFamily ρ'} (w : X'.MatrixFamily ρ) (full : Full2 X t) (hFullPrime : Full2 X' s) :
    AsymptoticLE σ (fun J => volume3 d X t J + volume3 d X' s J) (volume3 d (X.append2 X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, hFullPrime, (X.hCardBound4.add X'.hCardBound4).eventually_error_le_mul_scale hε] with J full hFullPrime sizeLogCost
  have := d.degree_blockSum_ge (X.word J) (X'.word J) (w J) full hFullPrime
  unfold volume3
  linarith

theorem height_reindex_eq {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.Generated S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.rationalVolume S' t' = d.rationalVolume S t := by
  have key : ∀ z : ι → A.M.W, act2 A.M.W (equivMatrix ℚ e) z = fun k => z (e.symm k) :=
    arithmeticAction_of_selection_entries e.symm _ (fun k => by simp [equivMatrix]) fun k i h => by simp [equivMatrix, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = perm_matrix e S := ext2 fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.rationalVolume_reindex e (Equiv.refl ρ) hS]

theorem full_scaled_identity (φ : ℝ) : Full2 (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) := .of_forall fun J => by
  classical
  rw [scalarMatrix, map_smul_of_isUnit (rational_exp_pos _ _).ne'.isUnit, SubmoduleModel.Sub.map_one2]

theorem tendsto_scaled_identity_volume (φ : ℝ) :
    Tendsto (fun J => volume3 d (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_log_rational_exp_div_scale σ (-φ)).const_mul _).congr fun J => ?_
  have pos := rational_exp_pos (σ.u J) (-φ)
  rw [volume3, scalarMatrix, d.rationalVolume_smul generated_top _ pos.ne', d.rationalVolume_one generated_top, SubmoduleModel.Sub.map_one2, dim_top, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem reducesTo.compare_rescaled_matrices (t : X.MatrixFamily ρ) (ϑ outerShift : ℝ) :
    reducesTo (outerShift - ϑ) X (fun J => rationalExp (σ.u J) outerShift • t J) X fun J => rationalExp (σ.u J) ϑ • t J :=
  .of_scalar ((scalar_exp_bound_rational_exp σ outerShift).mul (scalar_exp_bound_inv_rational_exp σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (rational_exp_pos _ _).ne']

theorem compare_scaled_identities (φ φ' : ℝ) : reducesTo (φ - φ') (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ') (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) := by
  classical
  exact (reducesTo.compare_rescaled_matrices (X := SubFamily.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem MatrixExpBound.compare_scaled_identity_of_bound {c : ℝ} (h : MatrixExpBound σ c t) : reducesTo 0 X t (SubFamily.top A σ ρ) (scalarMatrix σ ρ (-c)) := by
  refine ⟨_, (h.smul (scalar_exp_bound_inv_rational_exp σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨mem_top2 _, ?_⟩⟩
  rw [action_scalarMatrix, arithmeticAction_smul_apply, smul_smul, mul_inv_cancel₀ (rational_exp_pos _ _).ne', one_smul]

theorem tendsto_volume_of_two_comparisons {φ φ' : ℝ} (h : reducesTo 0 (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) X t)
    (h' : reducesTo 0 X t (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ')) :
    Tendsto (fun J => volume3 d X t J / σ.u J) σ.𝒰 (𝓝 (exists_ultrafilter_limit σ.𝒰 fun J => volume3 d X t J / σ.u J)) :=
  tendsto_div_of_asymptotic_bounds (h.volume_le_of_zero_error d (full_scaled_identity φ)) (h'.volume_le_of_zero_error d (h.intervalModel (full_scaled_identity φ)))
    (tendsto_scaled_identity_volume d φ) (tendsto_scaled_identity_volume d φ')

end AsymptoticFamilies
end AuxiliaryTheory
