/- Reading edition
Shows submodules over an algebraic extension with finite field models form a submodule
system whose normalized model dimension is well defined and yields a measured system
extending the original dimension.
-/

module

public import P.Auxiliary.S.ScalarExtensionModelRelation

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace AuxiliaryTheory.ScalarExtension
open SubmoduleModel FiniteRankModel
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem exists_finite_field_lift_matrix [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F),
      F₀ ≤ F ∧ s.map F.val = t := by
  let E := IntermediateField.adjoin K (Set.range fun p : κ × ι => t p.1 p.2)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F₀ ⊔ E, inferInstance, Matrix.of fun k i => ⟨t k i, (le_sup_right : E ≤ F₀ ⊔ E)
    (IntermediateField.subset_adjoin K _ ⟨(k, i), rfl⟩)⟩, le_sup_left, rfl⟩

def HasFiniteFieldModel (M : SubmoduleModel.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (b : Module.Basis n K F) (X : M.Sub (ι × n)), EvalHeightRestricts b S X

theorem EvalHeightRestricts.has_finite_field_model {M : SubmoduleModel.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n]
    [DecidableEq n] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)}
    {X : M.Sub (ι × n)} (h : EvalHeightRestricts b S X) :
    HasFiniteFieldModel M S := ⟨F, n, inferInstance, inferInstance, b, X, h⟩

variable {M : FiniteRankModel.{u} K} [Fintype ι] [Fintype κ]

theorem card_slotIndex {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr b.index_nonempty)

private theorem card_mul_dim_eq_of_models {S : Submodule K' (ι → K' ⊗[K] M.W)} {F E : IntermediateField K K'}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {c : Module.Basis m K E} {X : M.Sub (ι × n)} {Y : M.Sub (ι × m)} (hX : EvalHeightRestricts b S X)
    (hY : EvalHeightRestricts c S Y) : (Fintype.card m : ℝ) * size2 X = Fintype.card n * size2 Y := by
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis c
  have d := Module.finBasis K ↥(F ⊔ E)
  obtain ⟨Z, hZSpec, e₁⟩ := hX.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) d
  obtain ⟨Z', hZ', e₂⟩ := hY.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) d
  cases hZSpec.values_unique hZ'
  refine mul_left_cancel₀ (card_slotIndex d).ne' ?_
  linear_combination (-(Fintype.card m : ℝ)) * e₁ + (Fintype.card n : ℝ) * e₂

theorem exists_surjective_strict_of_complete (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), EvalHeightRestricts b S X → size2 X = Fintype.card n * r := by
  by_cases hS : HasFiniteFieldModel M.toSubmoduleModel S
  · obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
    refine ⟨size2 X₁ / Fintype.card n₁, fun F n _ _ b X h => ?_⟩
    rw [mul_div_assoc', eq_div_iff (card_slotIndex b₁).ne']
    linear_combination -card_mul_dim_eq_of_models h₁ h
  · exact ⟨0, fun F n _ _ b X h => (hS h.has_finite_field_model).elim⟩

def residueCount (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (exists_surjective_strict_of_complete S).choose

theorem EvalHeightRestricts.mass_eq {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : EvalHeightRestricts b S X) :
    size2 X = Fintype.card n * residueCount S :=
  (exists_surjective_strict_of_complete S).choose_spec F n b X h

private theorem bot_has_finite_field_model {M : SubmoduleModel.{u} K} : HasFiniteFieldModel M (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) :=
  (EvalHeightRestricts.map_const_bot (M := M) (ι := ι) (Module.finBasis K (⊥ : IntermediateField K K'))).has_finite_field_model

variable [Algebra.IsAlgebraic K K']

theorem exists_common_support {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : HasFiniteFieldModel M.toSubmoduleModel S) (hT : HasFiniteFieldModel M.toSubmoduleModel T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (b : Module.Basis n K F) (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      EvalHeightRestricts b S X ∧ EvalHeightRestricts b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, Y₁, h₂⟩ := hT
  have := Module.Finite.of_basis b₁
  have := Module.Finite.of_basis b₂
  obtain ⟨F, hF, s, hle, hs⟩ := exists_finite_field_lift_matrix t (F₁ ⊔ F₂)
  have d := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans hle)) (fun _ => rfl) d
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans hle)) (fun _ => rfl) d
  exact ⟨F, _, inferInstance, inferInstance, d, X, Y, s, hX, hY, hs⟩

omit [Algebra.IsAlgebraic K K'] in
theorem scalar_extension_has_model {M : SubmoduleModel.{u} K} (A : M.Sub ι) : HasFiniteFieldModel M (quarterMin K' A.1) :=
  (EvalHeightRestricts.quarterMin (Module.finBasis K (⊥ : IntermediateField K K')) A).has_finite_field_model

theorem scalar_extension_submodule_axioms (M : FiniteRankModel.{u} K) : IsSubmoduleSystem K' (K' ⊗[K] M.W) fun _ => {S | HasFiniteFieldModel M.toSubmoduleModel S} where
  bot_mem _ := bot_has_finite_field_model
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_support (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.inf2 hY).has_finite_field_model
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_support (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.sup2 hY).has_finite_field_model
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, Y, s, hX, -, rfl⟩ := exists_common_support (M := M) hA bot_has_finite_field_model t
    exact (hX.map s).has_finite_field_model
  closedUnderReindexing t _ hB := by
    obtain ⟨F, n, _, _, b, X, Y, s, -, hY, rfl⟩ := exists_common_support (M := M) bot_has_finite_field_model hB t
    exact (hY.comap2 s).has_finite_field_model

variable (K') in
def extendedSubmoduleSystem2 (M : FiniteRankModel.{u} K) : SubmoduleModel.{u} K' :=
  SubmoduleModel.of_dist_le2 (K' ⊗[K] M.W) (fun _ => {S | HasFiniteFieldModel M.toSubmoduleModel S}) (scalar_extension_submodule_axioms M)

theorem residueCount_mono {S T : (extendedSubmoduleSystem2 K' M).Sub ι} (h : S ≤ T) : residueCount (M := M) S.1 ≤ residueCount (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_support (M := M) S.2 T.2 (0 : Matrix ι ι K')
  have h' := dim_strictMono.monotone ((hX.app_le_app_iff hY).mp h)
  rw [hX.mass_eq, hY.mass_eq] at h'
  exact le_of_mul_le_mul_left h' (card_slotIndex b)

theorem normalized_dim_map_sup_sub (t : Matrix κ ι K') (S : (extendedSubmoduleSystem2 K' M).Sub ι) (T : (extendedSubmoduleSystem2 K' M).Sub κ) :
    residueCount (M := M) (S.map t ⊔ T).1 - residueCount (M := M) T.1 =
      residueCount (M := M) S.1 - residueCount (M := M) (S ⊓ T.comap2 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := exists_common_support (M := M) S.2 T.2 t
  have e₁ : size2 (M := M) (X.map (restrictMatrix b s) ⊔ Y) =
      Fintype.card n * residueCount (M := M) (S.map (s.map (algebraMap F K')) ⊔ T).1 :=
    ((hX.map s).sup2 hY).mass_eq
  have e₄ : size2 (M := M) (X ⊓ Y.comap2 (restrictMatrix b s)) =
      Fintype.card n * residueCount (M := M) (S ⊓ T.comap2 (s.map (algebraMap F K'))).1 :=
    (hX.inf2 (hY.comap2 s)).mass_eq
  have key := congrArg ENNReal.toReal (M.rel_map (restrictMatrix b s) X Y)
  rw [rel_toReal, rel_toReal] at key
  simp only [ValuedLattice.rel, val_eq_dim,
    inf_eq_right.mpr (le_sup_right : Y ≤ X.map (restrictMatrix b s) ⊔ Y)] at key
  refine mul_left_cancel₀ (card_slotIndex b).ne' ?_
  linear_combination -e₁ + hY.mass_eq + hX.mass_eq - e₄ + key

theorem normalized_dim_is_measured_system (M : FiniteRankModel.{u} K) : IsMeasuredSystem (extendedSubmoduleSystem2 K' M)
    fun S T => ENNReal.ofReal (residueCount (M := M) S.1 - residueCount (M := M) (S ⊓ T).1) where
  rel_eq_zero_of_le h := by simp only [inf_eq_left.mpr h, sub_self, ENNReal.ofReal_zero]
  rel_refl A B := by simp only [← inf_assoc, inf_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.mpr (hCB.trans hBA), inf_eq_right.mpr hBA, inf_eq_right.mpr hCB]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (residueCount_mono hBA)) (sub_nonneg.mpr (residueCount_mono hCB))]
    congr 1
    ring
  rel_map t A B := by
    simp only [inf_eq_right.mpr (le_sup_right : B ≤ A.map t ⊔ B)]
    rw [normalized_dim_map_sup_sub]

variable (K') in
def extendedMeasuredSystem (M : FiniteRankModel.{u} K) : MeasuredSystem.{u} K' :=
  MeasuredSystem.of_dist_le2 (extendedSubmoduleSystem2 K' M) (fun S T => ENNReal.ofReal (residueCount (M := M) S.1 - residueCount (M := M) (S ⊓ T).1))
    (normalized_dim_is_measured_system M)

variable (K') in
def extendScalarsLatticeHom (M : FiniteRankModel.{u} K) (ι : Type) [Fintype ι] :
    BoundedLatticeHom (M.Sub ι) ((extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι) where
  toFun A := ⟨quarterMin K' A.1, scalar_extension_has_model A⟩
  map_sup' A B := Subtype.ext (scalar_extension_sup A B)
  map_inf' A B := Subtype.ext (scalar_extension_inf A B)
  map_top' := Subtype.ext scalar_extension_top
  map_bot' := Subtype.ext scalar_extension_bot

theorem scalar_extension_hom_map (t : Matrix κ ι K) (A : M.Sub ι) :
    extendScalarsLatticeHom K' M κ (A.map t) = (extendScalarsLatticeHom K' M ι A).map (t.map (algebraMap K K')) :=
  Subtype.ext (scalar_extension_map t A)

theorem scalar_extension_hom_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    extendScalarsLatticeHom K' M ι (B.comap2 t) = (extendScalarsLatticeHom K' M κ B).comap2 (t.map (algebraMap K K')) :=
  Subtype.ext (scalar_extension_comap t B)

theorem card_mul_rel_bot_eq_model_dim {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : (extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι} {X : M.Sub (ι × n)} (h : EvalHeightRestricts b S.1 X) :
    Fintype.card n * ((extendedMeasuredSystem K' M).rel S ⊥).toReal = size2 X := by
  have d := Module.finBasis K (⊥ : IntermediateField K K')
  have h0 := (EvalHeightRestricts.map_const_bot (M := M.toSubmoduleModel) (ι := ι) (K' := K') d).mass_eq
  rw [dim_bot, zero_eq_mul] at h0
  replace h0 := h0.resolve_left (card_slotIndex d).ne'
  change _ * (ENNReal.ofReal (_ - residueCount (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq, h.mass_eq, ENNReal.toReal_ofReal] <;> erw [h0]
  · ring
  · exact sub_nonneg.mpr (h0.ge.trans (residueCount_mono bot_le))

theorem card_mul_rel_bot_map_eq_dim {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((extendedMeasuredSystem K' M).rel ((extendScalarsLatticeHom K' M ι A).map (t.map F.val)) ⊥).toReal =
      size2 (M := M) ((Sub.stack fun _ : n => A).map (restrictMatrix b t)) :=
  card_mul_rel_bot_eq_model_dim ((EvalHeightRestricts.quarterMin b A).map t)

theorem rel_bot_scalar_extension_eq_dim (A : M.Sub ι) : ((extendedMeasuredSystem K' M).rel (extendScalarsLatticeHom K' M ι A) ⊥).toReal = size2 A := by
  have b := Module.finBasis K (⊥ : IntermediateField K K')
  have h := card_mul_rel_bot_eq_model_dim (S := extendScalarsLatticeHom K' M ι A) (EvalHeightRestricts.quarterMin b A)
  rw [dim_prod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (card_slotIndex b).ne' h

theorem exists_map_scalar_extension_eq (S : (extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (extendScalarsLatticeHom K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ : HasFiniteFieldModel M.toSubmoduleModel S.1 := S.2
  exact ⟨ι × n, inferInstance, X, (injMatrix b ι).map (algebraMap F K'), Subtype.ext h.eq_map_scalar_extension_inj_matrix⟩

theorem rel_ne_top (S T : (extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι) : (extendedMeasuredSystem K' M).rel S T ≠ ∞ :=
  ENNReal.ofReal_ne_top

end AuxiliaryTheory.ScalarExtension
