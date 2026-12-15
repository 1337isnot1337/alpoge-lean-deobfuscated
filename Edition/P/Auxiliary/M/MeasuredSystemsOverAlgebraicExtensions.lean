/- Reading edition
Constructs a measured submodule system over an algebraic field extension using finite
intermediate fields and normalized dimensions, and proves that scalar extension preserves
dimension.
-/

module

public import P.Auxiliary.S.ScalarExtensionAndBasisCompatibility

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace AuxiliaryTheory.ScalarExtension
open SubmoduleModel FiniteRankModel
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem exists_finite_field_lift_matrix [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def HasFiniteFieldModel (M : SubmoduleModel.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), EvalHeightRestricts b S X

theorem EvalHeightRestricts.has_finite_field_model {M : SubmoduleModel.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : EvalHeightRestricts b S X) :
    HasFiniteFieldModel M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : FiniteRankModel.{u} K} [Fintype ι] [Fintype κ]

theorem card_slotIndex {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem exists_surjective_strict_of_complete (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), EvalHeightRestricts b S X → size2 X = Fintype.card n * r := by
  by_cases hS : HasFiniteFieldModel M.toSubmoduleModel S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.has_finite_field_model).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨size2 (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.values_unique k
  have := card_slotIndex b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (card_slotIndex c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def residueCount (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (exists_surjective_strict_of_complete S).choose

theorem EvalHeightRestricts.mass_eq {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : EvalHeightRestricts b S X) :
    size2 X = Fintype.card n * residueCount S := (exists_surjective_strict_of_complete S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem exists_common_support {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : HasFiniteFieldModel M.toSubmoduleModel S) (hT : HasFiniteFieldModel M.toSubmoduleModel T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      EvalHeightRestricts b S X ∧ EvalHeightRestricts b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := exists_finite_field_lift_matrix t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem scalar_extension_has_model {M : SubmoduleModel.{u} K} (A : M.Sub ι) : HasFiniteFieldModel M (quarterMin K' A.1) :=
  (EvalHeightRestricts.quarterMin (Module.finBasis K (⊥ : IntermediateField K K')) A).has_finite_field_model

theorem models_form_submodule_system (M : FiniteRankModel.{u} K) : IsSubmoduleSystem K' (K' ⊗[K] M.W) fun _ => {S | HasFiniteFieldModel M.toSubmoduleModel S} where
  bot_mem _ _ := (EvalHeightRestricts.map_const_bot (Module.finBasis K (⊥ : IntermediateField K K'))).has_finite_field_model
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_support hA hB 0
    exact (hX.inf2 hY).has_finite_field_model
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_support hA hB 0
    exact (hX.sup2 hY).has_finite_field_model
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := exists_common_support hA (scalar_extension_has_model ⊥) t
    exact (hX.map s).has_finite_field_model
  comap_mem t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := exists_common_support (scalar_extension_has_model ⊥) hB t
    exact (hY.comap2 s).has_finite_field_model

variable (K') in
def extendedSubmoduleSystem2 (M : FiniteRankModel.{u} K) : SubmoduleModel.{u} K' := SubmoduleModel.of_dist_le2 (K' ⊗[K] M.W) (fun _ => {S | HasFiniteFieldModel M.toSubmoduleModel S}) (models_form_submodule_system M)

theorem rank_difference_mono {S T : (extendedSubmoduleSystem2 K' M).Sub ι} (h : S ≤ T) : residueCount (M := M) S.1 ≤ residueCount (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_support S.2 T.2 0
  have := dim_mono ((hX.app_le_app_iff hY).1 h)
  rw [hX.mass_eq, hY.mass_eq] at this
  exact le_of_mul_le_mul_left this (card_slotIndex b)

theorem normalized_dim_map_sup_sub (t : Matrix κ ι K') (S : (extendedSubmoduleSystem2 K' M).Sub ι) (T : (extendedSubmoduleSystem2 K' M).Sub κ) :
    residueCount (M := M) (S.map t ⊔ T).1 - residueCount (M := M) T.1 = residueCount (M := M) S.1 - residueCount (M := M) (S ⊓ T.comap2 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := exists_common_support S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (restrictMatrix b s) X Y)
  rw [rel_toReal_eq_dim_sub le_sup_right, ← M.rel_refl, rel_toReal_eq_dim_sub inf_le_left, ((hX.map s).sup2 hY).mass_eq,
    (hX.inf2 (hY.comap2 s)).mass_eq, hX.mass_eq, hY.mass_eq, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (card_slotIndex b).ne' e

theorem normalized_dim_is_measured_system (M : FiniteRankModel.{u} K) : IsMeasuredSystem (extendedSubmoduleSystem2 K' M)
    fun S T => ENNReal.ofReal (residueCount (M := M) S.1 - residueCount (M := M) (S ⊓ T).1) where
  rel_eq_zero_of_le h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  rel_refl A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (rank_difference_mono h')) (sub_nonneg.2 (rank_difference_mono h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, normalized_dim_map_sup_sub]

variable (K') in
def extendedMeasuredSystem (M : FiniteRankModel.{u} K) : MeasuredSystem.{u} K' :=
  MeasuredSystem.of_dist_le2 (extendedSubmoduleSystem2 K' M) (fun S T => ENNReal.ofReal (residueCount (M := M) S.1 - residueCount (M := M) (S ⊓ T).1)) (normalized_dim_is_measured_system M)

variable (K') in
def scalarExtensionHom (M : FiniteRankModel.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι) where
  toFun A := ⟨quarterMin K' A.1, scalar_extension_has_model A⟩
  map_sup' A B := Subtype.ext (scalar_extension_sup A B)
  map_inf' A B := Subtype.ext (scalar_extension_inf A B)
  map_top' := Subtype.ext (scalar_extension_top (M := M.toSubmoduleModel))
  map_bot' := Subtype.ext (scalar_extension_bot (M := M.toSubmoduleModel))

theorem scalar_extension_hom_map (t : Matrix κ ι K) (A : M.Sub ι) :
    scalarExtensionHom K' M κ (A.map t) = (scalarExtensionHom K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (scalar_extension_map t A)

theorem scalar_extension_hom_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    scalarExtensionHom K' M ι (B.comap2 t) = (scalarExtensionHom K' M κ B).comap2 (t.map (algebraMap K K')) := Subtype.ext (scalar_extension_comap t B)

theorem card_mul_rel_bot_eq_model_dim {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι} {X : M.Sub (ι × n)} (h : EvalHeightRestricts b S.1 X) :
    Fintype.card n * ((extendedMeasuredSystem K' M).rel S ⊥).toReal = size2 X := by
  have h₀ : residueCount (M := M) (⊥ : (extendedSubmoduleSystem2 K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((EvalHeightRestricts.map_const_bot b).mass_eq.symm.trans dim_bot)).resolve_left (card_slotIndex b).ne'
  have h₁ : residueCount (M := M) (⊥ : (extendedSubmoduleSystem2 K' M).Sub ι).1 ≤ residueCount (M := M) S.1 := rank_difference_mono (bot_le (a := S))
  rw [h.mass_eq]
  change _ * (ENNReal.ofReal (residueCount (M := M) S.1 - residueCount (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem card_mul_rel_bot_map_eq_dim {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((extendedMeasuredSystem K' M).rel ((scalarExtensionHom K' M ι A).map (t.map F.val)) ⊥).toReal =
      size2 (M := M) ((Sub.stack fun _ : n => A).map (restrictMatrix b t)) := card_mul_rel_bot_eq_model_dim ((EvalHeightRestricts.quarterMin b A).map t)

theorem rel_bot_scalar_extension_eq_dim (A : M.Sub ι) : ((extendedMeasuredSystem K' M).rel (scalarExtensionHom K' M ι A) ⊥).toReal = size2 A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (card_slotIndex b).ne' ?_
  rw [card_mul_rel_bot_eq_model_dim (S := scalarExtensionHom K' M ι A) (EvalHeightRestricts.quarterMin b A), dim_prod]
  simp

theorem exists_map_scalar_extension_eq (S : (extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (scalarExtensionHom K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.eq_map_scalar_extension_inj_matrix⟩

theorem rel_ne_top (S T : (extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι) : (extendedMeasuredSystem K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end AuxiliaryTheory.ScalarExtension
