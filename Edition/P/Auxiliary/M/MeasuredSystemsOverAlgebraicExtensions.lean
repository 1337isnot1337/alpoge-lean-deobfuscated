/- Reading edition
For a finite-rank model M and an algebraic extension K′/K, constructs extendedMeasuredSystem
using intermediate fields of finite degree and normalizing by that degree. Proves
scalarExtensionHom preserves dimension, lattice operations, matrix images and preimages.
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

theorem exists_finite_extension_lift_matrix [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def HasFiniteExtensionModel (M : SubmoduleModel.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), BasisCompatible b S X

theorem BasisCompatible.has_finite_extension_model {M : SubmoduleModel.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : BasisCompatible b S X) :
    HasFiniteExtensionModel M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : FiniteRankModel.{u} K} [Fintype ι] [Fintype κ]

theorem basis_card_pos {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem exists_normalized_dim (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), BasisCompatible b S X → relativeDimension X = Fintype.card n * r := by
  by_cases hS : HasFiniteExtensionModel M.toSubmoduleModel S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.has_finite_extension_model).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨relativeDimension (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.values_unique k
  have := basis_card_pos b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (basis_card_pos c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def normalizedDim (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (exists_normalized_dim S).choose

theorem BasisCompatible.mass_eq {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : BasisCompatible b S X) :
    relativeDimension X = Fintype.card n * normalizedDim S := (exists_normalized_dim S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem exists_common_model {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : HasFiniteExtensionModel M.toSubmoduleModel S) (hT : HasFiniteExtensionModel M.toSubmoduleModel T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      BasisCompatible b S X ∧ BasisCompatible b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := exists_finite_extension_lift_matrix t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem scalar_extension_has_model {M : SubmoduleModel.{u} K} (A : M.Sub ι) : HasFiniteExtensionModel M (scalarExtend K' A.1) :=
  (BasisCompatible.scalarExtend_stack (Module.finBasis K (⊥ : IntermediateField K K')) A).has_finite_extension_model

theorem models_form_submodule_system (M : FiniteRankModel.{u} K) : IsSubmoduleSystem K' (K' ⊗[K] M.W) fun _ => {S | HasFiniteExtensionModel M.toSubmoduleModel S} where
  bot_mem _ _ := (BasisCompatible.bot (Module.finBasis K (⊥ : IntermediateField K K'))).has_finite_extension_model
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_model hA hB 0
    exact (hX.inf2 hY).has_finite_extension_model
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_model hA hB 0
    exact (hX.sup2 hY).has_finite_extension_model
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := exists_common_model hA (scalar_extension_has_model ⊥) t
    exact (hX.map s).has_finite_extension_model
  comap_mem t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := exists_common_model (scalar_extension_has_model ⊥) hB t
    exact (hY.comap2 s).has_finite_extension_model

variable (K') in
def extendedSubmoduleSystem2 (M : FiniteRankModel.{u} K) : SubmoduleModel.{u} K' := SubmoduleModel.ofAxioms (K' ⊗[K] M.W) (fun _ => {S | HasFiniteExtensionModel M.toSubmoduleModel S}) (models_form_submodule_system M)

theorem normalized_dim_mono {S T : (extendedSubmoduleSystem2 K' M).Sub ι} (h : S ≤ T) : normalizedDim (M := M) S.1 ≤ normalizedDim (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := exists_common_model S.2 T.2 0
  have := dim_mono ((hX.le_iff_le hY).1 h)
  rw [hX.mass_eq, hY.mass_eq] at this
  exact le_of_mul_le_mul_left this (basis_card_pos b)

theorem normalized_dim_map_sup_sub (t : Matrix κ ι K') (S : (extendedSubmoduleSystem2 K' M).Sub ι) (T : (extendedSubmoduleSystem2 K' M).Sub κ) :
    normalizedDim (M := M) (S.map t ⊔ T).1 - normalizedDim (M := M) T.1 = normalizedDim (M := M) S.1 - normalizedDim (M := M) (S ⊓ T.comap2 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := exists_common_model S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (restrictMatrix b s) X Y)
  rw [rel_toReal_eq_dim_sub le_sup_right, ← M.rel_inf_right, rel_toReal_eq_dim_sub inf_le_left, ((hX.map s).sup2 hY).mass_eq,
    (hX.inf2 (hY.comap2 s)).mass_eq, hX.mass_eq, hY.mass_eq, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (basis_card_pos b).ne' e

theorem normalized_dim_is_measured_system (M : FiniteRankModel.{u} K) : IsMeasuredSystem (extendedSubmoduleSystem2 K' M)
    fun S T => ENNReal.ofReal (normalizedDim (M := M) S.1 - normalizedDim (M := M) (S ⊓ T).1) where
  rel_eq_zero_of_le h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  rel_inf_right A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (normalized_dim_mono h')) (sub_nonneg.2 (normalized_dim_mono h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, normalized_dim_map_sup_sub]

variable (K') in
def extendedMeasuredSystem (M : FiniteRankModel.{u} K) : MeasuredSystem.{u} K' :=
  MeasuredSystem.ofIsMeasuredSystem (extendedSubmoduleSystem2 K' M) (fun S T => ENNReal.ofReal (normalizedDim (M := M) S.1 - normalizedDim (M := M) (S ⊓ T).1)) (normalized_dim_is_measured_system M)

variable (K') in
def scalarExtensionHom (M : FiniteRankModel.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι) where
  toFun A := ⟨scalarExtend K' A.1, scalar_extension_has_model A⟩
  map_sup' A B := Subtype.ext (scalar_extension_sup A B)
  map_inf' A B := Subtype.ext (scalar_extension_inf A B)
  map_top' := Subtype.ext (scalar_extension_top (M := M.toSubmoduleModel))
  map_bot' := Subtype.ext (scalar_extension_bot (M := M.toSubmoduleModel))

theorem scalar_extension_hom_map (t : Matrix κ ι K) (A : M.Sub ι) :
    scalarExtensionHom K' M κ (A.map t) = (scalarExtensionHom K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (scalar_extension_map t A)

theorem scalar_extension_hom_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    scalarExtensionHom K' M ι (B.comap2 t) = (scalarExtensionHom K' M κ B).comap2 (t.map (algebraMap K K')) := Subtype.ext (scalar_extension_comap t B)

theorem card_mul_rel_bot_eq_model_dim {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι} {X : M.Sub (ι × n)} (h : BasisCompatible b S.1 X) :
    Fintype.card n * ((extendedMeasuredSystem K' M).rel S ⊥).toReal = relativeDimension X := by
  have h₀ : normalizedDim (M := M) (⊥ : (extendedSubmoduleSystem2 K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((BasisCompatible.bot b).mass_eq.symm.trans dim_bot)).resolve_left (basis_card_pos b).ne'
  have h₁ : normalizedDim (M := M) (⊥ : (extendedSubmoduleSystem2 K' M).Sub ι).1 ≤ normalizedDim (M := M) S.1 := normalized_dim_mono (bot_le (a := S))
  rw [h.mass_eq]
  change _ * (ENNReal.ofReal (normalizedDim (M := M) S.1 - normalizedDim (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem card_mul_rel_bot_map_eq_dim {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((extendedMeasuredSystem K' M).rel ((scalarExtensionHom K' M ι A).map (t.map F.val)) ⊥).toReal =
      relativeDimension (M := M) ((Sub.stack fun _ : n => A).map (restrictMatrix b t)) := card_mul_rel_bot_eq_model_dim ((BasisCompatible.scalarExtend_stack b A).map t)

theorem rel_bot_scalar_extension_eq_dim (A : M.Sub ι) : ((extendedMeasuredSystem K' M).rel (scalarExtensionHom K' M ι A) ⊥).toReal = relativeDimension A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (basis_card_pos b).ne' ?_
  rw [card_mul_rel_bot_eq_model_dim (S := scalarExtensionHom K' M ι A) (BasisCompatible.scalarExtend_stack b A), dim_prod]
  simp

theorem exists_map_scalar_extension_eq (S : (extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (scalarExtensionHom K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.eq_map_scalar_extension_inj_matrix⟩

theorem rel_ne_top (S T : (extendedMeasuredSystem K' M).toSubmoduleModel.Sub ι) : (extendedMeasuredSystem K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end AuxiliaryTheory.ScalarExtension
