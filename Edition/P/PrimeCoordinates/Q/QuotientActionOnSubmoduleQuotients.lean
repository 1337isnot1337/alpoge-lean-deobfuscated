/- Reading edition
Builds the quotient map of a module by a submodule system, characterises its kernel and
image lattice, and realises stabilising endomorphisms as an algebra map acting on the
quotient.
-/

module
public import P.Auxiliary.S.SubquotientFiltrationContraction
public import P.PrimeCoordinates.S.StabilizersAndGradedLeadingSpaces

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (O : M.Sub Unit)

def weightLevelSet : M.W →ₗ[K] (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quotient_map_surjective : Function.Surjective (weightLevelSet O) := fun q => by
  obtain ⟨⟨v, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (O.1.comap (⊤ : M.Sub Unit).1.subtype) (q : (⊤ : M.Sub Unit).1 ⧸ O.1.comap (⊤ : M.Sub Unit).1.subtype)
  exact ⟨v (), rfl⟩

variable {O}

theorem quotientMap_eq_zero_iff {w : M.W} : weightLevelSet O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem stab_preserves_quotientMap_kernel {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Stab f O) {w : M.W} (hw : weightLevelSet O w = 0) : weightLevelSet O (f.1 w) = 0 :=
  quotientMap_eq_zero_iff.2 (SubmoduleModel.Sub.le_iff_pointwise.1 hf (SubmoduleModel.Sub.mem_mapEnd.2 ⟨_, quotientMap_eq_zero_iff.1 hw, rfl⟩))

theorem mem_quotient_image_iff {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (upper_companion ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => weightLevelSet O (x i)) = y := by
  have spec := (exists_subquotient_orderHom ⊤ O le_top).choose_spec ι S
  simp only [sigmaTensor_top, inf_top_eq] at spec
  constructor
  · intro hy
    choose x hx using fun i => quotient_map_surjective O (y i)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((spec fun p => x p.1).1
      ⟨fun _ => trivial, show (fun i => weightLevelSet O (x i)) ∈ _ from funext hx ▸ hy⟩)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [← hx i, show x i = a i + b i from (congrFun e i).symm, map_add,
      quotientMap_eq_zero_iff.2 ((mem_sigmaTensor_iff _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ((spec fun p => x p.1).2 (Submodule.mem_sup_left hx)).2

theorem quotient_image_top : upper_companion ⊤ O le_top Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := surjective_subquotientMap ⊤ O le_top Unit ⊤
  exact top_unique (hS.symm.le.trans ((upper_companion ⊤ O le_top Unit).monotone le_top))

theorem quotient_image_le_iff {S T : M.Sub Unit} : upper_companion ⊤ O le_top Unit S ≤ upper_companion ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  refine ⟨fun h => SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_, fun h => SubmoduleModel.Sub.le_iff_pointwise.2 fun y hy => ?_⟩
  · obtain ⟨t, ht, e⟩ := mem_quotient_image_iff.1 (SubmoduleModel.Sub.le_iff_pointwise.1 h (mem_quotient_image_iff.2 ⟨x, hx, rfl⟩))
    have hxt : weightLevelSet O (x () - t ()) = 0 := by rw [map_sub, ← congrFun e (), sub_self]
    exact Submodule.mem_sup.2 ⟨t, ht, x - t, quotientMap_eq_zero_iff.1 hxt, add_sub_cancel t x⟩
  · obtain ⟨x, hx, rfl⟩ := mem_quotient_image_iff.1 hy
    obtain ⟨t, ht, o, ho, rfl⟩ := Submodule.mem_sup.1 (SubmoduleModel.Sub.le_iff_pointwise.1 h hx)
    refine mem_quotient_image_iff.2 ⟨t, ht, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (quotientMap_eq_zero_iff (w := o i)).2 ho, add_zero]

theorem quotient_image_iSup {J : Sort*} (A : J → M.Sub Unit) :
    upper_companion ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, upper_companion ⊤ O le_top Unit (A j) := by
  have gc : GaloisConnection (upper_companion ⊤ O le_top Unit)
      (fun X => (surjective_subquotientMap ⊤ O le_top Unit X).choose ⊔ O) := fun S X => by
    have h := quotient_image_le_iff (O := O) (S := S) (T := (surjective_subquotientMap ⊤ O le_top Unit X).choose)
    rwa [(surjective_subquotientMap ⊤ O le_top Unit X).choose_spec] at h
  exact gc.l_iSup

theorem dim_quotient_image_le (S : M.Sub Unit) : FiniteRankModel.size2 (upper_companion ⊤ O le_top Unit S) ≤ FiniteRankModel.size2 S := by
  have h₁ := FiniteRankModel.dim_nonneg (S ⊓ productSub fun _ : Unit => O)
  have h₂ := FiniteRankModel.dim_strictMono.monotone (inf_le_left : (S ⊓ productSub fun _ : Unit => (⊤ : M.Sub Unit)) ≤ S)
  rw [val_subquotientMap]
  linarith

theorem exists_lift_endomorphism {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Stab f O) :
    ∃ g : (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top).toSubmoduleModel.endomorphismAlgebra, ∀ w, g.1 (weightLevelSet O w) = weightLevelSet O (f.1 w) := by
  let ψ := (LinearMap.compLeft f.1 Unit).restrict (p := (⊤ : M.Sub Unit).1) (q := (⊤ : M.Sub Unit).1)
    fun _ _ => trivial
  let φ : Module.End K (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top).W := Submodule.mapQ _ _ ψ
    fun x hx => SubmoduleModel.Sub.le_iff_pointwise.1 hf (SubmoduleModel.Sub.mem_mapEnd.2 ⟨x.1, hx, rfl⟩)
  have hφ : ∀ w, φ (weightLevelSet O w) = weightLevelSet O (f.1 w) := fun _ => rfl
  refine ⟨⟨φ, (upper_companion ⊤ O le_top (Unit ⊕ Unit) (SubmoduleModel.evalGraphClosure f)).1, (upper_companion ⊤ O le_top (Unit ⊕ Unit) (SubmoduleModel.evalGraphClosure f)).2,
    fun y => mem_quotient_image_iff.trans ⟨?_, fun hy => ?_⟩⟩, hφ⟩
  · rintro ⟨x, hx, rfl⟩
    show weightLevelSet O (x (.inr ())) = φ (weightLevelSet O (x (.inl ())))
    rw [hφ, SubmoduleModel.mem_endGraph.1 hx]
  · obtain ⟨a, ha⟩ := quotient_map_surjective O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => a) (fun _ => f.1 a), SubmoduleModel.mem_endGraph.2 rfl, funext ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    · exact ha
    · exact (hφ a).symm.trans (ha ▸ hy).symm

private theorem ext_on_levels {g g' : (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top).toSubmoduleModel.endomorphismAlgebra} (h : ∀ w, g.1 (weightLevelSet O w) = g'.1 (weightLevelSet O w)) :
    g = g' := Subtype.ext (LinearMap.ext fun q => by obtain ⟨w, rfl⟩ := quotient_map_surjective O q; exact h w)

variable (O) in
theorem exists_quotient_action_hom : ∃ Φ : stabilizerAlgebra O →ₐ[K] (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top).toSubmoduleModel.endomorphismAlgebra,
    ∀ f w, (Φ f).1 (weightLevelSet O w) = weightLevelSet O (f.1.1 w) := by
  choose g hg using fun f : stabilizerAlgebra O => exists_lift_endomorphism (O := O) f.2
  refine ⟨{ toFun := g
            map_one' := ext_on_levels fun w => by rw [hg]; rfl
            map_mul' := fun a b => ext_on_levels fun w => by
              rw [hg]
              show _ = (g a).1 ((g b).1 (weightLevelSet O w))
              rw [hg, hg]
              rfl
            map_zero' := ext_on_levels fun w => by rw [hg]; exact map_zero (weightLevelSet O)
            map_add' := fun a b => ext_on_levels fun w => by
              rw [hg]
              show weightLevelSet O (a.1.1 w + b.1.1 w) = (g a).1 (weightLevelSet O w) + (g b).1 (weightLevelSet O w)
              rw [map_add, hg, hg]
            commutes' := fun c => ext_on_levels fun w => by
              rw [hg]; exact map_smul (weightLevelSet O) c w }, hg⟩

variable (O) in
def quotientAction2 : stabilizerAlgebra O →ₐ[K] (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top).toSubmoduleModel.endomorphismAlgebra := (exists_quotient_action_hom O).choose

theorem quotientAction_apply (f : stabilizerAlgebra O) (w : M.W) : (quotientAction2 O f).1 (weightLevelSet O w) = weightLevelSet O (f.1.1 w) :=
  (exists_quotient_action_hom O).choose_spec f w

theorem quotient_image_map (f : stabilizerAlgebra O) (S : M.Sub Unit) :
    (upper_companion ⊤ O le_top Unit S).mapEnd (quotientAction2 O f) = upper_companion ⊤ O le_top Unit (S.mapEnd f.1) := by
  refine SubmoduleModel.Sub.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_quotient_image_iff.1 hz
    exact mem_quotient_image_iff.2 ⟨_, SubmoduleModel.Sub.mem_mapEnd.2 ⟨x, hx, rfl⟩, funext fun i => (quotientAction_apply f (x i)).symm⟩
  · obtain ⟨x', hx', rfl⟩ := mem_quotient_image_iff.1 hy
    obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hx'
    exact SubmoduleModel.Sub.mem_mapEnd.2 ⟨_, mem_quotient_image_iff.2 ⟨x, hx, rfl⟩, funext fun i => quotientAction_apply f (x i)⟩

theorem endoRange_lift (f : stabilizerAlgebra O) : endoRange (quotientAction2 O f) = upper_companion ⊤ O le_top Unit (endoRange f.1) := by
  unfold endoRange
  rw [← quotient_image_map, quotient_image_top]

theorem quotientAction_eq_zero_of_range_le {f : stabilizerAlgebra O} (h : endoRange f.1 ≤ O) : quotientAction2 O f = 0 := ext_on_levels fun w => by
  rw [quotientAction_apply]
  exact quotientMap_eq_zero_iff.2 (SubmoduleModel.Sub.le_iff_pointwise.1 h (SubmoduleModel.Sub.mem_mapEnd.2 ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.stabilizesTransportedSubmodule {f : stabilizerAlgebra O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (quotientAction2 O f) (upper_companion ⊤ O le_top Unit T) := by
  show (upper_companion ⊤ O le_top Unit T).mapEnd (quotientAction2 O f) ≤ _
  rw [quotient_image_map]
  exact (upper_companion ⊤ O le_top Unit).monotone h
end AuxiliaryTheory.PrimeCoordinates
