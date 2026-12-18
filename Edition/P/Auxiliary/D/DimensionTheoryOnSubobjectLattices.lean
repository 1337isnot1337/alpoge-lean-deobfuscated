/- Reading edition
Develops a real dimension on subobject lattices, proving modularity, strict monotonicity,
completeness, kernel splitting under matrices, product and power formulas, and showing
dimension-preserving morphisms preserve relations, order, suprema and infima.
-/

module

public import P.Auxiliary.S.StrictCompletionsOfMeasuredSystems
public import P.Auxiliary.F.FiltrationScalingAndOppositePairs
import P.Auxiliary.M.MeasuredSubmoduleLatticeValuation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R] (M : FiniteRankModel.{u} R)
abbrev Sub (ι : Type) := M.toSubmoduleModel.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def relativeDimension (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_isLUB3 (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := MeasuredSystem2.exists_lub s
theorem exists_isGLB2 (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := MeasuredSystem2.exists_glb s
theorem dim_sup_add_dim_inf (A B : M.Sub ι) : relativeDimension (A ⊔ B) + relativeDimension (A ⊓ B) = relativeDimension A + relativeDimension B := MeasuredSystem2.val_sup_add_val_inf3 A B
theorem dim_strictMono : StrictMono (relativeDimension : M.Sub ι → ℝ) := MeasuredSystem2.strictMono_val
theorem exists_limit_of_monotone (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => relativeDimension (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => relativeDimension (a n)) atTop (𝓝 (relativeDimension b)) := MeasuredSystem2.exists_upper_bound_tendsto_val a h
theorem exists_limit_of_antitone (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => relativeDimension (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => relativeDimension (a n)) atTop (𝓝 (relativeDimension b)) := MeasuredSystem2.exists_lower_bound_tendsto_val a h
theorem dim_bot : relativeDimension (⊥ : M.Sub ι) = 0 := by rw [relativeDimension, M.rel_eq_zero_of_le le_rfl]; rfl
instance : CompleteValuedLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toSubmoduleModel.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toSubmoduleModel.Sub ι))
  sSup s := (exists_isLUB3 s).choose
  sInf s := (exists_isGLB2 s).choose
  isLUB_sSup s := (exists_isLUB3 s).choose_spec
  isGLB_sInf s := (exists_isGLB2 s).choose_spec
  val := relativeDimension
  val_sup_add_val_inf2 := dim_sup_add_dim_inf
  strict := dim_strictMono
  up := exists_limit_of_monotone
  down := exists_limit_of_antitone
  val_bot := dim_bot
theorem val_eq_dim (A : M.Sub ι) : val A = relativeDimension A := rfl
def mass2 (M : FiniteRankModel.{u} R) : ℝ := relativeDimension (⊤ : M.Sub Unit)
theorem dim_top : relativeDimension (⊤ : M.Sub ι) = Fintype.card ι * M.mass2 := by
  rw [relativeDimension, MeasuredSystem2.rel_top_bot_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, mass2, relativeDimension]
theorem dim_eq_map_add_ker (t : Matrix κ ι R) (A : M.Sub ι) : relativeDimension A = relativeDimension (A.map t) + relativeDimension (A ⊓ SubmoduleModel.Sub.comap2 t ⊥) :=
  MeasuredSystem2.val_eq_add_val_inf_of_rel_eq (MeasuredSystem2.rel_map_eq_rel_comap _ t A ⊥)
theorem dim_sum (A : M.Sub ι) (B : M.Sub κ) : relativeDimension (A.blockSum B : M.Sub (ι ⊕ κ)) = relativeDimension A + relativeDimension B := by
  rw [relativeDimension, MeasuredSystem2.rel_blockSum_bot, ENNReal.toReal_add (MeasuredSystem2.rel_ne_top _ _) (MeasuredSystem2.rel_ne_top _ _), relativeDimension, relativeDimension]
abbrev F (M : FiniteRankModel.{u} R) := Filtration2 (M.Sub Unit)
theorem rel_ne_top (A B : M.Sub ι) : M.rel A B ≠ ∞ := MeasuredSystem2.rel_ne_top A B
theorem rel_eq_ofReal (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (ValuedLattice.rel A B) := by
  have h : ValuedLattice.rel A B = (M.rel A B).toReal := sub_eq_of_eq_add (MeasuredSystem2.val_eq_rel_add_val_inf A B)
  rw [h, ENNReal.ofReal_toReal (rel_ne_top A B)]
theorem rel_toReal (A B : M.Sub ι) : (M.rel A B).toReal = ValuedLattice.rel A B := by
  rw [rel_eq_ofReal, ENNReal.toReal_ofReal (ValuedLattice.rel_nonneg A B)]
theorem lattice_unitDim_eq : AuxiliaryTheory.mass2 (M.Sub Unit) = M.mass2 := rfl
theorem lattice_unitDim_pi : AuxiliaryTheory.mass2 (M.Sub ι) = Fintype.card ι * M.mass2 := dim_top
theorem dim_prod {J : Type} [Fintype J] (A : J → M.Sub ι) : relativeDimension (SubmoduleModel.Sub.stack A : M.Sub (ι × J)) = ∑ j, relativeDimension (A j) := by
  rw [relativeDimension, ← SubmoduleModel.Sub.pi_bot, M.rel_stack, ENNReal.toReal_sum fun _ _ => rel_ne_top _ _]
  rfl
theorem dim_pow (U : M.Sub Unit) : relativeDimension (U.pow ι : M.Sub ι) = Fintype.card ι * relativeDimension U := by
  rw [relativeDimension, ← SubmoduleModel.Sub.pow_bot, MeasuredSystem2.rel_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast, relativeDimension]
theorem dim_map_le (t : Matrix κ ι R) (A : M.Sub ι) : relativeDimension (A.map t : M.Sub κ) ≤ relativeDimension A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (dim_eq_map_add_ker t A).ge
theorem dim_eq_endo_add_ker (f : M.toSubmoduleModel.endomorphismAlgebra) (A : M.Sub ι) :
    relativeDimension A = relativeDimension (A.mapEnd f : M.Sub ι) + relativeDimension (A ⊓ SubmoduleModel.Sub.comapEnd f ⊥) :=
  MeasuredSystem2.val_eq_add_val_inf_of_rel_eq (MeasuredSystem2.rel_endMap_eq_rel_endComap _ f A ⊥)
theorem dist_map_le2 (t : Matrix κ ι R) (A B : M.Sub ι) : ValuedLattice.dist2 (A.map t : M.Sub κ) (B.map t) ≤ ValuedLattice.dist2 A B := by
  simp only [ValuedLattice.valDist_eq_rel_add_rel, ← rel_toReal]
  gcongr
  exacts [rel_ne_top _ _, M.rel_map_le t A B, rel_ne_top _ _, M.rel_map_le t B A]
theorem dist_comap_le (t : Matrix κ ι R) (A B : M.Sub κ) :
    ValuedLattice.dist2 (A.comap2 t : M.Sub ι) (B.comap2 t) ≤ ValuedLattice.dist2 A B := by
  simp only [ValuedLattice.valDist_eq_rel_add_rel, ← rel_toReal]
  gcongr
  exacts [rel_ne_top _ _, M.rel_comap_le t A B, rel_ne_top _ _, M.rel_comap_le t B A]
theorem map_iSup2 {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) := (SubmoduleModel.Sub.gc_map_comap2 t).l_iSup
theorem comap_iInf2 {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).comap2 t : M.Sub ι) = ⨅ j, ((A j).comap2 t : M.Sub ι) := (SubmoduleModel.Sub.gc_map_comap2 t).u_iInf
theorem iSup_val {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  have := Fintype.ofFinite J
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, SubmoduleModel.Sub.val_finset_sup]
theorem iSup_scaled_eq_map (t : Matrix κ ι R) (U : ι → M.Sub Unit) : (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U i) : M.Sub κ) =
    (SubmoduleModel.Sub.stack U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext ((iSup_val _).trans (MeasuredSystem2.iSup_scaled_eq_map t U))
theorem val_pow_sub_le (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) := by
  simp only [val_eq_dim, dim_pow, mul_sub, le_refl]
def powFiltration (ι : Type) [Fintype ι] (x : M.F) : Filtration2 (M.Sub ι) :=
  Filtration2.mapBounded ⟨SubmoduleModel.Sub.pow ι, fun _ _ => SubmoduleModel.Sub.pow_mono⟩ (Fintype.card ι) val_pow_sub_le SubmoduleModel.Sub.pow_top SubmoduleModel.Sub.pow_bot x
@[simp] theorem powFiltration_step (x : M.F) (a : ℝ) : (powFiltration ι x).step a = (x.step a).pow ι := rfl

def PreservesDim {M N : FiniteRankModel.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), relativeDimension (M := N) (φ.app ι A) = relativeDimension A
namespace PreservesDim
variable {M N P : FiniteRankModel.{u} R} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (h : PreservesDim φ)
theorem id2 (M : FiniteRankModel.{u} R) : PreservesDim (SubmoduleModel.Hom.id2 M.toSubmoduleModel) := fun _ _ _ => rfl
include h
theorem comp {ψ : N.toSubmoduleModel.Hom P.toSubmoduleModel} (h' : PreservesDim ψ) : PreservesDim (ψ.comp φ) := fun ι _ A => (h' ι _).trans (h ι A)
theorem latticeRel_eq (A B : M.Sub ι) : ValuedLattice.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValuedLattice.rel A B := by
  simp only [ValuedLattice.rel, val_eq_dim, ← φ.app_inf, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_ofReal, rel_eq_ofReal, h.latticeRel_eq]
theorem dist2 (A B : M.Sub ι) : ValuedLattice.dist2 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValuedLattice.dist2 A B := by
  rw [ValuedLattice.valDist_eq_rel_add_rel, ValuedLattice.valDist_eq_rel_add_rel, h.latticeRel_eq, h.latticeRel_eq]
theorem app_le_app_iff {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun l => ValuedLattice.le_of_rel_nonpos ((h.latticeRel_eq A B).symm.trans (ValuedLattice.rel_eq_zero_of_le l)).le, φ.mono⟩
theorem app_injective2 : Function.Injective (φ.app ι) := fun _ _ e => le_antisymm (h.app_le_app_iff.1 e.le) (h.app_le_app_iff.1 e.ge)
theorem mass2 : N.mass2 = M.mass2 := by rw [FiniteRankModel.mass2, ← φ.app_top, h, FiniteRankModel.mass2]
theorem app_iSup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  MeasuredSystem2.map_iSup3 (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
theorem app_iInf {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  MeasuredSystem2.map_iInf2 (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
end PreservesDim
theorem of_rel_eq {M N : FiniteRankModel.{u} R} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : PreservesDim φ := fun ι _ A => by
  rw [relativeDimension, ← φ.app_bot, h, relativeDimension]
def mapFiltration {M N : FiniteRankModel.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, relativeDimension (M := N) (φ.app Unit A) = relativeDimension A)
    (x : M.F) : N.F :=
  Filtration2.map2 (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h (φ.app Unit).map_top' x
end FiniteRankModel

end AuxiliaryTheory
