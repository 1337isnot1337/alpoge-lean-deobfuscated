/- Reading edition
Defines the dimension of submodules in a measured system, proves modularity, monotonicity,
additivity, and rank-nullity identities, and studies dimension-preserving homomorphisms
and induced filtrations.
-/

module

public import P.Auxiliary.M.MeasuredSystemRelationCompletion
public import P.Auxiliary.F.FiltrationConeAndOppositePairs
import P.Auxiliary.V.ValuedLatticeFromMeasuredSystem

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
def size2 (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_isLUB3 (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := MeasuredSystem2.exists_lub_directed s
theorem exists_isGLB2 (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := MeasuredSystem2.exists_glb_codirected s
theorem dim_sup_add_dim_inf (A B : M.Sub ι) : size2 (A ⊔ B) + size2 (A ⊓ B) = size2 A + size2 B :=
  MeasuredSystem2.val_sup_add_val_inf3 A B
theorem dim_strictMono : StrictMono (size2 : M.Sub ι → ℝ) := MeasuredSystem2.strictMono_val
theorem exists_limit_of_monotone (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => size2 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => size2 (a n)) atTop (𝓝 (size2 b)) :=
  MeasuredSystem2.exists_upper_bound_tendsto_val a h
theorem exists_limit_of_antitone (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => size2 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => size2 (a n)) atTop (𝓝 (size2 b)) :=
  MeasuredSystem2.exists_lower_bound_tendsto_val a h
theorem dim_bot : size2 (⊥ : M.Sub ι) = 0 := by simp [size2, M.rel_eq_zero_of_le le_rfl]
instance : CompleteValuedLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toSubmoduleModel.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toSubmoduleModel.Sub ι))
  sSup s := (exists_isLUB3 s).choose
  sInf s := (exists_isGLB2 s).choose
  isLUB_sSup s := (exists_isLUB3 s).choose_spec
  isGLB_sInf s := (exists_isGLB2 s).choose_spec
  val := size2
  val_sup_add_val_inf2 := dim_sup_add_dim_inf
  strict := dim_strictMono
  up := exists_limit_of_monotone
  down := exists_limit_of_antitone
  val_bot := dim_bot
theorem val_eq_dim (A : M.Sub ι) : val A = size2 A := rfl
def mass2 (M : FiniteRankModel.{u} R) : ℝ := size2 (⊤ : M.Sub Unit)
theorem dim_top : size2 (⊤ : M.Sub ι) = Fintype.card ι * M.mass2 := by
  rw [size2, MeasuredSystem2.rel_top_bot_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem dim_eq_map_add_ker (t : Matrix κ ι R) (A : M.Sub ι) :
    size2 A = size2 (A.map t) + size2 (A ⊓ SubmoduleModel.Sub.comap2 t ⊥) :=
  MeasuredSystem2.val_eq_add_val_inf_of_rel_eq (MeasuredSystem2.rel_map_eq_rel_comap M.toMeasuredSystem t A ⊥)
theorem dim_sum (A : M.Sub ι) (B : M.Sub κ) : size2 (A.blockSum B : M.Sub (ι ⊕ κ)) = size2 A + size2 B := by
  simp [size2, MeasuredSystem2.rel_blockSum_bot, ENNReal.toReal_add, MeasuredSystem2.rel_ne_top]
abbrev F (M : FiniteRankModel.{u} R) := Filtration2 (M.Sub Unit)
theorem rel_ne_top (A B : M.Sub ι) : M.rel A B ≠ ∞ := MeasuredSystem2.rel_ne_top A B
theorem rel_toReal (A B : M.Sub ι) : (M.rel A B).toReal = ValuedLattice.rel A B :=
  eq_sub_of_add_eq (MeasuredSystem2.val_eq_rel_add_val_inf A B).symm
theorem rel_eq_ofReal (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (ValuedLattice.rel A B) := by
  rw [← rel_toReal, ENNReal.ofReal_toReal (rel_ne_top A B)]
theorem lattice_unitDim_eq : AuxiliaryTheory.mass2 (M.Sub Unit) = M.mass2 := rfl
theorem lattice_unitDim_pi : AuxiliaryTheory.mass2 (M.Sub ι) = Fintype.card ι * M.mass2 := dim_top
theorem dim_prod {J : Type} [Fintype J] (A : J → M.Sub ι) :
    size2 (SubmoduleModel.Sub.stack A : M.Sub (ι × J)) = ∑ j, size2 (A j) := by
  rw [size2, ← SubmoduleModel.Sub.pi_bot, MeasuredSystem2.rel_stack, ENNReal.toReal_sum fun _ _ => rel_ne_top _ _]; rfl
theorem dim_pow (U : M.Sub Unit) : size2 (U.pow ι : M.Sub ι) = Fintype.card ι * size2 U := by
  rw [size2, ← SubmoduleModel.Sub.pow_bot, MeasuredSystem2.rel_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem dim_map_le (t : Matrix κ ι R) (A : M.Sub ι) : size2 (A.map t : M.Sub κ) ≤ size2 A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (dim_eq_map_add_ker t A).symm
theorem dim_eq_endo_add_ker (f : M.toSubmoduleModel.endomorphismAlgebra) (A : M.Sub ι) :
    size2 A = size2 (A.mapEnd f : M.Sub ι) + size2 (A ⊓ SubmoduleModel.Sub.comapEnd f ⊥) :=
  MeasuredSystem2.val_eq_add_val_inf_of_rel_eq (MeasuredSystem2.rel_endMap_eq_rel_endComap M.toMeasuredSystem f A ⊥)
private theorem dist_le_of_rel_le {A B : M.Sub ι} {C D : M.Sub κ} (h : M.rel C D ≤ M.rel A B)
    (h' : M.rel D C ≤ M.rel B A) : ValuedLattice.dist2 C D ≤ ValuedLattice.dist2 A B := by
  simp only [ValuedLattice.valDist_eq_rel_add_rel, ← rel_toReal]
  gcongr <;> simp [rel_ne_top, *]
theorem dist_map_le2 (t : Matrix κ ι R) (A B : M.Sub ι) :
    ValuedLattice.dist2 (A.map t : M.Sub κ) (B.map t) ≤ ValuedLattice.dist2 A B :=
  dist_le_of_rel_le (MeasuredSystem2.rel_map_le M.toMeasuredSystem t A B) (MeasuredSystem2.rel_map_le M.toMeasuredSystem t B A)
theorem dist_comap_le (t : Matrix κ ι R) (A B : M.Sub κ) :
    ValuedLattice.dist2 (A.comap2 t : M.Sub ι) (B.comap2 t) ≤ ValuedLattice.dist2 A B :=
  dist_le_of_rel_le (MeasuredSystem2.rel_comap_le M.toMeasuredSystem t A B) (MeasuredSystem2.rel_comap_le M.toMeasuredSystem t B A)
theorem map_iSup2 {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) :=
  (SubmoduleModel.Sub.gc_map_comap2 t).l_iSup
theorem comap_iInf2 {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).comap2 t : M.Sub ι) = ⨅ j, ((A j).comap2 t : M.Sub ι) :=
  (SubmoduleModel.Sub.gc_map_comap2 t).u_iInf
theorem iSup_val {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  cases nonempty_fintype J
  rw [← Finset.sup_univ_eq_iSup A, SubmoduleModel.Sub.val_finset_sup, Finset.sup_univ_eq_iSup]
theorem iSup_scaled_eq_map (t : Matrix κ ι R) (U : ι → M.Sub Unit) :
    (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U i) : M.Sub κ) =
    (SubmoduleModel.Sub.stack U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext (by rw [iSup_val]; exact MeasuredSystem2.iSup_scaled_eq_map t U)
theorem val_pow_sub_le (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) :=
  by simp only [val_eq_dim, dim_pow, mul_sub, le_refl]
def powFiltration (ι : Type) [Fintype ι] (x : M.F) : Filtration2 (M.Sub ι) :=
  Filtration2.mapBounded ⟨SubmoduleModel.Sub.pow ι, fun _ _ => SubmoduleModel.Sub.pow_mono⟩ (Fintype.card ι) val_pow_sub_le SubmoduleModel.Sub.pow_top
    SubmoduleModel.Sub.pow_bot x
@[simp] theorem powFiltration_step (x : M.F) (a : ℝ) : (powFiltration ι x).step a = (x.step a).pow ι := rfl

def PreservesDim {M N : FiniteRankModel.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), size2 (M := N) (φ.app ι A) = size2 A
namespace PreservesDim
variable {M N P : FiniteRankModel.{u} R} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (h : PreservesDim φ)
theorem id2 (M : FiniteRankModel.{u} R) : PreservesDim (SubmoduleModel.Hom.id2 M.toSubmoduleModel) := fun _ _ _ => by simp
include h
theorem comp {ψ : N.toSubmoduleModel.Hom P.toSubmoduleModel} (h' : PreservesDim ψ) : PreservesDim (ψ.comp φ) :=
  fun ι _ A => by simp [h ι A, h' ι]
theorem latticeRel_eq (A B : M.Sub ι) :
    ValuedLattice.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValuedLattice.rel A B := by
  simp only [ValuedLattice.rel, ← SubmoduleModel.Hom.app_inf, val_eq_dim, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_ofReal, rel_eq_ofReal, h.latticeRel_eq]
theorem dist2 (A B : M.Sub ι) : ValuedLattice.dist2 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValuedLattice.dist2 A B := by
  rw [ValuedLattice.valDist_eq_rel_add_rel, ValuedLattice.valDist_eq_rel_add_rel, h.latticeRel_eq, h.latticeRel_eq]
theorem app_le_app_iff {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun e => ValuedLattice.le_of_rel_nonpos ((h.latticeRel_eq A B).symm.trans (ValuedLattice.rel_eq_zero_of_le e)).le, (φ.mono ·)⟩
theorem injective_apply_zero : Function.Injective (φ.app ι) :=
  fun _ _ e => le_antisymm (h.app_le_app_iff.1 e.le) (h.app_le_app_iff.1 e.ge)
theorem mass2 : N.mass2 = M.mass2 := by simpa [FiniteRankModel.mass2] using h Unit ⊤
theorem app_iSup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  MeasuredSystem2.map_iSup3 (φ.app ι) (fun A => h ι A) A
theorem app_iInf {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  MeasuredSystem2.map_iInf2 (φ.app ι) (fun A => h ι A) A
end PreservesDim
theorem of_rel_eq {M N : FiniteRankModel.{u} R} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : PreservesDim φ :=
  fun ι _ A => by simpa [size2] using congrArg ENNReal.toReal (h ι A ⊥)
def mapFiltration {M N : FiniteRankModel.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (h : ∀ A : M.Sub Unit, size2 (M := N) (φ.app Unit A) = size2 A) (x : M.F) : N.F :=
  Filtration2.map2 (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h
    (φ.app Unit).map_top' x
end FiniteRankModel

end AuxiliaryTheory
