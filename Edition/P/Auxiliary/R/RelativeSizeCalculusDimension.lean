/- Reading edition
Develops basic rules for the relative size of submodules, including monotonicity,
behaviour under matrix maps and comaps, additivity over block sums, and the resulting
dimension and distance formulas.
-/

module

public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleModel SubmoduleModel.Sub

theorem rel_self (A : M.toSubmoduleModel.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem rel_sup_left (A B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa using M.rel_map (1 : Matrix ι ι R) A B

theorem rel_sup_left_comm (A B : M.toSubmoduleModel.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by
  rw [sup_comm, rel_sup_left]

theorem rel_eq_of_inf_eq {A B B' : M.toSubmoduleModel.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_refl A B, h, M.rel_refl]

theorem rel_mono_left {A A' : M.toSubmoduleModel.Sub ι} (h : A ≤ A') (B : M.toSubmoduleModel.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← rel_sup_left M A, ← rel_sup_left M A', M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem rel_anti_right (A : M.toSubmoduleModel.Sub ι) {B B' : M.toSubmoduleModel.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_refl A B, ← M.rel_refl A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_map_eq_rel_comap (t : Matrix κ ι R) (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap2 t) := by
  rw [← M.rel_map, rel_sup_left]

theorem rel_map_map (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ comap2 t ⊥) := by
  rw [rel_map_eq_rel_comap, comap_map_eq2]

theorem rel_map_map_of_le (t : Matrix κ ι R) {A B : M.toSubmoduleModel.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ comap2 t ⊥) := by
  rw [rel_map_map]
  apply rel_eq_of_inf_eq
  rw [sup_comm B (A ⊓ _), inf_sup_assoc_of_le _ h, inf_left_idem, sup_comm]

theorem rel_eq_rel_map_add_rel_kernel (t : Matrix κ ι R) {A B : M.toSubmoduleModel.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ comap2 t ⊥) B := by
  rw [rel_map_map_of_le M t h, M.rel_add le_sup_left (sup_le h inf_le_left), rel_sup_left_comm]

theorem rel_map_map_of_inf_kernel_eq_bot (t : Matrix κ ι R) {A B : M.toSubmoduleModel.Sub ι}
    (h : (A ⊔ B) ⊓ comap2 t ⊥ = ⊥) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [rel_map_map]
  apply rel_eq_of_inf_eq
  conv_lhs => rw [← inf_of_le_left (le_sup_left : A ≤ A ⊔ B), inf_assoc, sup_comm B,
    ← inf_sup_assoc_of_le _ (le_sup_right : B ≤ A ⊔ B), h, bot_sup_eq]

theorem rel_map_eq [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toSubmoduleModel.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [rel_map_map, comap_bot_of_leftInverse h, sup_bot_eq]

private theorem rel_blockSum_top_left (X : M.toSubmoduleModel.Sub ι) (Y Z : M.toSubmoduleModel.Sub κ) :
    M.rel (X.blockSum Y) ((⊤ : M.toSubmoduleModel.Sub ι).blockSum Z) = M.rel Y Z := by
  rw [prod_eq_inf_comap ⊤ Z, comap_top2, top_inf_eq, ← rel_map_eq_rel_comap]
  congr
  ext y
  simp only [mem_map_reindex, mem_prod2]
  exact ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩

private theorem rel_blockSum_top_right (X W : M.toSubmoduleModel.Sub ι) (Y : M.toSubmoduleModel.Sub κ) :
    M.rel (X.blockSum Y) (W.blockSum (⊤ : M.toSubmoduleModel.Sub κ)) = M.rel X W := by
  rw [prod_eq_inf_comap W ⊤, comap_top2, inf_top_eq, ← rel_map_eq_rel_comap]
  congr
  ext y
  simp only [mem_map_reindex, mem_prod2]
  exact ⟨fun ⟨x, ⟨hx, _⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim y 0, ⟨hy, Y.1.zero_mem⟩, rfl⟩⟩

theorem rel_blockSum (A B : M.toSubmoduleModel.Sub ι) (A' B' : M.toSubmoduleModel.Sub κ) :
    M.rel (A.blockSum A') (B.blockSum B') = M.rel A B + M.rel A' B' := by
  rw [← M.rel_refl (A.blockSum A'), prod_inf_prod,
    M.rel_add (prod_mono2 le_rfl inf_le_left) (prod_mono2 inf_le_left le_rfl),
    ← rel_blockSum_top_right M A B A', ← rel_blockSum_top_left M (A ⊓ B) A' B',
    ← M.rel_refl _ (B.blockSum ⊤), ← M.rel_refl _ ((⊤ : M.toSubmoduleModel.Sub ι).blockSum B')]
  simp only [prod_inf_prod, inf_top_eq]
end MeasuredSystem

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dim_nonneg (A : M.Sub ι) : 0 ≤ size2 A := ENNReal.toReal_nonneg

theorem dim_mono {A B : M.Sub ι} (h : A ≤ B) : size2 A ≤ size2 B := dim_strictMono.monotone h

theorem eq_of_le_of_dim_le {A B : M.Sub ι} (h : A ≤ B) (h' : size2 B ≤ size2 A) : A = B :=
  h.eq_of_not_lt fun hl => (dim_strictMono hl).not_ge h'

theorem rel_toReal_eq_dim_sub {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = size2 A - size2 B := by
  unfold size2
  rw [M.rel_add bot_le h, ENNReal.toReal_add (rel_ne_top A B) (rel_ne_top B ⊥),
    add_sub_cancel_right]

theorem valDist_of_le {A B : M.Sub ι} (h : B ≤ A) : ValuedLattice.dist2 A B = size2 A - size2 B := by
  simp [ValuedLattice.dist2, h, val_eq_dim]

theorem dist_map_add_dist_kernel_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    ValuedLattice.dist2 (A.map t : M.Sub κ) (B.map t) +
      ValuedLattice.dist2 (A ⊓ SubmoduleModel.Sub.comap2 t ⊥) (B ⊓ SubmoduleModel.Sub.comap2 t ⊥) ≤ ValuedLattice.dist2 A B := by
  simp only [ValuedLattice.dist2, val_eq_dim, ← SubmoduleModel.Sub.map_sup2, inf_inf_inf_comm, inf_idem]
  linarith [dim_eq_map_add_ker t (A ⊔ B), dim_eq_map_add_ker t (A ⊓ B), dim_mono (SubmoduleModel.Sub.map_inf_le2 t A B),
    dim_mono (M := M) (sup_le (inf_le_inf_right (SubmoduleModel.Sub.comap2 t ⊥) (le_sup_left (b := B)))
      (inf_le_inf_right _ (le_sup_right (a := A))))]
end FiniteRankModel

end AuxiliaryTheory
