import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Order.Group.Lattice
import RationalAbc.LocalEstimate.Boxes
import RationalAbc.LocalEstimate.TranslatedSpan
import RationalAbc.LocalEstimate.LiftLength

/-!
# From matrix actions to valued lattices

This file collects 17 project 11 modules. The source labels mark their
boundaries. P.M64373 defines the action of a matrix on tuples and the
coordinate-selection matrices. P.M52415 and P.M80787 specify which
submodules are admissible and how morphisms preserve them. P.M63154
and P.M31575 pass to products and subquotients. P.M06216 and P.M19394
construct the algebra of endomorphisms with admissible graphs.

A measured system in P.M03434 takes extended nonnegative values. Its
finite version assumes finite length only on the ambient space with
one coordinate. P.M51352 proves additivity over coordinate stacks.
P.M96151 deduces finiteness for every finite power and obtains a
real-valued lattice valuation. P.M01175, P.M54777 and P.M49428 supply
the lattice theory used to compare lifts, including the triangle
inequality for the valuation distance.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M64373
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

def matrixAction {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def blockSum {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem matrixAction_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : matrixAction W t x k = ∑ i, t k i • x i := rfl
theorem matrixAction_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    matrixAction W (s * t) = matrixAction W s ∘ₗ matrixAction W t := by
  ext1 x; funext m
  simp only [matrixAction_apply, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem matrixAction_comp_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    matrixAction W s (matrixAction W t x) = matrixAction W (s * t) x := by rw [matrixAction_mul]; rfl
@[simp] theorem matrixAction_one [Fintype ι] [DecidableEq ι] : matrixAction W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply, Matrix.one_apply]
@[simp] theorem matrixAction_zero [Fintype ι] : matrixAction W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply]
theorem matrixAction_add [Fintype ι] (s t : Matrix κ ι R) : matrixAction W (s + t) = matrixAction W s + matrixAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply, add_smul, Finset.sum_add_distrib]
theorem matrixAction_neg [Fintype ι] (t : Matrix κ ι R) : matrixAction W (-t) = -matrixAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply]
theorem matrixAction_sub [Fintype ι] (s t : Matrix κ ι R) : matrixAction W (s - t) = matrixAction W s - matrixAction W t := by
  rw [sub_eq_add_neg, matrixAction_add, matrixAction_neg, sub_eq_add_neg]
theorem matrixAction_smul [Fintype ι] (c : R) (t : Matrix κ ι R) : matrixAction W (c • t) = c • matrixAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply, Finset.smul_sum, mul_smul]
theorem matrixAction_zero_apply [Fintype ι] (x : ι → W) : matrixAction W (0 : Matrix κ ι R) x = 0 := by rw [matrixAction_zero]; rfl
theorem matrixAction_add_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : matrixAction W (s + t) x = matrixAction W s x + matrixAction W t x := by
  rw [matrixAction_add]; rfl
theorem matrixAction_neg_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : matrixAction W (-t) x = -matrixAction W t x := by rw [matrixAction_neg]; rfl
theorem matrixAction_sub_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : matrixAction W (s - t) x = matrixAction W s x - matrixAction W t x := by
  rw [matrixAction_sub]; rfl
theorem matrixAction_smul_apply [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : matrixAction W (c • t) x = c • matrixAction W t x := by
  rw [matrixAction_smul]; rfl
theorem matrixAction_one_apply [Fintype ι] [DecidableEq ι] (x : ι → W) : matrixAction W (1 : Matrix ι ι R) x = x := by rw [matrixAction_one]; rfl
theorem matrixAction_mul_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    matrixAction W (s * t) x = matrixAction W s (matrixAction W t x) := (matrixAction_comp_apply s t x).symm
theorem matrixAction_fromRows [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    matrixAction W (Matrix.fromRows s t) x = Sum.elim (matrixAction W s x) (matrixAction W t x) := by
  funext k; cases k <;> simp [matrixAction_apply]
theorem matrixAction_fromCols [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    matrixAction W (Matrix.fromCols s t) x = matrixAction W s (fun i => x (.inl i)) + matrixAction W t fun k => x (.inr k) := by
  funext k; simp [matrixAction_apply, Fintype.sum_sum_type]
theorem matrixAction_fromBlocks [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : matrixAction W (Matrix.fromBlocks a b c d) x =
      Sum.elim (matrixAction W a (fun i => x (.inl i)) + matrixAction W b fun k => x (.inr k))
        (matrixAction W c (fun i => x (.inl i)) + matrixAction W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [matrixAction_apply, Fintype.sum_sum_type]
theorem matrixAction_submatrix [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    matrixAction W (t.submatrix f e) x = matrixAction W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [matrixAction_apply, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem matrixAction_selection [Fintype ι] (f : κ → ι) : matrixAction W (selectionMatrix R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [matrixAction_apply, Finset.sum_eq_single (f k) (fun i _ h => by simp [selectionMatrix, h]) (by simp)]
  simp [selectionMatrix, LinearMap.funLeft_apply]
theorem matrixAction_selection_apply [Fintype ι] (f : κ → ι) (x : ι → W) : matrixAction W (selectionMatrix R f) x = x ∘ f := by
  rw [matrixAction_selection]; rfl
theorem selection_mul_selection [Fintype κ] (g : μ → κ) (f : κ → ι) : selectionMatrix R g * selectionMatrix R f = selectionMatrix R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [selectionMatrix, h]) (by simp)]
  simp [selectionMatrix]
theorem selection_id [DecidableEq ι] : selectionMatrix R (id : ι → ι) = 1 := by
  ext i j; simp [selectionMatrix, Matrix.one_apply, eq_comm]
theorem selection_map {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (selectionMatrix R f).map φ = selectionMatrix S f := by
  ext k i; simp [selectionMatrix, apply_ite φ]
theorem mem_blockSum {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ blockSum A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end LinearSystems
end

-- Project 11 · P.M52415
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

structure SubmoduleModel (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [addCommGroup : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (matrixAction W t) ∈ D κ
  comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (matrixAction W t) ∈ D ι
attribute [instance] SubmoduleModel.addCommGroup SubmoduleModel.mod

namespace SubmoduleModel
variable {R : Type} [CommRing R] (M : SubmoduleModel.{u} R)
theorem top_mem (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.comap_mem (ι := ι) (κ := ι) 0 (M.bot_mem ι)
  convert h using 1
  ext x; simp [matrixAction, funext_iff]
theorem blockSum_mem {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    blockSum A B ∈ M.D (ι ⊕ κ) := by
  simpa [blockSum] using M.inf_mem (M.comap_mem (selectionMatrix R Sum.inl) hA) (M.comap_mem (selectionMatrix R Sum.inr) hB)
theorem iInf_mem {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)} (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.top_mem ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.top_mem ι⟩
  le_top _ := (le_top : _ ≤ (⊤ : Submodule R (ι → M.W)))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := (bot_le : (⊥ : Submodule R (ι → M.W)) ≤ _)
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (matrixAction M.W t), M.map_mem t A.2⟩
def Sub.comap2 (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (matrixAction M.W t), M.comap_mem t B.2⟩
def Sub.blockSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) := ⟨LinearSystems.blockSum A.1 B.1, M.blockSum_mem A.2 B.2⟩
theorem iInf_comap_mem {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.iInf_mem fun j => by simpa using M.comap_mem (selectionMatrix R fun i => (i, j)) (A j).2
def Sub.stack {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), iInf_comap_mem A⟩
theorem coordinatewise_membership_admissible (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.iInf_mem fun i => by
    have h := M.comap_mem (selectionMatrix R fun _ : Unit => i) U.2
    rw [matrixAction_selection] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), coordinatewise_membership_admissible ι U⟩
def Sub.mapVector (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : SubmoduleModel.{u} R) (N : SubmoduleModel.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  mapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  comapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B, app ι (B.comap2 t) = (app κ B).comap2 t
structure CompatibleOrder (M : SubmoduleModel.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι}, le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.comap2 t) (B.comap2 t)
end SubmoduleModel
namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R}
inductive Generated (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → Generated 𝒰 Unit U
  | bot (ι) [Fintype ι] : Generated 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : Generated 𝒰 ι A → Generated 𝒰 ι B → Generated 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : Generated 𝒰 ι A → Generated 𝒰 ι B → Generated 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : Generated 𝒰 ι A → Generated 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : Generated 𝒰 κ B → Generated 𝒰 ι (B.comap2 t)
end SubmoduleModel
structure SubmoduleModel.GroupAction {R : Type} [CommRing R] (G : Type) [Group G] (M : SubmoduleModel.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure IsSubmoduleSystem (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (matrixAction W t) ∈ D κ
  comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (matrixAction W t) ∈ D ι
@[reducible] def SubmoduleModel.ofLaws {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : IsSubmoduleSystem R W D) : SubmoduleModel.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  comap_mem := h.comap_mem

end LinearSystems
end

-- Project 11 · P.M80787
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M N P : SubmoduleModel.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [finiteJ : Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem le_iff_pointwise {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem val_inf (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem val_sup (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem val_top : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem val_bot2 : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem val_map (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (matrixAction M.W t) := rfl
@[simp] theorem val_comap (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap2 t).1 = B.1.comap (matrixAction M.W t) := rfl
theorem mem_map2 {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, matrixAction M.W t x = y := Iff.rfl
theorem mem_comap2 {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.comap2 t).1 ↔ matrixAction M.W t x ∈ B.1 := Iff.rfl
theorem mem_prod {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.blockSum B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem mem_pi {A : J → M.Sub ι} {x} : x ∈ (Sub.stack A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem mem_pow_iff {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem mem_vectorImage {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.mapVector v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [matrixAction_apply]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [matrixAction_apply]⟩
instance : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
include finiteJ in
theorem val_finset_sup (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
include finiteJ in
theorem val_finset_inf (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem gc_map_comap (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.comap2 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem map_le_iff_le_comap2 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.comap2 t :=
  gc_map_comap t A B
theorem map_mono2 (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (gc_map_comap t).monotone_l h
theorem comap_mono2 (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.comap2 t ≤ B.comap2 t :=
  (gc_map_comap t).monotone_u h
theorem map_sup2 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (gc_map_comap t).l_sup
theorem comap_inf2 (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).comap2 t = A.comap2 t ⊓ B.comap2 t :=
  (gc_map_comap t).u_inf
@[simp] theorem map_bot2 (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (gc_map_comap t).l_bot
@[simp] theorem comap_top2 (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap2 t = ⊤ := (gc_map_comap t).u_top
theorem map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [matrixAction_mul, Submodule.map_comp]
theorem comap_comap (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.comap2 s).comap2 t = C.comap2 (s * t) :=
  Subtype.ext <| by simp [matrixAction_mul, Submodule.comap_comp]
@[simp] theorem map_one2 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap2 (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem map_zero2 (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem comap_zero (B : M.Sub κ) : B.comap2 (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem map_inf_comap (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.comap2 t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem map_comap_eq2 (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap2 t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← map_inf_comap, top_inf_eq]
theorem comap_map_eq2 (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).comap2 t = A ⊔ (⊥ : M.Sub κ).comap2 t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem map_eq_comap_of_inverse [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.comap2 s := by
  refine le_antisymm (map_le_iff_le_comap2.2 ?_) ?_
  · rw [comap_comap, h', comap_one]
  · intro y hy
    exact ⟨_, hy, by rw [matrixAction_comp_apply, h, matrixAction_one_apply]⟩
theorem mem_comap_reindex {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.comap2 (selectionMatrix R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [mem_comap2, matrixAction_selection_apply]
theorem mem_map_reindex {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (selectionMatrix R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [mem_map2, matrixAction_selection_apply]
theorem prod_eq_inf_comap (A : M.Sub ι) (B : M.Sub κ) : A.blockSum B = A.comap2 (selectionMatrix R Sum.inl) ⊓ B.comap2 (selectionMatrix R Sum.inr) :=
  Sub.ext fun _ => mem_prod.trans (and_congr mem_comap_reindex.symm mem_comap_reindex.symm)
theorem pi_eq_finset_inf_comap (A : J → M.Sub ι) : Sub.stack A = Finset.univ.inf fun j => (A j).comap2 (selectionMatrix R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [mem_pi, val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_comap_reindex]
    rfl
theorem pow_eq_finset_inf_comap (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.comap2 (selectionMatrix R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [mem_pow_iff, val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_comap_reindex]
    rfl
theorem prod_mono2 {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.blockSum B ≤ A'.blockSum B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem pi_mono {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.stack A ≤ Sub.stack B :=
  fun _ hx => mem_pi.2 fun j => h j (mem_pi.1 hx j)
theorem pow_mono {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => mem_pow_iff.2 fun j => h (mem_pow_iff.1 hx j)
theorem vectorImage_mono (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.mapVector v ≤ V.mapVector v := map_mono2 _ h
@[simp] theorem prod_top_top : (⊤ : M.Sub ι).blockSum (⊤ : M.Sub κ) = ⊤ := by simp [prod_eq_inf_comap]
@[simp] theorem pi_top : Sub.stack (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => mem_pi.2 fun _ => trivial
@[simp] theorem pow_top : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => mem_pow_iff.2 fun _ => trivial
@[simp] theorem prod_bot_bot : (⊥ : M.Sub ι).blockSum (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem pi_bot : Sub.stack (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from mem_pi.1 hx p.2) p.1
@[simp] theorem pow_bot : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from mem_pow_iff.1 hx i) ()
theorem prod_inf_prod (A A' : M.Sub ι) (B B' : M.Sub κ) : A.blockSum B ⊓ A'.blockSum B' = (A ⊓ A').blockSum (B ⊓ B') := by
  simp only [prod_eq_inf_comap, comap_inf2]; ac_rfl
theorem pi_inf (A B : J → M.Sub ι) : (Sub.stack fun j => A j ⊓ B j) = Sub.stack A ⊓ Sub.stack B :=
  Sub.ext fun x => by simp only [val_inf, Submodule.mem_inf, mem_pi, forall_and]
theorem pow_inf (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [val_inf, Submodule.mem_inf, mem_pow_iff, forall_and]
theorem pi_sup (A B : J → M.Sub ι) : (Sub.stack fun j => A j ⊔ B j) = Sub.stack A ⊔ Sub.stack B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (pi_mono fun _ => le_sup_left) (pi_mono fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_pi.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, mem_pi.2 ha, fun p => b p.2 p.1, mem_pi.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem pow_sup (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (pow_mono le_sup_left) (pow_mono le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_pow_iff.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), mem_pow_iff.2 ha, fun i => b i (), mem_pow_iff.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem prod_sup (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').blockSum (B ⊔ B') = A.blockSum B ⊔ A'.blockSum B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (prod_mono2 le_sup_left le_sup_left) (prod_mono2 le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem map_vectorImage (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.mapVector v).map t = U.mapVector (t.mulVec v) := by
  rw [mapVector, map_map]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def id2 (M : SubmoduleModel.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  mapComm t A := by simp only [BoundedLatticeHom.comp_apply, φ.mapComm, ψ.mapComm]
  comapComm t A := by simp only [BoundedLatticeHom.comp_apply, φ.comapComm, ψ.comapComm]
@[simp] theorem id_app (A : M.Sub ι) : (Hom.id2 M).app ι A = A := rfl
@[simp] theorem comp_app (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem app_inf (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem app_sup (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem app_top : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem app_bot : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
include finiteJ in
theorem app_finset_sup (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
include finiteJ in
theorem app_finset_inf (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem app_prod (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.blockSum B) = (φ.app ι A).blockSum (φ.app κ B) := by
  simp only [Sub.prod_eq_inf_comap, app_inf, φ.comapComm]
theorem app_pi (A : J → M.Sub ι) : φ.app _ (Sub.stack A) = Sub.stack fun j => φ.app ι (A j) := by
  simp only [Sub.pi_eq_finset_inf_comap, map_finset_inf, Function.comp_def, φ.comapComm]
theorem app_pow (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.pow_eq_finset_inf_comap, map_finset_inf, Function.comp_def, φ.comapComm]
theorem app_vectorImage (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.mapVector v) = (φ.app Unit U).mapVector v := φ.mapComm _ U
theorem generated_app {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, Generated 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : Generated 𝒰 ι A) : Generated 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_bot]; exact .bot _
  | inf _ _ a b => rw [app_inf]; exact a.inf b
  | sup _ _ a b => rw [app_sup]; exact a.sup b
  | map t _ a => rw [φ.mapComm]; exact a.map t
  | comap t _ a => rw [φ.comapComm]; exact a.comap t
theorem app_eq_of_eq_on_generators {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : Generated 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_bot, app_bot]
  | inf _ _ a b => rw [app_inf, app_inf, a, b]
  | sup _ _ a b => rw [app_sup, app_sup, a, b]
  | map t _ a => rw [φ.mapComm, ψ.mapComm, a]
  | comap t _ a => rw [φ.comapComm, ψ.comapComm, a]
end Hom

namespace Generated
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : Generated 𝒰 ι ⊤ := by
  simpa using (Generated.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
include finiteJ in
theorem finset_sup (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, Generated 𝒰 ι (A j)) : Generated 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
include finiteJ in
theorem finset_inf (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, Generated 𝒰 ι (A j)) : Generated 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem blockSum {A : M.Sub ι} {B : M.Sub κ} (a : Generated 𝒰 ι A) (b : Generated 𝒰 κ B) : Generated 𝒰 _ (A.blockSum B) := by
  rw [Sub.prod_eq_inf_comap]; exact (a.comap _).inf (b.comap _)
theorem stack {A : J → M.Sub ι} (h : ∀ j, Generated 𝒰 ι (A j)) : Generated 𝒰 _ (Sub.stack A) := by
  rw [Sub.pi_eq_finset_inf_comap]; exact finset_inf _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, Generated 𝒱 Unit U) {A : M.Sub ι} (hA : Generated 𝒰 ι A) : Generated 𝒱 ι A :=
  (Hom.id2 M).generated_app h hA
end Generated

namespace GroupAction
variable {G : Type} [Group G] (a : GroupAction G M)
@[simp] theorem inv_app_app (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem app_inv_app (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def orderIso (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.inv_app_app g
  right_inv := a.app_inv_app g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem orderIso_apply (g : G) (A : M.Sub ι) : a.orderIso g ι A = (a.hom g).app ι A := rfl
def comap2 {H : Type} [Group H] (f : H →* G) : GroupAction H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end GroupAction
end SubmoduleModel

end LinearSystems
end

-- Project 11 · P.M03434
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

structure MeasuredSystem (R : Type) [CommRing R] extends SubmoduleModel.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toSubmoduleModel.Sub ι → toSubmoduleModel.Sub ι → ℝ≥0∞
  relative_zero : ∀ {ι} [Fintype ι] {A B : toSubmoduleModel.Sub ι}, A ≤ B → rel A B = 0
  rel_inf_right_eq : ∀ {ι} [Fintype ι] (A B : toSubmoduleModel.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toSubmoduleModel.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toSubmoduleModel.Sub ι) (B : toSubmoduleModel.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap2 t)

structure MeasuredSystem.Complete {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toSubmoduleModel.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toSubmoduleModel.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure StrictMeasuredSystem (R : Type) [CommRing R] extends MeasuredSystem.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toSubmoduleModel.Sub ι}, rel A B = 0 → A ≤ B
  complete : toMeasuredSystem.Complete

structure ValuedSpace (R : Type) [CommRing R] extends StrictMeasuredSystem.{u} R where
  fin : rel (⊤ : toSubmoduleModel.Sub Unit) ⊥ ≠ ∞

structure IsMeasuredSystem {R : Type} [CommRing R] (M : SubmoduleModel.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  relative_zero : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  rel_inf_right_eq : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap2 t)
@[reducible] def MeasuredSystem.ofLaws {R : Type} [CommRing R] (M : SubmoduleModel.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : IsMeasuredSystem M rel) : MeasuredSystem.{u} R where
  toSubmoduleModel := M
  rel := rel
  relative_zero := h.relative_zero
  rel_inf_right_eq := h.rel_inf_right_eq
  rel_add := h.rel_add
  rel_map := h.rel_map
structure IsStrictCompleteFinite {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.toSubmoduleModel.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.Complete
  fin : M.rel (⊤ : M.toSubmoduleModel.Sub Unit) ⊥ ≠ ∞
@[reducible] def ValuedSpace.ofLaws {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) (h : IsStrictCompleteFinite M) : ValuedSpace.{u} R where
  toMeasuredSystem := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end LinearSystems
end

-- Project 11 · P.M63154
section
open scoped BigOperators
namespace LinearSystems.SubmoduleGraphs
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']

def imageOfPreimage (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem imageOfPreimage_le_iff (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    imageOfPreimage j q S ≤ imageOfPreimage j q T ↔ S ≤ T := by
  rw [imageOfPreimage, imageOfPreimage, Submodule.map_le_map_iff_of_injective hj, Submodule.comap_le_comap_iff_of_surjective hq]

theorem above_inf (hj : Function.Injective j) (S T : Submodule R Q) :
    imageOfPreimage j q (S ⊓ T) = imageOfPreimage j q S ⊓ imageOfPreimage j q T := by
  rw [imageOfPreimage, Submodule.comap_inf, Submodule.map_inf _ hj, imageOfPreimage, imageOfPreimage]

theorem above_map_eq_sup (Z : Submodule R X) : imageOfPreimage j q (Z.map q) = Z.map j ⊔ imageOfPreimage j q ⊥ := by
  rw [imageOfPreimage, Submodule.comap_map_eq, Submodule.map_sup, imageOfPreimage, Submodule.comap_bot]

theorem above_sup (hq : Function.Surjective q) (S T : Submodule R Q) :
    imageOfPreimage j q (S ⊔ T) = imageOfPreimage j q S ⊔ imageOfPreimage j q T := by
  have image : S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, above_map_eq_sup, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem above_map_comap_eq_inf_sup (Z : Submodule R Y) : imageOfPreimage j q ((Z.comap j).map q) = Z ⊓ imageOfPreimage j q ⊤ ⊔ imageOfPreimage j q ⊥ := by
  rw [above_map_eq_sup, Submodule.map_comap_eq, inf_comm, imageOfPreimage, imageOfPreimage, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem interval_lift_map (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : imageOfPreimage j' q' (S.map a) = (imageOfPreimage j q S).map c ⊔ imageOfPreimage j' q' ⊥ := by
  have image : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, above_map_eq_sup, ← Submodule.map_comp, ← hcb, Submodule.map_comp, imageOfPreimage, imageOfPreimage]

theorem interval_lift_comap (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q') : imageOfPreimage j q (S.comap a) = (imageOfPreimage j' q' S).comap c ⊓ imageOfPreimage j q ⊤ := by
  have preimage : (S.comap a).comap q = ((imageOfPreimage j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, imageOfPreimage,
      Submodule.comap_map_eq_of_injective hj']
  rw [imageOfPreimage, preimage, Submodule.map_comap_eq, inf_comm, imageOfPreimage, imageOfPreimage, Submodule.comap_top, Submodule.map_top]
end Over

section JetIndex
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def flattenSubmodule (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_submodule_injective (A : Submodule R (κ → W)) : Function.Injective (flattenSubmodule A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))

theorem comp_left_surjective {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q : X →ₗ[R] Q} (hq : Function.Surjective q) : Function.Surjective (q.compLeft ι) :=
  hq.comp_left

theorem matrixAction_comp_left [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q : X →ₗ[R] Q) (t : Matrix ι' ι R) : matrixAction Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ matrixAction X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply]

open Classical in
theorem kronecker_action_flatten [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    matrixAction W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ flattenSubmodule A ι = flattenSubmodule A ι' ∘ₗ matrixAction A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [matrixAction_apply, flattenSubmodule, Fintype.sum_prod_type, Matrix.one_apply]

theorem coordinate_action_eq_apply [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => matrixAction (∀ i, V i) t x k i) = matrixAction (V i) t fun k => x k i := by
  funext k
  simp [matrixAction_apply]
end JetIndex

end LinearSystems.SubmoduleGraphs
end

-- Project 11 · P.M31575
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem isSubmoduleSystem_pi {I : Type} (M : I → SubmoduleModel.{u} R) : IsSubmoduleSystem R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (SubmoduleGraphs.coordinate_action_eq_apply t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((SubmoduleGraphs.coordinate_action_eq_apply t (fun k i => y i k) i).trans (e i)) k⟩
  comap_mem := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).comap2 t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [SubmoduleGraphs.coordinate_action_eq_apply, Sub.mem_comap2]
def stack {I : Type} (M : I → SubmoduleModel.{u} R) : SubmoduleModel.{u} R := ofLaws (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (isSubmoduleSystem_pi M)
def quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem add_mem_quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ quotientLiftSet A B S) (hy : y ∈ quotientLiftSet A B S) : x + y ∈ quotientLiftSet A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem zero_mem_quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ quotientLiftSet A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem smul_mem_quotientLiftSet (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ quotientLiftSet A B S) : c • x ∈ quotientLiftSet A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def quotientLift (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := quotientLiftSet A B S
  add_mem' := add_mem_quotientLiftSet A B S
  zero_mem' := zero_mem_quotientLiftSet A B S
  smul_mem' := smul_mem_quotientLiftSet A B S
section SubmoduleQuotients
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem quotientLift_eq_imageOfPreimage (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B S = SubmoduleGraphs.imageOfPreimage (SubmoduleGraphs.flattenSubmodule A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem mkQ_compLeft_surjective (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  SubmoduleGraphs.comp_left_surjective (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem quotientLift_le_iff {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    quotientLift A B S ≤ quotientLift A B T ↔ S ≤ T := by
  rw [quotientLift_eq_imageOfPreimage, quotientLift_eq_imageOfPreimage, SubmoduleGraphs.imageOfPreimage_le_iff (SubmoduleGraphs.flatten_submodule_injective _) (mkQ_compLeft_surjective A B ι)]
omit [Fintype κ] in
private theorem quotientLift_inf (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S ⊓ T) = quotientLift A B S ⊓ quotientLift A B T := by
  rw [quotientLift_eq_imageOfPreimage, quotientLift_eq_imageOfPreimage, quotientLift_eq_imageOfPreimage, SubmoduleGraphs.above_inf (SubmoduleGraphs.flatten_submodule_injective _)]
omit [Fintype κ] in
private theorem quotientLift_sup (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S ⊔ T) = quotientLift A B S ⊔ quotientLift A B T := by
  simp only [quotientLift_eq_imageOfPreimage, SubmoduleGraphs.above_sup (mkQ_compLeft_surjective A B ι)]
omit [Fintype κ] in
private theorem mem_quotientLift_top {x : ι × κ → M.W} : x ∈ quotientLift A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem mem_quotientLift_bot (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ quotientLift A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem mem_rowProductSubmodule_iff [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.stack fun _ : ι => A).comap2 (selectionMatrix R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_comap_reindex.trans Sub.mem_pi
private theorem quotientLift_top [Fintype ι] :
    quotientLift A B (ι := ι) ⊤ = ((Sub.stack fun _ : ι => A).comap2 (selectionMatrix R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_quotientLift_top A B).trans (mem_rowProductSubmodule_iff A).symm
private theorem quotientLift_bot [Fintype ι] (hBA : B ≤ A) :
    quotientLift A B (ι := ι) ⊥ = ((Sub.stack fun _ : ι => B).comap2 (selectionMatrix R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_quotientLift_bot A B hBA).trans (mem_rowProductSubmodule_iff B).symm
open Classical in
private theorem quotientLift_map [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S.map (matrixAction _ t)) =
      (quotientLift A B S).map (matrixAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ quotientLift A B ⊥ := by
  simp only [quotientLift_eq_imageOfPreimage]
  exact SubmoduleGraphs.interval_lift_map (mkQ_compLeft_surjective A B ι) (SubmoduleGraphs.matrixAction_comp_left _ t) (SubmoduleGraphs.kronecker_action_flatten _ t) S
open Classical in
private theorem quotientLift_comap [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLift A B (S.comap (matrixAction _ t)) =
      (quotientLift A B S).comap (matrixAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ quotientLift A B ⊤ := by
  simp only [quotientLift_eq_imageOfPreimage]
  exact SubmoduleGraphs.interval_lift_comap (SubmoduleGraphs.flatten_submodule_injective _) (SubmoduleGraphs.matrixAction_comp_left _ t) (SubmoduleGraphs.kronecker_action_flatten _ t) S
omit [Fintype κ] in
private theorem exists_quotientLift_eq (X : Submodule R (ι × κ → M.W)) :
    ∃ S, quotientLift A B S = X ⊓ quotientLift A B ⊤ ⊔ quotientLift A B ⊥ := by
  simp only [quotientLift_eq_imageOfPreimage]
  exact ⟨_, SubmoduleGraphs.above_map_comap_eq_inf_sup X⟩
end SubmoduleQuotients
theorem isSubmoduleSystem_quotient (A B : M.Sub κ) (hBA : B ≤ A) : IsSubmoduleSystem R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | quotientLift A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], quotientLift A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [quotientLift_top]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], quotientLift A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [quotientLift_bot A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact quotientLift_inf A B _ _ ▸ M.inf_mem hS hT
  · exact quotientLift_sup A B _ _ ▸ M.sup_mem hS hT
  · exact quotientLift_map A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact quotientLift_comap A B t _ ▸ M.inf_mem (M.comap_mem _ hS) (top _)
def subquotientModel (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleModel.{u} R :=
  ofLaws (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | quotientLift A B S ∈ M.D (ι × κ)}) (isSubmoduleSystem_quotient A B hBA)
def piSub {I : Type} {M : I → SubmoduleModel.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (stack M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section SubmoduleFamilies
variable {I : Type} {N : I → SubmoduleModel.{u} R}
omit [Fintype ι] in
theorem mem_piSub {S : ∀ i, (N i).Sub ι} {x} : x ∈ (piSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem exists_pi_witness (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (piSub S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => mem_piSub.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem piSub_bijective : Function.Bijective (piSub : (∀ i, (N i).Sub ι) → (stack N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => mem_piSub.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := exists_pi_witness i x
  rw [← hy, ← hy, e]
theorem piSub_le_iff {S T : ∀ i, (N i).Sub ι} : piSub S ≤ piSub T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => mem_piSub.2 fun i => h i (mem_piSub.1 hx i)⟩
  obtain ⟨y, hy⟩ := exists_pi_witness i x
  exact (hy T).1 (h ((hy S).2 hx))
private def piSubOrderIso : (∀ i, (N i).Sub ι) ≃o (stack N).Sub ι := ⟨Equiv.ofBijective piSub piSub_bijective, piSub_le_iff⟩
theorem piSub_inf (S T : ∀ i, (N i).Sub ι) : piSub (S ⊓ T) = piSub S ⊓ piSub T := piSubOrderIso.map_inf S T
theorem piSub_sup (S T : ∀ i, (N i).Sub ι) : piSub (S ⊔ T) = piSub S ⊔ piSub T := piSubOrderIso.map_sup S T
theorem piSub_top : piSub (⊤ : ∀ i, (N i).Sub ι) = ⊤ := piSubOrderIso.map_top
theorem piSub_bot : piSub (⊥ : ∀ i, (N i).Sub ι) = ⊥ := piSubOrderIso.map_bot
theorem piSub_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : piSub (fun i => (S i).map t) = (piSub S).map t := by
  refine Sub.ext fun x => mem_piSub.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, mem_piSub.2 hy,
      funext fun k => funext fun i => congrFun ((SubmoduleGraphs.coordinate_action_eq_apply t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, mem_piSub.1 hy i, (SubmoduleGraphs.coordinate_action_eq_apply t y i).symm⟩
theorem piSub_comap (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    piSub (fun i => (S i).comap2 t) = (piSub S).comap2 t :=
  Sub.ext fun x => mem_piSub.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (SubmoduleGraphs.coordinate_action_eq_apply t x i).symm)).trans (Sub.mem_comap2.trans mem_piSub).symm
def piComponent (A : (stack N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem piSub_piComponent (A : (stack N).Sub ι) : piSub (piComponent A) = A :=
  Sub.ext fun x => mem_piSub.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem piComponent_piSub (S : ∀ i, (N i).Sub ι) : piComponent (piSub S) = S := piSub_bijective.1 (piSub_piComponent _)
def Hom.piLift (φ : ∀ i, M.Hom (N i)) : M.Hom (stack N) where
  app ι _ :=
    { toFun A := piSub fun i => (φ i).app ι A
      map_sup' A B := by rw [← piSub_sup]; congr; funext i; exact (φ i).app_sup A B
      map_inf' A B := by rw [← piSub_inf]; congr; funext i; exact (φ i).app_inf A B
      map_top' := by rw [← piSub_top]; congr; funext i; exact (φ i).app_top
      map_bot' := by rw [← piSub_bot]; congr; funext i; exact (φ i).app_bot }
  mapComm t A := (congrArg piSub (funext fun i => (φ i).mapComm t A)).trans (piSub_map t _)
  comapComm t A := (congrArg piSub (funext fun i => (φ i).comapComm t A)).trans (piSub_comap t _)
theorem Hom.piLift_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.piLift φ).app ι A = piSub fun i => (φ i).app ι A := rfl
theorem exists_projection_hom (i : I) : ∃ φ : (stack N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (piSub S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => piComponent A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (piComponent_piSub S) i⟩
  · rw [← piSub_piComponent A, ← piSub_piComponent B, ← piSub_sup]
    simp only [piComponent_piSub, Pi.sup_apply]
  · rw [← piSub_piComponent A, ← piSub_piComponent B, ← piSub_inf]
    simp only [piComponent_piSub, Pi.inf_apply]
  · rw [← piSub_top]
    exact congrFun (piComponent_piSub _) i
  · rw [← piSub_bot]
    exact congrFun (piComponent_piSub _) i
  · change piComponent (A.map t) i = (piComponent A i).map t
    rw [← piSub_piComponent A, ← piSub_map, piComponent_piSub, piComponent_piSub]
  · change piComponent (A.comap2 t) i = (piComponent A i).comap2 t
    rw [← piSub_piComponent A, ← piSub_comap, piComponent_piSub, piComponent_piSub]
end SubmoduleFamilies
section SubmoduleSequence
variable {A B : M.Sub κ} {hBA : B ≤ A}
def quotientEmbed (S : (subquotientModel A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨quotientLift A B S.1, S.2⟩
def Sub.rowProductSubmodule (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.stack fun _ : ι => A).comap2 (selectionMatrix R Prod.swap)
theorem Sub.mem_rowProductSubmodule_iff {A : M.Sub κ} {x} : x ∈ (A.rowProductSubmodule ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_comap_reindex.trans Sub.mem_pi
theorem quotientEmbed_le_iff {S T : (subquotientModel A B hBA).Sub ι} : quotientEmbed S ≤ quotientEmbed T ↔ S ≤ T := quotientLift_le_iff A B
theorem quotientEmbed_inf (S T : (subquotientModel A B hBA).Sub ι) : quotientEmbed (S ⊓ T) = quotientEmbed S ⊓ quotientEmbed T :=
  Subtype.ext (quotientLift_inf A B S.1 T.1)
theorem quotientEmbed_sup (S T : (subquotientModel A B hBA).Sub ι) : quotientEmbed (S ⊔ T) = quotientEmbed S ⊔ quotientEmbed T :=
  Subtype.ext (quotientLift_sup A B S.1 T.1)
theorem quotientEmbed_top : quotientEmbed (⊤ : (subquotientModel A B hBA).Sub ι) = A.rowProductSubmodule ι := Subtype.ext (quotientLift_top A B)
theorem quotientEmbed_bot : quotientEmbed (⊥ : (subquotientModel A B hBA).Sub ι) = B.rowProductSubmodule ι := Subtype.ext (quotientLift_bot A B hBA)
open Classical in
theorem quotientEmbed_map {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (subquotientModel A B hBA).Sub ι) :
    quotientEmbed (S.map t) = (quotientEmbed S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.rowProductSubmodule ι' :=
  Subtype.ext ((quotientLift_map A B t S.1).trans (congrArg _ (quotientLift_bot A B hBA)))
open Classical in
theorem quotientEmbed_comap {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (subquotientModel A B hBA).Sub ι') :
    quotientEmbed (S.comap2 t) = (quotientEmbed S).comap2 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.rowProductSubmodule ι :=
  Subtype.ext ((quotientLift_comap A B t S.1).trans (congrArg _ (quotientLift_top A B)))
theorem exists_quotientEmbed_eq (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (subquotientModel A B hBA).Sub ι, quotientEmbed S = X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι := by
  obtain ⟨S, hS⟩ := exists_quotientLift_eq A B X.1
  rw [quotientLift_top, quotientLift_bot A B hBA] at hS
  have mem : quotientLift A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def quotientOf (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (subquotientModel A B hBA).Sub ι := (exists_quotientEmbed_eq hBA X).choose
theorem quotientEmbed_quotientOf (X : M.Sub (ι × κ)) : quotientEmbed (quotientOf hBA X) = X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι :=
  (exists_quotientEmbed_eq hBA X).choose_spec
private theorem quotientEmbed_injective : Function.Injective (quotientEmbed : (subquotientModel A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (quotientEmbed_le_iff.1 e.le) (quotientEmbed_le_iff.1 e.ge)
private theorem quotientEmbed_quotientOf_of_between {X : M.Sub (ι × κ)} (hB : B.rowProductSubmodule ι ≤ X) (hA : X ≤ A.rowProductSubmodule ι) :
    quotientEmbed (quotientOf hBA X) = X := by rw [quotientEmbed_quotientOf, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem rowProductSubmodule_le_quotientEmbed (S : (subquotientModel A B hBA).Sub ι) : B.rowProductSubmodule ι ≤ quotientEmbed S :=
  quotientEmbed_bot.ge.trans (quotientEmbed_le_iff.2 bot_le)
private theorem quotientEmbed_le_rowProductSubmodule (S : (subquotientModel A B hBA).Sub ι) : quotientEmbed S ≤ A.rowProductSubmodule ι :=
  (quotientEmbed_le_iff.2 le_top).trans quotientEmbed_top.le
theorem quotientOf_mono {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : quotientOf hBA X ≤ quotientOf hBA Y :=
  quotientEmbed_le_iff.1 (by rw [quotientEmbed_quotientOf, quotientEmbed_quotientOf]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.app_rowProductSubmodule {N : SubmoduleModel.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.rowProductSubmodule ι) = (φ.app κ A).rowProductSubmodule ι := by rw [Sub.rowProductSubmodule, φ.comapComm, φ.app_pi, Sub.rowProductSubmodule]
set_option maxHeartbeats 600000 in
theorem Hom.induceOnSubquotient {N : SubmoduleModel.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (subquotientModel A B hBA).Hom (subquotientModel A' B' h'),
      ∀ ι [Fintype ι] S, quotientEmbed (ψ.app ι S) = φ.app _ (quotientEmbed S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (subquotientModel A B hBA).Sub ι), ∃ T : (subquotientModel _ _ h').Sub ι, quotientEmbed T = φ.app _ (quotientEmbed S) :=
    fun ι _ S => ⟨_, quotientEmbed_quotientOf_of_between ((φ.app_rowProductSubmodule B).ge.trans (φ.mono (rowProductSubmodule_le_quotientEmbed S)))
      ((φ.mono (quotientEmbed_le_rowProductSubmodule S)).trans (φ.app_rowProductSubmodule A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => quotientEmbed_injective ?_⟩,
    fun S T => quotientEmbed_injective ?_⟩, quotientEmbed_injective ?_, quotientEmbed_injective ?_⟩,
    fun t S => quotientEmbed_injective ?_, fun t S => quotientEmbed_injective ?_⟩, lift⟩
  · simp only [lift, quotientEmbed_sup, app_sup]
  · simp only [lift, quotientEmbed_inf, app_inf]
  · simp only [lift, quotientEmbed_top, app_rowProductSubmodule]
  · simp only [lift, quotientEmbed_bot, app_rowProductSubmodule]
  · refine (lift _ _).trans ?_
    rw [quotientEmbed_map, quotientEmbed_map, app_sup, φ.mapComm, app_rowProductSubmodule]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [quotientEmbed_comap, quotientEmbed_comap, app_inf, φ.comapComm, app_rowProductSubmodule]
    exact congrArg (fun X => Sub.comap2 _ X ⊓ _) (lift _ S).symm
theorem GroupAction.induceOnSubquotient {G : Type} [Group G] (a : GroupAction G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : GroupAction G (subquotientModel A B hBA),
      ∀ g ι [Fintype ι] S, quotientEmbed ((b.hom g).app ι S) = (a.hom g).app _ (quotientEmbed S) := by
  choose ψ hψ using fun g => (a.hom g).induceOnSubquotient hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => quotientEmbed_injective ?_, fun g h ι _ S => quotientEmbed_injective ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end SubmoduleSequence
theorem Hom.exists_pi_hom_map {I : Type} {N N' : I → SubmoduleModel.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (stack N).Hom (stack N'), ∀ ι [Fintype ι] S, Φ.app ι (piSub S) = piSub fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => exists_projection_hom (N := N) i
  exact ⟨Hom.piLift fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.piLift_app, Hom.comp_app, hπ]⟩
end SubmoduleModel

end LinearSystems
end

-- Project 11 · P.M06216
section
open scoped BigOperators
namespace LinearSystems.SubmoduleGraphs
open SubmoduleModel
universe u
variable {R : Type} [CommRing R] {M N : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def IsGraph (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem IsGraph.graph_unique {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (h' : IsGraph Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem IsGraph.map_unique {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : IsGraph Γ f) (h' : IsGraph Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem IsGraph.map_first_eq_top {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) : Γ.map (selectionMatrix R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.mem_map_reindex.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem IsGraph.inf_kernel_first_eq_bot {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) :
    Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.mem_comap_reindex.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem exists_graph_of_total_single {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (selectionMatrix R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥ = ⊥) : ∃ f, IsGraph Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.mem_comap_reindex.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (selectionMatrix R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.mem_map_reindex.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem IsGraph.app_exists_graph {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (φ : M.Hom N) : ∃ g, IsGraph (φ.app _ Γ) g :=
  exists_graph_of_total_single (by rw [← φ.mapComm, h.map_first_eq_top, φ.app_top])
    (by rw [← φ.app_bot, ← φ.comapComm, ← φ.app_inf, h.inf_kernel_first_eq_bot, φ.app_bot])

def pair2 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.comap2 (selectionMatrix R (Sum.elim (fun _ => a) fun _ => b))

theorem IsGraph.mem_pair_iff {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) {a b : μ} {x} :
    x ∈ (pair2 Γ a b).1 ↔ x b = f (x a) := Sub.mem_comap_reindex.trans (h _)

theorem app_pair (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (pair2 Γ a b) = pair2 (φ.app _ Γ) a b := φ.comapComm _ Γ

def scalarGraph (M : SubmoduleModel.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.comap2 (selectionMatrix R Sum.inr - r • selectionMatrix R Sum.inl) (⊥ : M.Sub Unit)

theorem isGraph_scalarGraph (r : R) : IsGraph (scalarGraph M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [scalarGraph, Sub.mem_comap2, matrixAction_sub_apply, matrixAction_smul_apply, matrixAction_selection_apply, matrixAction_selection_apply, Sub.val_bot2, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem app_scalarGraph (φ : M.Hom N) (r : R) : φ.app _ (scalarGraph M r) = scalarGraph N r := by
  rw [scalarGraph, φ.comapComm, φ.app_bot, scalarGraph]

def graphMul (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair2 Δ (0 : Fin 3) 1 ⊓ pair2 Γ 1 2).map (selectionMatrix R (Sum.elim (fun _ => 0) fun _ => 2))

theorem IsGraph.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsGraph Γ f) (hg : IsGraph Δ g) :
    IsGraph (graphMul Γ Δ) (f * g) := fun x => Sub.mem_map_reindex.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.mem_pair_iff.1 h₂).trans (congrArg f (hg.mem_pair_iff.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.mem_pair_iff.2 rfl, hf.mem_pair_iff.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem app_graphMul (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (graphMul Γ Δ) = graphMul (φ.app _ Γ) (φ.app _ Δ) := by
  rw [graphMul, φ.mapComm, φ.app_inf, app_pair, app_pair, graphMul]

def graphAdd (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair2 Γ (0 : Fin 3) 1 ⊓ pair2 Δ 0 2).map
    (Matrix.fromRows (selectionMatrix R fun _ => 0) (selectionMatrix R (fun _ => 1) + selectionMatrix R fun _ => 2))

theorem IsGraph.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsGraph Γ f) (hg : IsGraph Δ g) :
    IsGraph (graphAdd Γ Δ) (f + g) := fun x => Sub.mem_map2.trans <| by
  simp only [matrixAction_fromRows, matrixAction_add_apply, matrixAction_selection_apply]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.mem_pair_iff.1 h₁) (hg.mem_pair_iff.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.mem_pair_iff.2 rfl, hg.mem_pair_iff.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem app_graphAdd (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (graphAdd Γ Δ) = graphAdd (φ.app _ Γ) (φ.app _ Δ) := by
  rw [graphAdd, φ.mapComm, φ.app_inf, app_pair, app_pair, graphAdd]

def graphImage (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.comap2 (selectionMatrix R Sum.inl)).map (selectionMatrix R Sum.inr)
def graphPreimage (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.comap2 (selectionMatrix R Sum.inr)).map (selectionMatrix R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem graphImage_eq_map (A : M.Sub ι) : (graphImage G A).1 = A.1.map F := Submodule.ext fun y => Sub.mem_map_reindex.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.mem_comap_reindex.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.mem_comap_reindex.2 hx⟩, rfl⟩⟩

theorem graphPreimage_eq_comap (B : M.Sub κ) : (graphPreimage G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.mem_map_reindex.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.mem_comap_reindex.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.mem_comap_reindex.2 hy⟩, rfl⟩⟩
end

theorem app_graphImage (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (graphImage G A) = graphImage (φ.app _ G) (φ.app ι A) := by
  rw [graphImage, φ.mapComm, φ.app_inf, φ.comapComm, graphImage]

theorem app_graphPreimage (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (graphPreimage G B) = graphPreimage (φ.app _ G) (φ.app κ B) := by
  rw [graphPreimage, φ.mapComm, φ.app_inf, φ.comapComm, graphPreimage]

def coordinateGraph (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => pair2 Γ (.inl i) (.inr i)

theorem IsGraph.mem_coordinateGraph_iff {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (x) :
    x ∈ (coordinateGraph ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [coordinateGraph, Sub.val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.mem_pair_iff]
  exact funext_iff.symm

theorem app_coordinateGraph (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (coordinateGraph ι Γ) = coordinateGraph ι (φ.app _ Γ) := by
  simp only [coordinateGraph, φ.app_finset_inf, app_pair]

def matrixGraph (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => pair2 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (selectionMatrix R Sum.inl) (Matrix.fromCols 0 (selectionMatrix R Prod.fst).transpose))

theorem mem_matrixGraph_iff {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, IsGraph (Γ k i) (f k i)) (x) :
    x ∈ (matrixGraph Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, matrixAction M.W (selectionMatrix R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [matrixAction_apply, selectionMatrix, Fintype.sum_prod_type_right]
  simp only [matrixGraph, Sub.mem_map2, Sub.val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).mem_pair_iff, matrixAction_fromRows, matrixAction_fromCols, matrixAction_zero_apply, zero_add, matrixAction_selection_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem exists_projection_graph_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    IsGraph Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.comap2 (selectionMatrix R Sum.inr) ⊓ B.comap2 (selectionMatrix R Sum.inl - selectionMatrix R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.mem_comap_reindex (by rw [SetLike.mem_coe, Sub.mem_comap2, matrixAction_sub_apply, matrixAction_selection_apply, matrixAction_selection_apply])
  have total : Γ.map (selectionMatrix R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.mem_map_reindex.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.mem_comap_reindex.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := exists_graph_of_total_single total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end LinearSystems.SubmoduleGraphs
end

-- Project 11 · P.M19394
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [finiteKappa : Fintype κ]
def HasAdmissibleGraph (M : SubmoduleModel.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem hasAdmissibleGraph_iff_exists_graph {f : M.W →ₗ[R] M.W} : M.HasAdmissibleGraph f ↔ ∃ Γ, SubmoduleGraphs.IsGraph Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem HasAdmissibleGraph.mul {f g : Module.End R M.W} (hf : M.HasAdmissibleGraph f) (hg : M.HasAdmissibleGraph g) : M.HasAdmissibleGraph (f * g) := by
  obtain ⟨Γ, hΓ⟩ := hasAdmissibleGraph_iff_exists_graph.1 hf
  obtain ⟨Δ, hΔ⟩ := hasAdmissibleGraph_iff_exists_graph.1 hg
  exact hasAdmissibleGraph_iff_exists_graph.2 ⟨_, hΓ.mul hΔ⟩
theorem HasAdmissibleGraph.add {f g : Module.End R M.W} (hf : M.HasAdmissibleGraph f) (hg : M.HasAdmissibleGraph g) : M.HasAdmissibleGraph (f + g) := by
  obtain ⟨Γ, hΓ⟩ := hasAdmissibleGraph_iff_exists_graph.1 hf
  obtain ⟨Δ, hΔ⟩ := hasAdmissibleGraph_iff_exists_graph.1 hg
  exact hasAdmissibleGraph_iff_exists_graph.2 ⟨_, hΓ.add hΔ⟩
theorem hasAdmissibleGraph_algebraMap (r : R) : M.HasAdmissibleGraph (algebraMap R (Module.End R M.W) r) :=
  hasAdmissibleGraph_iff_exists_graph.2 ⟨_, SubmoduleGraphs.isGraph_scalarGraph r⟩
def endomorphismAlgebra (M : SubmoduleModel.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.HasAdmissibleGraph f}
  mul_mem' := HasAdmissibleGraph.mul
  add_mem' := HasAdmissibleGraph.add
  algebraMap_mem' := hasAdmissibleGraph_algebraMap
theorem map_end_mem (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := hasAdmissibleGraph_iff_exists_graph.1 f.2
  exact SubmoduleGraphs.graphImage_eq_map hΓ.mem_coordinateGraph_iff A ▸ Subtype.prop _
def Sub.mapEnd (f : M.endomorphismAlgebra) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), map_end_mem f A⟩
theorem comap_end_mem (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := hasAdmissibleGraph_iff_exists_graph.1 f.2
  exact SubmoduleGraphs.graphPreimage_eq_comap hΓ.mem_coordinateGraph_iff A ▸ Subtype.prop _
def Sub.comapEnd (f : M.endomorphismAlgebra) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), comap_end_mem f A⟩
theorem Sub.mem_mapEnd {f : M.endomorphismAlgebra} {A : M.Sub ι} {y} :
    y ∈ (A.mapEnd f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_comapEnd {f : M.endomorphismAlgebra} {A : M.Sub ι} {x} :
    x ∈ (A.comapEnd f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.gc_mapEnd_comapEnd (f : M.endomorphismAlgebra) : GaloisConnection (Sub.mapEnd (ι := ι) f) (Sub.comapEnd f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.mapEnd_mul (f g : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (f * g) = (A.mapEnd g).mapEnd f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.mapEnd_one (A : M.Sub ι) : A.mapEnd 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.mapEnd_zero (A : M.Sub ι) : A.mapEnd 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.mapEnd_add_le (f g : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (f + g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.mapEnd_map (f : M.endomorphismAlgebra) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).mapEnd f = (A.mapEnd f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← SubmoduleGraphs.matrixAction_comp_left, Submodule.map_comp]
theorem Sub.mapEnd_pow (f : M.endomorphismAlgebra) (U : M.Sub Unit) : (U.pow ι).mapEnd f = (U.mapEnd f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.mem_pow_iff.2 fun i => ⟨_, Sub.mem_pow_iff.1 hx i, rfl⟩
  · choose x hx e using Sub.mem_pow_iff.1 hy
    exact ⟨fun i => x i (), Sub.mem_pow_iff.2 hx, funext fun i => congrFun (e i) ()⟩
def endMatrixAction (t : Matrix κ ι M.endomorphismAlgebra) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
include finiteKappa in
theorem endMatrixAction_apply (t : Matrix κ ι M.endomorphismAlgebra) (x : ι → M.W) (k : κ) : endMatrixAction t x k = ∑ i, (t k i).1 (x i) := by
  simp [endMatrixAction]
theorem exists_endMatrixAction_graph (t : Matrix κ ι M.endomorphismAlgebra) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = endMatrixAction t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => hasAdmissibleGraph_iff_exists_graph.1 (t k i).2
  refine ⟨_, (SubmoduleGraphs.matrixGraph Γ).2, fun x => (SubmoduleGraphs.mem_matrixGraph_iff hΓ x).trans ?_⟩
  simp only [funext_iff, endMatrixAction_apply]
theorem map_endMatrixAction_mem (t : Matrix κ ι M.endomorphismAlgebra) (A : M.Sub ι) : A.1.map (endMatrixAction t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := exists_endMatrixAction_graph t
  exact SubmoduleGraphs.graphImage_eq_map (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem comap_endMatrixAction_mem (t : Matrix κ ι M.endomorphismAlgebra) (B : M.Sub κ) : B.1.comap (endMatrixAction t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := exists_endMatrixAction_graph t
  exact SubmoduleGraphs.graphPreimage_eq_comap (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.mapEndMatrix (t : Matrix κ ι M.endomorphismAlgebra) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (endMatrixAction t), map_endMatrixAction_mem t A⟩
def Sub.comapEndMatrix (t : Matrix κ ι M.endomorphismAlgebra) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (endMatrixAction t), comap_endMatrixAction_mem t B⟩
def endGraph (f : M.endomorphismAlgebra) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_endGraph {f : M.endomorphismAlgebra} {x} : x ∈ (endGraph f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem exists_projector_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.endomorphismAlgebra, e * e = e ∧ Sub.mapEnd e ⊤ = A ∧ Sub.mapEnd (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := SubmoduleGraphs.exists_projection_graph_of_isCompl h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, hasAdmissibleGraph_iff_exists_graph.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem apply_apply_of_idempotent {e : M.endomorphismAlgebra} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem projector_eq_of_ranges_eq {e e' : M.endomorphismAlgebra} (_he : e * e = e) (hComparison : e' * e' = e')
    (h₁ : Sub.mapEnd e (⊤ : M.Sub Unit) = Sub.mapEnd e' ⊤)
    (h₂ : Sub.mapEnd (1 - e) (⊤ : M.Sub Unit) = Sub.mapEnd (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.mem_mapEnd.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.mem_mapEnd.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, apply_apply_of_idempotent hComparison]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, apply_apply_of_idempotent hComparison, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem mapEnd_le_iff_split {e : M.endomorphismAlgebra} (he : e * e = e) (S : M.Sub ι) :
    S.mapEnd e ≤ S ↔ S = S ⊓ Sub.mapEnd e ⊤ ⊔ S ⊓ Sub.mapEnd (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [apply_apply_of_idempotent he]) hy
private theorem Sub.mapEnd_unit_eq_comapEnd_inv (f : M.endomorphismAlgebraˣ) (A : M.Sub ι) : A.mapEnd f.1 = A.comapEnd f⁻¹.1 := by
  refine le_antisymm ((Sub.gc_mapEnd_comapEnd _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.comapEnd_comap (f : M.endomorphismAlgebra) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.comap2 t).comapEnd f = (B.comapEnd f).comap2 t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, SubmoduleGraphs.matrixAction_comp_left, Submodule.comap_comp]
theorem exists_hom_of_unit (f : M.endomorphismAlgebraˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.mapEnd f.1, fun _ _ => (Sub.gc_mapEnd_comapEnd _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.gc_mapEnd_comapEnd _).l_bot⟩, fun t A => Sub.mapEnd_map _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.mapEnd_unit_eq_comapEnd_inv]
    exact (Sub.gc_mapEnd_comapEnd _).u_inf
  · exact (Sub.mapEnd_unit_eq_comapEnd_inv f ⊤).trans (Sub.gc_mapEnd_comapEnd _).u_top
  · change (B.comap2 t).mapEnd f.1 = (B.mapEnd f.1).comap2 t
    simp only [Sub.mapEnd_unit_eq_comapEnd_inv, Sub.comapEnd_comap]
private theorem endGraph_isGraph (f : M.endomorphismAlgebra) : SubmoduleGraphs.IsGraph (endGraph f) f.1 := fun _ => mem_endGraph
private theorem mapEnd_eq_graph_image (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd f = SubmoduleGraphs.graphImage (SubmoduleGraphs.coordinateGraph ι (endGraph f)) A :=
  Subtype.ext (SubmoduleGraphs.graphImage_eq_map (endGraph_isGraph f).mem_coordinateGraph_iff A).symm
private theorem comapEnd_eq_graph_preimage (f : M.endomorphismAlgebra) (A : M.Sub ι) :
    A.comapEnd f = SubmoduleGraphs.graphPreimage (SubmoduleGraphs.coordinateGraph ι (endGraph f)) A :=
  Subtype.ext (SubmoduleGraphs.graphPreimage_eq_comap (endGraph_isGraph f).mem_coordinateGraph_iff A).symm
theorem Hom.exists_endomorphismAlgebraHom {N : SubmoduleModel.{u} R} (φ : M.Hom N) : ∃ ψ : M.endomorphismAlgebra →ₐ[R] N.endomorphismAlgebra,
    (∀ f, φ.app _ (endGraph f) = endGraph (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.mapEnd f) = (φ.app ι A).mapEnd (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.comapEnd f) = (φ.app ι A).comapEnd (ψ f) := by
  choose g hg using fun f : M.endomorphismAlgebra => (endGraph_isGraph f).app_exists_graph φ
  let ψ : M.endomorphismAlgebra → N.endomorphismAlgebra := fun f => ⟨g f, hasAdmissibleGraph_iff_exists_graph.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.endomorphismAlgebra} {f' : N.endomorphismAlgebra} {Γ}, SubmoduleGraphs.IsGraph Γ f.1 → SubmoduleGraphs.IsGraph (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).map_unique ((endGraph_isGraph _).graph_unique hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (SubmoduleGraphs.isGraph_scalarGraph r) (SubmoduleGraphs.app_scalarGraph φ r ▸ SubmoduleGraphs.isGraph_scalarGraph r)
  have hMapGen : ∀ f, φ.app _ (endGraph f) = endGraph (ψ f) := fun f => (hg f).graph_unique (endGraph_isGraph (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((endGraph_isGraph f).mul (endGraph_isGraph f'))
              (SubmoduleGraphs.app_graphMul φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((endGraph_isGraph f).add (endGraph_isGraph f'))
              (SubmoduleGraphs.app_graphAdd φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, hMapGen, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [mapEnd_eq_graph_image, mapEnd_eq_graph_image, SubmoduleGraphs.app_graphImage, SubmoduleGraphs.app_coordinateGraph, hMapGen]
    rfl
  · rw [comapEnd_eq_graph_preimage, comapEnd_eq_graph_preimage, SubmoduleGraphs.app_graphPreimage, SubmoduleGraphs.app_coordinateGraph, hMapGen]
    rfl
end SubmoduleModel

end LinearSystems
end

-- Project 11 · P.M56427
section
open scoped BigOperators
namespace LinearSystems.SubmoduleGraphs
open SubmoduleModel
universe u
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] {𝒰 : Set (M.Sub Unit)}

def MatchedGenerated (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R) (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ matrixAction M.W k x = 0 ∧ matrixAction M.W p x = y

private theorem sum_elim_eq_zero {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem MatchedGenerated.gen {U} (hU : U ∈ 𝒰) : MatchedGenerated 𝒰 U := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => ?_⟩
  simp only [matrixAction_zero_apply, matrixAction_one_apply]
  exact ⟨fun hy => ⟨y, fun _ => hy, trivial, rfl⟩, fun ⟨x, hx, _, e⟩ => e ▸ hx ()⟩

theorem MatchedGenerated.generated_bottom : MatchedGenerated 𝒰 (⊥ : M.Sub ι) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => ⊤, 0, 0, fun _ => .inr rfl, fun y => ?_⟩
  simp only [matrixAction_zero_apply]
  exact ⟨fun hy => ⟨0, fun _ => trivial, trivial, hy.symm⟩, fun ⟨_, _, _, e⟩ => e.symm⟩

theorem MatchedGenerated.map (t : Matrix κ ι R) {A : M.Sub ι} (h : MatchedGenerated 𝒰 A) : MatchedGenerated 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  refine ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => ?_⟩
  simp only [Sub.mem_map2, hA, matrixAction_mul_apply]
  exact ⟨fun ⟨_, ⟨x, hx, hk, e⟩, e'⟩ => ⟨x, hx, hk, e ▸ e'⟩, fun ⟨x, hx, hk, e⟩ => ⟨_, ⟨x, hx, hk, rfl⟩, e⟩⟩

theorem MatchedGenerated.comap2 (t : Matrix κ ι R) {B : M.Sub κ} (h : MatchedGenerated 𝒰 B) : MatchedGenerated 𝒰 (B.comap2 t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨ι ⊕ n, m ⊕ κ, inferInstance, inferInstance, Sum.elim (fun _ => ⊤) U, Matrix.fromBlocks 0 k (-t) p,
    selectionMatrix R Sum.inl, Sum.forall.2 ⟨fun _ => .inr rfl, hU⟩, fun y => ?_⟩
  simp only [Sub.mem_comap2, hB, matrixAction_fromBlocks, matrixAction_zero_apply, zero_add, matrixAction_neg_apply, matrixAction_selection_apply, sum_elim_eq_zero,
    neg_add_eq_zero]
  exact ⟨fun ⟨x, hx, hk, e⟩ => ⟨Sum.elim y x, Sum.forall.2 ⟨fun _ => trivial, hx⟩, ⟨hk, e.symm⟩, rfl⟩,
    fun ⟨x, hx, ⟨hk, e⟩, e'⟩ => ⟨_, fun j => hx (.inr j), hk, e' ▸ e.symm⟩⟩

theorem MatchedGenerated.sup2 {A B : M.Sub ι} (h : MatchedGenerated 𝒰 A) (h' : MatchedGenerated 𝒰 B) : MatchedGenerated 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U', Matrix.fromBlocks k 0 0 k',
    Matrix.fromCols p p', Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.val_sup, Submodule.mem_sup, hA, hB, matrixAction_fromBlocks, matrixAction_fromCols, matrixAction_zero_apply, zero_add, add_zero,
    sum_elim_eq_zero]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩

theorem MatchedGenerated.inf2 {A B : M.Sub ι} (h : MatchedGenerated 𝒰 A) (h' : MatchedGenerated 𝒰 B) : MatchedGenerated 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromBlocks k 0 0 k') (Matrix.fromCols (-p) p'), Matrix.fromCols p 0,
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.val_inf, Submodule.mem_inf, hA, hB, matrixAction_fromRows, matrixAction_fromBlocks, matrixAction_fromCols, matrixAction_zero_apply, matrixAction_neg_apply,
    zero_add, add_zero, sum_elim_eq_zero, neg_add_eq_zero]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩

theorem matched_generated_of_generated {A : M.Sub ι} (h : Generated 𝒰 ι A) : MatchedGenerated 𝒰 A := by
  induction h with
  | gen hU => exact .gen hU
  | bot => exact .generated_bottom
  | inf _ _ a b => exact a.inf2 b
  | sup _ _ a b => exact a.sup2 b
  | map t _ a => exact a.map t
  | comap t _ a => exact a.comap2 t

theorem MatchedGenerated.fin {A : M.Sub ι} (h : MatchedGenerated 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.stack U ⊓ Sub.comap2 k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let a := (Fintype.equivFin n).symm
  let b := (Fintype.equivFin m).symm
  let e : Unit × Fin (Fintype.card n) ≃ n := (Equiv.uniqueProd _ _).trans a
  refine ⟨_, _, U ∘ a, k.submatrix b e, p.submatrix id e, fun j => hU _, Sub.ext fun y => ?_⟩
  have kernel : ∀ z : m → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
    ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
  simp only [hA, Sub.mem_map2, Sub.val_inf, Submodule.mem_inf, Sub.mem_pi, Sub.mem_comap2, matrixAction_submatrix, Sub.val_bot2,
    Submodule.mem_bot, kernel, Function.comp_id]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    have back : (x ∘ e) ∘ e.symm = x := funext fun j => congrArg x (e.apply_symm_apply j)
    exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
  · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
    refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
    exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)

end LinearSystems.SubmoduleGraphs
end

-- Project 11 · P.M84607
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem Generated.exists_finite_matrix_presentation {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι} (h : Generated 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.stack U ⊓ Sub.comap2 k ⊥).map p := (SubmoduleGraphs.matched_generated_of_generated h).fin
end SubmoduleModel
theorem SubmoduleModel.Hom.exists_factor_of_surjective {R : Type} [CommRing R] {M N P : SubmoduleModel.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend : ∀ ι [Fintype ι], ∃ χ : N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.app_sup, hχ, hχ, hχ, ψ.app_sup]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.app_inf, hχ, hχ, hχ, ψ.app_inf]
  · change χ ι _ = _
    rw [← φ.app_top, hχ, ψ.app_top]
  · change χ ι _ = _
    rw [← φ.app_bot, hχ, ψ.app_bot]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.mapComm, hχ, hχ, ψ.mapComm]
  · change χ _ _ = (χ _ _).comap2 t
    rw [← φ.comapComm, hχ, hχ, ψ.comapComm]

end LinearSystems
end

-- Project 11 · P.M47759
section
open scoped BigOperators
namespace LinearSystems
universe u

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

theorem matrixAction_of_selection_entries (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1) (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : matrixAction W t x = fun k => x (f k) := by
  ext k
  rw [matrixAction_apply, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul]) (by simp), h₁, one_smul]

end act

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem ext2 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)

theorem le_iff_mem {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem mem_top2 (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := Submodule.mem_top

theorem mem_bot2 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_inf2 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem mem_sup2 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup

theorem map_le_iff_le_comap3 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.comap2 t :=
  Submodule.map_le_iff_le_comap

theorem map_smul_of_isUnit {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  obtain ⟨c, rfl⟩ := hc
  refine ext2 fun y => ⟨fun ⟨x, hx, e⟩ => ⟨(c : R) • x, A.1.smul_mem _ hx, ?_⟩,
    fun ⟨x, hx, e⟩ => ⟨((c⁻¹ : Rˣ) : R) • x, A.1.smul_mem _ hx, ?_⟩⟩
  · rw [map_smul, ← matrixAction_smul_apply, e]
  · rw [matrixAction_smul_apply, map_smul, smul_smul, Units.mul_inv, one_smul, e]

theorem comap_smul_of_isUnit {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.comap2 (c • t) = B.comap2 t := by
  refine ext2 fun x => ?_
  rw [mem_comap2, mem_comap2, matrixAction_smul_apply]
  obtain ⟨c, rfl⟩ := hc
  exact Submodule.smul_mem_iff' _ c

omit [Fintype ι] in
theorem eq_of_isEmpty [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  ext2 fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem

end SubmoduleModel.Sub

end LinearSystems
end

-- Project 11 · P.M60539
section
open scoped BigOperators
namespace LinearSystems
universe u

open Classical in
def coordinateMatrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem coordinateMatrix_map {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (coordinateMatrix R f).map φ = coordinateMatrix S f := by
  ext k i; simp only [coordinateMatrix, Matrix.map_apply]; split_ifs <;> simp
theorem coordinateMatrix_mul {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    coordinateMatrix R f * t = t.submatrix f id := by
  classical
  ext k m; simp [coordinateMatrix, Matrix.mul_apply]
theorem coordinateMatrix_mul_transpose {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : coordinateMatrix R f * (coordinateMatrix R f).transpose = 1 := by
  ext k m; simp [coordinateMatrix_mul, coordinateMatrix, Matrix.one_apply, hf.eq_iff]
theorem sum_block_projection_eq_one (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (coordinateMatrix R fun i : ι => (i, j)).transpose * coordinateMatrix R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, coordinateMatrix, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem sum_coordinate_projection_eq_one (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (coordinateMatrix R fun _ : Unit => j).transpose * coordinateMatrix R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, coordinateMatrix, Matrix.one_apply, @eq_comm _ i']

section GroupAction
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem coordinateMatrix_action (f : κ → ι) (x : ι → W) : matrixAction W (coordinateMatrix R f) x = fun k => x (f k) := by
  classical
  funext k; simp [matrixAction_apply, coordinateMatrix]
end GroupAction

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mem_finset_inf {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.inf_insert, ih]

theorem map_comap_le (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap2 t).map t ≤ B := map_le_iff_le_comap3.2 le_rfl
theorem le_comap_map (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).comap2 t := map_le_iff_le_comap3.1 le_rfl
theorem map_inf_le2 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (map_mono2 t inf_le_left) (map_mono2 t inf_le_right)
theorem map_smul_matrix_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [matrixAction_smul_apply, map_smul]⟩
theorem comap_bot_of_leftInverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    comap2 t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_bot2.2 <| by
    rw [← matrixAction_one_apply (R := R) x, ← h, matrixAction_mul_apply, mem_bot2.1 (mem_comap2.1 hx), LinearMap.map_zero]
theorem map_top_of_rightInverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨matrixAction M.W s y, mem_top2 _, by rw [← matrixAction_mul_apply, h, matrixAction_one_apply]⟩
theorem map_eq_inf_comap_of_leftInverse [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = comap2 (1 - t * s) ⊥ ⊓ A.comap2 s := by
  refine ext2 fun y => ?_
  simp only [mem_map2, mem_inf2, mem_comap2, mem_bot2, matrixAction_sub_apply, matrixAction_one_apply, matrixAction_mul_apply, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← matrixAction_mul_apply s, h, matrixAction_one_apply]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem mem_comap_coordinateMatrix {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.comap2 (coordinateMatrix R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [mem_comap2, coordinateMatrix_action]

theorem map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_pow_iff.2 fun k => ?_
  have : (fun _ : Unit => matrixAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [matrixAction_apply]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_pow_iff.1 hx i)
theorem map_pow [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (map_pow_le t U) <| by
    rw [← map_one2 (pow κ U), ← h, ← map_map]
    exact map_mono2 t (map_pow_le s U)
theorem pow_unit (U : M.Sub Unit) : pow Unit U = U :=
  ext2 fun x => by rw [mem_pow_iff]; exact ⟨fun h => h (), fun h _ => h⟩
theorem map_blockSum_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.blockSum A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).blockSum (A'.map t') := by
  refine ext2 fun y => ?_
  simp only [mem_map2, mem_prod, matrixAction_fromBlocks, matrixAction_zero_apply, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem map_blockSum_fromCols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.blockSum A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine ext2 fun y => ?_
  simp only [mem_map2, mem_prod, mem_sup2, matrixAction_fromCols]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem stack_eq_inf_comap {J : Type} [Fintype J] (A : J → M.Sub ι) :
    stack A = Finset.univ.inf fun j => (A j).comap2 (coordinateMatrix R fun i => (i, j)) :=
  ext2 fun x => by simp only [mem_pi, mem_finset_inf, mem_comap2, Finset.mem_univ, forall_true_left, coordinateMatrix_action]
theorem inf_comap_le_of_sum_eq_one [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).comap2 (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, matrixAction M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, matrixAction M.W (I j) (matrixAction M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, matrixAction_add_apply, matrixAction_mul_apply, ih]
  rw [← matrixAction_one_apply (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, mem_finset_inf.1 hx j hj, rfl⟩
theorem map_coordinate_le_stack {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (coordinateMatrix R fun i => (i, j)).transpose ≤ stack A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_pi.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [matrixAction_apply, coordinateMatrix, h] using hx
  · simp only [matrixAction_apply, coordinateMatrix, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem map_coordinate_le_inf_comap (U : ι → M.Sub Unit) (j : ι) : (U j).map (coordinateMatrix R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').comap2 (coordinateMatrix R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_finset_inf.2 fun j' _ => mem_comap_coordinateMatrix.2 ?_
  by_cases h : j' = j
  · simpa [matrixAction_apply, coordinateMatrix, h] using hx
  · simp only [matrixAction_apply, coordinateMatrix, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end SubmoduleModel.Sub

end LinearSystems
end

-- Project 11 · P.M51352
section
open scoped ENNReal BigOperators
namespace LinearSystems.MeasuredSystem2
universe u
open SubmoduleModel SubmoduleModel.Sub

variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_self (A : M.toSubmoduleModel.Sub ι) : M.rel A A = 0 := M.relative_zero le_rfl

theorem rel_sup_left (A B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.map_one2, comap_one] using M.rel_map 1 A B

theorem rel_eq_of_inf_eq {A B B' : M.toSubmoduleModel.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_right_eq, h, M.rel_inf_right_eq]

theorem rel_mono_left {A A' : M.toSubmoduleModel.Sub ι} (h : A ≤ A') (B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := rel_eq_of_inf_eq M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (rel_sup_left M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.rel_inf_right_eq _ _

theorem rel_anti_right (A : M.toSubmoduleModel.Sub ι) {B B' : M.toSubmoduleModel.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf_right_eq A B, ← M.rel_inf_right_eq A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_mono_antitone {A A' B B' : M.toSubmoduleModel.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (rel_mono_left M hA B).trans (rel_anti_right M A' hB)

theorem rel_triangle (A B C : M.toSubmoduleModel.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_anti_right M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf_right_eq, M.rel_inf_right_eq]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_mono_left M inf_le_right C)

theorem rel_inf_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (rel_eq_of_inf_eq M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (rel_mono_left M inf_le_left B)

theorem rel_sup_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (rel_mono_left M (sup_le_sup_left le_sup_right A) _).trans
    ((rel_sup_left M A (B ⊔ C)).trans_le (rel_anti_right M A le_sup_left))

theorem rel_sup_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle M _ (A' ⊔ B) _).trans (add_le_add (rel_sup_le M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_sup_le M _ _ _

theorem rel_inf_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle M _ (A' ⊓ B) _).trans (add_le_add (rel_inf_le M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_inf_le M _ _ _

theorem rel_map_eq_rel_comap (t : Matrix κ ι R) (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap2 t) := by rw [← M.rel_map, rel_sup_left]

theorem rel_map_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (rel_map_eq_rel_comap M t A _).trans_le (rel_anti_right M A (le_comap_map t B))

theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub κ) : M.rel (A.comap2 t) (B.comap2 t) ≤ M.rel A B :=
  (rel_map_eq_rel_comap M t _ B).ge.trans (rel_mono_left M (map_comap_le t A) B)

theorem rel_comap_selectionMatrix_equiv (e : κ ≃ ι) (A B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.comap2 (selectionMatrix R e)) (B.comap2 (selectionMatrix R e)) = M.rel A B := by
  have top : (⊤ : M.toSubmoduleModel.Sub ι).map (selectionMatrix R e) = ⊤ :=
    top_unique fun y _ => mem_map_reindex.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← rel_map_eq_rel_comap, map_comap_eq2, top, top_inf_eq]

theorem map_stack_projection {J : Type} [Fintype J] {N : SubmoduleModel.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.stack C).map (selectionMatrix R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => mem_map_reindex.trans ⟨fun ⟨x, hx, e⟩ => e ▸ mem_pi.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, mem_pi.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem mem_stack_inf_on_finset {J : Type} [Fintype J] [DecidableEq J] {N : SubmoduleModel.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.stack fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.stack A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [mem_pi, mem_pi, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem rel_stack_inf_on_finset {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toSubmoduleModel.Sub ι) (s : Finset J) :
    M.rel (Sub.stack A) (Sub.stack fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using rel_self M _
  | insert j s hj ih =>
    have cut : (Sub.stack fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.stack fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).comap2 (selectionMatrix R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [mem_inf2, mem_stack_inf_on_finset, mem_stack_inf_on_finset, Finset.forall_mem_insert, mem_comap_reindex]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.stack fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.stack A :=
      fun x hx => (mem_stack_inf_on_finset.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.rel_inf_right_eq, ← rel_map_eq_rel_comap, map_stack_projection, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem rel_stack {J : Type} [Fintype J] (A B : J → M.toSubmoduleModel.Sub ι) :
    M.rel (Sub.stack A) (Sub.stack B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← rel_stack_inf_on_finset, ← M.rel_inf_right_eq, ← pi_inf]
  simp

theorem rel_rowProductSubmodule (A B : M.toSubmoduleModel.Sub κ) : M.rel (A.rowProductSubmodule ι) (B.rowProductSubmodule ι) = Fintype.card ι * M.rel A B := by
  refine (rel_comap_selectionMatrix_equiv M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [rel_stack, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_pow (ι : Type) [Fintype ι] (U V : M.toSubmoduleModel.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.toSubmoduleModel.Sub Unit, X.pow ι = (Sub.stack fun _ : ι => X).comap2 (selectionMatrix R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [mem_pow_iff, mem_comap_reindex, mem_pi]; rfl
  rw [pow, pow, rel_comap_selectionMatrix_equiv, rel_stack, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_blockSum_bot (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) : M.rel (A.blockSum B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.blockSum B).map (selectionMatrix R Sum.inl) = A := Sub.ext fun y => mem_map_reindex.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.toSubmoduleModel.Sub ι).blockSum B).map (selectionMatrix R Sum.inr) = B := Sub.ext fun y => mem_map_reindex.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.toSubmoduleModel.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.blockSum B) ((⊥ : M.toSubmoduleModel.Sub ι).blockSum B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, rel_map_eq_rel_comap]
    refine rel_eq_of_inf_eq M ?_
    simp only [prod_eq_inf_comap]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.toSubmoduleModel.Sub ι).blockSum B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, rel_map_eq_rel_comap]
    refine rel_eq_of_inf_eq M ?_
    rw [← prod_bot_bot, prod_inf_prod]
    simp only [prod_eq_inf_comap, inf_idem, comap_inf2, inf_assoc]
  rw [M.rel_add bot_le (prod_mono2 bot_le le_rfl), h₁, h₂]

theorem rel_map_eq_rel_comap_of_graph {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toSubmoduleModel.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.toSubmoduleModel.Sub ι}
    {A' B : M.toSubmoduleModel.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.comap2 (selectionMatrix R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) mem_comap_reindex
  have left : G.map (selectionMatrix R Sum.inl) = A := Sub.ext fun y => mem_map_reindex.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (selectionMatrix R Sum.inr) = A' := Sub.ext fun y => by
    rw [mem_map_reindex, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, rel_map_eq_rel_comap, rel_map_eq_rel_comap]
  refine rel_eq_of_inf_eq M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine mem_comap_reindex.trans (Iff.trans ?_ mem_comap_reindex.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem rel_endMatrixMap_eq_rel_endMatrixComap (t : Matrix κ ι M.toSubmoduleModel.endomorphismAlgebra) (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.mapEndMatrix t) B = M.rel A (B.comapEndMatrix t) := by
  obtain ⟨Γ, hΓ, mem⟩ := exists_endMatrixAction_graph t
  exact rel_map_eq_rel_comap_of_graph M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem rel_endMap_eq_rel_endComap (f : M.toSubmoduleModel.endomorphismAlgebra) (A B : M.toSubmoduleModel.Sub ι) :
    M.rel (A.mapEnd f) B = M.rel A (B.comapEnd f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := exists_endMatrixAction_graph (Matrix.diagonal fun _ : ι => f)
  have diag : endMatrixAction (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [endMatrixAction_apply, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact rel_map_eq_rel_comap_of_graph M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end LinearSystems.MeasuredSystem2
end

-- Project 11 · P.M01175
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

class ValuedLattice (L : Type*) [Lattice L] where
  val : L → ℝ
  valuation_sup_add_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export ValuedLattice (val)

namespace ValuedLattice
variable {L : Type*} [Lattice L] [ValuedLattice L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
def latticeDistance (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
end ValuedLattice

class CompleteValuedLattice (L : Type*) extends CompleteLattice L, ValuedLattice L where
  val_bot : val (⊥ : L) = 0
def totalValue (L : Type*) [CompleteValuedLattice L] : ℝ := val (⊤ : L)

class ShiftValuedLattice (L : Type*) [Lattice L] extends ValuedLattice L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  volumeShift : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  base_value_zero : val base = 0
  baseLeShift : ∀ s, 0 ≤ s → base ≤ shift s base

end LinearSystems
end

-- Project 11 · P.M54777
section
namespace LinearSystems.AntitoneFamilies

variable {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
  {x : α → L} {y : β → L}

def pairwiseMeet (x : α → L) (y : β → L) (p : α × β) : L := x p.1 ⊓ y p.2

omit [OrderBot L] [IsModularLattice L] in
theorem pairwiseMeet_antitone (hx : Antitone x) (hy : Antitone y) {p q : α × β} (h₁ : p.1 ≤ q.1) (h₂ : p.2 ≤ q.2) :
    pairwiseMeet x y q ≤ pairwiseMeet x y p := inf_le_inf (hx h₁) (hy h₂)

open Classical in
noncomputable def truncate (a : α) (s : Finset (α × β)) : Finset (α × β) := s.image fun p => (max p.1 a, p.2)

theorem sup_inf_le_truncate_sup (hx : Antitone x) (hy : Antitone y) (s : Finset (α × β)) (a : α) :
    s.sup (pairwiseMeet x y) ⊓ x a ≤ (truncate a s).sup (pairwiseMeet x y) := by
  classical
  set R := (truncate a s).sup (pairwiseMeet x y)
  have hR : ∀ p ∈ s, pairwiseMeet x y (max p.1 a, p.2) ≤ R := fun p hp => Finset.le_sup (Finset.mem_image_of_mem _ hp)
  have hGridCornerLeR : ∀ p ∈ s, a ≤ p.1 → pairwiseMeet x y p ≤ R := fun p hp h => by
    have := hR p hp
    rwa [max_eq_left h] at this
  have hRLeXa : R ≤ x a := Finset.sup_le fun q hq => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact inf_le_of_left_le (hx (le_max_right ..))
  rcases (s.filter fun p => p.1 < a).eq_empty_or_nonempty with h | h
  · exact inf_le_of_left_le (Finset.sup_le fun p hp => hGridCornerLeR p hp (not_lt.1 (Finset.filter_eq_empty_iff.1 h hp)))
  obtain ⟨p₀, hp₀, hMinimalCoordinate⟩ := Finset.exists_min_image _ Prod.snd h
  rw [Finset.mem_filter] at hp₀
  have hs : s.sup (pairwiseMeet x y) ≤ R ⊔ y p₀.2 := Finset.sup_le fun p hp => by
    rcases le_or_gt a p.1 with h | h
    · exact le_sup_of_le_left (hGridCornerLeR p hp h)
    · exact le_sup_of_le_right (inf_le_of_right_le (hy (hMinimalCoordinate p (Finset.mem_filter.2 ⟨hp, h⟩))))
  calc s.sup (pairwiseMeet x y) ⊓ x a ≤ (R ⊔ y p₀.2) ⊓ x a := inf_le_inf_right _ hs
    _ = R ⊔ y p₀.2 ⊓ x a := sup_inf_assoc_of_le _ hRLeXa
    _ ≤ R := sup_le le_rfl <| le_trans (by rw [max_eq_right hp₀.2.le, inf_comm]; rfl) (hR p₀ hp₀.1)

def cornerDistribUpTo (x : α → L) (y : β → L) (z : L) (n : ℕ) : Prop :=
  ∀ s t : Finset (α × β), s.card + t.card ≤ n → (∀ p ∈ s, ∀ q ∈ t, pairwiseMeet x y p ⊓ pairwiseMeet x y q ≤ z) →
    s.sup (pairwiseMeet x y) ⊓ t.sup (pairwiseMeet x y) ≤ z

variable {z : L} {n : ℕ}

omit [LinearOrder α] [LinearOrder β] in
theorem cornerDistrib_step_of_le (ih : cornerDistribUpTo x y z n) {s t : Finset (α × β)} (hn : s.card + t.card ≤ n + 1)
    (H : ∀ p ∈ s, ∀ q ∈ t, pairwiseMeet x y p ⊓ pairwiseMeet x y q ≤ z) {u v : α × β} (hu : u ∈ s) (hWitness : v ∈ t)
    (huv : pairwiseMeet x y v ≤ pairwiseMeet x y u) : s.sup (pairwiseMeet x y) ⊓ t.sup (pairwiseMeet x y) ≤ z := by
  classical
  have hcard := Finset.card_erase_add_one hWitness
  rw [← Finset.insert_erase hWitness, Finset.sup_insert, inf_comm, sup_inf_assoc_of_le _ (huv.trans (Finset.le_sup hu)),
    inf_comm]
  exact sup_le ((le_inf huv le_rfl).trans (H u hu v hWitness))
    (ih s _ (by omega) fun p hp q hq => H p hp q (Finset.mem_of_mem_erase hq))

theorem cornerDistrib_step_of_fst_le (hx : Antitone x) (hy : Antitone y) (ih : cornerDistribUpTo x y z n) {s t : Finset (α × β)}
    (hn : s.card + t.card ≤ n + 1) (H : ∀ p ∈ s, ∀ q ∈ t, pairwiseMeet x y p ⊓ pairwiseMeet x y q ≤ z) {u v : α × β}
    (hu : u ∈ s) (hWitness : v ∈ t) (huv : u.1 ≤ v.1) (hMinimalCoordinate : ∀ q ∈ t, v.1 ≤ q.1) :
    s.sup (pairwiseMeet x y) ⊓ t.sup (pairwiseMeet x y) ≤ z := by
  classical
  have ht : t.sup (pairwiseMeet x y) ≤ x v.1 := Finset.sup_le fun q hq => inf_le_of_left_le (hx (hMinimalCoordinate q hq))
  have hInfSupLe : s.sup (pairwiseMeet x y) ⊓ t.sup (pairwiseMeet x y) ≤ (truncate v.1 s).sup (pairwiseMeet x y) ⊓ t.sup (pairwiseMeet x y) :=
    le_inf ((inf_le_inf_left _ ht).trans (sup_inf_le_truncate_sup hx hy s v.1)) inf_le_right
  have hcard : (truncate v.1 s).card ≤ s.card := Finset.card_image_le
  have H' : ∀ p ∈ truncate v.1 s, ∀ q ∈ t, pairwiseMeet x y p ⊓ pairwiseMeet x y q ≤ z := fun p' hp' q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    exact (inf_le_inf_right _ (inf_le_inf_right _ (hx (le_max_left ..)))).trans (H p hp q hq)
  have hu' : (v.1, u.2) ∈ truncate v.1 s := Finset.mem_image.2 ⟨u, hu, by rw [max_eq_right huv]⟩
  refine hInfSupLe.trans ?_
  rcases le_total u.2 v.2 with h | h
  · exact cornerDistrib_step_of_le ih (by omega) H' hu' hWitness (pairwiseMeet_antitone hx hy le_rfl h)
  · rw [inf_comm]
    exact cornerDistrib_step_of_le ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H' p hp q hq)) hWitness hu'
      (pairwiseMeet_antitone hx hy le_rfl h)

theorem cornerDistrib_all (hx : Antitone x) (hy : Antitone y) (z : L) (n : ℕ) : cornerDistribUpTo x y z n := by
  induction n with
  | zero =>
    intro s t hn _
    rw [Finset.card_eq_zero.1 (show s.card = 0 by omega), Finset.sup_empty, bot_inf_eq]
    exact bot_le
  | succ n ih =>
    intro s t hn H
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    obtain ⟨u, hu, huMin⟩ := s.exists_min_image Prod.fst hs
    obtain ⟨v, hWitness, hFstMin⟩ := t.exists_min_image Prod.fst ht
    rcases le_total u.1 v.1 with h | h
    · exact cornerDistrib_step_of_fst_le hx hy ih hn H hu hWitness h hFstMin
    · rw [inf_comm]
      exact cornerDistrib_step_of_fst_le hx hy ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H p hp q hq)) hWitness hu h huMin

omit [OrderBot L] [IsModularLattice L] in
theorem pairwiseMeet_inf (hx : Antitone x) (hy : Antitone y) (p q : α × β) :
    pairwiseMeet x y p ⊓ pairwiseMeet x y q = x (max p.1 q.1) ⊓ y (max p.2 q.2) := by
  rw [hx.map_sup, hy.map_sup, pairwiseMeet, pairwiseMeet, inf_inf_inf_comm]

theorem sup_inf_sup_eq_prod_sup (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := by
  simp only [← pairwiseMeet_inf hx hy]
  refine le_antisymm (cornerDistrib_all hx hy _ _ s t le_rfl fun p hp q hq => ?_) (Finset.sup_le fun q hq => ?_)
  · exact Finset.le_sup (f := fun q : (α × β) × α × β => pairwiseMeet x y q.1 ⊓ pairwiseMeet x y q.2)
      (Finset.mk_mem_product hp hq)
  · rw [Finset.mem_product] at hq
    exact inf_le_inf (Finset.le_sup (f := pairwiseMeet x y) hq.1) (Finset.le_sup (f := pairwiseMeet x y) hq.2)

end LinearSystems.AntitoneFamilies
end

-- Project 11 · P.M49428
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace ValuedLattice
variable {L : Type*} [Lattice L] [ValuedLattice L]
theorem isModularLattice_of_valuation : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := valuation_sup_add_inf (x ⊔ y) z
  have e₂ := valuation_sup_add_inf y z
  have e₃ := valuation_sup_add_inf x (y ⊓ z)
  have e₄ := valuation_sup_add_inf x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) instIsModularLattice : IsModularLattice L := isModularLattice_of_valuation
theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem eq_of_le_of_val_le {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem rel_nonneg (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (val_mono inf_le_left)
theorem rel_eq_val_sup_sub (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [valuation_sup_add_inf a b]
theorem relative_zero {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem le_of_rel_nonpos {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (sub_nonpos.1 h))
theorem rel_mono_left {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_eq_val_sup_sub, rel_eq_val_sup_sub]; exact sub_le_sub_right (val_mono (sup_le_sup_right h b)) _
theorem rel_anti_right (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (val_mono (inf_le_inf_left a h)) _
theorem rel_inf_le (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := rel_mono_left (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem rel_sup_le (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := rel_anti_right a (le_sup_left : b ≤ b ⊔ c)
  rwa [rel_eq_val_sup_sub, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← rel_eq_val_sup_sub] at this
theorem rel_triangle (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := rel_inf_le b c a
  have h₂ := val_mono (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem rel_sup_left_le (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := rel_triangle (a ⊔ a') (b ⊔ a') b
  have h₁ := rel_sup_le a b a'
  have h₂ := rel_sup_le a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem rel_inf_right_le (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := rel_triangle a (a ⊓ b') (b ⊓ b')
  have h₁ := rel_inf_le a b b'
  have h₂ := rel_inf_le a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem distance_eq_sum (a b : L) : latticeDistance a b = rel a b + rel b a := by
  rw [rel_eq_val_sup_sub a b, rel, latticeDistance, inf_comm b a]; ring
theorem valDist_nonneg (a b : L) : 0 ≤ latticeDistance a b := sub_nonneg.2 (val_mono inf_le_sup)
theorem valDist_of_le {a b : L} (h : a ≤ b) : latticeDistance a b = val b - val a := by rw [latticeDistance, sup_eq_right.2 h, inf_eq_left.2 h]
theorem val_sub_eq_rel_sub (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem abs_val_sub_le_valDist (a b : L) : |val a - val b| ≤ latticeDistance a b := by
  rw [distance_eq_sum, val_sub_eq_rel_sub, abs_le]; constructor <;> linarith [rel_nonneg a b, rel_nonneg b a]
theorem distance_sup_right (a b c : L) : latticeDistance (a ⊔ c) (b ⊔ c) ≤ latticeDistance a b := by
  rw [distance_eq_sum, distance_eq_sum]; exact add_le_add (rel_sup_le ..) (rel_sup_le ..)
theorem distance_inf_right (a b c : L) : latticeDistance (a ⊓ c) (b ⊓ c) ≤ latticeDistance a b := by
  rw [distance_eq_sum, distance_eq_sum]; exact add_le_add (rel_inf_le ..) (rel_inf_le ..)
theorem rel_map_le {L' : Type*} [Lattice L'] [ValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hWitness : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, hWitness, ← hWitness (a ⊓ b)]; exact sub_le_sub_left (val_mono (hf.map_inf_le a b)) _
theorem valDist_map_le {L' : Type*} [Lattice L'] [ValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hWitness : ∀ a, val (f a) = val a) (a b : L) : latticeDistance (f a) (f b) ≤ latticeDistance a b := by
  rw [distance_eq_sum, distance_eq_sum]; exact add_le_add (rel_map_le hf hWitness a b) (rel_map_le hf hWitness b a)
theorem valDist_self (a : L) : latticeDistance a a = 0 := by simp [latticeDistance]
theorem valDist_comm (a b : L) : latticeDistance a b = latticeDistance b a := by rw [latticeDistance, latticeDistance, sup_comm, inf_comm]
theorem distance_triangle (a b c : L) : latticeDistance a c ≤ latticeDistance a b + latticeDistance b c := by
  simp only [distance_eq_sum]; linarith [rel_triangle a b c, rel_triangle c b a]
theorem eq_of_valDist_eq_zero {a b : L} (h : latticeDistance a b = 0) : a = b := by
  rw [distance_eq_sum] at h
  exact le_antisymm (le_of_rel_nonpos (by linarith [rel_nonneg b a])) (le_of_rel_nonpos (by linarith [rel_nonneg a b]))
@[reducible] def toMetricSpace : MetricSpace L where
  dist := latticeDistance
  dist_self := valDist_self
  dist_comm := valDist_comm
  dist_triangle := distance_triangle
  eq_of_dist_eq_zero := eq_of_valDist_eq_zero
private theorem rel_of_ge {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem rel_le_valDist (a b : L) : rel a b ≤ latticeDistance a b := by linarith [distance_eq_sum a b, rel_nonneg b a]
private theorem exists_lub_directed_aux {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a has_transfer hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, has_transfer 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', hComparison, h₁, h₂⟩ := hs e he _ (has_transfer (n + 1))
      exact ⟨e', hComparison, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (val_mono hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have hValEqMax : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => val_mono (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => le_of_rel_nonpos (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => le_of_rel_nonpos (ge_of_tendsto' h0 fun n => ?_)⟩, hValEqMax ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (has_transfer n)
    calc rel x b ≤ rel e (a n) := (rel_anti_right x (hab n)).trans (rel_mono_left h₁ _)
      _ ≤ M - val (a n) := (rel_of_ge h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (rel_anti_right b (hy (has_transfer n))).trans (by rw [rel_of_ge (hab n), hValEqMax])
private theorem exists_lub_of_geometric (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (rel_anti_right (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [rel_eq_val_sup_sub, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have hUpperBound : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, hWitness⟩ := exists_lub_directed_aux (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, hUpperBound⟩
  refine ⟨b, ?_, hWitness.2 hUpperBound⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem exists_limit_of_fast_cauchy (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → latticeDistance (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => latticeDistance (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    exists_lub_of_geometric _ (by positivity) fun k =>
      (rel_le_valDist ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb hWitness using hb
  have hUpperBound : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((abs_val_sub_le_valDist (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [val_mono (hUpperBound n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => valDist_nonneg ..) (fun n => ?_) h0⟩
  have h₁ := distance_triangle (u n) (b n) x
  rw [valDist_of_le (hUpperBound n), valDist_comm (b n), valDist_of_le (hx n)] at h₁
  linarith [hWitness n]
theorem valuationMetric_complete : @CompleteSpace L (toMetricSpace (L := L)).toUniformSpace := by
  let := toMetricSpace (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := exists_limit_of_fast_cauchy u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem exists_lub_directed {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := exists_lub_directed_aux hs ne hb
@[reducible] private def dualValuation : ValuedLattice Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  valuation_sup_add_inf a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [valuation_sup_add_inf (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
theorem exists_glb_codirected {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, hWitness⟩ := @exists_lub_directed Lᵒᵈ _ dualValuation s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => val_mono (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (hWitness.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem exists_limit_of_cauchy (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, latticeDistance (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => latticeDistance (a n) b) atTop (𝓝 0) := by
  let := toMetricSpace (L := L)
  have := valuationMetric_complete (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem le_of_tendsto_of_le {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => latticeDistance (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => latticeDistance (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le_of_rel_nonpos (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := rel_triangle x (a i) y
  have h₂ := (rel_mono_left hi y).trans (rel_le_valDist ..)
  linarith [rel_le_valDist x (a i), valDist_comm x (a i)]
theorem exists_isLUB2 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := exists_lub_directed mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => val_mono le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem exists_isGLB [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @exists_isLUB2 Lᵒᵈ _ dualValuation _ s
def valClosure (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, latticeDistance a b < ε}
theorem subset_valClosure (s : Set L) : s ⊆ valClosure s := fun a ha ε hε => ⟨a, ha, by rwa [valDist_self]⟩
theorem valClosure_idem (s : Set L) : valClosure (valClosure s) = valClosure s := by
  refine (subset_valClosure _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [distance_triangle a b c]⟩
theorem supClosed_valClosure {s : Set L} (h : SupClosed s) : SupClosed (valClosure s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := distance_sup_right b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [distance_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), distance_sup_right a a' b]
theorem infClosed_valClosure {s : Set L} (h : InfClosed s) : InfClosed (valClosure s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := distance_inf_right b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [distance_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), distance_inf_right a a' b]
end ValuedLattice

namespace CompleteValuedLattice
@[reducible] def toCompleteValued (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : ValuedLattice L] (h : val (⊥ : L) = 0) :
    CompleteValuedLattice L where
  __ := i
  __ := j
  sSup s := (ValuedLattice.exists_isLUB2 s).choose
  sInf s := (ValuedLattice.exists_isGLB s).choose
  isLUB_sSup s := (ValuedLattice.exists_isLUB2 s).choose_spec
  isGLB_sInf s := (ValuedLattice.exists_isGLB s).choose_spec
  toValuedLattice := v
  val_bot := h
variable {L : Type*} [CompleteValuedLattice L]
theorem val_nonneg (a : L) : 0 ≤ val a := val_bot (L := L) ▸ ValuedLattice.val_mono bot_le
theorem val_le_total (a : L) : val a ≤ totalValue L := ValuedLattice.val_mono le_top
theorem total_nonneg : 0 ≤ totalValue L := val_nonneg ⊤
theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ := (ValuedLattice.eq_of_le_of_val_le bot_le (by rwa [val_bot])).symm
theorem eq_top_of_total_le {a : L} (h : totalValue L ≤ val a) : a = ⊤ := ValuedLattice.eq_of_le_of_val_le le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem isLUB_val_iSup (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hWitness⟩ := ValuedLattice.exists_lub_directed h.directedOn_range (Set.range_nonempty a)
    ⟨totalValue L, Set.forall_mem_image.2 fun x _ => val_le_total x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at hWitness
theorem isGLB_val_iInf (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hWitness⟩ := ValuedLattice.exists_glb_codirected h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => val_nonneg x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at hWitness
omit [Nonempty ι] in
private theorem le_zero_of_le_mul_glb {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem map_iSup_directed_aux {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := isLUB_val_iSup h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (ValuedLattice.eq_of_le_of_val_le hf.le_map_iSup (sub_nonpos.1 (le_zero_of_le_mul_glb hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (ValuedLattice.val_mono (le_iSup (fun i => f (a i)) i)) _).trans (hWitness _ _ (le_iSup a i))
private theorem map_iInf_directed_aux {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := isGLB_val_iInf h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine ValuedLattice.eq_of_le_of_val_le hf.map_iInf_le (sub_nonpos.1 (le_zero_of_le_mul_glb hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (ValuedLattice.val_mono (iInf_le (fun i => f (a i)) i)) _).trans (hWitness _ _ (iInf_le a i))
theorem inf_iSup_directed (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine map_iSup_directed_aux (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ValuedLattice.rel_inf_le x y b
  rw [ValuedLattice.rel_of_ge (inf_le_inf_right b hxy), ValuedLattice.rel_of_ge hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem sup_iInf_directed (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine map_iInf_directed_aux (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ValuedLattice.rel_sup_le x y b
  rw [ValuedLattice.rel_of_ge (sup_le_sup_right hxy b), ValuedLattice.rel_of_ge hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem map_iSup_directed {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := map_iSup_directed_aux hf hWitness h
theorem map_iInf_directed {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := map_iInf_directed_aux hf hWitness h
end Directed
theorem tendsto_val_iSup {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => ValuedLattice.val_mono (h hij)) (isLUB_val_iSup h.directed_le)
theorem tendsto_val_iInf {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => ValuedLattice.val_mono (h hij)) (isGLB_val_iInf h.directed_ge)
theorem exists_finset_val_iSup_lt {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (isLUB_val_iSup mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [ValuedLattice.val_mono hle]⟩
theorem exists_finset_val_iInf_lt {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (isGLB_val_iInf anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [ValuedLattice.val_mono hle]⟩
theorem exists_upper_limit_Icc {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (tendsto_val_iSup (a := fun n => (c n).1) h).sub_const _⟩
theorem exists_lower_limit_Icc {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (tendsto_val_iInf (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def intervalValuation (b a : L) : ValuedLattice (Set.Icc b a) where
  val c := val c.1 - val b
  valuation_sup_add_inf c d := by
    have := ValuedLattice.valuation_sup_add_inf c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (ValuedLattice.strict (L := L) h) _
  up c h _ := exists_upper_limit_Icc c h
  down c h _ := exists_lower_limit_Icc c h
instance instIccValued (b a : L) [Fact (b ≤ a)] : CompleteValuedLattice (Set.Icc b a) :=
  @toCompleteValued (Set.Icc b a) _ _ (intervalValuation b a) (sub_self (val b))
theorem val_Icc {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end CompleteValuedLattice

theorem sup_inf_sup_antitone_prod {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := AntitoneFamilies.sup_inf_sup_eq_prod_sup hx hy s t

end LinearSystems
end

-- Project 11 · P.M96151
section
open Filter Topology
open scoped ENNReal BigOperators
namespace LinearSystems.MeasuredSystem2
universe u
open SubmoduleModel SubmoduleModel.Sub

section StrictMeasuredSystem
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_top_bot_eq_card_mul : M.rel (⊤ : M.toSubmoduleModel.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toSubmoduleModel.Sub Unit) ⊥ := by
  rw [← rel_pow, pow_top, pow_bot]

theorem rel_top_bot_ne_top : M.rel (⊤ : M.toSubmoduleModel.Sub ι) ⊥ ≠ ∞ := by
  rw [rel_top_bot_eq_card_mul]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_ne_top (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (rel_mono_antitone _ le_top bot_le)

theorem iSup_rel_ne_top (A B : ℕ → M.toSubmoduleModel.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (iSup_le fun _ => rel_mono_antitone _ le_top bot_le)

abbrev finiteLength (A : M.toSubmoduleModel.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem val_eq_rel_add_val_inf (A B : M.toSubmoduleModel.Sub ι) : finiteLength A = (M.rel A B).toReal + finiteLength (A ⊓ B) := by
  rw [finiteLength, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.rel_inf_right_eq,
    ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)]

theorem val_eq_rel_add_val_of_le {A B : M.toSubmoduleModel.Sub ι} (h : B ≤ A) : finiteLength A = (M.rel A B).toReal + finiteLength B := by
  rw [val_eq_rel_add_val_inf A B, inf_eq_right.2 h]

theorem val_sup_add_val_inf (A B : M.toSubmoduleModel.Sub ι) : finiteLength (A ⊔ B) + finiteLength (A ⊓ B) = finiteLength A + finiteLength B := by
  rw [val_eq_rel_add_val_of_le (le_sup_right : B ≤ A ⊔ B), rel_sup_left, val_eq_rel_add_val_inf A B, add_right_comm]

theorem strictMono_val : StrictMono (finiteLength : M.toSubmoduleModel.Sub ι → ℝ) := fun A B h => by
  rw [val_eq_rel_add_val_of_le h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (rel_ne_top _ _)

theorem exists_upper_bound_tendsto_val (A : ℕ → M.toSubmoduleModel.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => finiteLength (A n)) atTop (𝓝 (finiteLength B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (iSup_rel_ne_top _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (finiteLength B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (val_eq_rel_add_val_of_le (M.strict (hB n)))

theorem exists_lower_bound_tendsto_val (A : ℕ → M.toSubmoduleModel.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => finiteLength (A n)) atTop (𝓝 (finiteLength B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (iSup_rel_ne_top _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (finiteLength B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (val_eq_rel_add_val_of_le (M.strict (hB n))).symm

@[reducible] def submoduleValuedLattice : ValuedLattice (M.toSubmoduleModel.Sub ι) where
  val := finiteLength
  valuation_sup_add_inf := val_sup_add_val_inf
  strict := strictMono_val
  up A h _ := exists_upper_bound_tendsto_val A h
  down A h _ := exists_lower_bound_tendsto_val A h

theorem subspaces_have_lub (s : Set (M.toSubmoduleModel.Sub ι)) : ∃ B, IsLUB s B :=
  letI := submoduleValuedLattice (M := M) (ι := ι)
  ValuedLattice.exists_isLUB2 s

theorem subspaces_have_glb (s : Set (M.toSubmoduleModel.Sub ι)) : ∃ B, IsGLB s B :=
  letI := submoduleValuedLattice (M := M) (ι := ι)
  ValuedLattice.exists_isGLB s

theorem val_eq_add_val_inf_of_rel_eq {A K : M.toSubmoduleModel.Sub ι} {A' : M.toSubmoduleModel.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    finiteLength A = finiteLength A' + finiteLength (A ⊓ K) := by rw [val_eq_rel_add_val_inf A K, ← h]
end StrictMeasuredSystem

theorem iSup_scaled_eq_map {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.mapVector (fun k => t k i) (U i)).1 =
      ((Sub.stack U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := mem_vectorImage.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, mem_pi.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [matrixAction_apply, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : matrixAction M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [matrixAction_apply, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (mem_vectorImage.2 ⟨_, mem_pi.1 hx i, rfl⟩)

section ValuationPreservingHom
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : BoundedLatticeHom L L') (hPreservesValue : ∀ a, val (f a) = val a)
include hPreservesValue

theorem map_iSup {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (ValuedLattice.eq_of_le_of_val_le (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iSup_lt (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← hPreservesValue (s.sup _), map_finset_sup] at hs
  rw [hPreservesValue]
  exact hs.le.trans (add_le_add (ValuedLattice.val_mono (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem map_iInf {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine ValuedLattice.eq_of_le_of_val_le (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iInf_lt (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← hPreservesValue (s.inf _), map_finset_inf] at hs
  rw [hPreservesValue]
  exact (ValuedLattice.val_mono (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end ValuationPreservingHom

end LinearSystems.MeasuredSystem2
end

end RationalAbcReading.LocalGeometry
