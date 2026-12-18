/- Reading edition
Shows lattice expressions are closed under finite meets, stacking and tensor-like
products, and that every generated subobject equals the evaluation of a uniform expression
preserving generation.
-/

module
public import P.Analytic.S.SingleModuleReexportG

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace LatticeExpr
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_finset_inf {J : Type} (s : Finset J) (w : J → LatticeExpr R A ι) :
    ∃ w' : LatticeExpr R A ι, ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.comap 0 (.bot ι), fun M U => by simp [LatticeExpr.eval]⟩
  | cons j s hj ih =>
    obtain ⟨v, hWitness⟩ := ih
    exact ⟨.inf (w j) v, fun M U => by simp [LatticeExpr.eval, hWitness]⟩

theorem exists_uniform_representation (w : LatticeExpr R A ι) (κ : Type) [Fintype κ] : ∃ w' : LatticeExpr R A (ι × κ),
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), w'.eval U = SubmoduleModel.Sub.stack fun _ : κ => w.eval U := by
  obtain ⟨v, hWitness⟩ :=
    exists_finset_inf Finset.univ fun j : κ => LatticeExpr.comap (selectionMatrix R fun i : ι => (i, j)) w
  exact ⟨v, fun M U => by rw [hWitness, SubmoduleModel.Sub.pi_eq_finset_inf_comap]; rfl⟩

theorem exists_vectorTimesRow (w : LatticeExpr R A ι) (w' : LatticeExpr R A κ) : ∃ v : LatticeExpr R A (ι × κ),
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).vectorTimesRow (w'.eval U) := by
  obtain ⟨v₁, h₁⟩ := exists_uniform_representation.{u} w κ
  obtain ⟨v₂, h₂⟩ := exists_uniform_representation.{u} w' ι
  classical
  exact ⟨.inf v₁ (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v₂),
    fun M U => by
      simp only [LatticeExpr.eval, SubmoduleModel.Sub.vectorTimesRow]
      rw [h₁, h₂]⟩
end LatticeExpr

variable {N : Type} [SizedIndex N] {K : Type} [Field K] {Q : PartitionPath N → Prop}

theorem exists_expr_of_generated {M : FiniteRankModel.{u} K} {F : PartitionPath N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubmoduleModel.Generated (supportedSteps Q F A) ι S) : ∃ w : LatticeExpr K ({x // Q x} × ℝ) ι, w.eval (stepAt Q F) = S ∧
      ∀ (M' : FiniteRankModel.{u} K) (F' : PartitionPath N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.AdaptedTo A → (F' x).step a ∈ 𝒰) → SubmoduleModel.Generated 𝒰 ι (w.eval (stepAt Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hA, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx hA)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.inf w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).inf (hw' M' F' 𝒰 h)⟩
  | sup _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.sup w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).sup (hw' M' F' 𝒰 h)⟩
  | map t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.map t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).map t⟩
  | comap t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.comap t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).comap t⟩

end AuxiliaryTheory
