/- Reading edition
Proves dimension formulas for submodule systems under comaps of stacked matrices,
existence of joint lifts of two systems, and extension of maps from generated subspaces.
-/

module

public import P.Auxiliary.C.ClosedFamilyRestrictedSubsystem

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R]

theorem Sub.comap_fromRows_bot {M : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (p : Matrix ι μ R) (k : Matrix κ μ R) :
    Sub.comap2 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.comap2 k ⊥ ⊓ Sub.comap2 p ⊥ :=
  Sub.ext fun x => by
    simp [arithmeticAction_fromRows, funext_iff, Sum.forall, and_comm]

theorem exists_jointly_surjective_system (M N : SubmoduleModel.{u} R) : ∃ (P : SubmoduleModel.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  let F : Bool → SubmoduleModel.{u} R := fun b => cond b M N
  obtain ⟨φ, hφ⟩ := exists_projection_hom (N := F) true
  obtain ⟨ψ, hψ⟩ := exists_projection_hom (N := F) false
  exact ⟨SubmoduleModel.stack F, φ, ψ, fun A B =>
    ⟨piSub fun b => Bool.rec (motive := fun b => (F b).Sub Unit) B A b, hφ Unit _, hψ Unit _⟩⟩
end SubmoduleModel

namespace FiniteRankModel
open SubmoduleModel
variable {R : Type} [CommRing R] {M N : FiniteRankModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem dim_map_inf_ker_eq_dim_sub (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    size2 ((S ⊓ Sub.comap2 k ⊥).map p : M.Sub ι) =
      size2 (S.map (Matrix.fromRows p k) : M.Sub _) - size2 (S.map k : M.Sub κ) := by
  have h1 := dim_eq_map_add_ker (Matrix.fromRows p k) S
  rw [Sub.comap_fromRows_bot, ← inf_assoc] at h1
  linarith [dim_eq_map_add_ker k S, dim_eq_map_add_ker p (S ⊓ Sub.comap2 k ⊥)]

theorem map_stack_eq_iSup_map_vector (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.stack U).map t = (⨆ i, Sub.mapVector (fun k => t k ((), i)) (U i) : M.Sub κ) := by
  rw [iSup_scaled_eq_map (fun k i => t k ((), i)) U]
  congr 1

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤)
  (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    size2 (M := M) (⨆ i, Sub.mapVector (fun k => t k i) (U (a i))) =
      size2 (M := N) (⨆ i, Sub.mapVector (fun k => t k i) (V (a i))))
include hU hV h

theorem dim_eq_on_generated_submodules {P : SubmoduleModel.{u} R} (φ : P.Hom M.toSubmoduleModel) (ψ : P.Hom N.toSubmoduleModel) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : Generated (Set.range W) ι A) : size2 (M := N) (ψ.app ι A) = size2 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, W', k, p, hW', rfl⟩ := hA.exists_gaussian_dim
  have ex : ∀ j, ∃ o, φ.app Unit (W' j) = U o ∧ ψ.app Unit (W' j) = V o := fun j => by
    rcases hW' j with ⟨o, ho⟩ | ho
    · exact ⟨o, ho ▸ hφ o, ho ▸ hψ o⟩
    · exact ⟨none, by rw [ho, Hom.app_top, hU], by rw [ho, Hom.app_top, hV]⟩
  choose a ha using ex
  have key : ∀ {κ' : Type} [Fintype κ'] (t : Matrix κ' (Unit × Fin n) R),
      size2 (M := N) ((Sub.stack fun j => V (a j)).map t) =
        size2 (M := M) ((Sub.stack fun j => U (a j)).map t) := fun t => by
    rw [map_stack_eq_iSup_map_vector, map_stack_eq_iSup_map_vector, h a fun k i => t k ((), i)]
  simp only [Hom.mapComm, Hom.app_inf, Hom.comapComm, Hom.app_bot, Hom.app_pi, ha]
  rw [dim_map_inf_ker_eq_dim_sub, dim_map_inf_ker_eq_dim_sub, key, key]

theorem exists_hom_of_dense_generators (hgen : ∀ (ι : Type) [Fintype ι],
      ValuedLattice.valClosure (L := M.Sub ι) {A | Generated (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toSubmoduleModel.Hom N.toSubmoduleModel, (∀ j, χ.app Unit (U j) = V j) ∧ PreservesDim χ := by
  obtain ⟨P, φ, ψ, hP⟩ := SubmoduleModel.exists_jointly_surjective_system M.toSubmoduleModel N.toSubmoduleModel
  choose W hW using fun j => hP (U j) (V j)
  have hC := generated_closed (M := P) (Set.range W)
  have hlg := fun (ι : Type) [Fintype ι] (A : hC.rankStructure.Sub ι) => dim_eq_on_generated_submodules hU hV h φ ψ
    (fun j => (hW j).1) (fun j => (hW j).2) (hC.range_projection_eq.subset ⟨A, rfl⟩)
  have hd : SubmoduleModel.Hom.HasDenseRange (N := M.toStrictMeasuredSystem.toMeasuredSystem) (φ.comp hC.genericFiberProjection) := by
    intro ι _ B ε hε
    obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    rw [ENNReal.ofReal_pos] at hr
    obtain ⟨b, hb, hdb⟩ := (hgen ι).symm.subset (Set.mem_univ B) r hr
    obtain ⟨A₀, hA₀, rfl⟩ :=
      Hom.exists_generated_preimage φ (𝒱 := Set.range W) (𝒰 := Set.range U)
        (fun _ ⟨j, hj⟩ => ⟨W j, ⟨j, rfl⟩, (hW j).1.trans hj⟩) hb
    obtain ⟨A, hA⟩ : A₀ ∈ Set.range (hC.genericFiberProjection.app ι) := hC.range_projection_eq.symm.subset hA₀
    refine ⟨A, ?_⟩
    rw [Hom.comp_app2, hA, rel_eq_ofReal, rel_eq_ofReal,
      ← ENNReal.ofReal_add (ValuedLattice.rel_nonneg _ _) (ValuedLattice.rel_nonneg _ _), ← ValuedLattice.valDist_eq_rel_add_rel,
      ValuedLattice.valDist_comm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hdb).trans hrε
  obtain ⟨χ, ⟨hChiExt, hChiProp⟩, -⟩ := hd.extend2 (P := N.toStrictMeasuredSystem) (ψ.comp hC.genericFiberProjection) 1
    fun ι _ A B => by
      simp only [ENNReal.coe_one, one_mul, rel_eq_ofReal, ValuedLattice.rel, Hom.comp_app2, ← Hom.app_inf,
        val_eq_dim, hlg]
  refine ⟨χ, fun j => ?_, of_rel_eq fun ι _ A B => by rw [hChiProp, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ : W j ∈ Set.range (hC.genericFiberProjection.app Unit) :=
    hC.range_projection_eq.symm.subset (Generated.gen ⟨j, rfl⟩)
  simpa only [Hom.comp_app2, hA, hW] using hChiExt Unit A
end Tagged
end FiniteRankModel

end AuxiliaryTheory
