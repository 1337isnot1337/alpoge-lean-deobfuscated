/- Reading edition
Builds the subalgebra of endomorphisms whose graphs are admissible, defines the induced
image and preimage operations on submodules, and relates idempotents, units and morphisms
to these operations.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
import P.Auxiliary.L.LinearMapGraphSubobjects
import P.Auxiliary.S.SubquotientTransferLattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def HasAdmissibleGraph (M : SubmoduleModel.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem hasAdmissibleGraph_iff_exists_graph {f : M.W →ₗ[R] M.W} : M.HasAdmissibleGraph f ↔ ∃ Γ, LinearGraph.IsGraph Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem HasAdmissibleGraph.mul {f g : Module.End R M.W} (hf : M.HasAdmissibleGraph f) (hg : M.HasAdmissibleGraph g) : M.HasAdmissibleGraph (f * g) :=
  (hasAdmissibleGraph_iff_exists_graph.1 hf).elim fun _ hΓ => (hasAdmissibleGraph_iff_exists_graph.1 hg).elim fun _ hΔ => hasAdmissibleGraph_iff_exists_graph.2 ⟨_, hΓ.mul hΔ⟩
theorem HasAdmissibleGraph.add {f g : Module.End R M.W} (hf : M.HasAdmissibleGraph f) (hg : M.HasAdmissibleGraph g) : M.HasAdmissibleGraph (f + g) :=
  (hasAdmissibleGraph_iff_exists_graph.1 hf).elim fun _ hΓ => (hasAdmissibleGraph_iff_exists_graph.1 hg).elim fun _ hΔ => hasAdmissibleGraph_iff_exists_graph.2 ⟨_, hΓ.add hΔ⟩
theorem hasAdmissibleGraph_algebraMap (r : R) : M.HasAdmissibleGraph (algebraMap R (Module.End R M.W) r) :=
  hasAdmissibleGraph_iff_exists_graph.2 ⟨_, LinearGraph.isGraph_scalarGraph (M := M) r⟩
def endomorphismAlgebra (M : SubmoduleModel.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.HasAdmissibleGraph f}
  mul_mem' := HasAdmissibleGraph.mul
  add_mem' := HasAdmissibleGraph.add
  algebraMap_mem' := hasAdmissibleGraph_algebraMap
def evalGraphClosure (f : M.endomorphismAlgebra) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_endGraph {f : M.endomorphismAlgebra} {x} : x ∈ (evalGraphClosure f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) :=
  f.2.choose_spec.2 x
private theorem endGraph_isGraph (f : M.endomorphismAlgebra) : LinearGraph.IsGraph (evalGraphClosure f) f.1 :=
  fun _ => mem_endGraph
theorem map_end_mem (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  LinearGraph.graphImage_eq_map (endGraph_isGraph f).mem_coordinateGraph_iff A ▸ (LinearGraph.graphImage _ A).2
def Sub.mapEnd (f : M.endomorphismAlgebra) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.map (LinearMap.compLeft f.1 ι), map_end_mem f A⟩
theorem comap_end_mem (f : M.endomorphismAlgebra) (A : M.Sub ι) :
    A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  LinearGraph.graphPreimage_eq_comap (endGraph_isGraph f).mem_coordinateGraph_iff A ▸ (LinearGraph.graphPreimage _ A).2
def Sub.comapEnd (f : M.endomorphismAlgebra) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.comap (LinearMap.compLeft f.1 ι), comap_end_mem f A⟩
theorem Sub.mem_mapEnd {f : M.endomorphismAlgebra} {A : M.Sub ι} {y} :
    y ∈ (A.mapEnd f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_comapEnd {f : M.endomorphismAlgebra} {A : M.Sub ι} {x} :
    x ∈ (A.comapEnd f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.gc_mapEnd_comapEnd (f : M.endomorphismAlgebra) : GaloisConnection (Sub.mapEnd (ι := ι) f) (Sub.comapEnd f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.mapEnd_mul (f g : M.endomorphismAlgebra) (A : M.Sub ι) :
    A.mapEnd (f * g) = (A.mapEnd g).mapEnd f :=
  Subtype.ext (Submodule.map_comp (LinearMap.compLeft g.1 ι) (LinearMap.compLeft f.1 ι) A.1)
theorem Sub.mapEnd_one (A : M.Sub ι) : A.mapEnd 1 = A :=
  Subtype.ext (Submodule.map_id A.1)
theorem Sub.mapEnd_zero (A : M.Sub ι) : A.mapEnd 0 = ⊥ :=
  Subtype.ext (Submodule.map_zero A.1)
theorem Sub.mapEnd_add_le (f g : M.endomorphismAlgebra) (A : M.Sub ι) :
    A.mapEnd (f + g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  rw [Sub.le_iff_pointwise, Sub.val_sup]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.add_mem_sup (s := LinearMap.compLeft f.1 ι x) (t := LinearMap.compLeft g.1 ι x)
    ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
private theorem arithmetic_action_map_end2 (f : M.endomorphismAlgebra) (t : Matrix κ ι R) (x : ι → M.W) :
    act2 M.W t (fun i => f.1 (x i)) = fun k => f.1 (act2 M.W t x k) := by
  funext k
  simp only [arithmeticAction_apply, map_sum, map_smul]
theorem Sub.mapEnd_map (f : M.endomorphismAlgebra) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).mapEnd f = (A.mapEnd f).map t := by
  refine Subtype.ext ?_
  simp only [Sub.mapEnd, Sub.map, ← Submodule.map_comp]
  exact congrArg (Submodule.map · A.1) (LinearMap.ext fun x => (arithmetic_action_map_end2 f t x).symm)
theorem Sub.mapEnd_pow (f : M.endomorphismAlgebra) (U : M.Sub Unit) :
    (U.pow ι).mapEnd f = (U.mapEnd f).pow ι := by
  ext y
  simp only [Sub.mem_mapEnd, Sub.mem_step_iff_fixed]
  refine ⟨fun ⟨x, hx, h⟩ i => ⟨fun _ => x i, hx i, by subst h; rfl⟩, fun h => ?_⟩
  choose u hu e using h
  exact ⟨fun i => u i (), hu, funext fun i => congrFun (e i) ()⟩
def endMatrixAction (t : Matrix κ ι M.endomorphismAlgebra) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem endMatrixAction_apply (t : Matrix κ ι M.endomorphismAlgebra) (x : ι → M.W) (k : κ) :
    endMatrixAction t x k = ∑ i, (t k i).1 (x i) := by
  simp [endMatrixAction, LinearMap.sum_apply]
theorem exists_endMatrixAction_graph (t : Matrix κ ι M.endomorphismAlgebra) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = endMatrixAction t fun i => x (.inl i) :=
  ⟨_, (LinearGraph.matrixGraph fun k i => evalGraphClosure (t k i)).2, fun x => by
    simp only [LinearGraph.mem_matrixGraph_iff fun k i => endGraph_isGraph (t k i), funext_iff, endMatrixAction_apply]⟩
theorem map_endMatrixAction_mem (t : Matrix κ ι M.endomorphismAlgebra) (A : M.Sub ι) : A.1.map (endMatrixAction t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, h⟩ := exists_endMatrixAction_graph t
  exact LinearGraph.graphImage_eq_map (G := ⟨Γ, hΓ⟩) h A ▸ (LinearGraph.graphImage _ A).2
theorem comap_endMatrixAction_mem (t : Matrix κ ι M.endomorphismAlgebra) (B : M.Sub κ) :
    B.1.comap (endMatrixAction t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, h⟩ := exists_endMatrixAction_graph t
  exact LinearGraph.graphPreimage_eq_comap (G := ⟨Γ, hΓ⟩) h B ▸ (LinearGraph.graphPreimage _ B).2
def Sub.mapEndMatrix (t : Matrix κ ι M.endomorphismAlgebra) (A : M.Sub ι) : M.Sub κ :=
  ⟨A.1.map (endMatrixAction t), map_endMatrixAction_mem t A⟩
def Sub.comapEndMatrix (t : Matrix κ ι M.endomorphismAlgebra) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (endMatrixAction t), comap_endMatrixAction_mem t B⟩
theorem exists_projector_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.endomorphismAlgebra, e * e = e ∧ Sub.mapEnd e ⊤ = A ∧ Sub.mapEnd (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := LinearGraph.exists_projection_graph_of_isCompl h
  have hA : ∀ w, (fun _ : Unit => e w) ∈ A.1 := fun w => ((he w _).1 rfl).1
  have hFixConstants : ∀ a, (fun _ : Unit => a) ∈ A.1 → e a = a := fun a ha =>
    ((he a a).2 ⟨ha, by rw [sub_self]; exact B.1.zero_mem⟩).symm
  refine ⟨⟨e, hasAdmissibleGraph_iff_exists_graph.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => hFixConstants _ (hA w)), ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ hA (y ()), fun hx => ⟨x, by simp, funext fun i => hFixConstants _ hx⟩⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ ((he (y ()) _).1 rfl).2, fun hx => ⟨x, by simp, funext fun i =>
      sub_eq_self.2 ((he _ 0).2 ⟨A.1.zero_mem, by rw [sub_zero]; exact hx⟩).symm⟩⟩
private theorem apply_apply_of_idempotent {e : M.endomorphismAlgebra} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
private theorem const_mem_map_top_iff {g : M.endomorphismAlgebra} {w : M.W} :
    (fun _ : Unit => w) ∈ (Sub.mapEnd g (⊤ : M.Sub Unit)).1 ↔ ∃ u, g.1 u = w :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x (), congrFun hx ()⟩,
    fun ⟨u, hu⟩ => ⟨fun _ => u, by simp, funext fun _ => hu⟩⟩
theorem projector_eq_of_ranges_eq {e e' : M.endomorphismAlgebra} (he : e * e = e) (hOneLeE4 : e' * e' = e')
    (h₁ : Sub.mapEnd e (⊤ : M.Sub Unit) = Sub.mapEnd e' ⊤)
    (h₂ : Sub.mapEnd (1 - e) (⊤ : M.Sub Unit) = Sub.mapEnd (1 - e') ⊤) : e = e' := by
  have k : ∀ {g g' : M.endomorphismAlgebra}, g' * g' = g' → Sub.mapEnd g (⊤ : M.Sub Unit) = Sub.mapEnd g' ⊤ →
      g' * g = g := fun {g g'} hg' h => Subtype.ext <| LinearMap.ext fun w => by
    obtain ⟨u, hu⟩ := const_mem_map_top_iff.1 (h ▸ (const_mem_map_top_iff (g := g)).2 ⟨w, rfl⟩)
    show g'.1 (g.1 w) = g.1 w
    rw [← hu, apply_apply_of_idempotent hg']
  have h₃ := k (IsIdempotentElem.one_sub hOneLeE4) h₂
  simpa [mul_sub, sub_mul, k hOneLeE4 h₁] using h₃.symm
theorem mapEnd_le_iff_split {e : M.endomorphismAlgebra} (he : e * e = e) (S : M.Sub ι) :
    S.mapEnd e ≤ S ↔ S = S ⊓ Sub.mapEnd e ⊤ ⊔ S ⊓ Sub.mapEnd (1 - e) ⊤ := by
  refine ⟨fun hS => ?_, fun hS => Sub.le_iff_pointwise.2 ?_⟩
  · refine le_antisymm (Sub.le_iff_pointwise.2 fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : LinearMap.compLeft e.1 ι x ∈ S.1 := Sub.le_iff_pointwise.1 hS ⟨x, hx, rfl⟩
    rw [Sub.val_sup, show x = LinearMap.compLeft e.1 ι x + (x - LinearMap.compLeft e.1 ι x) by abel]
    exact Submodule.add_mem_sup ⟨hex, x, by simp, rfl⟩ ⟨S.1.sub_mem hx hex, x, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hS, Sub.val_sup] at hx
    obtain ⟨_, ⟨haS, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    refine (congrArg (· ∈ S.1) (funext fun i => ?_ : _ = LinearMap.compLeft e.1 ι y)).mpr haS
    simp [apply_apply_of_idempotent he]
private theorem Sub.mapEnd_unit_eq_comapEnd_inv (f : M.endomorphismAlgebraˣ) (A : M.Sub ι) :
    A.mapEnd f.1 = A.comapEnd f⁻¹.1 := by
  refine le_antisymm ((Sub.gc_mapEnd_comapEnd _).le_iff_le.1 ?_) ?_
  · rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]
  · have h := (Sub.gc_mapEnd_comapEnd f.1).monotone_l ((Sub.gc_mapEnd_comapEnd (f⁻¹).1).l_u_le A)
    rwa [← Sub.mapEnd_mul, Units.mul_inv, Sub.mapEnd_one] at h
theorem exists_hom_of_unit (f : M.endomorphismAlgebraˣ) :
    ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 :=
  ⟨{ app := fun ι _ =>
      { toFun := fun A => A.mapEnd f.1
        map_sup' := fun A B => (Sub.gc_mapEnd_comapEnd f.1).l_sup
        map_inf' := fun A B => by simpa only [Sub.mapEnd_unit_eq_comapEnd_inv] using (Sub.gc_mapEnd_comapEnd (f⁻¹).1).u_inf
        map_top' := by simpa only [Sub.mapEnd_unit_eq_comapEnd_inv] using (Sub.gc_mapEnd_comapEnd (f⁻¹).1).u_top
        map_bot' := (Sub.gc_mapEnd_comapEnd f.1).l_bot }
     mapComm := fun t A => Sub.mapEnd_map f.1 t A
     comapComm := fun t B => by
       show (B.comap2 t).mapEnd f.1 = (B.mapEnd f.1).comap2 t
       ext x
       simp only [Sub.mapEnd_unit_eq_comapEnd_inv, Sub.mem_comapEnd, Sub.mem_comap2, arithmetic_action_map_end2] },
    fun _ _ _ => rfl⟩
private theorem mapEnd_eq_graph_image (f : M.endomorphismAlgebra) (A : M.Sub ι) :
    A.mapEnd f = LinearGraph.graphImage (LinearGraph.coordinateGraph ι (evalGraphClosure f)) A :=
  Subtype.ext (LinearGraph.graphImage_eq_map (endGraph_isGraph f).mem_coordinateGraph_iff A).symm
private theorem comapEnd_eq_graph_preimage (f : M.endomorphismAlgebra) (A : M.Sub ι) :
    A.comapEnd f = LinearGraph.graphPreimage (LinearGraph.coordinateGraph ι (evalGraphClosure f)) A :=
  Subtype.ext (LinearGraph.graphPreimage_eq_comap (endGraph_isGraph f).mem_coordinateGraph_iff A).symm
theorem Hom.exists_endomorphismAlgebraHom {N : SubmoduleModel.{u} R} (φ : M.Hom N) : ∃ ψ : M.endomorphismAlgebra →ₐ[R] N.endomorphismAlgebra,
    (∀ f, φ.app _ (evalGraphClosure f) = evalGraphClosure (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.mapEnd f) = (φ.app ι A).mapEnd (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.comapEnd f) = (φ.app ι A).comapEnd (ψ f) := by
  have ex : ∀ f : M.endomorphismAlgebra, ∃ g : N.endomorphismAlgebra, LinearGraph.IsGraph (φ.app _ (evalGraphClosure f)) g.1 :=
    fun f => let ⟨g, hg⟩ := (endGraph_isGraph f).map_mem2 φ; ⟨⟨g, hasAdmissibleGraph_iff_exists_graph.2 ⟨_, hg⟩⟩, hg⟩
  choose ψ hψ using ex
  have key : ∀ f g {Γ}, LinearGraph.IsGraph Γ (f : M.endomorphismAlgebra).1 →
      LinearGraph.IsGraph (φ.app _ Γ) (g : N.endomorphismAlgebra).1 → ψ f = g := fun f g _ h hg =>
    Subtype.ext ((hψ f).map_unique ((endGraph_isGraph f).graph_unique h ▸ hg))
  have hcomm : ∀ r, ψ (algebraMap R M.endomorphismAlgebra r) = algebraMap R N.endomorphismAlgebra r := fun r =>
    key _ _ (LinearGraph.isGraph_scalarGraph r)
      (LinearGraph.app_scalarGraph φ r ▸ LinearGraph.isGraph_scalarGraph r)
  have hg : ∀ f, φ.app _ (evalGraphClosure f) = evalGraphClosure (ψ f) := fun f => (hψ f).graph_unique (endGraph_isGraph (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using hcomm 1
            map_mul' f g := key _ _ ((endGraph_isGraph f).mul (endGraph_isGraph g))
              (LinearGraph.app_graphMul φ _ _ ▸ (hψ f).mul (hψ g))
            map_zero' := by simpa using hcomm 0
            map_add' f g := key _ _ ((endGraph_isGraph f).add (endGraph_isGraph g))
              (LinearGraph.app_graphAdd φ _ _ ▸ (hψ f).add (hψ g))
            commutes' := hcomm }, hg, fun f ι _ A => ?_, fun f ι _ A => ?_⟩ <;>
  simp only [mapEnd_eq_graph_image, comapEnd_eq_graph_preimage, LinearGraph.app_graphImage, LinearGraph.app_graphPreimage,
    LinearGraph.app_coordinateGraph, hg] <;> rfl
end SubmoduleModel

end AuxiliaryTheory
