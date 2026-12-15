/- Reading edition
Characterizes subobjects of a submodule system that are graphs of linear maps, builds
graphs of scalars, sums and products, images, preimages and matrix graphs, and shows
homomorphisms preserve these constructions.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.LinearGraph
open SubmoduleModel
universe u
variable {R : Type} [CommRing R] {M N : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

def IsGraph (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop :=
  ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem IsGraph.graph_unique {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (h' : IsGraph Δ f) :
    Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem IsGraph.map_unique {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : IsGraph Γ f) (h' : IsGraph Γ g) :
    f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem IsGraph.total_layout_size_le {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) :
    Γ.map (selectionMatrix R Sum.inl) = ⊤ :=
  Sub.ext fun x => iff_of_true
    (Sub.mem_map_reindex.2 ⟨Sum.elim x fun _ => f (x ()), (h _).2 rfl, rfl⟩) (by simp)

theorem IsGraph.of_single {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) :
    Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥ = ⊥ := by
  refine Sub.ext fun x => ?_
  simp only [Sub.val_inf, Submodule.mem_inf, Sub.mem_comap_reindex, Sub.val_bot2, Submodule.mem_bot,
    h x]
  refine ⟨fun ⟨h1, h0⟩ => funext fun u => ?_, fun hx => by simp [hx]⟩
  have : x (.inl ()) = 0 := congrFun h0 ()
  rcases u with ⟨⟩ | ⟨⟩ <;> simp [h1, this]

theorem exists_graph_of_total_single {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (selectionMatrix R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥ = ⊥) : ∃ f, IsGraph Γ f := by
  let π : Γ.1 →ₗ[R] M.W := (LinearMap.proj (.inl ())).comp Γ.1.subtype
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => Subtype.ext ?_
    have : (x : Unit ⊕ Unit → M.W) ∈ (Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥).1 := by
      simp [funext_iff]
      exact fun _ => hx
    simpa [single] using this
  have surj : Function.Surjective π := fun w => by
    obtain ⟨x, hx, hxw⟩ :=
      Sub.mem_map_reindex.1 (by simp [total] : (fun _ => w) ∈ (Γ.map (selectionMatrix R Sum.inl)).1)
    exact ⟨⟨x, hx⟩, congrFun hxw ()⟩
  let e := LinearEquiv.ofBijective π ⟨inj, surj⟩
  refine ⟨(LinearMap.proj (.inr ())).comp (Γ.1.subtype.comp e.symm.toLinearMap),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have he : e.symm (x (.inl ())) = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
    simp [he]
  · convert (e.symm (x (.inl ()))).2 using 1
    ext (⟨⟩ | ⟨⟩)
    exacts [(e.apply_symm_apply _).symm, hx]

theorem IsGraph.map_mem2 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (φ : M.Hom N) :
    ∃ g, IsGraph (φ.app _ Γ) g := by
  refine exists_graph_of_total_single ?_ ?_
  · rw [← φ.mapComm, h.total_layout_size_le, Hom.app_top]
  · rw [show (⊥ : N.Sub Unit) = φ.app Unit ⊥ from (Hom.app_bot φ).symm, ← φ.comapComm,
      ← Hom.app_inf, h.of_single, Hom.app_bot]

def pair2 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ :=
  Γ.comap2 (selectionMatrix R (Sum.elim (fun _ => a) fun _ => b))

theorem IsGraph.mem_pair_iff {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) {a b : μ} {x} :
    x ∈ (pair2 Γ a b).1 ↔ x b = f (x a) := by
  unfold pair2
  exact Sub.mem_comap_reindex.trans (h _)

theorem app_pair (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (pair2 Γ a b) = pair2 (φ.app _ Γ) a b :=
  φ.comapComm _ _

def scalarGraph (M : SubmoduleModel.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.comap2 (selectionMatrix R Sum.inr - r • selectionMatrix R Sum.inl) (⊥ : M.Sub Unit)

theorem isGraph_scalarGraph (r : R) : IsGraph (scalarGraph M r) (algebraMap R (Module.End R M.W) r) := by
  intro x
  rw [scalarGraph, Sub.mem_comap2, Sub.val_bot2, Submodule.mem_bot, arithmeticAction_sub_apply, arithmeticAction_smul_apply, arithmeticAction_selection_apply,
    arithmeticAction_selection_apply, sub_eq_zero, funext_iff, Module.algebraMap_end_apply]
  exact ⟨fun h => h (), fun h u => by cases u; exact h⟩

theorem app_scalarGraph (φ : M.Hom N) (r : R) : φ.app _ (scalarGraph M r) = scalarGraph N r := by
  unfold scalarGraph
  rw [φ.comapComm, Hom.app_bot]

def graphMul (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair2 Δ (0 : Fin 3) 1 ⊓ pair2 Γ 1 2).map (selectionMatrix R (Sum.elim (fun _ => 0) fun _ => 2))

theorem IsGraph.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsGraph Γ f)
    (hg : IsGraph Δ g) : IsGraph (graphMul Γ Δ) (f * g) := by
  intro x
  simp only [graphMul, Sub.mem_map_reindex, Sub.val_inf, Submodule.mem_inf, hg.mem_pair_iff, hf.mem_pair_iff]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [h1, h2]
  · refine fun hx => ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], by simp [hx], ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp

theorem app_graphMul (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (graphMul Γ Δ) = graphMul (φ.app _ Γ) (φ.app _ Δ) := by
  unfold graphMul
  rw [φ.mapComm, Hom.app_inf, app_pair, app_pair]

def graphAdd (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair2 Γ (0 : Fin 3) 1 ⊓ pair2 Δ 0 2).map
    (Matrix.fromRows (selectionMatrix R fun _ => 0) (selectionMatrix R (fun _ => 1) + selectionMatrix R fun _ => 2))

theorem IsGraph.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsGraph Γ f)
    (hg : IsGraph Δ g) : IsGraph (graphAdd Γ Δ) (f + g) := by
  intro x
  simp only [graphAdd, Sub.mem_map2, Sub.val_inf, Submodule.mem_inf, hf.mem_pair_iff, hg.mem_pair_iff]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [arithmeticAction_fromRows, arithmeticAction_add_apply, h1, h2]
  · refine fun hx => ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], by simp, ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp [arithmeticAction_fromRows, arithmeticAction_add_apply, hx]

theorem app_graphAdd (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (graphAdd Γ Δ) = graphAdd (φ.app _ Γ) (φ.app _ Δ) := by
  unfold graphAdd
  rw [φ.mapComm, Hom.app_inf, app_pair, app_pair]

def graphImage (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ :=
  (G ⊓ A.comap2 (selectionMatrix R Sum.inl)).map (selectionMatrix R Sum.inr)
def graphPreimage (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι :=
  (G ⊓ B.comap2 (selectionMatrix R Sum.inr)).map (selectionMatrix R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem graphImage_eq_map (A : M.Sub ι) : (graphImage G A).1 = A.1.map F := by
  ext y
  simp only [graphImage, Sub.mem_map_reindex, Submodule.mem_map, Sub.val_inf, Submodule.mem_inf,
    Sub.mem_comap_reindex]
  constructor
  · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
    exact ⟨_, hA, ((hG x).1 hx).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Sum.elim a (F a), ⟨(hG _).2 rfl, ha⟩, rfl⟩

theorem graphPreimage_eq_comap (B : M.Sub κ) : (graphPreimage G B).1 = B.1.comap F := by
  ext x
  simp only [graphPreimage, Sub.mem_map_reindex, Submodule.mem_comap, Sub.val_inf, Submodule.mem_inf,
    Sub.mem_comap_reindex]
  constructor
  · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
    exact (hG z).1 hz ▸ hB
  · exact fun hx => ⟨Sum.elim x (F x), ⟨(hG _).2 rfl, hx⟩, rfl⟩
end

theorem app_graphImage (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (graphImage G A) = graphImage (φ.app _ G) (φ.app ι A) := by
  unfold graphImage
  rw [φ.mapComm, Hom.app_inf, φ.comapComm]

theorem app_graphPreimage (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (graphPreimage G B) = graphPreimage (φ.app _ G) (φ.app κ B) := by
  unfold graphPreimage
  rw [φ.mapComm, Hom.app_inf, φ.comapComm]

def coordinateGraph (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => pair2 Γ (.inl i) (.inr i)

theorem IsGraph.mem_coordinateGraph_iff {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (x) :
    x ∈ (coordinateGraph ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  rw [coordinateGraph, Sub.val_finset_inf, Submodule.mem_finsetInf, funext_iff]
  simp only [Finset.mem_univ, true_implies, h.mem_pair_iff]
  rfl

theorem app_coordinateGraph (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (coordinateGraph ι Γ) = coordinateGraph ι (φ.app _ Γ) := by
  unfold coordinateGraph
  rw [Hom.app_finset_inf]
  simp only [app_pair]

def matrixGraph (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => pair2 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (selectionMatrix R Sum.inl) (Matrix.fromCols 0 (selectionMatrix R Prod.fst).transpose))

private theorem selection_transpose_apply (w : κ × ι → M.W) (k : κ) :
    act2 M.W (selectionMatrix R (Prod.fst : κ × ι → κ)).transpose w k = ∑ i, w (k, i) := by
  classical
  simp [arithmeticAction_apply, Fintype.sum_prod_type_right, Matrix.transpose_apply, selectionMatrix]

theorem mem_matrixGraph_iff {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, IsGraph (Γ k i) (f k i)) (x) :
    x ∈ (matrixGraph Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have hmem : ∀ z : ι ⊕ κ × ι → M.W, z ∈ (Finset.univ.inf fun p : κ × ι =>
      pair2 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).1 ↔
      ∀ p : κ × ι, z (.inr p) = f p.1 p.2 (z (.inl p.2)) := by
    intro z
    simp only [Sub.val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, true_implies]
    exact forall_congr' fun p => (h p.1 p.2).mem_pair_iff
  have hact : ∀ z : ι ⊕ κ × ι → M.W, act2 M.W (Matrix.fromRows (selectionMatrix R Sum.inl)
      (Matrix.fromCols 0 (selectionMatrix R Prod.fst).transpose)) z =
      Sum.elim (fun i => z (.inl i)) fun k => ∑ i, z (.inr (k, i)) := by
    intro z
    rw [arithmeticAction_fromRows, arithmeticAction_fromCols, arithmeticAction_selection_apply, arithmeticAction_zero_apply, zero_add]
    congr 1
    funext k
    exact selection_transpose_apply _ k
  rw [matrixGraph, Sub.mem_map2]
  simp only [hmem, hact]
  constructor
  · rintro ⟨z, hz, rfl⟩ k
    simp [hz]
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun p => rfl, ?_⟩
    ext (i | k)
    · rfl
    · simp [hx k]

theorem exists_projection_graph_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    IsGraph Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) :=
    A.comap2 (selectionMatrix R Sum.inr) ⊓ B.comap2 (selectionMatrix R Sum.inl - selectionMatrix R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x => by
    simp only [Γ, Sub.val_inf, Submodule.mem_inf, Sub.mem_comap2, arithmeticAction_sub_apply, arithmeticAction_selection_apply]
  have hinf : A.1 ⊓ B.1 = ⊥ := by rw [← Sub.val_inf, h.inf_eq_bot, Sub.val_bot2]
  have hsup : A.1 ⊔ B.1 = ⊤ := by rw [← Sub.val_sup, h.sup_eq_top, Sub.val_top]
  have total : Γ.map (selectionMatrix R Sum.inl) = ⊤ := by
    refine Sub.ext fun w => iff_of_true ?_ (by simp)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ A.1 ⊔ B.1)
    exact Sub.mem_map_reindex.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥ = ⊥ := by
    refine Sub.ext fun x => ?_
    simp only [Sub.val_inf, Submodule.mem_inf, Sub.mem_comap_reindex, mem, Sub.val_bot2,
      Submodule.mem_bot]
    refine ⟨fun ⟨⟨ha, hb⟩, h0⟩ => ?_, fun hx => by simp [hx]⟩
    rw [h0, zero_sub, neg_mem_iff] at hb
    have h2 : x ∘ Sum.inr ∈ A.1 ⊓ B.1 := ⟨ha, hb⟩
    rw [hinf, Submodule.mem_bot] at h2
    ext (⟨⟩ | ⟨⟩)
    exacts [congrFun h0 (), congrFun h2 ()]
  obtain ⟨e, he⟩ := exists_graph_of_total_single total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end AuxiliaryTheory.LinearGraph
