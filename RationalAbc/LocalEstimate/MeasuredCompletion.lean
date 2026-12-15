import RationalAbc.LocalEstimate.GeometryLattices

/-!
# Realizing a compatible order and completing a measured system

In P.M76425, read `MeasuredSystem.exists_dense_strict_extension` first.
For each finite power, the morphism preserves relative length and its
image is dense in the symmetric extended distance. The target bundles
strictness and completeness in `StrictMeasuredSystem`. In the source,
distinct subspaces can have distance zero, so injectivity is unnecessary.

The proof uses two constructions.

* P.M72098 through P.M93497 realize a compatible preorder by a surjective
  morphism. A finite collection of generators packages linear constraints
  on formal coordinates. Eliminating generators with maximal depth proves
  that the construction reflects the original preorder.
* P.M71159 through P.M68011 supply the metric argument. Take the diagonal
  in a constant ultraproduct along an ultrafilter extending the tail filter.
  Its image closure is complete. Then apply the preorder construction to
  the relation of zero relative length to obtain a strict quotient.

P.M76425 also gives a unique extension theorem for a second morphism
whose relative lengths are a single nonnegative multiple of the first.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M72098
section
namespace LinearSystems.OrderRealization
open SubmoduleModel Function Set
universe u v

variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem enumerate_finite_set {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem factor_through_of_range_subset {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem common_injective_enumeration (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := enumerate_finite_set ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := factor_through_of_range_subset (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := factor_through_of_range_subset (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem map_comap_selection_of_injective {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.comap2 (selectionMatrix R f)).map (selectionMatrix R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_reindex.1 h
    exact Sub.mem_comap_reindex.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.mem_map_reindex.2 ⟨_, Sub.mem_comap_reindex.2 (e.symm ▸ h), e⟩

theorem project_comap_sumMap (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.comap2 (selectionMatrix R (Sum.map f id))).map (selectionMatrix R Sum.inl) = (T.map (selectionMatrix R Sum.inl)).comap2 (selectionMatrix R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_reindex.1 h
    exact Sub.mem_comap_reindex.2 (Sub.mem_map_reindex.2 ⟨_, Sub.mem_comap_reindex.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.mem_map_reindex.1 (Sub.mem_comap_reindex.1 h)
    refine Sub.mem_map_reindex.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.mem_comap_reindex.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem compatibleOrder_inf (c : M.CompatibleOrder) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem mem_pull {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem pull_comp (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.comap2 (selectionMatrix R f)) :=
  Submodule.ext fun _ => by rw [mem_pull, mem_pull, Sub.mem_comap_reindex]; rfl

theorem pull_inf (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem le_of_pull_le_pull {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := mem_pull.1 (h (mem_pull.2 (e.symm ▸ hy)))
  rwa [e] at this

def SupportedOn (M : SubmoduleModel.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem supportedOn_pull {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : SupportedOn M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem SupportedOn.mono {s t : Set X} {A} (h : SupportedOn M s A) (hst : s ⊆ t) : SupportedOn M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact supportedOn_pull (hx.trans hst) S

theorem supportedOn_top (s : Set X) : SupportedOn M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem SupportedOn.inf {s : Set X} {A B} (hA : SupportedOn M s A) (hB : SupportedOn M s B) : SupportedOn M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.blockSum T, by simp [hx, hy], rfl⟩

theorem supportedOn_finset_inf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, SupportedOn M s (A j)) : SupportedOn M s (G.inf A) :=
  Finset.inf_induction (supportedOn_top s) (fun _ a _ b => a.inf b) h

def Le (c : M.CompatibleOrder) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.CompatibleOrder} {A B C : Submodule R (X → M.W)}

theorem le_pull_of_compatible (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.of_le_left (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.of_le_right (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem SupportedOn.le_self {s : Set X} (h : SupportedOn M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact le_pull_of_compatible x (c.of_le le_rfl)

theorem rel_le_top : Le c A ⊤ := (supportedOn_top univ).le_self.of_le_left le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := common_injective_enumeration x y
  simp only [pull_comp] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (le_of_pull_le_pull hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.inf (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := common_injective_enumeration x y
  simp only [pull_comp] at h₁ h₃ h₁' h₃'
  exact ((le_pull_of_compatible w (compatibleOrder_inf c (c.comap _ h₂) (c.comap _ h₂'))).of_le_left (le_inf h₁ h₁')).of_le_right
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := common_injective_enumeration z y
  simp only [pull_comp] at h₁ h₃
  have h := c.trans (c.of_le (le_of_pull_le_pull hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (le_of_pull_le_pull hw h₃)))
  simpa only [map_comap_selection_of_injective hz.of_comp] using c.map (selectionMatrix R f) h

theorem Le.elim {s : Set X} (hC : SupportedOn M s C) (hA : SupportedOn M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (hFresh : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (selectionMatrix R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := enumerate_finite_set (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := factor_through_of_range_subset (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := factor_through_of_range_subset (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := factor_through_of_range_subset (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => hFresh j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.comap2 (selectionMatrix R Sum.inl)) := fun S =>
    pull_comp (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [pull_comp] at h ⊢
  rw [e₁, e₁, ← pull_inf] at h
  have h' := c.map (selectionMatrix R Sum.inl) (h.congr hwy)
  rw [map_comap_selection_of_injective Sum.inl_injective, inf_comm, Sub.map_inf_comap, project_comap_sumMap, inf_comm] at h'
  exact le_pull_of_compatible w h'

def ev (M : SubmoduleModel.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem ev_apply {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def basisVectors (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem ev_basisVectors {α : Type} (x : α → X) (ω : X → M.W) : ev M (basisVectors R x) ω = ω ∘ x := by
  funext i; simp [ev_apply, basisVectors]

theorem ev_matrixAction (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (matrixAction (X →₀ R) t v) ω = matrixAction M.W t (ev M v ω) := by
  funext k; simp [ev_apply, matrixAction_apply]

theorem ev_add {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [ev_apply]

theorem ev_sub {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [ev_apply]

theorem ev_smul {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [ev_apply]

theorem ev_zero {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [ev_apply]

theorem exists_matrix_basisVectors (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = matrixAction (X →₀ R) V (basisVectors R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := enumerate_finite_set (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [matrixAction_apply, basisVectors, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def evalPreimage {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem mem_evalPreimage {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ evalPreimage v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem evalPreimage_basisVectors {α : Type} (x : α → X) (S : M.Sub α) : evalPreimage (basisVectors R x) S = pull x S :=
  Submodule.ext fun ω => by rw [mem_evalPreimage, ev_basisVectors, mem_pull]

theorem evalPreimage_matrixAction (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    evalPreimage (matrixAction (X →₀ R) t v) S = evalPreimage v (S.comap2 t) :=
  Submodule.ext fun ω => by rw [mem_evalPreimage, ev_matrixAction, mem_evalPreimage, Sub.mem_comap2]

theorem le_evalPreimage (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (evalPreimage v S) (evalPreimage v T) := by
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_basisVectors v
  rw [evalPreimage_matrixAction, evalPreimage_matrixAction, evalPreimage_basisVectors, evalPreimage_basisVectors]
  exact le_pull_of_compatible x (c.comap V h)

end LinearSystems.OrderRealization
end

-- Project 11 · P.M11853
section
namespace LinearSystems.OrderRealization
open SubmoduleModel Function Set
universe u

variable {R : Type} [CommRing R]

inductive FormalCoordinate (M : SubmoduleModel.{u} R) : Type u
  | output (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → FormalCoordinate M) (j : Fin m) : FormalCoordinate M

structure Generator (M : SubmoduleModel.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → FormalCoordinate M

variable {M : SubmoduleModel.{u} R}

def FormalCoordinate.depth : FormalCoordinate M → ℕ
  | .output _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def FormalCoordinate.generator : FormalCoordinate M → Generator M
  | .output n m T x _ => ⟨n, m, T, x⟩

namespace Generator
variable (g : Generator M)

def output (j : Fin g.m) : FormalCoordinate M := .output g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

def constraint : Submodule R (FormalCoordinate M → M.W) := pull (Sum.elim g.x g.output) g.T

def pre : Submodule R (FormalCoordinate M → M.W) := pull g.x (g.T.map (selectionMatrix R Sum.inl))

@[simp] theorem generator_output (j : Fin g.m) : (g.output j).generator = g := rfl

theorem output_injective : Injective g.output := fun _ _ h => by simpa [output] using h

theorem input_depth_lt (i : Fin g.n) : (g.x i).generator.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).generator.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def outsideOutputs : Set (FormalCoordinate M) := {a | a.generator ≠ g}

variable {g} {h : Generator M}

theorem range_subset_outsideOutputs (hd : h.depth ≤ g.depth) : range h.x ⊆ g.outsideOutputs := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.input_depth_lt i) (not_lt.2 hd)

theorem supportedOn_constraint (hd : h.depth ≤ g.depth) (hOther : h ≠ g) : SupportedOn M g.outsideOutputs h.constraint :=
  supportedOn_pull (by rw [Sum.range_eq]; exact union_subset (range_subset_outsideOutputs hd) (range_subset_iff.2 fun _ => hOther)) _

end Generator

variable (c : M.CompatibleOrder)

def conj (G : Finset (Generator M)) : Submodule R (FormalCoordinate M → M.W) := G.inf Generator.constraint

theorem conj_antitone {G H : Finset (Generator M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def Admissible (G : Finset (Generator M)) : Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (Generator M)} {A B : Submodule R (FormalCoordinate M → M.W)}

theorem Admissible.union [DecidableEq (Generator M)] (hG : Admissible c G) (hH : Admissible c H) : Admissible c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).of_le_left (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).of_le_left (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem Admissible.insert [DecidableEq (Generator M)] (hG : Admissible c G) {g : Generator M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : Admissible c (insert g G) := by
  intro h hh
  refine Le.of_le_left ?_ (conj_antitone (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem Admissible.restrict (hG : Admissible c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : Admissible c H := by
  refine fun h hh => (hG h (hHG hh)).of_le_left (conj_antitone fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem Admissible.erase_maximal [DecidableEq (Generator M)] (hG : Admissible c G) {g : Generator M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : SupportedOn M g.outsideOutputs A) (h : Le c (conj G) A) : Le c (conj (G.erase g)) A := by
  have hC : SupportedOn M g.outsideOutputs (conj (G.erase g)) := supportedOn_finset_inf _ fun h hh =>
    Generator.supportedOn_constraint (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.constraint := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).of_le_left <| conj_antitone fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (Generator.range_subset_outsideOutputs le_rfl) g.output_injective (fun j h => h rfl) (e ▸ h)
  exact (hC.le_self.inf hpre).trans key

theorem Admissible.eliminate_outputs (hG : Admissible c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → SupportedOn M g.outsideOutputs A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | hNonempty
    · exact h.of_le_left (conj_antitone (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image Generator.depth hNonempty
      obtain ⟨hg, hgNotMem⟩ := Finset.mem_sdiff.1 hg
      have hMaxDepth : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases hkMem : k ∈ H
        · exact hd g hg hgNotMem k hkMem
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, hkMem⟩)
      have hsub := Finset.erase_subset g G
      have hErase : Admissible c (G.erase g) := hG.restrict hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun hOther => hn (Finset.mem_erase.2 ⟨hOther, hk⟩)
        exact hMaxDepth l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) hErase (Finset.subset_erase.2 ⟨hHG, hgNotMem⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.erase_maximal hg hMaxDepth (hA g hg hgNotMem) h)

def Derivable (c : M.CompatibleOrder) (A : Submodule R (FormalCoordinate M → M.W)) : Prop := ∃ G, Admissible c G ∧ Le c (conj G) A

theorem derivable_top : Derivable c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), rel_le_top⟩

theorem Derivable.of_implication (h : Derivable c A) (hAB : Le c A B) : Derivable c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem Derivable.mono (h : Derivable c A) (hAB : A ≤ B) : Derivable c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.of_le_right hAB⟩

theorem Derivable.inf (hA : Derivable c A) (hB : Derivable c B) : Derivable c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.union hH, (hA.of_le_left (conj_antitone Finset.subset_union_left)).inf
    (hB.of_le_left (conj_antitone Finset.subset_union_right))⟩

theorem conj_le_constraint {g : Generator M} (hg : g ∈ G) : Le c (conj G) g.constraint :=
  (supportedOn_pull (subset_univ _) g.T).le_self.of_le_left (Finset.inf_le hg)

theorem Derivable.constraint {g : Generator M} (h : Derivable c g.pre) : Derivable c g.constraint := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.insert (hG.eliminate_outputs (Finset.filter_subset _ _) ?_ ?_ h),
    conj_le_constraint (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have hNotLower : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 hNotLower)
  · intro k hk hn
    exact supportedOn_pull (Generator.range_subset_outsideOutputs (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem Derivable.consequence_of_nullary {g : Generator M} (hg : g.n = 0) (hA : SupportedOn M (range g.output) A) (h : Derivable c A) : Le c g.constraint A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [Generator.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [Generator.pre, mem_pull, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : Admissible c (insert g G) := hG.insert (hpre ▸ rel_le_top)
  have key := hG'.eliminate_outputs (H := {g}) (by simp) (by simp [hd]) ?_ (h.of_le_left (conj_antitone (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end LinearSystems.OrderRealization
end

-- Project 11 · P.M12098
section
namespace LinearSystems.OrderRealization
open SubmoduleModel Function
universe u

variable {R : Type} [CommRing R]

structure Presentation (M : SubmoduleModel.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  psi_inf : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  psi_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.comap2 t) = (ψ B).comap (matrixAction F t)
  psi_map_le_sup_bot : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (matrixAction F t) ⊔ ψ (⊥ : M.Sub κ)

namespace Presentation
variable {M : SubmoduleModel.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : Presentation M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem psi_mono {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.psi_inf, inf_eq_left.2 h]

theorem psi_top : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.comap_zero (κ := ι) ⊥, P.psi_comap, matrixAction_zero, Submodule.comap_zero]

def nullSpace : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem mem_psi_bot {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.nullSpace := by
  rw [← Sub.pow_bot, Sub.pow_eq_finset_inf_comap,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.psi_inf P.psi_top, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.psi_comap, Submodule.mem_comap, matrixAction_selection_apply]
  rfl

abbrev W : Type u := F ⧸ P.nullSpace

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.nullSpace.mkQ.compLeft α

theorem quotient_surjective (α : Type) : Surjective (P.q α) := fun w => by
  choose v hWitness using fun i => P.nullSpace.mkQ_surjective (w i)
  exact ⟨v, funext hWitness⟩

theorem ker_quotient : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [mem_psi_bot, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem quotient_matrixAction (t : Matrix κ ι R) (v : ι → F) : P.q κ (matrixAction F t v) = matrixAction P.W t (P.q ι v) := by
  funext k
  change P.nullSpace.mkQ (matrixAction F t v k) = _
  simp only [matrixAction_apply, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_quotient_phi (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, ker_quotient, sup_eq_left.2 (P.psi_mono bot_le)]

theorem quotient_mem_phi {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comap_quotient_phi, Submodule.mem_comap]

theorem phi_le_iff {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comap_quotient_phi]

theorem phi_bot : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← ker_quotient, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem phi_top : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, psi_top, Submodule.map_top, LinearMap.range_eq_top.2 (P.quotient_surjective ι)]

theorem phi_inf (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.quotient_surjective ι w
  simp only [Submodule.mem_inf, quotient_mem_phi, P.psi_inf]

theorem phi_comap (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.comap2 t) = (P.φ B).comap (matrixAction P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.quotient_surjective ι w
  simp only [Submodule.mem_comap, ← quotient_matrixAction, quotient_mem_phi, P.psi_comap]

theorem phi_map (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (matrixAction P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hWitness, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.psi_map_le_sup_bot t A hWitness)
    rw [← ker_quotient, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.quotient_mem_phi.2 ha, by rw [map_add, hz, add_zero, quotient_matrixAction]⟩
  · rw [Submodule.map_le_iff_le_comap, ← phi_comap, phi_le_iff]
    exact P.psi_mono (Sub.map_le_iff_le_comap2.1 le_rfl)

theorem _root_.RationalAbcReading.LocalGeometry.LinearSystems.OrderRealization.sup_eq_map_blockSum {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (blockSum A B).map (matrixAction W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, matrixAction_fromCols, matrixAction_one_apply, mem_blockSum]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem phi_sup (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.blockSum B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (sup_eq_map_blockSum A.1 B.1)
  rw [e, phi_map, Sub.prod_eq_inf_comap, phi_inf, phi_comap, phi_comap, sup_eq_map_blockSum, matrixAction_selection, matrixAction_selection, blockSum]

theorem range_isSubmoduleSystem : IsSubmoduleSystem R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.phi_bot⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.phi_inf A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.phi_sup A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.phi_map t A⟩
  comap_mem := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.comap2 t, P.phi_comap t B⟩

def quotientModel : SubmoduleModel.{u} R := SubmoduleModel.ofLaws P.W _ P.range_isSubmoduleSystem

def hom : M.Hom P.quotientModel where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.phi_sup A B)
      map_inf' A B := Subtype.ext (P.phi_inf A B)
      map_top' := Subtype.ext P.phi_top
      map_bot' := Subtype.ext P.phi_bot }
  mapComm t A := Subtype.ext (P.phi_map t A)
  comapComm t B := Subtype.ext (P.phi_comap t B)

theorem hom_surjective : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem hom_le_iff {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.phi_le_iff

end Presentation
end LinearSystems.OrderRealization
end

-- Project 11 · P.M16174
section
namespace LinearSystems.OrderRealization
open SubmoduleModel Function Set
universe u

variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {c : M.CompatibleOrder} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_generator_for {n : ℕ} (x : Fin n → FormalCoordinate M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : Generator M) (y : ι → FormalCoordinate M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.output ∧ g.constraint = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (selectionMatrix R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : Generator M := ⟨n, Fintype.card ι, T.comap2 (selectionMatrix R (Sum.map id e)), x⟩
  refine ⟨g, g.output ∘ e, rfl, g.output_injective.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [Generator.constraint, ← pull_comp, Sum.elim_comp_map]
    rfl
  · have h := map_comap_selection_of_injective (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (selectionMatrix R Sum.inl)) h, Sub.map_map, selection_mul_selection]
    rfl

def forcedVectors (c : M.CompatibleOrder) {α : Type} (S : M.Sub α) : Submodule R (α → FormalCoordinate M →₀ R) where
  carrier := {v | Derivable c (evalPreimage v S)}
  zero_mem' := derivable_top.mono fun ω _ => mem_evalPreimage.2 (by rw [ev_zero]; exact zero_mem _)
  add_mem' h h' := (Derivable.inf h h').mono fun ω hω => mem_evalPreimage.2 (by rw [ev_add]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := Derivable.mono h fun ω hω => mem_evalPreimage.2 (by rw [ev_smul]; exact S.1.smul_mem r hω)

theorem mem_forcedVectors {α : Type} {S : M.Sub α} {v : α → FormalCoordinate M →₀ R} : v ∈ forcedVectors c S ↔ Derivable c (evalPreimage v S) := Iff.rfl

theorem forcedVectors_inf (A B : M.Sub ι) : forcedVectors c (A ⊓ B) = forcedVectors c A ⊓ forcedVectors c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨Derivable.mono h fun _ hω => hω.1, Derivable.mono h fun _ hω => hω.2⟩, fun h => Derivable.inf h.1 h.2⟩

theorem forcedVectors_comap (t : Matrix κ ι R) (B : M.Sub κ) :
    forcedVectors c (B.comap2 t) = (forcedVectors c B).comap (matrixAction (FormalCoordinate M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, mem_forcedVectors, mem_forcedVectors, evalPreimage_matrixAction]

theorem forcedVectors_map_le_sup_bot (t : Matrix κ ι R) (A : M.Sub ι) :
    forcedVectors c (A.map t) ≤ (forcedVectors c A).map (matrixAction (FormalCoordinate M →₀ R) t) ⊔ forcedVectors c (⊥ : M.Sub κ) := by
  intro v hWitness
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_basisVectors v
  let T : M.Sub (Fin n ⊕ ι) := A.comap2 (selectionMatrix R Sum.inr) ⊓ (⊥ : M.Sub κ).comap2 (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ matrixAction M.W V (a ∘ Sum.inl) - matrixAction M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.mem_comap_reindex ?_
    rw [SetLike.mem_coe, Sub.mem_comap2, matrixAction_fromCols, matrixAction_neg_apply, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, hConstraint, hpre⟩ := exists_generator_for x T
  have hg : Derivable c g.pre := Derivable.mono hWitness fun ω hω => by
    rw [mem_evalPreimage, ev_matrixAction, ev_basisVectors] at hω
    obtain ⟨b, hb, e⟩ := Sub.mem_map2.1 hω
    rw [hpre, mem_pull]
    exact Sub.mem_map_reindex.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := hConstraint ▸ hg.constraint
  refine Submodule.mem_sup.2 ⟨_, ⟨basisVectors R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [evalPreimage_basisVectors]
    exact ((hT _).1 hω).1
  · rw [mem_evalPreimage, ev_sub, ev_matrixAction, ev_matrixAction, ev_basisVectors, ev_basisVectors]
    exact ((hT _).1 hω).2

def canonicalPresentation (c : M.CompatibleOrder) : Presentation M (FormalCoordinate M →₀ R) where
  ψ := forcedVectors c
  psi_inf := forcedVectors_inf
  psi_comap := forcedVectors_comap
  psi_map_le_sup_bot := forcedVectors_map_le_sup_bot

theorem forcedVectors_le_iff {A B : M.Sub ι} : forcedVectors c A ≤ forcedVectors c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v hWitness => Derivable.of_implication hWitness (le_evalPreimage v h)⟩
  obtain ⟨g, y, hn, hy, hyg, hConstraint, hpre⟩ := exists_generator_for (M := M) Fin.elim0 (A.comap2 (selectionMatrix R Sum.inr))
  have hPullEq : g.constraint = pull y A := by rw [hConstraint, ← pull_comp, Sum.elim_comp_inr]
  have hg : Derivable c g.pre := derivable_top.mono fun ω _ => by
    rw [hpre, mem_pull, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : basisVectors R y ∈ forcedVectors c A := by rw [mem_forcedVectors, evalPreimage_basisVectors, ← hPullEq]; exact hg.constraint
  have hB : Derivable c (pull y B) := evalPreimage_basisVectors y B ▸ mem_forcedVectors.1 (h hA)
  exact (hPullEq ▸ hB.consequence_of_nullary hn (supportedOn_pull hyg B)).congr hy

theorem exists_surjective_hom (M : SubmoduleModel.{u} R) (c : M.CompatibleOrder) : ∃ (N : SubmoduleModel.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(canonicalPresentation c).quotientModel, (canonicalPresentation c).hom, fun _ _ => (canonicalPresentation c).hom_surjective,
    fun _ _ _ _ => (canonicalPresentation c).hom_le_iff.trans forcedVectors_le_iff⟩

end LinearSystems.OrderRealization
end

-- Project 11 · P.M93497
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R]
theorem exists_surjective_hom (M : SubmoduleModel.{u} R) (c : M.CompatibleOrder) : ∃ (N : SubmoduleModel.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B := OrderRealization.exists_surjective_hom M c
end SubmoduleModel

end LinearSystems
end

-- Project 11 · P.M71159
section
open Filter Topology
open scoped ENNReal
namespace LinearSystems.MeasuredSystem2
universe u

variable {R : Type} [CommRing R] {M : MeasuredSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem distance_triangle (A B C : M.toSubmoduleModel.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (rel_triangle M A B C) (rel_triangle M C B A)

scoped instance instRelPseudoEMetricSpace : PseudoEMetricSpace (M.toSubmoduleModel.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [rel_self, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := distance_triangle

theorem edist_eq_rel_add (A B : M.toSubmoduleModel.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem rel_le_edist (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem rel_le_edist_swap (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_rel {α : Type*} {l : Filter α} {A : α → M.toSubmoduleModel.Sub ι} {B : M.toSubmoduleModel.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, edist_eq_rel_add]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem cauchySeq_iff_rel {A : ℕ → M.toSubmoduleModel.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  refine ⟨fun h ε hε => (h ε hε).imp fun k hk m hm n hn => (rel_le_edist _ _).trans (hk m hm n hn).le,
    fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  obtain ⟨k, hk⟩ := h (δ / 2) (ENNReal.half_pos h₀.ne')
  refine ⟨k, fun m hm n hn => lt_of_le_of_lt ?_ h₁⟩
  rw [← ENNReal.add_halves δ]
  exact add_le_add (hk m hm n hn) (hk n hn m hm)

theorem limit_unique_strict {N : StrictMeasuredSystem.{u} R} {α : Type*} {l : Filter α} [l.NeBot] {A : α → N.toSubmoduleModel.Sub ι}
    {B C : N.toSubmoduleModel.Sub ι} (hB : Tendsto A l (𝓝 B)) (hC : Tendsto A l (𝓝 C)) : B = C := by
  have h : edist B C = 0 := (tendsto_nhds_unique_inseparable hB hC).edist_eq_zero
  exact le_antisymm (N.strict (add_eq_zero.1 h).1) (N.strict (add_eq_zero.1 h).2)

theorem continuous_rel : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (rel_triangle M _ q.1 _).trans (add_le_add le_rfl (rel_triangle M _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((rel_le_edist _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((rel_le_edist_swap _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuous_of_rel_le {f : M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuous_uncurry_of_rel_le_add {f : M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub ι}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubmoduleModel.Sub ι} {S S' : M.toSubmoduleModel.Sub ι} {B : α → M.toSubmoduleModel.Sub κ}
  {T : M.toSubmoduleModel.Sub κ}
theorem tendsto_rel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_rel.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_matrixImage (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_of_rel_le (rel_map_le M t)).tendsto S).comp h
theorem tendsto_matrixPreimage (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).comap2 t) l (𝓝 (T.comap2 t)) :=
  ((continuous_of_rel_le (rel_comap_le M t)).tendsto T).comp h
theorem tendsto_meet (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using
    ((continuous_uncurry_of_rel_le_add (rel_inf_le_add M)).tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_join (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  simpa only [Function.comp_def] using
    ((continuous_uncurry_of_rel_le_add (rel_sup_le_add M)).tendsto (S, S')).comp (h.prodMk_nhds h')
end Tendsto

private theorem exists_tail_upper_bounds (hM : M.Complete) (u : ℕ → M.toSubmoduleModel.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.toSubmoduleModel.Sub ι, ∀ n, (∀ k, M.rel (u (k + n)) (D n) = 0) ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have run : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤
      ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := fun n k => by
    induction k with
    | zero => simpa using rel_self M _
    | succ k ih =>
      rw [Finset.sum_range_succ_comm]
      refine (rel_triangle M _ (partialSups (fun j => u (j + n)) k) _).trans (add_le_add ?_ ih)
      rw [partialSups_add_one, sup_comm, rel_sup_left, Nat.add_right_comm]
      exact rel_anti_right M _ (le_partialSups (fun j => u (j + n)) k)
  have hb : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) :=
    fun n k => (run n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => hM.up (partialSups fun j => u (j + n)) (partialSups _).monotone
    (ne_top_of_le_ne_top (hfin n) (iSup_le fun k => by simpa using hb n k))
  refine ⟨D, fun n => ⟨fun k => le_zero_iff.1 ?_, ?_⟩⟩
  · exact (rel_mono_left M (le_partialSups (fun j => u (j + n)) k) _).trans (hD n k).le
  · refine ge_of_tendsto' (by simpa using (hlim n).add_const _) fun k =>
      (rel_triangle M _ _ _).trans (add_le_add le_rfl (hb n k))

private theorem exists_limit_of_tsum_edist_ne_top (hM : M.Complete) (u : ℕ → M.toSubmoduleModel.Sub ι)
    (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) : ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => rel_le_edist_swap _ _)
  obtain ⟨D, hD⟩ := exists_tail_upper_bounds hM u h'
  have hTailTendsto : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  let E : ℕ → M.toSubmoduleModel.Sub ι := fun n => (Finset.range (n + 1)).inf D
  have hE : Antitone E := fun m n hmn => Finset.inf_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  have hELeD : ∀ n, E n ≤ D n := fun n => Finset.inf_le (Finset.self_mem_range_succ n)
  have hRelZero : ∀ n, M.rel (u n) (E n) = 0 := fun n => by
    refine Finset.inf_induction (p := fun X => M.rel (u n) X = 0) (M.relative_zero le_top) (fun X hX Y hY => ?_)
      fun k hk => ?_
    · simpa [hX, hY] using rel_inf_le_add M (u n) X (u n) Y
    · simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)] using (hD k).1 (n - k)
  have hRelBound : ∀ n, M.rel (E 0) (E n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (rel_triangle M _ (u 0) _).trans (add_le_add ((rel_mono_left M (hELeD 0) _).trans (hD 0).2) ?_)
    refine (rel_triangle M _ (u n) _).trans ?_
    rw [hRelZero, add_zero]
    exact (rel_le_edist _ _).trans ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _))
  obtain ⟨F, hF, hlim⟩ := hM.down E hE (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le hRelBound))
  refine ⟨F, tendsto_iff_rel.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add hTailTendsto) (fun _ => zero_le) fun n => add_le_add ?_ ?_)⟩
  · simpa [hRelZero] using rel_triangle M (u n) (E n) F
  · simpa [hF] using (rel_triangle M F (E n) (u n)).trans (add_le_add le_rfl (rel_mono_left M (hELeD n) _))

theorem completeSpace_of_complete (hM : M.Complete) : CompleteSpace (M.toSubmoduleModel.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => exists_limit_of_tsum_edist_ne_top hM u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]

theorem exists_limit_of_cauchy (hM : M.Complete) {A : ℕ → M.toSubmoduleModel.Sub ι} (hA : CauchySeq A) : ∃ B, Tendsto A atTop (𝓝 B) :=
  have := completeSpace_of_complete (ι := ι) hM
  cauchySeq_tendsto_of_complete hA

private theorem exists_near_upper_bound {a : ℕ → ℝ≥0∞} (h : (⨆ n, a n) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ m, a m ≤ ε + a k := by
  obtain ⟨k, hk⟩ : ∃ k, ⨆ n, a n < a k + ε := by
    by_contra! hcon
    have := iSup_le hcon
    rw [← ENNReal.iSup_add] at this
    exact (ENNReal.lt_add_right h hε.ne').not_ge this
  exact ⟨k, fun m => (le_iSup a m).trans (hk.le.trans_eq (add_comm _ _))⟩

theorem cauchySeq_of_monotone {A : ℕ → M.toSubmoduleModel.Sub ι} (hA : Monotone A) (h : (⨆ n, M.rel (A n) (A 0)) ≠ ∞) :
    CauchySeq A := by
  refine cauchySeq_iff_rel.2 fun ε hε => (exists_near_upper_bound h hε).imp fun k hk m hm n hn => ?_
  refine (rel_anti_right M _ (hA hn)).trans ?_
  have fin : M.rel (A k) (A 0) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  rw [← ENNReal.add_le_add_iff_right fin, ← M.rel_add (hA k.zero_le) (hA hm)]
  exact hk m

theorem cauchySeq_of_antitone {A : ℕ → M.toSubmoduleModel.Sub ι} (hA : Antitone A) (h : (⨆ n, M.rel (A 0) (A n)) ≠ ∞) :
    CauchySeq A := by
  refine cauchySeq_iff_rel.2 fun ε hε => (exists_near_upper_bound h hε).imp fun k hk m hm n hn => ?_
  refine (rel_mono_left M (hA hm) _).trans ?_
  have fin : M.rel (A 0) (A k) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  rw [← ENNReal.add_le_add_iff_left fin, ← M.rel_add (hA hn) (hA k.zero_le), add_comm]
  exact hk n

theorem complete_of_cauchySeq (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubmoduleModel.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.Complete where
  up A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (cauchySeq_of_monotone hA hb)
    refine ⟨B, fun n => ?_, by simpa [rel_self] using tendsto_rel (tendsto_const_nhds (x := B)) hB⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_rel (tendsto_const_nhds (x := A n)) hB) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.relative_zero (hA hm)
  down A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (cauchySeq_of_antitone hA hb)
    refine ⟨B, fun n => ?_, by simpa [rel_self] using tendsto_rel hB (tendsto_const_nhds (x := B))⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_rel hB (tendsto_const_nhds (x := A n))) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.relative_zero (hA hm)

end LinearSystems.MeasuredSystem2
end

-- Project 11 · P.M54279
section
open Filter Topology
open scoped NNReal ENNReal
namespace LinearSystems.MeasuredSystem2
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : MeasuredSystem.{u} R) : M.toSubmoduleModel.CompatibleOrder where
  le A B := M.rel A B = 0
  of_le := M.relative_zero
  trans {_ _ A B C} h h' := le_zero_iff.1 ((rel_triangle M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((rel_inf_le M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((rel_sup_le M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((rel_map_le M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((rel_comap_le M t _ _).trans h.le)

theorem rel_le_of_zero {M : MeasuredSystem.{u} R} {A A' B B' : M.toSubmoduleModel.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle M A A' B).trans (add_le_add le_rfl (rel_triangle M A' B' B))

theorem isMeasuredSystem_of_surjective {M : MeasuredSystem.{u} R} {N : SubmoduleModel.{u} R} (φ : M.toSubmoduleModel.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : IsMeasuredSystem N r where
  relative_zero {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.app_inf, hr, M.relative_zero inf_le_right]
  rel_inf_right_eq {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.app_inf, hr, hr, M.rel_inf_right_eq]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.app_inf, ← φ.app_inf, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.mapComm, ← φ.app_sup, ← φ.comapComm, hr, hr, M.rel_map]

theorem complete_of_surjective {M N : MeasuredSystem.{u} R} (hM : M.Complete) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.Complete :=
  complete_of_cauchySeq fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := exists_limit_of_cauchy hM (A := A) (by simpa only [cauchySeq_iff_rel, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [tendsto_iff_rel, ← hA, hr] using hB⟩

theorem exists_strict_quotient (M : MeasuredSystem.{u} R) (h : M.Complete) : ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toSubmoduleModel.exists_surjective_hom (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (rel_le_of_zero ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (rel_le_of_zero ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : MeasuredSystem.{u} R := .ofLaws N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (isMeasuredSystem_of_surjective φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, complete_of_surjective (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : SubmoduleModel.{u} R} {N : MeasuredSystem.{u} R} {P : StrictMeasuredSystem.{u} R} {φ : M.Hom N.toSubmoduleModel} {ψ : M.Hom P.toSubmoduleModel} {c : ℝ≥0}

theorem exists_seq_of_dense (hφ : ∀ B : N.toSubmoduleModel.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.toSubmoduleModel.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendsto_nnreal_mul {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem exists_image_limit (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toSubmoduleModel.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toSubmoduleModel.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have hImageCauchy : CauchySeq fun n => ψ.app ι (A₀ n) := cauchySeq_iff_rel.2 fun ε hε => by
    have lim := tendsto_nnreal_mul c (tendsto_rel (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [rel_self, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := exists_limit_of_cauchy P.complete hImageCauchy
  refine ⟨C, fun A hA => tendsto_iff_rel.2 ?_⟩
  have hAsymptotic : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, edist_eq_rel_add, h, ← mul_add, rel_self, add_zero, mul_zero] using tendsto_nnreal_mul c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [edist_eq_rel_add] using hAsymptotic.add (tendsto_iff_rel.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem exists_unique_dense_extension (hφ : ∀ ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleModel.Hom P.toSubmoduleModel, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => exists_seq_of_dense (hφ ι)
  choose f hf using fun ι [Fintype ι] B => exists_image_limit (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    limit_unique_strict (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toSubmoduleModel.Hom P.toSubmoduleModel :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine limit_unique_strict (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendsto_join hA hB)) ?_
            simpa using tendsto_join (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine limit_unique_strict (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendsto_meet hA hB)) ?_
            simpa using tendsto_meet (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      mapComm {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine limit_unique_strict (hf κ _ (fun n => (A n).map t) (by simpa only [φ.mapComm] using tendsto_matrixImage t hA)) ?_
        simp only [ψ.mapComm]
        exact tendsto_matrixImage t (hf ι X A hA)
      comapComm {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine limit_unique_strict (hf ι _ (fun n => (A n).comap2 t)
          (by simpa only [φ.comapComm] using tendsto_matrixPreimage t hA)) ?_
        simp only [ψ.comapComm]
        exact tendsto_matrixPreimage t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => SubmoduleModel.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendsto_rel (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendsto_nnreal_mul c (tendsto_rel hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine limit_unique_strict ?_ (hf ι X A hA)
    simpa only [tendsto_iff_rel, ← ext', scale, ← mul_add, mul_zero] using tendsto_nnreal_mul c (tendsto_iff_rel.1 hA)
end Extend

end LinearSystems.MeasuredSystem2
end

-- Project 11 · P.M68011
section
open Filter Topology
open scoped NNReal ENNReal
namespace LinearSystems.MeasuredSystem2
universe u
open SubmoduleModel

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def ultralimit (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_ultralimit (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (ultralimit 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem ultralimit_const (c : ℝ≥0∞) : ultralimit 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_ultralimit 𝒰 _) tendsto_const_nhds

theorem ultralimit_add (a b : I → ℝ≥0∞) : ultralimit 𝒰 (fun i => a i + b i) = ultralimit 𝒰 a + ultralimit 𝒰 b :=
  tendsto_nhds_unique (tendsto_ultralimit 𝒰 _) ((tendsto_ultralimit 𝒰 a).add (tendsto_ultralimit 𝒰 b))

variable (M : I → MeasuredSystem.{u} R)

def ultraRel {ι : Type} [Fintype ι] (X Y : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι) : ℝ≥0∞ :=
  ultralimit 𝒰 fun i => (M i).rel (piComponent X i) (piComponent Y i)

theorem ultraRel_piSub (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) :
    ultraRel 𝒰 M (piSub S) (piSub T) = ultralimit 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [ultraRel, piComponent_piSub, piComponent_piSub]

theorem ultraRel_laws : IsMeasuredSystem (SubmoduleModel.stack fun i => (M i).toSubmoduleModel) (ultraRel 𝒰 M) where
  relative_zero {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    simp only [ultraRel_piSub, fun i => (M i).relative_zero (piSub_le_iff.1 h i), ultralimit_const]
  rel_inf_right_eq X Y := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    simp only [← piSub_inf, ultraRel_piSub, Pi.inf_apply, MeasuredSystem.rel_inf_right_eq]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    obtain ⟨U, rfl⟩ := piSub_bijective.2 Z
    simp only [ultraRel_piSub, fun i => (M i).rel_add (piSub_le_iff.1 h i) (piSub_le_iff.1 h' i), ultralimit_add]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    simp only [← piSub_map, ← piSub_comap, ← piSub_sup, ultraRel_piSub, Pi.sup_apply, MeasuredSystem.rel_map]

def ultraproduct : MeasuredSystem.{u} R := .ofLaws _ (ultraRel 𝒰 M) (ultraRel_laws 𝒰 M)
end Ultra

section Closure
variable {M : SubmoduleModel.{u} R} {Q : MeasuredSystem.{u} R} (φ : M.Hom Q.toSubmoduleModel)

theorem pullback_laws : IsMeasuredSystem M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  relative_zero h := Q.relative_zero (φ.mono h)
  rel_inf_right_eq A B := by rw [φ.app_inf, Q.rel_inf_right_eq]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.app_sup, φ.mapComm, φ.comapComm, Q.rel_map]

def InImageClosure (X : Q.toSubmoduleModel.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def closureSubspaces (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], InImageClosure φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem mem_closureSubspaces [i : Fintype ι] {X : Q.toSubmoduleModel.Sub ι} : X.1 ∈ closureSubspaces φ ι ↔ InImageClosure φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem app_inImageClosure (A : M.Sub ι) : InImageClosure φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem closureSubspaces_laws : IsSubmoduleSystem R Q.W (closureSubspaces φ) where
  bot_mem ι _ := (mem_closureSubspaces (X := ⊥)).2 (by simpa using app_inImageClosure φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (mem_closureSubspaces (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendsto_meet hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (mem_closureSubspaces (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendsto_join hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (mem_closureSubspaces (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.mapComm] using tendsto_matrixImage t hA⟩
  comap_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (mem_closureSubspaces (X := Sub.comap2 t ⟨_, hX⟩)).2
      ⟨fun n => (A n).comap2 t, by simpa only [φ.comapComm] using tendsto_matrixPreimage t hA⟩

def closureModel : SubmoduleModel.{u} R := .ofLaws Q.W (closureSubspaces φ) (closureSubspaces_laws φ)

def closureInclusion : (closureModel φ).Hom Q.toSubmoduleModel where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  mapComm _ _ := rfl
  comapComm _ _ := rfl

def toClosure : M.Hom (closureModel φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, mem_closureSubspaces.2 (app_inImageClosure φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_bot (ι := ι)) :) }
  mapComm t A := Subtype.ext (congrArg Subtype.val (φ.mapComm t A) :)
  comapComm t A := Subtype.ext (congrArg Subtype.val (φ.comapComm t A) :)

def measuredClosure : MeasuredSystem.{u} R := .ofLaws (closureModel φ) _ (pullback_laws (closureInclusion φ))

theorem closure_approximation (X : (measuredClosure φ).toSubmoduleModel.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((closureInclusion φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (mem_closureSubspaces (X := (closureInclusion φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem cauchySeq_of_asymptotic {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem complete_closure_of_cauchy (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (measuredClosure φ).Complete :=
  complete_of_cauchySeq fun ι _ X hX => by
    choose A hA using fun n : ℕ => closure_approximation φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have hAsymptotic : Tendsto (fun n => (φ.app ι (A n), (closureInclusion φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (closureInclusion φ).app ι (X n) := cauchySeq_iff_rel.2 (cauchySeq_iff_rel.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (cauchySeq_of_asymptotic hX' hAsymptotic)
    exact ⟨⟨Y.1, mem_closureSubspaces.2 ⟨A, hY⟩⟩, tendsto_iff_rel.2 (tendsto_iff_rel.1 (hY.congr_uniformity hAsymptotic) :)⟩
end Closure

def diagonalHom (𝒰 : Ultrafilter ℕ) (M : MeasuredSystem.{u} R) : M.toSubmoduleModel.Hom (ultraproduct 𝒰 fun _ => M).toSubmoduleModel :=
  Hom.piLift fun _ => Hom.id2 M.toSubmoduleModel

theorem diagonal_preserves_rel (𝒰 : Ultrafilter ℕ) (M : MeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub ι) :
    (ultraproduct 𝒰 fun _ => M).rel ((diagonalHom 𝒰 M).app ι A) ((diagonalHom 𝒰 M).app ι B) = M.rel A B :=
  (ultraRel_piSub 𝒰 (fun _ => M) _ _).trans (ultralimit_const 𝒰 _)

theorem tendsto_diagonal_of_cauchy {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : MeasuredSystem.{u} R}
    {A : ℕ → M.toSubmoduleModel.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (ultraproduct 𝒰 fun _ => M).toSubmoduleModel.Sub ι) (fun n => (diagonalHom 𝒰 M).app ι (A n)) atTop
      (𝓝 (piSub A)) := by
  refine tendsto_iff_rel.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (ultraRel_piSub 𝒰 (fun _ => M) _ _) (ultraRel_piSub 𝒰 (fun _ => M) _ _)).trans
    (ultralimit_add 𝒰 _ _).symm).trans_le (le_of_tendsto (tendsto_ultralimit 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem exists_dense_strict_extension (M : MeasuredSystem.{u} R) : ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
    (∀ ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := diagonalHom (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := exists_strict_quotient (measuredClosure δ) <| complete_closure_of_cauchy δ fun ι _ A hA =>
    ⟨_, tendsto_diagonal_of_cauchy Nat.hyperfilter_le_atTop (by simpa only [cauchySeq_iff_rel, δ, diagonal_preserves_rel] using hA)⟩
  refine ⟨N, φ.comp (toClosure δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (diagonal_preserves_rel _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := closure_approximation δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end LinearSystems.MeasuredSystem2
end

-- Project 11 · P.M76425
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_triangle (A B C : M.toSubmoduleModel.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := MeasuredSystem2.rel_triangle M A B C
theorem rel_inf_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := MeasuredSystem2.rel_inf_le M A B C
theorem rel_sup_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := MeasuredSystem2.rel_sup_le M A B C
theorem rel_map_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  MeasuredSystem2.rel_map_le M t A B
theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub κ) : M.rel (A.comap2 t) (B.comap2 t) ≤ M.rel A B :=
  MeasuredSystem2.rel_comap_le M t A B
end MeasuredSystem
namespace MeasuredSystem
variable {R : Type} [CommRing R]
theorem exists_strict_quotient (M : MeasuredSystem.{u} R) (h : M.Complete) : ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := MeasuredSystem2.exists_strict_quotient M h
def _root_.RationalAbcReading.LocalGeometry.LinearSystems.SubmoduleModel.Hom.HasDenseImage {M : SubmoduleModel.{u} R} {N : MeasuredSystem.{u} R} (φ : M.Hom N.toSubmoduleModel) : Prop :=
  ∀ ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem Complete.exists_limit_of_cauchy {M : MeasuredSystem.{u} R} (h : M.Complete) {ι : Type} [Fintype ι]
    (A : ℕ → M.toSubmoduleModel.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (MeasuredSystem2.exists_limit_of_cauchy h (MeasuredSystem2.cauchySeq_iff_rel.2 hA)).imp fun _ => MeasuredSystem2.tendsto_iff_rel.1
theorem complete_of_cauchySeq {M : MeasuredSystem.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubmoduleModel.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.Complete :=
  MeasuredSystem2.complete_of_cauchySeq fun ι _ A hA => (h ι A (MeasuredSystem2.cauchySeq_iff_rel.1 hA)).imp fun _ => MeasuredSystem2.tendsto_iff_rel.2
theorem _root_.RationalAbcReading.LocalGeometry.LinearSystems.SubmoduleModel.Hom.HasDenseImage.exists_unique_extension {M : SubmoduleModel.{u} R} {N P : StrictMeasuredSystem.{u} R} {φ : M.Hom N.toSubmoduleModel}
    (hφ : SubmoduleModel.Hom.HasDenseImage (N := N.toMeasuredSystem) φ) (ψ : M.Hom P.toSubmoduleModel) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleModel.Hom P.toSubmoduleModel, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := MeasuredSystem2.exists_unique_dense_extension hφ h
theorem rel_mapEndMatrix_sup (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι M.toSubmoduleModel.endomorphismAlgebra)
    (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) : M.rel (A.mapEndMatrix t ⊔ B) B = M.rel A (B.comapEndMatrix t) :=
  (MeasuredSystem2.rel_sup_left M _ B).trans (MeasuredSystem2.rel_endMatrixMap_eq_rel_endMatrixComap M t A B)
theorem rel_mapEnd_sup (M : MeasuredSystem.{u} R) {ι : Type} [Fintype ι] (f : M.toSubmoduleModel.endomorphismAlgebra) (A B : M.toSubmoduleModel.Sub ι) :
    M.rel (A.mapEnd f ⊔ B) B = M.rel A (B.comapEnd f) :=
  (MeasuredSystem2.rel_sup_left M _ B).trans (MeasuredSystem2.rel_endMap_eq_rel_endComap M f A B)
theorem rel_stack (M : MeasuredSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toSubmoduleModel.Sub ι) :
    M.rel (SubmoduleModel.Sub.stack A) (SubmoduleModel.Sub.stack B) = ∑ j, M.rel (A j) (B j) := MeasuredSystem2.rel_stack M A B
theorem rel_rowProductSubmodule (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.rowProductSubmodule ι) (B.rowProductSubmodule ι) = Fintype.card ι * M.rel A B := MeasuredSystem2.rel_rowProductSubmodule M A B
theorem exists_dense_strict_extension (M : MeasuredSystem.{u} R) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel), SubmoduleModel.Hom.HasDenseImage (N := N.toMeasuredSystem) φ ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := MeasuredSystem2.exists_dense_strict_extension M
theorem exists_strict_extension (M : MeasuredSystem.{u} R) : ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
    ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.exists_dense_strict_extension
  ⟨N, φ, h.2⟩
end MeasuredSystem

end LinearSystems
end

end RationalAbcReading.LocalGeometry
