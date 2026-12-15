/- Reading edition
Shows lattice expressions are closed under reindexing, finite infima, stacking and row
products, that closed classes are eventually preserved, and that dimensions of evaluated
expressions transfer through limits.
-/

module
public import P.Auxiliary.G.GradedFamilyClosureAndIndependence

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem LatticeExpr.exists_reindex (f : A → B) (w : LatticeExpr R A ι) :
    ∃ w' : LatticeExpr R B ι, ∀ (M : SubmoduleModel.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨v, hWitness⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.inf v v', fun M U => by simp only [LatticeExpr.eval, hWitness, hv']⟩
  | sup _ _ h h' =>
    obtain ⟨v, hWitness⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.sup v v', fun M U => by simp only [LatticeExpr.eval, hWitness, hv']⟩
  | map t _ h =>
    obtain ⟨v, hWitness⟩ := h
    exact ⟨.map t v, fun M U => by simp only [LatticeExpr.eval, hWitness]⟩
  | comap t _ h =>
    obtain ⟨v, hWitness⟩ := h
    exact ⟨.comap t v, fun M U => by simp only [LatticeExpr.eval, hWitness]⟩

private theorem LatticeExpr.exists_finset_inf2 {J : Type} (s : Finset J) (w : J → LatticeExpr R A ι) : ∃ w' : LatticeExpr R A ι,
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.comap 0 (.bot Unit), fun M U => by simp only [LatticeExpr.eval, comap_zero2, Finset.inf_empty]⟩
  | insert j s _ h =>
    obtain ⟨v, hWitness⟩ := h
    exact ⟨.inf (w j) v, fun M U => by simp only [LatticeExpr.eval, hWitness, Finset.inf_insert]⟩

private theorem LatticeExpr.exists_stack2 (w : LatticeExpr R A ι) (κ : Type) [Fintype κ] : ∃ w' : LatticeExpr R A (ι × κ),
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.stack fun _ : κ => w.eval U := by
  obtain ⟨v, hWitness⟩ := LatticeExpr.exists_finset_inf2 (Finset.univ : Finset κ) fun j => .comap (selectionMatrix R fun i => (i, j)) w
  exact ⟨v, fun M U => by rw [hWitness, Sub.pi_eq_finset_inf_comap]; rfl⟩

open Classical in
private theorem LatticeExpr.exists_vectorTimesRow2 (w : LatticeExpr R A ι) (w' : LatticeExpr R A κ) : ∃ p : LatticeExpr R A (ι × κ),
    ∀ (M : SubmoduleModel.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).vectorTimesRow (w'.eval U) := by
  obtain ⟨v, hWitness⟩ := LatticeExpr.exists_stack2 w κ
  obtain ⟨v', hv'⟩ := LatticeExpr.exists_stack2 w' ι
  exact ⟨.inf v (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v'),
    fun M U => by rw [Sub.vectorTimesRow, ← hWitness, ← hv']; rfl⟩

theorem LatticeExpr.eventually_eval_mem {I : Type*} {l : Filter I} {M : I → SubmoduleModel.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleModel.Closed2 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : LatticeExpr R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact Eventually.of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem FiniteRankModel.transfer_of_tendsto_dim_eval {I : Type*} {l : Filter I} [l.NeBot] {M : I → FiniteRankModel.{u} R} {N : FiniteRankModel.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : LatticeExpr R A ι), Tendsto (fun i => FiniteRankModel.size2 (M := M i) (w.eval (U i))) l
      (𝓝 (FiniteRankModel.size2 (M := N) (w.eval V))))
    {𝒱 otherFamily3 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubmoduleModel.Closed2 (𝒱 i)) (c' : ∀ i, SubmoduleModel.Closed2 (otherFamily3 i))
    (h : ∀ i, (M i).Indep (𝒱 i) (otherFamily3 i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ otherFamily3 i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : SubmoduleModel.Generated (Set.range fun a : Subtype p => V a) ι S) (hT : SubmoduleModel.Generated (Set.range fun a : Subtype p' => V a) κ T) :
    FiniteRankModel.size2 (M := N) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T := by
  obtain ⟨w, rfl⟩ := (SubmoduleModel.generated_iff_exists_expr _ S).1 hS
  obtain ⟨w', rfl⟩ := (SubmoduleModel.generated_iff_exists_expr _ T).1 hT
  obtain ⟨v, hWitness⟩ := LatticeExpr.exists_reindex Subtype.val w
  obtain ⟨v', hv'⟩ := LatticeExpr.exists_reindex Subtype.val w'
  obtain ⟨q, hq⟩ := LatticeExpr.exists_vectorTimesRow2 v v'
  have e := LatticeExpr.eventually_eval_mem c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w
  have e' := LatticeExpr.eventually_eval_mem c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'
  have key : ∀ᶠ i in l, FiniteRankModel.size2 (M := M i) (q.eval (U i)) = FiniteRankModel.size2 (v.eval (U i)) * FiniteRankModel.size2 (v'.eval (U i)) :=
    (e.and e').mono fun i hi => by rw [hq, hWitness, hv']; exact h i _ hi.1 _ hi.2
  have := tendsto_nhds_unique ((lim q).congr' key) ((lim v).mul (lim v'))
  rwa [hq, hWitness, hv'] at this

end AuxiliaryTheory
