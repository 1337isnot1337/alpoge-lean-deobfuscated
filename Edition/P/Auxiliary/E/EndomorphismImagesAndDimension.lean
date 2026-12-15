/- Reading edition
Studies images of subspace systems under algebra endomorphisms, covering monotonicity,
idempotent decompositions, graphs of endomorphisms, dimension bounds and injective
invariance, distances between graphs, and completeness of a dimension metric.
-/

module

public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.EndomorphismTheory
universe u
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι : Type} [Fintype ι]

theorem map_end_mono (f : M.endomorphismAlgebra) {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  (SubmoduleModel.Sub.gc_mapEnd_comapEnd f).monotone_l h

theorem endoMap_neg (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  refine SubmoduleModel.Sub.ext fun y => ?_
  simp only [SubmoduleModel.Sub.mem_mapEnd]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, A.1.neg_mem hx, by funext i; simp⟩

theorem endoMap_mul_top_le (f g : M.endomorphismAlgebra) :
    (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f :=
  (SubmoduleModel.Sub.mapEnd_mul f g ⊤).trans_le (map_end_mono f le_top)

theorem endoMap_top_eq_bot_iff {f : M.endomorphismAlgebra} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ SubmoduleModel.Sub.mapEnd_zero _⟩
  have hw :=
    SubmoduleModel.Sub.le_iff_mem.1 h.le _ (SubmoduleModel.Sub.mem_mapEnd.2 ⟨fun _ : Unit => w, SubmoduleModel.Sub.mem_top2 _, rfl⟩)
  exact congrFun (SubmoduleModel.Sub.mem_bot2.1 hw) ()

theorem endo_map_top_eq_pow (f : M.endomorphismAlgebra) :
    (⊤ : M.Sub ι).mapEnd f = ((⊤ : M.Sub Unit).mapEnd f).pow ι := by
  simpa using SubmoduleModel.Sub.mapEnd_pow (ι := ι) f ⊤

theorem idempotent_fixes_image_coord {e : M.endomorphismAlgebra} (he : e * e = e) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e).1) (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem mul_zero_annihilates_image_coord {e e' : M.endomorphismAlgebra} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem orthogonal_idempotent_images {e e' : M.endomorphismAlgebra} (he : e * e = e) (hOneLeE4 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) :
    (⊤ : M.Sub ι).mapEnd (e + e') = (⊤ : M.Sub ι).mapEnd e ⊔ (⊤ : M.Sub ι).mapEnd e' ∧
      (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = ⊥ := by
  refine ⟨le_antisymm (SubmoduleModel.Sub.mapEnd_add_le _ _ _) (sup_le ?_ ?_), eq_bot_iff.2 ?_⟩ <;>
    refine SubmoduleModel.Sub.le_iff_mem.2 fun x hx => ?_
  · exact SubmoduleModel.Sub.mem_mapEnd.2 ⟨x, SubmoduleModel.Sub.mem_top2 _, funext fun i => by
      simp [idempotent_fixes_image_coord he hx, mul_zero_annihilates_image_coord h' hx]⟩
  · exact SubmoduleModel.Sub.mem_mapEnd.2 ⟨x, SubmoduleModel.Sub.mem_top2 _, funext fun i => by
      simp [idempotent_fixes_image_coord hOneLeE4 hx, mul_zero_annihilates_image_coord h hx]⟩
  · rw [SubmoduleModel.Sub.mem_inf2] at hx
    exact SubmoduleModel.Sub.mem_bot2.2 (funext fun i =>
      (idempotent_fixes_image_coord he hx.1 i).symm.trans (mul_zero_annihilates_image_coord h hx.2 i))

theorem inf_endo_ker_eq_bot_of_injective {f : M.endomorphismAlgebra} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ comapEnd f ⊥ = ⊥ := by
  refine eq_bot_iff.2 (SubmoduleModel.Sub.le_iff_mem.2 fun x hx => SubmoduleModel.Sub.mem_bot2.2 (funext fun i => hf ?_))
  rw [SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comapEnd, SubmoduleModel.Sub.mem_bot2] at hx
  simpa using congrFun hx.2 i

theorem exists_endo_of_total_single_valued (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.endomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) :=
    fun x hx y hy hxy => by simpa [sub_eq_zero] using single _ (Γ.1.sub_mem hx hy) (by simp [hxy])
  choose c hc hFactorLeFour using total
  let g : M.W →ₗ[R] M.W :=
    { toFun := fun w => c w (.inr ())
      map_add' := fun a b => by
        simpa using uniq _ (hc (a + b)) _ (Γ.1.add_mem (hc a) (hc b)) (by simp [hFactorLeFour])
      map_smul' := fun r a => by
        simpa using uniq _ (hc (r • a)) _ (Γ.1.smul_mem r (hc a)) (by simp [hFactorLeFour]) }
  have key : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = g (x (.inl ())) := fun x =>
    ⟨fun hx => uniq x hx _ (hc _) (hFactorLeFour _).symm, fun hx => by
      convert hc (x (.inl ()))
      ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exacts [(hFactorLeFour _).symm, hx]⟩
  exact ⟨⟨g, Γ.1, Γ.2, key⟩, key⟩

theorem map_fst_graph (f : M.endomorphismAlgebra) : (evalGraphClosure f).map (selectionMatrix R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (SubmoduleModel.Sub.le_iff_mem.2 fun y _ =>
    SubmoduleModel.Sub.mem_map_reindex.2 ⟨Sum.elim y fun _ => f.1 (y ()), SubmoduleModel.mem_endGraph.2 rfl, rfl⟩)

theorem map_graph_inf_eq_ker_sub (f g : M.endomorphismAlgebra) :
    (evalGraphClosure f ⊓ evalGraphClosure g).map (selectionMatrix R Sum.inl) = (⊥ : M.Sub Unit).comapEnd (f - g) := by
  refine SubmoduleModel.Sub.ext fun y => ?_
  rw [SubmoduleModel.Sub.mem_map_reindex, SubmoduleModel.Sub.mem_comapEnd, SubmoduleModel.Sub.mem_bot2]
  simp only [SubmoduleModel.Sub.mem_inf2, SubmoduleModel.mem_endGraph]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact funext fun _ => show f.1 _ - g.1 _ = 0 from sub_eq_zero.2 (h1.symm.trans h2)
  · exact fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), ⟨rfl, sub_eq_zero.1 (congrFun hy ())⟩, rfl⟩
end Elements

section DimensionTheory2
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]

theorem dim_sup_le_add (A B : M.Sub ι) : size2 (A ⊔ B) ≤ size2 A + size2 B := by
  linarith [dim_sup_add_dim_inf A B, dim_nonneg (A ⊓ B)]

theorem dim_endoMap_le (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) : size2 (M := M) (S.mapEnd f) ≤ size2 S := by
  linarith [dim_eq_endo_add_ker f S, dim_nonneg (S ⊓ SubmoduleModel.Sub.comapEnd f ⊥)]

theorem dim_endo_map_of_injective {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Function.Injective f.1) (S : M.Sub ι) :
    size2 (M := M) (S.mapEnd f) = size2 S := by
  simpa [inf_endo_ker_eq_bot_of_injective hf, dim_bot] using (dim_eq_endo_add_ker f S).symm

theorem dim_map_fst_of_le_graph {f : M.toSubmoduleModel.endomorphismAlgebra} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ evalGraphClosure f) :
    size2 (G.map (selectionMatrix R Sum.inl) : M.Sub Unit) = size2 G := by
  have hk : G ⊓ SubmoduleModel.Sub.comap2 (selectionMatrix R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := by
    refine eq_bot_iff.2 (SubmoduleModel.Sub.le_iff_mem.2 fun x hx => SubmoduleModel.Sub.mem_bot2.2 ?_)
    rw [SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_bot2] at hx
    have h0 : x (.inl ()) = 0 := congrFun hx.2 ()
    have h1 := SubmoduleModel.mem_endGraph.1 (SubmoduleModel.Sub.le_iff_mem.1 h _ hx.1)
    ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [h1, h0]
  rw [dim_eq_map_add_ker (selectionMatrix R Sum.inl) G, hk, dim_bot, add_zero]

theorem dim_graph_eq_dim_comap (f : M.toSubmoduleModel.endomorphismAlgebra) : size2 (M := M) (evalGraphClosure f) = M.mass2 := by
  rw [← dim_map_fst_of_le_graph (le_refl (evalGraphClosure f)), map_fst_graph]
  rfl

theorem exists_endo_of_graph_dimensions (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : size2 (Γ.map (selectionMatrix R Sum.inl) : M.Sub Unit) = M.mass2)
    (h₂ : size2 Γ = M.mass2) : ∃ f : M.toSubmoduleModel.endomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have hInfEqBot : Γ ⊓ SubmoduleModel.Sub.comap2 (selectionMatrix R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    (eq_of_le_of_dim_le bot_le (by rw [dim_bot]; linarith [dim_eq_map_add_ker (selectionMatrix R Sum.inl) Γ])).symm
  refine exists_endo_of_total_single_valued (M := M.toSubmoduleModel) Γ (fun w => ?_) (fun x hx h0 => ?_)
  · obtain ⟨x, hx, hxw⟩ := SubmoduleModel.Sub.mem_map_reindex.1 (SubmoduleModel.Sub.le_iff_mem.1
      (eq_of_le_of_dim_le le_top h₁.ge).ge _ (SubmoduleModel.Sub.mem_top2 fun _ : Unit => w))
    exact ⟨x, hx, congrFun hxw ()⟩
  · have hx' := SubmoduleModel.Sub.le_iff_mem.1 hInfEqBot.le x
      (SubmoduleModel.Sub.mem_inf2.2 ⟨hx, SubmoduleModel.Sub.mem_comap_reindex.2 (SubmoduleModel.Sub.mem_bot2.2 (funext fun _ => h0))⟩)
    exact congrFun (SubmoduleModel.Sub.mem_bot2.1 hx') _

theorem dist_graph_eq_twice_rank_sub (f g : M.toSubmoduleModel.endomorphismAlgebra) : ValuedLattice.dist2 (L := M.Sub (Unit ⊕ Unit)) (evalGraphClosure f) (evalGraphClosure g) =
    2 * size2 ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have hA := map_graph_inf_eq_ker_sub f g ▸ dim_map_fst_of_le_graph (G := evalGraphClosure f ⊓ evalGraphClosure g) inf_le_left
  have hk := dim_eq_endo_add_ker (f - g) (⊤ : M.Sub Unit)
  rw [top_inf_eq] at hk
  have hm : size2 (⊤ : M.Sub Unit) = M.mass2 := rfl
  rw [ValuedLattice.dist2, val_eq_dim, val_eq_dim]
  linarith [dim_sup_add_dim_inf (evalGraphClosure f) (evalGraphClosure g), dim_graph_eq_dim_comap f, dim_graph_eq_dim_comap g]

theorem rel_map_le_dim_sub_add (f g : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) :
    ValuedLattice.rel (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤
    Fintype.card ι * size2 ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have hAB : (S.mapEnd f : M.Sub ι) ≤ S.mapEnd g ⊔ (⊤ : M.Sub ι).mapEnd (f - g) := by
    simpa using (SubmoduleModel.Sub.mapEnd_add_le g (f - g) S).trans (sup_le_sup_left (map_end_mono _ le_top) _)
  have hC := dim_pow (M := M) (ι := ι) ((⊤ : M.Sub Unit).mapEnd (f - g))
  rw [← endo_map_top_eq_pow] at hC
  rw [ValuedLattice.rel, val_eq_dim, val_eq_dim]
  linarith [dim_sup_add_dim_inf (S.mapEnd f : M.Sub ι) (S.mapEnd g), dim_mono (sup_le hAB le_sup_left),
    dim_sup_le_add (S.mapEnd g : M.Sub ι) ((⊤ : M.Sub ι).mapEnd (f - g))]

theorem exists_limit_of_cauchy (f : ℕ → M.toSubmoduleModel.endomorphismAlgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, size2 (Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleModel.endomorphismAlgebra,
      Tendsto (fun n => size2 (Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ⟩ := ValuedLattice.exists_limit_of_cauchy (fun n => (evalGraphClosure (f n) : M.Sub (Unit ⊕ Unit))) fun ε hε => by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by simp only [dist_graph_eq_twice_rank_sub]; linarith [hN m hm n hn]⟩
  have hm : size2 (⊤ : M.Sub Unit) = M.mass2 := rfl
  have hd : ∀ n, |M.mass2 - size2 Γ| ≤ ValuedLattice.dist2 (L := M.Sub (Unit ⊕ Unit)) (evalGraphClosure (f n)) Γ :=
    fun n => by simpa [val_eq_dim, dim_graph_eq_dim_comap] using ValuedLattice.abs_val_sub_le_valDist (evalGraphClosure (f n)) Γ
  have hd' : ∀ n, M.mass2 - size2 (Γ.map (selectionMatrix R Sum.inl) : M.Sub Unit) ≤
      ValuedLattice.dist2 (L := M.Sub (Unit ⊕ Unit)) (evalGraphClosure (f n)) Γ := fun n => by
    have h1 := dist_map_le2 (selectionMatrix R Sum.inl) (evalGraphClosure (f n)) Γ
    rw [map_fst_graph, valDist_of_le le_top] at h1
    linarith
  have e₂ : size2 Γ = M.mass2 := by linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ hd)]
  have e₁ : size2 (Γ.map (selectionMatrix R Sum.inl) : M.Sub Unit) = M.mass2 :=
    le_antisymm (dim_mono le_top) (by linarith [ge_of_tendsto' hΓ hd'])
  obtain ⟨g, hg⟩ := exists_endo_of_graph_dimensions Γ e₁ e₂
  have hGraphEqGamma : evalGraphClosure g = Γ := SubmoduleModel.Sub.ext fun x => by rw [SubmoduleModel.mem_endGraph, hg]
  exact ⟨g, by simpa [← hGraphEqGamma, dist_graph_eq_twice_rank_sub] using hΓ.div_const 2⟩
end DimensionTheory2

end AuxiliaryTheory.EndomorphismTheory
