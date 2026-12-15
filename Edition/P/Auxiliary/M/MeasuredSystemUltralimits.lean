/- Reading edition
Forms ultralimits of measured systems by taking ultrafilter limits of relations, verifies
the axioms, and shows completeness transfers when it holds along countably many
ultrafilter-large index sets.
-/

module

public import P.Auxiliary.M.MeasuredSystemRelationCompletion
public import P.Auxiliary.U.UltrafilterLimitsOfRealSequences

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.Ultralimit2
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSystem.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendsto_limUnder_ennreal (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def ultraRel (A B : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (SubmoduleModel.piComponent A i) (SubmoduleModel.piComponent B i)

theorem tendsto_rel_piSub (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (ultraRel 𝒰 M (SubmoduleModel.piSub S) (SubmoduleModel.piSub T))) := by
  simpa only [ultraRel, SubmoduleModel.piComponent_piSub] using tendsto_limUnder_ennreal 𝒰 fun i => (M i).rel (S i) (T i)

private theorem ultraRel_eq_of_tendsto {A B : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι} {a : ℝ≥0∞}
    (h : Tendsto (fun i => (M i).rel (SubmoduleModel.piComponent A i) (SubmoduleModel.piComponent B i)) 𝒰 (𝓝 a)) :
    ultraRel 𝒰 M A B = a :=
  tendsto_nhds_unique (tendsto_limUnder_ennreal 𝒰 _) h

private theorem submodule_projection_mono {A B : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι} (h : A ≤ B) :
    SubmoduleModel.piComponent A ≤ SubmoduleModel.piComponent B :=
  SubmoduleModel.piSub_le_iff.1 (by rwa [SubmoduleModel.piSub_piComponent, SubmoduleModel.piSub_piComponent])

theorem ultraproduct_dimension_axioms : IsMeasuredSystem (SubmoduleModel.stack fun i => (M i).toSubmoduleModel) (ultraRel 𝒰 M) where
  rel_eq_zero_of_le h := ultraRel_eq_of_tendsto 𝒰 M <| tendsto_const_nhds.congr fun i =>
    ((M i).rel_eq_zero_of_le (submodule_projection_mono M h i)).symm
  rel_refl A B := by
    rw [← SubmoduleModel.piSub_piComponent A, ← SubmoduleModel.piSub_piComponent B, ← SubmoduleModel.piSub_inf]
    simp only [ultraRel, SubmoduleModel.piComponent_piSub, Pi.inf_apply, MeasuredSystem.rel_refl]
  rel_add hCB hBA := ultraRel_eq_of_tendsto 𝒰 M <| ((tendsto_limUnder_ennreal 𝒰 _).add (tendsto_limUnder_ennreal 𝒰 _)).congr
    fun i => ((M i).rel_add (submodule_projection_mono M hCB i) (submodule_projection_mono M hBA i)).symm
  rel_map t A B := by
    rw [← SubmoduleModel.piSub_piComponent A, ← SubmoduleModel.piSub_piComponent B, ← SubmoduleModel.piSub_map, ← SubmoduleModel.piSub_comap, ← SubmoduleModel.piSub_sup]
    simp only [ultraRel, SubmoduleModel.piComponent_piSub, Pi.sup_apply, MeasuredSystem.rel_map]

abbrev pre : MeasuredSystem.{u} R :=
  MeasuredSystem.of_dist_le2 (SubmoduleModel.stack fun i => (M i).toSubmoduleModel) (ultraRel 𝒰 M) (ultraproduct_dimension_axioms 𝒰 M)

def sym (N : MeasuredSystem.{u} R) (A B : N.toSubmoduleModel.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem sym_triangle (N : MeasuredSystem.{u} R) (A B C : N.toSubmoduleModel.Sub ι) :
    sym N A C ≤ sym N A B + sym N B C := by
  unfold sym
  exact (add_le_add (N.rel_triangle A B C) (N.rel_triangle C B A)).trans_eq (by ring)

theorem tendsto_sym_piSub (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰
      (𝓝 (sym (pre 𝒰 M) (SubmoduleModel.piSub S) (SubmoduleModel.piSub T))) :=
  (tendsto_rel_piSub 𝒰 M S T).add (tendsto_rel_piSub 𝒰 M T S)

theorem sym_le_of_tendsto {N : MeasuredSystem.{u} R} {T : ℕ → N.toSubmoduleModel.Sub ι} {B : N.toSubmoduleModel.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ :=
  ge_of_tendsto (by simpa using (tendsto_const_nhds (x := δ)).add hB) <| eventually_atTop.2
    ⟨j, fun n hn => (sym_triangle N _ (T n) _).trans (add_le_add_left (h n hn) _)⟩

theorem exists_sym_bound_up_to {N : MeasuredSystem.{u} R} (T : ℕ → N.toSubmoduleModel.Sub ι) {δ : ℕ → ℝ≥0∞}
    (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.Complete2) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    obtain ⟨B, hB⟩ := (hm rfl).exists_limit_of_cauchy T fun ε hε => by
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hε))
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with hab | hab
      · exact le_self_add.trans ((h b (ENat.natCast_lt_top b) a hab).trans (hk a ha).le)
      · exact le_add_self.trans ((h a (ENat.natCast_lt_top a) b hab).trans (hk b hb).le)
    exact ⟨B, fun j _ => sym_le_of_tendsto hB fun n hn => h n (ENat.natCast_lt_top n) j hn⟩
  | coe k =>
    refine ⟨T (k - 1), fun j hj => ?_⟩
    rw [Nat.cast_lt] at hj
    exact h _ (Nat.cast_lt.2 (by omega)) j (by omega)

theorem exists_sym_bound_ultralimit
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).Complete2)
    (S : ℕ → ∀ i, (M i).toSubmoduleModel.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (SubmoduleModel.piSub (S j)) (SubmoduleModel.piSub (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (SubmoduleModel.piSub (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hsSpec⟩ := hc
  have hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I),
      i ∈ s n ∧ ∀ j ∈ Set.Iic n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    Filter.Eventually.and (hs n) <| (Set.finite_Iic n).eventually_all.2 fun j hj =>
      ((tendsto_sym_piSub 𝒰 M (S j) (S n)).eventually (gt_mem_nhds (h n j hj))).mono fun _ => le_of_lt
  obtain ⟨m, hm1, hmSpec⟩ := exists_enat_cutoff 𝒰 _ hp
  choose B hB using fun i => exists_sym_bound_up_to (fun n => S n i) hδ (m i)
    (fun htop => hsSpec i fun n => (hmSpec i n (htop ▸ ENat.natCast_lt_top n)).1)
    (fun n hn j hj => (hmSpec i n hn).2 j hj)
  exact ⟨SubmoduleModel.piSub B, fun j => le_of_tendsto (tendsto_sym_piSub 𝒰 M (S j) B) <|
    (hm1 (j + 1)).mono fun i hi => hB i j ((Nat.cast_lt.2 (Nat.lt_add_one j)).trans_le hi)⟩

theorem complete_of_sym_approximation {N : MeasuredSystem.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toSubmoduleModel.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.Complete2 := by
  refine MeasuredSystem.complete_of_cauchy_seq_tendsto fun ι _ A hA => ?_
  choose ε hε0 hεδ using fun j => exists_between (pos j)
  choose k hk using fun j => hA _ (ENNReal.half_pos (hε0 j).ne')
  have hsym : ∀ j a b, k j ≤ a → k j ≤ b → sym N (A a) (A b) < δ j := fun j a b ha hb =>
    (add_le_add (hk j a ha b hb) (hk j b hb a ha)).trans_lt
      ((ENNReal.add_halves _).trans_lt (hεδ j))
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ j n, j ≤ n → k j ≤ K n :=
    ⟨fun n => (Finset.range (n + 1)).sup k,
      fun j n hjn => Finset.le_sup (f := k) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨B, hB⟩ := h ι (fun n => A (K n)) fun n j hjn => hsym j _ _ (hK j j le_rfl) (hK j n hjn)
  refine ⟨B, ENNReal.tendsto_nhds_zero.2 fun e he => ?_⟩
  obtain ⟨j, hj⟩ := ((hδ.add hδ).eventually (gt_mem_nhds (by rwa [add_zero]))).exists
  exact eventually_atTop.2 ⟨k j, fun n hn => (sym_triangle N _ (A (K j)) _).trans
    ((add_le_add (hsym j n (K j) hn (hK j j le_rfl)).le (hB j)).trans hj.le)⟩

theorem complete_pre
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).Complete2) :
    (pre 𝒰 M).Complete2 :=
  complete_of_sym_approximation ENNReal.tendsto_inv_nat_nhds_zero (fun j => by simp) fun ι _ A hA => by
    simpa only [SubmoduleModel.piSub_piComponent] using exists_sym_bound_ultralimit 𝒰 M hc (fun n => SubmoduleModel.piComponent (A n))
      ENNReal.tendsto_inv_nat_nhds_zero (by simpa only [SubmoduleModel.piSub_piComponent] using hA)

theorem exists_surjective_strict_of_complete
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).Complete2) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Hom N.toSubmoduleModel),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleModel.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubmoduleModel.piSub S)) (φ.app ι (SubmoduleModel.piSub T)))) := by
  obtain ⟨N, φ, hs, hr⟩ := MeasuredSystem.exists_surjective_strict_of_complete (pre 𝒰 M) (complete_pre 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => hr ι _ _ ▸ tendsto_rel_piSub 𝒰 M S T⟩

end AuxiliaryTheory.Ultralimit2
