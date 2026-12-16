/- Reading edition
Defines idempotent cell projections and submodule systems stable under them, shows such
systems are closed under joins and maps, and proves dimension and graph-subgroup
compatibility for opposite pairs.
-/

module

public import P.Auxiliary.A.AsymptoticCompatibilityViaUltralimits
public import P.Auxiliary.E.EndomorphismGrowthAndProjectionCells
import P.Auxiliary.C.CompatibleOppositePairsL2Model
import P.Auxiliary.E.EndomorphismImagesOfSubobjects
import P.Auxiliary.D.DimensionUnderSelectionComap
import P.Filtrations.O.OppositePairBoxCompatibility
import P.Filtrations.O.OppositeFiltrationCharacterization

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.FieldInvariants

open MetricCone FiniteRankModel SubmoduleModel SubmoduleModel.Sub

variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def IsCellProjection2 (a b : M.F) (e : M.toSubmoduleModel.endomorphismAlgebra) : Prop :=
  e * e = e ∧ ∀ U, Filtration2.IsCellSplit a b U → U.mapEnd e ≤ U

def IsInvariantUnderPair (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, IsCellProjection2 a b e → S.mapEnd e ≤ S

theorem splitData_bot : IsInvariantUnderPair a b (⊥ : M.Sub ι) := fun e _ => by rw [endoMap_bot]

theorem IsInvariantUnderPair.sup2 {S T : M.Sub ι} (hS : IsInvariantUnderPair a b S) (hT : IsInvariantUnderPair a b T) : IsInvariantUnderPair a b (S ⊔ T) :=
  fun e he => by rw [endoMap_sup]; exact sup_le_sup (hS e he) (hT e he)

theorem splitData_mapVector (v : ι → K) {U : M.Sub Unit} (hU : Filtration2.IsCellSplit a b U) : IsInvariantUnderPair a b (U.mapVector v) :=
  fun e he => by rw [SubmoduleModel.Sub.mapVector, Sub.mapEnd_map]; exact map_mono2 _ (he.2 U hU)

theorem exists_cellProjection_step (h : Filtration2.IsOpposite a b) (t : ℝ) :
    ∃ e, IsCellProjection2 a b e ∧ mapEnd e ⊤ = a.step t := by
  obtain ⟨e, he, hA, hB⟩ := exists_projector_of_isCompl (h.isCompl_step_iSup_gt t)
  refine ⟨e, ⟨he, fun U hU => ?_⟩, hA⟩
  set B' := ⨆ s ∈ Set.Ioi (-t), b.step s
  have hMemStep : ∀ w : Unit → M.W, (fun i => e.1 (w i)) ∈ (a.step t).1 :=
    fun w => hA ▸ ⟨w, trivial, rfl⟩
  have hOneSubEMem : ∀ w : Unit → M.W, (fun i => (1 - e).1 (w i)) ∈ B'.1 := fun w => hB ▸ ⟨w, trivial, rfl⟩
  have kill : ∀ w : Unit → M.W, w ∈ B'.1 → (fun i => e.1 (w i)) = 0 := fun w hw =>
      funext fun i => by
    simpa [show (1 - e).1 = 1 - e.1 from rfl] using (mem_endoMap_top_iff_fixed
      (IsIdempotentElem.one_sub (show IsIdempotentElem e from he))).1 (hB ▸ hw) i
  have bound : ∀ r < t, a.extendedGroupLaw {r} = 0 → size2 (U ⊔ U.mapEnd e) ≤ size2 U +
      (size2 (a.step r) - size2 (a.step t)) := by
    intro r hr hr0
    have hSmallPowLeHalf : a.step t ≤ a.step r := a.anti hr.le
    have hStepNegLe : b.step (-r) ≤ B' := le_iSup₂_of_le (-r) (neg_lt_neg hr) le_rfl
    have sub : U.mapEnd e ≤ U ⊔ (a.step r ⊓ B') := by
      rintro _ ⟨u, hu, rfl⟩
      rw [(h.isCellSplit_iff U).1 hU r hr0] at hu
      obtain ⟨u1, hu1, uRight, hu2, rfl⟩ := Submodule.mem_sup.1 hu
      have hKillRight := congrFun (kill uRight (hStepNegLe hu2.2))
      have e1 : (fun i => e.1 ((u1 + uRight) i)) = u1 - (u1 - fun i => e.1 (u1 i)) := funext fun i => by
        have := hKillRight i; simp only [Pi.add_apply, map_add, Pi.sub_apply, Pi.zero_apply] at this ⊢
        rw [this]; abel
      show (fun i => e.1 ((u1 + uRight) i)) ∈ (U ⊔ a.step r ⊓ B').1
      rw [e1]
      exact Submodule.sub_mem_sup hu1.1
        ⟨Submodule.sub_mem _ hu1.2 (hSmallPowLeHalf (hMemStep u1)), by convert hOneSubEMem u1 using 1⟩
    have hs : a.step t ⊔ a.step r ⊓ B' = a.step r := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ hSmallPowLeHalf, (h.isCompl_step_iSup_gt t).sup_eq_top, top_inf_eq]
    have m := dim_sup_add_dim_inf (a.step t) (a.step r ⊓ B')
    rw [← inf_assoc, inf_eq_left.2 hSmallPowLeHalf, (h.isCompl_step_iSup_gt t).inf_eq_bot, dim_bot, hs] at m
    linarith [dim_sup_le_add U (a.step r ⊓ B'), dim_strictMono.monotone (sup_le le_sup_left sub)]
  have hFrequentlyZeroLeft : ∃ᶠ r in 𝓝[<] t, a.extendedGroupLaw {r} = 0 := Filter.frequently_iff.2 fun hV => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hV
    obtain ⟨r, hr, hlr, hSmallPowLeHalf⟩ :=
      (MeasureTheory.Measure.dense_of_ae (Filtration2.FiltrationGeometry.ae_law_singleton_zero a)).exists_between hl
    exact ⟨r, hsub ⟨hlr, hSmallPowLeHalf⟩, hr⟩
  suffices hle : size2 (U ⊔ U.mapEnd e) ≤ size2 U from
    le_sup_right.trans (eq_of_le_of_dim_le le_sup_left hle).symm.le
  by_contra! hlt
  have ev := ((Filtration2.tendsto_val_step_left a t).sub_const (val (a.step t))).eventually
    (Iio_mem_nhds (show _ < size2 (U ⊔ U.mapEnd e) - size2 U by rw [sub_self]; exact sub_pos.2 hlt))
  obtain ⟨r, hr0, hEventAtR, hr⟩ := (hFrequentlyZeroLeft.and_eventually (ev.and self_mem_nhdsWithin)).exists
  simp only [val_eq_dim] at hEventAtR
  linarith [bound r hr hr0]

theorem intervalMap_inf_of_projection {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toSubmoduleModel.endomorphismAlgebra} (he : e * e = e)
    (image : mapEnd e ⊤ = c') {S T : M.Sub ι} (hS : S.mapEnd e ≤ S) (hT : T.mapEnd e ≤ T) :
    intervalMap h ι S ⊓ intervalMap h ι T = intervalMap h ι (S ⊓ T) := by
  have hE : (⊤ : M.Sub ι).mapEnd e = c'.pow ι := by rw [← pow_top, Sub.mapEnd_pow, image]
  have fix : ∀ x : ι → M.W, x ∈ (c'.pow ι).1 → (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((mem_endoMap_top_iff_fixed he).1 (hE ▸ hx))
  have mem_adjoin_base_of_generating : ∀ x : ι → M.W, (fun i => e.1 (x i)) ∈ (c'.pow ι).1 := fun x => hE ▸ ⟨x, trivial, rfl⟩
  have part : ∀ X : M.Sub ι, X.mapEnd e ≤ X → ∀ z : ι → M.W, z ∈ (X ⊓ c.pow ι ⊔ c'.pow ι).1 →
      (z - fun i => e.1 (z i)) ∈ (X ⊓ c.pow ι).1 := by
    intro X hX z hz
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have hSubEAdd : ((s + b) - fun i => e.1 ((s + b) i)) = s - fun i => e.1 (s i) := funext fun i => by
      have hi := congrFun (fix b hb) i
      simp only [Pi.add_apply, Pi.sub_apply, map_add] at hi ⊢; rw [hi]; abel
    rw [hSubEAdd]
    exact Submodule.sub_mem _ hs ⟨hX ⟨s, hs.1, rfl⟩, pow_mono h (mem_adjoin_base_of_generating s)⟩
  have norm : ∀ X : M.Sub ι, intervalMap h ι X = intervalMap h ι (X ⊓ c.pow ι ⊔ c'.pow ι) := fun X =>
    le_antisymm ((quotient_le_iff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
      ((quotient_le_iff h).2 inf_le_left)
  refine le_antisymm ?_ (le_inf ((intervalMap h ι).monotone inf_le_left)
      ((intervalMap h ι).monotone inf_le_right))
  rw [norm S, norm T, ← quotient_inf_of_le h le_sup_right, quotient_le_iff]
  intro z hz
  have h1 := part S hS z hz.1.1
  rw [← sub_add_cancel z fun i => e.1 (z i)]
  exact Submodule.add_mem_sup ⟨⟨h1.1, (part T hT z hz.1.2).1⟩, h1.2⟩ (mem_adjoin_base_of_generating z)

theorem rank_chain_inf_eq_sum (h : Filtration2.IsOpposite a b) (C : M.DescendingFlag)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : IsInvariantUnderPair a b S) (hT : IsInvariantUnderPair a b T) : size2 (C.gradedMap ι S ⊓ C.gradedMap ι T) =
        size2 (S ⊓ T) := by
  have hIntervalMapInf : ∀ j : Fin C.n, intervalMap (C.combined_span_mono j) ι S ⊓ intervalMap (C.combined_span_mono j) ι T =
      intervalMap (C.combined_span_mono j) ι (S ⊓ T) := fun j => by
    rcases hC j.succ with e | e | ⟨t, e⟩
    · exact intervalMap_inf_of_projection _ (mul_one 1) (by rw [Sub.mapEnd_one, e]) (Sub.mapEnd_one S).le
        (Sub.mapEnd_one T).le
    · exact intervalMap_inf_of_projection _ (mul_zero 0) (by rw [Sub.mapEnd_zero, e])
        ((Sub.mapEnd_zero S).trans_le bot_le) ((Sub.mapEnd_zero T).trans_le bot_le)
    · obtain ⟨f, hf, im⟩ := exists_cellProjection_step h t
      exact intervalMap_inf_of_projection _ hf.1 (im.trans e.symm) (hS f hf) (hT f hf)
  have := C.rank_chain_inf_eq_sum (S ⊓ T) (S ⊓ T)
  simp only [inf_idem] at this
  rw [C.rank_chain_inf_eq_sum, Finset.sum_congr rfl fun j _ => by rw [hIntervalMapInf j], ← this]
  exact C.pushforward2.rank_split_eq ι (S ⊓ T)

theorem exists_asymptotic_map_preserving_sup (a : M.F) :
    ∃ (N : FiniteRankModel.{0} K) (d : DimensionPreservingMap M N) (a' : N.F), AsymptoticCompatibility d a a' ∧
    ∀ b, Filtration2.IsOpposite a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), IsInvariantUnderPair a b S → IsInvariantUnderPair a b T →
      d.inducedMap ι (S ⊔ T) = d.inducedMap ι S ⊔ d.inducedMap ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, inducedMap, -⟩ := exists_equivariant_flag_ultralimit M a
      (GroupAction2.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', inducedMap, fun b h ι _ S T hS hT => ?_⟩
  rw [U.pushforward_apply, U.pushforward_apply, U.pushforward_apply, ← U.class_sup]
  congr 1; funext i
  show (C i).gradedMap ι (S ⊔ T) = (C i).gradedMap ι S ⊔ (C i).gradedMap ι T
  have l := fun X => (C i).pushforward2.rank_split_eq ι X
  refine (eq_of_le_of_dim_le (sup_le ((C i).gradedMap ι |>.mono le_sup_left)
    ((C i).gradedMap ι |>.mono le_sup_right)) ?_).symm
  have := dim_sup_add_dim_inf ((C i).gradedMap ι S) ((C i).gradedMap ι T); have := dim_sup_add_dim_inf S T
  have := l (S ⊔ T); have := l S; have := l T; have := rank_chain_inf_eq_sum h (C i) (hC i) hS hT
  change size2 ((C i).gradedMap ι (S ⊔ T)) ≤ _
  simp only [DescendingFlag.pushforward2] at *
  linarith

theorem dim_mapVector_of_ne_zero {v : ι → K} (hWitness : v ≠ 0) (U : M.Sub Unit) : size2 (M := M) (U.mapVector v) = size2 U := by
  refine dim_map_of_comap_bot (bot_unique fun x hx => ?_) U
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hWitness
  have h := congrFun (show act2 M.W _ x = 0 from hx) i
  simp [arithmeticAction_apply] at h; show x = 0; funext u; exact h.resolve_left hi

theorem graphSubgroup_mapVector (d : DimensionPreservingMap M N) (v : ι → K) (U : M.Sub Unit) : d.inducedMap ι (U.mapVector v) =
    (d.inducedMap Unit U).mapVector v := by
  by_cases hWitness : v = 0
  · have h0 : ∀ {P : FiniteRankModel.{0} K} (W : P.Sub Unit), W.mapVector v = ⊥ := fun W => bot_unique fun x hx => by
      obtain ⟨w, -, rfl⟩ := mem_vectorImage.1 hx; show _ = 0; funext i; simp [hWitness]
    rw [h0, h0, d.split_bot]
  exact (eq_of_le_of_dim_le (d.map_le _ U)
      ((le_of_eq (by rw [← mapVector, ← mapVector, dim_mapVector_of_ne_zero hWitness, d.rank_split_eq, d.rank_split_eq, dim_mapVector_of_ne_zero hWitness])))).symm

section Sum

variable {d : DimensionPreservingMap M N}
  (sup : ∀ S T : M.Sub ι, IsInvariantUnderPair a b S → IsInvariantUnderPair a b T → d.inducedMap ι (S ⊔ T) = d.inducedMap ι S ⊔ d.inducedMap ι T)

include sup

theorem split_and_map_iSup_mapVector {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit}
    (hU : ∀ i, Filtration2.IsCellSplit a b (U i)) :
    IsInvariantUnderPair a b (⨆ i, (U i).mapVector (v i) : M.Sub ι) ∧
      d.inducedMap ι (⨆ i, (U i).mapVector (v i)) = ⨆ i, ((d.inducedMap Unit (U i)).mapVector (v i) : N.Sub ι) := by
  classical
  have key : ∀ s : Finset κ, IsInvariantUnderPair a b (s.sup fun i => (U i).mapVector (v i)) ∧
      d.inducedMap ι (s.sup fun i => (U i).mapVector (v i)) = s.sup fun i =>
          ((d.inducedMap Unit (U i)).mapVector (v i) : N.Sub ι) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨splitData_bot, d.split_bot⟩
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact ⟨(splitData_mapVector _ (hU j)).sup2 ih.1, by rw [sup _ _ (splitData_mapVector _ (hU j)) ih.1, ih.2, graphSubgroup_mapVector]⟩
  simpa only [← Finset.sup_univ_eq_iSup] using key Finset.univ

end Sum

section OppositeFiltrations

variable {d : DimensionPreservingMap M N} {a' : N.F} (inducedMap : AsymptoticCompatibility d a a') (h : Filtration2.IsOpposite a b)

include inducedMap h

theorem toFiltration_opposite_eq : d.toFiltration3 b = a' := by
  have h' := d.transfer_equiv_of_dist_eq h (inducedMap.preserves_pairing_of_additivity (by
    rw [show a ⊞₂ b = 0 from h, inner_zero_right2, h.inner_opposite_eq_neg (Filtration2.IsOpposite.compatible_left h)]; ring))
  exact inducedMap.of_equiv2.field_point_ext_of_base_change (inducedMap.eval_pairing_cancels b) inducedMap.of_equiv2.compatible_right (Eq.trans h'.symm (Eq.symm inducedMap.of_equiv2.symm))

theorem toFiltration_box_opposite {y : M.F} (hy : Filtration2.CancelsOnSteps a b y) : d.toFiltration3 (y ⊞₂ b) = d.toFiltration3 y ⊞₂ a' := by
  rw [d.transfer_add_of_inner_eq (by rw [toFiltration_opposite_eq inducedMap h, inducedMap.of_equiv2.inner_opposite_eq_neg (inducedMap.eval_pairing_cancels y), inducedMap.inner_eq_integral_mul, h.inner_opposite_eq_neg hy]),
    toFiltration_opposite_eq inducedMap h]

end OppositeFiltrations

theorem dim_matrix_steps_of_common_opposites {a b b' : M.F} (h : Filtration2.IsOpposite a b) (h' : Filtration2.IsOpposite a b')
    {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, Filtration2.CancelsOnSteps a b (x i) ∧ Filtration2.CancelsOnSteps a b' (x i))
    (hy : ∀ k, Filtration2.CancelsOnSteps a b (y k) ∧ Filtration2.CancelsOnSteps a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    size2 (M := M) ((⨆ i, mapVector (v i) ((x i).step (α i))) ⊔ (⨆ k, mapVector (v' k) ((y k ⊞₂ b).step (β k)))) =
    size2 (M := M) ((⨆ i, mapVector (v i) ((x i).step (α i))) ⊔
             (⨆ k, mapVector (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', inducedMap, sup⟩ := exists_asymptotic_map_preserving_sup a
  have side : ∀ c, Filtration2.IsOpposite a c → (∀ i, Filtration2.CancelsOnSteps a c (x i)) → (∀ k, Filtration2.CancelsOnSteps a c (y k)) →
      size2 (M := M) ((⨆ i, mapVector (v i) ((x i).step (α i))) ⊔
               (⨆ k, mapVector (v' k) ((y k ⊞₂ c).step (β k)))) =
      size2 (M := N) ((⨆ i, mapVector (v i) ((d.toFiltration3 (x i)).step (α i))) ⊔
        (⨆ k, mapVector (v' k) ((d.toFiltration3 (y k) ⊞₂ a').step (β k)))) := by
    intro c hc hxc hyc
    have hX := split_and_map_iSup_mapVector (sup c hc ρ) v (U := fun i => (x i).step (α i)) fun i => hxc i _
    have hY := split_and_map_iSup_mapVector (sup c hc ρ) v' (U := fun k => (y k ⊞₂ c).step (β k))
      fun k => hc.compatible_box (hyc k) hc.compatible_right _
    rw [← d.rank_split_eq, sup c hc ρ _ _ hX.1 hY.1, hX.2, hY.2]
    congr 2; exact iSup_congr fun k => by rw [← toFiltration_box_opposite inducedMap hc (hyc k), DimensionPreservingMap.toFiltration_step]
  rw [side b h (fun i => (hx i).1) (fun k => (hy k).1), side b' h' (fun i => (hx i).2)
      (fun k => (hy k).2)]

end AuxiliaryTheory.PrimeCoordinates.FieldInvariants
