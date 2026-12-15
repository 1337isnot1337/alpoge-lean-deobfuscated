/- Reading edition
Constructs projection decompositions from graded cells and chains of projections, then
combines commuting decompositions to represent truncated filtration steps at prescribed
thresholds.
-/

module

public import P.PrimeCoordinates.F.FiltrationSplittingDistanceBounds
public import P.PrimeCoordinates.P.PrimePowerCellsAndJetAveraging

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem invariant_iff_maps_mem {S : M.Sub Unit} {u : Module.End K M.W} :
    S.BoundedTensorSublattice u ↔ ∀ w ∈ toSubmodule2 S, u w ∈ toSubmodule2 S :=
  ⟨fun h w hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem invariant_iff_map_le {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toSubmoduleModel.endomorphismAlgebra} :
    S.BoundedTensorSublattice u.1 ↔ S.mapEnd u ≤ S := by
  refine ⟨fun h y hy => ?_, fun h x hx => h (SubmoduleModel.Sub.mem_mapEnd.2 ⟨x, hx, rfl⟩)⟩
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hy
  exact h x hx
theorem mem_complement_iff_proj_eq_zero {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ toSubmodule2 P ↔ q w = w)
    (hq : ∀ w, q w ∈ toSubmodule2 P) (h : IsCompl P N) (hN : N.BoundedTensorSublattice q) (w : M.W) :
    w ∈ toSubmodule2 N ↔ q w = 0 := by
  have hN' := invariant_iff_maps_mem.1 hN
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have := mem_inf_toSubmodule.2 ⟨hq w, hN' w hw⟩
    rw [h.inf_eq_bot] at this
    exact mem_bot_toSubmodule_iff.1 this
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_toSubmodule.1 (h.sup_eq_top ▸ mem_top_toSubmodule w)
    rw [map_add, (hP a).1 ha] at hw
    rw [eq_neg_of_add_eq_zero_left hw]
    exact (toSubmodule2 N).add_mem ((toSubmodule2 N).neg_mem (hN' b hb)) hb
theorem commute_of_invariant_range_kernel {P N : M.Sub Unit} {q u : M.toSubmoduleModel.endomorphismAlgebra} (hq : q * q = q)
    (hP : ∀ w, w ∈ toSubmodule2 P ↔ q.1 w = w) (hN : ∀ w, w ∈ toSubmodule2 N ↔ q.1 w = 0) (h : P.BoundedTensorSublattice u.1)
    (h' : N.BoundedTensorSublattice u.1) :
    Commute u q := by
  have qq : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h1 : q.1 (u.1 (q.1 w)) = u.1 (q.1 w) := (hP _).1 (invariant_iff_maps_mem.1 h _ ((hP _).2 (qq w)))
  have h2 : q.1 (u.1 (w - q.1 w)) = 0 :=
    (hN _).1 (invariant_iff_maps_mem.1 h' _ ((hN _).2 (by rw [map_sub, qq, sub_self])))
  rw [map_sub, map_sub, h1, sub_eq_zero] at h2
  exact h2.symm
private theorem invariant_mul {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.BoundedTensorSublattice f)
    (hg : S.BoundedTensorSublattice g) : S.BoundedTensorSublattice (f * g) := fun x hx => hf _ (hg x hx)
private theorem invariant_sub {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.BoundedTensorSublattice f)
    (hg : S.BoundedTensorSublattice g) : S.BoundedTensorSublattice (f - g) := fun x hx => S.1.sub_mem (hf x hx) (hg x hx)
private theorem ProjectionDecomposition.P_singleton_eq_pr (F : ProjectionDecomposition M I) (k : I) : F.P {k} = F.pr k := by
  classical
  exact (Finset.sum_eq_single k (fun l _ hl => if_neg hl)
    (fun h => absurd (Finset.mem_univ k) h)).trans (if_pos (Set.mem_singleton k))
private theorem ProjectionDecomposition.mem_E_compl_iff_p_eq_zero (F : ProjectionDecomposition M I) (A : Set I) (w : M.W) :
    w ∈ toSubmodule2 (F.E Aᶜ) ↔ F.p A w = 0 :=
  ⟨fun hw => ProjectionDecomposition.p_eq_zero_of_disjoint_support hw fun k hk hk' => hk hk', fun h0 =>
    ProjectionDecomposition.mem_E_of_p_eq_zero (A := Set.univ) (F.E_univ ▸ mem_top_toSubmodule w) h0 fun k _ hk => hk⟩
private theorem mapEnd_top_eq_of_mem_iff_fixed {u : M.toSubmoduleModel.endomorphismAlgebra} (hu : u * u = u) {S : M.Sub Unit}
    (h : ∀ w, w ∈ toSubmodule2 S ↔ u.1 w = w) : SubmoduleModel.Sub.mapEnd u ⊤ = S :=
  le_antisymm (le_of_toSubmodule_le fun w hw => (h w).2 ((mem_idempotent_range_iff hu).1 hw))
    (le_of_toSubmodule_le fun w hw => (mem_idempotent_range_iff hu).2 ((h w).1 hw))
private theorem exists_cell_projection_decomposition (c : LocalModels.CellDecomposition M) : ∃ F : ProjectionDecomposition M (Finset.Icc (-c.R : ℤ) c.R),
    (∀ m : ℤ, c.z.step m = F.E {k | m ≤ (k : ℤ)}) ∧
    (∀ m : ℤ, c.z'.step (-m) = F.E {k | (k : ℤ) ≤ m}) ∧ (∀ k, F.E {k} = gradedPiece c k) ∧
    ∀ S : M.Sub Unit, Filtration2.IsCellSplit c.z c.z' S → ∀ k, S.BoundedTensorSublattice (F.pr k).1 := by
  obtain ⟨π, idem, trace_zero_on_real_span, sum, hProjectionSpec2, hz, hz', eval_pairing_cancels⟩ := c.exists_idempotent_of_opposite
  have zero : ∀ m ∉ Finset.Icc (-c.R : ℤ) c.R, π m = 0 := fun m hm => by
    rw [← mul_one (π m), ← sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => trace_zero_on_real_span m i fun e => hm (e ▸ hi)
  let F : ProjectionDecomposition M (Finset.Icc (-c.R : ℤ) c.R) :=
    ⟨fun k => π k, fun k => idem k, fun k l h => trace_zero_on_real_span k l fun e => h (Subtype.ext e),
      (Finset.sum_coe_sort (Finset.Icc _ _) π).trans sum⟩
  have one : ∀ k, F.E {k} = SubmoduleModel.Sub.mapEnd (π k) ⊤ := fun k =>
    congrArg (SubmoduleModel.Sub.mapEnd · ⊤) (ProjectionDecomposition.P_singleton_eq_pr F k)
  have sup : ∀ r : ℤ → Prop, ⨆ i, ⨆ (_ : r i), SubmoduleModel.Sub.mapEnd (π i) ⊤ = F.E {k | r k} := by
    refine fun r => le_antisymm (iSup₂_le fun i hi => ?_) (F.E_le_of_singletons fun k hk => ?_)
    · by_cases hm : i ∈ Finset.Icc (-c.R : ℤ) c.R
      · rw [← one ⟨i, hm⟩]
        exact ProjectionDecomposition.E_mono fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hi
      · rw [zero i hm]
        refine SubmoduleModel.Sub.le_iff_mem.2 fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hx
        exact (F.E _).1.zero_mem
    · rw [one k]
      exact le_iSup₂_of_le (k : ℤ) hk le_rfl
  exact ⟨F, fun m => (hz m).trans (sup fun i => m ≤ i), fun m => (hz' m).trans (sup fun i => i ≤ m),
    fun k => (one k).trans (hProjectionSpec2 k), fun S hS k => invariant_iff_map_le.2 ((eval_pairing_cancels S).1 hS k)⟩
theorem isCompl_step_one_sub_ceil (c : LocalModels.CellDecomposition M) (n : ℤ) :
    IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  obtain ⟨F, hz, hz', -, -⟩ := exists_cell_projection_decomposition c
  rw [hz, Int.cast_neg, hz']
  have : {k : Finset.Icc (-c.R : ℤ) c.R | (k : ℤ) ≤ n} =
      {k : Finset.Icc (-c.R : ℤ) c.R | n + 1 ≤ (k : ℤ)}ᶜ := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
  rw [this]
  exact F.is_compl_E _
namespace ProjectionDecomposition
private theorem eq_E_compl_of_invariant (F : ProjectionDecomposition M I) {B : Set I} {S : M.Sub Unit} (h : IsCompl (F.E B) S)
    (hS : ∀ A, S.BoundedTensorSublattice (F.p A)) : S = F.E Bᶜ := by
  refine le_antisymm (le_of_toSubmodule_le fun w hw => (mem_E_compl_iff_p_eq_zero F B w).2 ?_) (le_of_toSubmodule_le fun w hw => ?_)
  · have := mem_inf_toSubmodule.2 ⟨F.p_mem_E B w, invariant_iff_maps_mem.1 (hS B) w hw⟩
    rw [h.inf_eq_bot] at this
    exact mem_bot_toSubmodule_iff.1 this
  · obtain ⟨b, hb, s, hs, rfl⟩ := mem_sup_toSubmodule.1 (h.sup_eq_top ▸ mem_top_toSubmodule w)
    rw [← F.mem_to_submodule_iff_proj_eq_self.1 hw, map_add, p_eq_zero_of_disjoint_support (B := Bᶜ) hb fun k hk hk' => hk' hk, zero_add]
    exact invariant_iff_maps_mem.1 (hS _) s hs
theorem represents_of_steps_and_invariance (F : ProjectionDecomposition M I) {c : LocalModels.CellDecomposition M} {f : I → ℤ}
    (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).BoundedTensorSublattice (F.p A)) : F.DegreeCompatible c f := by
  intro a
  refine ⟨by rw [c.int.1 a, hz]; congr 1; ext k; simp only [Set.mem_setOf_eq, Int.ceil_le], ?_⟩
  have hc := isCompl_step_one_sub_ceil c (-⌈a⌉)
  rw [neg_neg, hz] at hc
  rw [c.boundedBy_dual.1 a, eq_E_compl_of_invariant F hc (hz' _)]
  congr 1
  ext k
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, ← Int.cast_neg, ← Int.ceil_le]
  omega
theorem eq_E_of_fiber_intersections (F : ProjectionDecomposition M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.IsFiberStable m S)
    {A : ℤ → Set I} (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) :
    S = F.E {k | k ∈ A (m k)} := by
  classical
  have e := fun w => F.sum_p_inter_fibers_apply m Set.univ w
  simp only [Set.univ_inter, p_univ_apply] at e
  refine le_antisymm (le_of_toSubmodule_le fun w hw => ?_) (le_of_toSubmodule_le fun w hw => ?_) <;> rw [← e w] <;>
    refine Submodule.sum_mem _ fun n hn => ?_ <;> obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
  · have h1 := mem_inf_toSubmodule.2 ⟨hS (m k) w hw, F.p_mem_E _ w⟩
    rw [h k, ← E_inter] at h1
    exact toSubmodule_mono (E_mono fun l hl => by
      rw [Set.mem_setOf_eq, (show m l = m k from hl.2)]; exact hl.1) h1
  · have h1 := p_mem_E_of_inter_subset (B := {l | m l = m k}) (C := A (m k) ∩ {l | m l = m k}) hw
      fun l hl hl' => ⟨(show m l = m k from hl') ▸ hl, hl'⟩
    rw [E_inter, ← h k] at h1
    exact (mem_inf_toSubmodule.1 h1).1
theorem invariant_proj_of_invariant_coords (F : ProjectionDecomposition M I) {S : M.Sub Unit} (h : ∀ k, S.BoundedTensorSublattice (F.pr k).1) (A : Set I) :
    S.BoundedTensorSublattice (F.p A) := by
  show S.BoundedTensorSublattice (F.P A).1
  refine Finset.sum_induction _ (fun u : M.toSubmoduleModel.endomorphismAlgebra => S.BoundedTensorSublattice u.1)
    (fun u v hu hv x hx => S.1.add_mem (hu x hx) (hv x hx)) (fun x _ => S.1.zero_mem) fun k _ => ?_
  split_ifs
  exacts [h k, fun x _ => S.1.zero_mem]
theorem P_singleton (F : ProjectionDecomposition M I) (k : I) : F.P {k} = F.pr k := P_singleton_eq_pr F k
def abelianProd (F : ProjectionDecomposition M I) (G : ProjectionDecomposition M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) :
    ProjectionDecomposition M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  trace_zero_on_real_span q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.trace_zero_on_real_span _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.trace_zero_on_real_span _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem product_P_preimage_fst (F : ProjectionDecomposition M I) (G : ProjectionDecomposition M J) (h) (A : Set I) :
    (F.abelianProd G h).P {q | q.1 ∈ A} = F.P A := by
  classical
  simp only [ProjectionDecomposition.P, ProjectionDecomposition.abelianProd, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact (Finset.sum_congr rfl fun l _ => if_pos hk).trans
      (by rw [← Finset.mul_sum, G.sum, mul_one])
  · exact Finset.sum_eq_zero fun l _ => if_neg hk
theorem product_P_preimage_snd (F : ProjectionDecomposition M I) (G : ProjectionDecomposition M J) (h) (B : Set J) :
    (F.abelianProd G h).P {q | q.2 ∈ B} = G.P B := by
  classical
  simp only [ProjectionDecomposition.P, ProjectionDecomposition.abelianProd, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · exact (Finset.sum_congr rfl fun k _ => if_pos hl).trans
      (by rw [← Finset.sum_mul, F.sum, one_mul])
  · exact Finset.sum_eq_zero fun k _ => if_neg hl
private theorem abelianProd_E_fst (F : ProjectionDecomposition M I) (G : ProjectionDecomposition M J) (h) (A : Set I) :
    (F.abelianProd G h).E {q | q.1 ∈ A} = F.E A :=
  congrArg (SubmoduleModel.Sub.mapEnd · ⊤) (F.product_P_preimage_fst G h A)
private theorem abelianProd_E_snd (F : ProjectionDecomposition M I) (G : ProjectionDecomposition M J) (h) (B : Set J) :
    (F.abelianProd G h).E {q | q.2 ∈ B} = G.E B :=
  congrArg (SubmoduleModel.Sub.mapEnd · ⊤) (F.product_P_preimage_snd G h B)
def ofProjectionChain (Q : ℕ → M.toSubmoduleModel.endomorphismAlgebra) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0)
    (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    ProjectionDecomposition M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  trace_zero_on_real_span i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn,
      sub_zero]
theorem projection_chain_P_tail (Q : ℕ → M.toSubmoduleModel.endomorphismAlgebra) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (ofProjectionChain Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  calc (ofProjectionChain Q n h₀ hn mul).P {i | k ≤ i}
      = ∑ i : Fin n, (Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))) :=
        Finset.sum_congr rfl fun i _ => by
          split_ifs with hi
          · have hi' : (k : ℕ) ≤ i := hi
            rw [max_eq_right hi', max_eq_right (by omega)]
            rfl
          · have hi' : ¬(k : ℕ) ≤ i := hi
            rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
    _ = Q k := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))),
          Finset.sum_range_sub', max_eq_left (Nat.zero_le _), max_eq_right k.2.le, hn, sub_zero]
end ProjectionDecomposition

theorem exists_glb_finite_approx (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Filtration2.IsOpposite α α') (t : ℝ) :
    ∃ (q : M.toSubmoduleModel.endomorphismAlgebra) (y : M.F), q * q = q ∧ (∀ w, w ∈ toSubmodule2 (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ toSubmodule2 (y.step 0) ↔ q.1 w = 0) ∧ Filtration2.CancelsOnSteps α α' y ∧
      (∀ u u', Filtration2.IsOpposite u u' → Filtration2.CancelsOnSteps u u' α → Filtration2.CancelsOnSteps u u' α' → Filtration2.CancelsOnSteps u u' y) ∧
      ∀ x, Filtration2.CancelsOnSteps α α' x → ∀ b, (x.step b).BoundedTensorSublattice q.1 := by
  obtain ⟨F, hz, hz', -, hS⟩ := exists_cell_projection_decomposition (primePowerCell p h 0 (-t) 1)
  refine ⟨F.P {k | 0 ≤ (k : ℤ)}, (primePowerCell p h 0 (-t) 1).z'.translate2 (-1),
    by rw [F.P_mul_P, Set.inter_self], fun w => ?_, fun w => ?_,
    fun a => (cancels_on_steps_of_discretization h 0 (-t) 1).2 _,
    fun u u' hu h₁ h₂ a => (cancels_on_rounded_pair h 0 (-t) 1 hu h₁ h₂).2 _,
    fun x hx b => ProjectionDecomposition.invariant_proj_of_invariant_coords F (hS _ (rounded_pair_cancels_on_steps h 0 (-t) 1 hx b)) _⟩
  · rw [show α.step t = (primePowerCell p h 0 (-t) 1).z.step ((0 : ℤ) : ℝ) by rw [rounded_pair_z_eq_normalize_trunc]; norm_num [normalizeTrunc,
      Filtration2.step_truncate, Filtration2.smul_eq_actOn, Filtration2.scale_one], hz]
    exact F.mem_to_submodule_iff_proj_eq_self
  · rw [Filtration2.step_translate, show (0 : ℝ) - -1 = -((-1 : ℤ) : ℝ) by norm_num, hz']
    refine (Iff.of_eq (congrArg (w ∈ toSubmodule2 ·) (congrArg F.E (Set.ext fun k => ?_)))).trans
      (ProjectionDecomposition.mem_E_compl_iff_p_eq_zero F _ w)
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
structure GaussianRayAgreement (e : LocalModels.CellDecomposition M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I]
    extends ProjectionDecomposition M I where
  m : I → ℤ
  a : I → ℝ
  mLeN : ∀ k, |m k| ≤ e.R
  coeffMem : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  gradedPiece_eq_image : ∀ k, toProjectionDecomposition.E {l | m l = m k} = gradedPiece e (m k)
  eval_pairing_cancels : ∀ n S, Filtration2.IsCellSplit e.z e.z' S → S.mapEnd (toProjectionDecomposition.P {l | m l = n}) ≤ S
  le : ∀ s, toProjectionDecomposition.E {k | s ≤ a k} ≤ (α.truncate2 ϱ).step s
  good : ∀ t ∈ Γ, toProjectionDecomposition.E {k | t ≤ a k} = (α.truncate2 ϱ).step t
  bounded_images_form_sublattice : ∀ x : M.F, Filtration2.CancelsOnSteps e.z e.z' x → Filtration2.CancelsOnSteps α α' x → ∀ t A,
    (x.step t).BoundedTensorSublattice (toProjectionDecomposition.p A)

theorem exists_graded_piece_decomposition (e : LocalModels.CellDecomposition M) : ∃ F : ProjectionDecomposition M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = gradedPiece e k) ∧ ∀ k S, Filtration2.IsCellSplit e.z e.z' S → S.BoundedTensorSublattice (F.pr k).1 := by
  obtain ⟨F, -, -, h, hS⟩ := exists_cell_projection_decomposition e
  exact ⟨F, h, fun k S hk => hS S hk k⟩
theorem exists_truncated_step_projections (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Filtration2.IsOpposite α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toSubmoduleModel.endomorphismAlgebra, (∀ t, SubmoduleModel.Sub.mapEnd (q t) ⊤ = (α.truncate2 ϱ).step t) ∧
      (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧
      (∀ x, Filtration2.CancelsOnSteps α α' x → ∀ t b, (x.step b).BoundedTensorSublattice (q t).1) ∧
      ∀ (e : LocalModels.CellDecomposition M) (u : M.toSubmoduleModel.endomorphismAlgebra), Filtration2.CancelsOnSteps e.z e.z' α → Filtration2.CancelsOnSteps e.z e.z' α' →
        (∀ S, Filtration2.IsCellSplit e.z e.z' S → S.BoundedTensorSublattice u.1) → ∀ t, Commute u (q t) := by
  choose Q y hScaledQLe hP hN hy hCoordValid2 hQx using fun t => exists_glb_finite_approx p h t
  have hQCommute : ∀ s t, Commute (Q s) (Q t) := fun s t =>
    commute_of_invariant_range_kernel (hScaledQLe t) (hP t) (hN t) (hQx s α h.compatible_left t) (hQx s _ (hy t) 0)
  have L : ∀ s t, s ≤ t → Q s * Q t = Q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (hP s _).1 (toSubmodule_mono (α.anti hst) ((hP t _).2
      (LinearMap.congr_fun (congrArg Subtype.val (hScaledQLe t)) w))))
  refine ⟨fun t => if t ≤ -(ϱ : ℝ) then 1 else if t ≤ ϱ then Q t else 0, fun t => ?_,
    fun t ht => if_pos ht,
    fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩ <;> dsimp only
  · rw [Filtration2.step_truncate, NNReal.coe_natCast]
    split_ifs
    · exact mapEnd_top_eq_of_mem_iff_fixed (mul_one 1) fun w => ⟨fun _ => rfl, fun _ => mem_top_toSubmodule w⟩
    · exact mapEnd_top_eq_of_mem_iff_fixed (hScaledQLe t) (hP t)
    · refine mapEnd_top_eq_of_mem_iff_fixed (mul_zero 0) fun w => ?_
      rw [mem_bot_toSubmodule_iff]
      exact ⟨fun e => by subst e; exact map_zero _, fun e => e.symm⟩
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst]
      split_ifs <;> first | exact one_mul _ | exact mul_zero _ | exact L s t hst | skip
      all_goals (exfalso; linarith)
    · rw [max_eq_left hst]
      split_ifs <;> first | exact mul_one _ | exact zero_mul _ | skip
      all_goals first | exact (hQCommute s t).eq.trans (L t s hst) | skip
      all_goals (exfalso; linarith)
  · split_ifs
    exacts [fun z hz => hz, hQx t x hx b, fun z _ => (x.step b).1.zero_mem]
  · split_ifs
    exacts [Commute.one_right u, commute_of_invariant_range_kernel (hScaledQLe t) (hP t) (hN t) (hu _ (h₁ t))
      (hu _ (hCoordValid2 t e.z e.z' e.of_equiv2 h₁ h₂ 0)), Commute.zero_right u]
theorem exists_finite_chain_decomposition {q : ℝ → M.toSubmoduleModel.endomorphismAlgebra} {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : ProjectionDecomposition M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  have mem : ∀ s, s ∈ T ↔ s = -ϱ ∨ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ := by simp [hT]
  let f := T.orderEmbOfFin rfl
  obtain ⟨i₀, hi₀⟩ := (Finset.range_orderEmbOfFin T rfl).ge ((mem _).2 (.inl rfl))
  let Q : ℕ → M.toSubmoduleModel.endomorphismAlgebra := fun k => if hk : k < T.card then q (f ⟨k, hk⟩) else 0
  have hQMul : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    rcases le_total i j with hij | hij
    · rw [max_eq_right hij]
      by_cases hj : j < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hj), dif_pos hj, mul,
          max_eq_right (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hj, mul_zero]
    · rw [max_eq_left hij]
      by_cases hi : i < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hi), dif_pos hi, mul,
          max_eq_left (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hi, zero_mul]
  refine ⟨T.card, ProjectionDecomposition.ofProjectionChain Q T.card ?_ (by simp [Q]) hQMul, f, fun i => ?_,
    fun s hs => (Finset.range_orderEmbOfFin T rfl).ge ((mem s).2 (.inr hs)), fun i => ?_,
    fun i => ?_⟩
  · simp only [Q, dif_pos i₀.pos]
    exact one _ (by rw [← hi₀]; exact f.monotone (Nat.zero_le _))
  · rcases (mem _).1 (Finset.orderEmbOfFin_mem T rfl i) with h | h
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · exact h.2
  · rw [show {j | f i ≤ f j} = {j | i ≤ j} from Set.ext fun j => f.le_iff_le, ProjectionDecomposition.projection_chain_P_tail]
    simp [Q]
  · by_cases hi : (i : ℕ) + 1 < T.card
    exacts [⟨f i, f ⟨i + 1, hi⟩, .inl (by simp [Q, hi, ProjectionDecomposition.ofProjectionChain])⟩,
      ⟨f i, f i, .inr (by simp [Q, hi, ProjectionDecomposition.ofProjectionChain])⟩]
theorem local_model_log_estimate (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Filtration2.IsOpposite α α') (ϱ : ℕ) (e : LocalModels.CellDecomposition M)
    (h₁ : Filtration2.CancelsOnSteps e.z e.z' α) (h₂ : Filtration2.CancelsOnSteps e.z e.z' α') {Γ : Set ℝ}
    (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (GaussianRayAgreement e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hFSpec⟩ := exists_graded_piece_decomposition e
  obtain ⟨q, hq, one, mul, hProjectionSpec, comm⟩ := exists_truncated_step_projections p h ϱ
  obtain ⟨N, G, t, hNSpec4, hGSpec3, hTSpec, hNGTSpec⟩ :=
    exists_finite_chain_decomposition (ϱ := (ϱ : ℝ)) (Nat.cast_nonneg _) one mul hΓ
  have hc : ∀ k l, Commute (F.pr k) (G.pr l) := fun k l => by
    have hu := comm e _ h₁ h₂ (hFSpec k)
    obtain ⟨s, s', hl | hl⟩ := hNGTSpec l <;> rw [hl]
    exacts [(hu s).sub_right (hu s'), hu s]
  have hG : ∀ x, Filtration2.CancelsOnSteps α α' x → ∀ s l, (x.step s).BoundedTensorSublattice (G.pr l).1 := fun x hx s l => by
    obtain ⟨r, r', hl | hl⟩ := hNGTSpec l <;> rw [hl]
    exacts [invariant_sub (hProjectionSpec x hx r s) (hProjectionSpec x hx r' s), hProjectionSpec x hx r s]
  have hle : ∀ s, (F.abelianProd G hc).E {k | s ≤ t k.2} ≤ (α.truncate2 ϱ).step s := fun s =>
    (ProjectionDecomposition.abelianProd_E_snd F G hc {i | s ≤ t i}).trans_le (G.E_le_of_singletons fun i hi =>
      ((ProjectionDecomposition.E_mono (F := G) (B := {j | t i ≤ t j}) fun j hj => by
        rw [Set.mem_singleton_iff.1 hj]; exact le_refl (t i)).trans_eq
        ((congrArg (SubmoduleModel.Sub.mapEnd · ⊤) (hTSpec i)).trans (hq _))).trans ((α.truncate2 ϱ).anti hi))
  refine ⟨Finset.Icc (-e.R : ℤ) e.R × Fin N, inferInstance, ⟨{
    toProjectionDecomposition := F.abelianProd G hc
    m := fun k => k.1
    a := fun k => t k.2
    mLeN := fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2)
    coeffMem := fun k => hNSpec4 k.2
    gradedPiece_eq_image := fun k => (ProjectionDecomposition.abelianProd_E_fst F G hc {x | (x : ℤ) = k.1}).trans
      ((congrArg F.E (Set.ext fun x => Subtype.ext_iff.symm)).trans (hF k.1))
    eval_pairing_cancels := fun n S hS =>
      (congrArg (S.mapEnd · ≤ S) (ProjectionDecomposition.product_P_preimage_fst F G hc {x | (x : ℤ) = n})).mpr
      (invariant_iff_map_le.1 (ProjectionDecomposition.invariant_proj_of_invariant_coords F (hFSpec · S hS) _))
    le := hle
    good := fun s hs => (hle s).antisymm (by
      show _ ≤ (F.abelianProd G hc).E {q | q.2 ∈ {i | s ≤ t i}}
      rw [ProjectionDecomposition.abelianProd_E_snd, Filtration2.step_truncate, NNReal.coe_natCast]
      split_ifs with h₃ h₄
      · exact (G.E_eq_top_of_forall_mem (A := {i | s ≤ t i}) fun i => h₃.trans (hNSpec4 i).1).ge
      · obtain ⟨i, rfl⟩ := hGSpec3 s ⟨hs, (not_le.1 h₃).le, h₄⟩
        rw [ProjectionDecomposition.E, hTSpec, hq, Filtration2.step_truncate, NNReal.coe_natCast, if_neg h₃, if_pos h₄]
      · exact bot_le)
    bounded_images_form_sublattice := fun x hx hx' s A =>
      ProjectionDecomposition.invariant_proj_of_invariant_coords _ (fun k => invariant_mul (hFSpec k.1 _ (hx s)) (hG x hx' s k.2)) A }⟩⟩
end AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
