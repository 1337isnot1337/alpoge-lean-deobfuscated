/- Reading edition
Constructs finite decompositions from commuting projections and nested chains, then
combines them to represent graded pieces and selected steps of a truncated filtration.
-/

module

public import P.PrimeCoordinates.C.CoordinateSplittingAndCommutation
public import P.PrimeCoordinates.R.RoundedOppositeJetComparison

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem invariant_iff_maps_mem {S : M.Sub Unit} {u : Module.End K M.W} : S.BoundedTensorSublattice u ↔ ∀ w ∈ toSubmodule2 S, u w ∈ toSubmodule2 S :=
  ⟨fun h _ hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem invariant_iff_map_le {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toSubmoduleModel.endomorphismAlgebra} : S.BoundedTensorSublattice u.1 ↔ S.mapEnd u ≤ S :=
  ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩
theorem mem_complement_iff_proj_eq_zero {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ toSubmodule2 P ↔ q w = w)
    (hq : ∀ w, q w ∈ toSubmodule2 P) (h : IsCompl P N) (hN : N.BoundedTensorSublattice q) (w : M.W) : w ∈ toSubmodule2 N ↔ q w = 0 := by
  have zero : ∀ w ∈ toSubmodule2 N, q w = 0 := fun w hw => mem_bot_toSubmodule_iff.1 (h.inf_eq_bot ▸ ⟨hq w, invariant_iff_maps_mem.1 hN w hw⟩)
  refine ⟨zero w, fun h0 => ?_⟩
  obtain ⟨u, hu, v, hWitness, rfl⟩ := mem_sup_toSubmodule.1 (h.sup_eq_top ▸ mem_top_toSubmodule w)
  rw [map_add, zero v hWitness, (hP u).1 hu, add_zero] at h0
  rwa [h0, zero_add]
theorem commute_of_invariant_range_kernel {P N : M.Sub Unit} {q u : M.toSubmoduleModel.endomorphismAlgebra} (hq : q * q = q)
    (hP : ∀ w, w ∈ toSubmodule2 P ↔ q.1 w = w) (hN : ∀ w, w ∈ toSubmodule2 N ↔ q.1 w = 0) (h : P.BoundedTensorSublattice u.1) (h' : N.BoundedTensorSublattice u.1) :
    Commute u q := by
  have idem : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h₁ := (hP _).1 (invariant_iff_maps_mem.1 h _ ((hP _).2 (idem w)))
  have h₂ := (hN _).1 (invariant_iff_maps_mem.1 h' (w - q.1 w) ((hN _).2 (by rw [map_sub, idem, sub_self])))
  rw [map_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
theorem isCompl_step_one_sub_ceil (c : LocalModels.CellDecomposition M) (n : ℤ) : IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  have box := c.int.box_step_eq_iSup_int c.boundedBy_dual
  rw [c.of_equiv2] at box
  constructor
  · have := box 1
    rw [Filtration2.zero_step, ite_eq_right (by norm_num)] at this
    refine disjoint_iff.2 (bot_unique (this ▸ le_iSup_of_le (n + 1) (le_of_eq ?_)))
    congr 3; ring
  · have := box 0
    rw [Filtration2.zero_step, ite_eq_left (by norm_num)] at this
    refine codisjoint_iff.2 (top_unique (this ▸ iSup_le fun a => ?_))
    rcases le_or_gt (n + 1) a with h | h
    · exact inf_le_left.trans ((c.z.anti (Int.cast_le.2 h)).trans le_sup_left)
    · exact inf_le_right.trans ((c.z'.anti (Int.cast_le.2 (by omega))).trans le_sup_right)

namespace ProjectionDecomposition
theorem represents_of_steps_and_invariance (F : ProjectionDecomposition M I) {c : LocalModels.CellDecomposition M} {f : I → ℤ} (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).BoundedTensorSublattice (F.p A)) : F.DegreeCompatible c f := fun a => by
  constructor
  · rw [c.int.1, hz]; simp only [Int.ceil_le]
  · rw [c.boundedBy_dual.1]
    have h := isCompl_step_one_sub_ceil c (-⌈a⌉)
    rw [hz, neg_neg] at h
    have e := mem_complement_iff_proj_eq_zero (fun _ => F.mem_E_iff) (F.p_mem_E _) h (hz' _ _)
    have le : ∀ k, a ≤ -f k ↔ ⌈a⌉ ≤ -f k := fun k => by rw [Int.ceil_le, Int.cast_neg]
    simp only [le]
    exact le_antisymm (le_of_toSubmodule_le fun w hw => mem_E_of_p_eq_zero (F.mem_E_iff.2 (F.p_univ_apply w)) ((e w).1 hw) (by tiles))
      (le_of_toSubmodule_le fun w hw => (e w).2 (p_eq_zero_of_disjoint_support hw (by tiles)))
theorem eq_E_of_fiber_intersections (F : ProjectionDecomposition M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.IsFiberStable m S) {A : ℤ → Set I}
    (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) : S = F.E {k | k ∈ A (m k)} := by
  refine le_antisymm (le_of_toSubmodule_le fun w hw => ?_) (F.E_le_of_singletons fun k hk => le_trans ?_ ((h k).ge.trans inf_le_left))
  · rw [← F.p_univ_apply w, ← F.sum_p_inter_fibers_apply m]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
    rw [Set.univ_inter]
    have : F.p {l | m l = m k} w ∈ toSubmodule2 (S ⊓ F.E {l | m l = m k}) := ⟨hS _ w hw, F.p_mem_E _ w⟩
    rw [h, ← E_inter] at this
    exact toSubmodule_mono (E_mono fun l hl => by rw [Set.mem_ofPred_eq, show m l = m k from hl.2]; exact hl.1) this
  · exact le_inf (E_mono (Set.singleton_subset_iff.2 hk)) (E_mono (Set.singleton_subset_iff.2 rfl))
theorem invariant_proj_of_invariant_coords (F : ProjectionDecomposition M I) {S : M.Sub Unit} (h : ∀ k, S.BoundedTensorSublattice (F.pr k).1) (A : Set I) : S.BoundedTensorSublattice (F.p A) := by
  refine invariant_iff_maps_mem.2 fun w hw => ?_
  simp only [p, P, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  exacts [invariant_iff_maps_mem.1 (h k) w hw, Submodule.zero_mem _]
theorem P_singleton (F : ProjectionDecomposition M I) (k : I) : F.P {k} = F.pr k := by
  rw [P, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), ite_eq_left (Set.mem_singleton k)]

def abelianProd (F : ProjectionDecomposition M I) (G : ProjectionDecomposition M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) : ProjectionDecomposition M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  trace_zero_on_real_span q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.trace_zero_on_real_span _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.trace_zero_on_real_span _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem product_P_preimage_fst (F : ProjectionDecomposition M I) (G : ProjectionDecomposition M J) (h) (A : Set I) : (F.abelianProd G h).P {q | q.1 ∈ A} = F.P A := by
  simp only [P, abelianProd, Fintype.sum_prod_type, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.mul_sum, G.sum]
theorem product_P_preimage_snd (F : ProjectionDecomposition M I) (G : ProjectionDecomposition M J) (h) (B : Set J) : (F.abelianProd G h).P {q | q.2 ∈ B} = G.P B := by
  simp only [P, abelianProd, Fintype.sum_prod_type_right, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.sum_mul, F.sum]

def ofProjectionChain (Q : ℕ → M.toSubmoduleModel.endomorphismAlgebra) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0) (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    ProjectionDecomposition M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  trace_zero_on_real_span i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn, sub_zero]
theorem projection_chain_P_tail (Q : ℕ → M.toSubmoduleModel.endomorphismAlgebra) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (ofProjectionChain Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  simp only [P, ofProjectionChain, Set.mem_ofPred_eq, Fin.le_def]
  have := Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i then Q i - Q (i + 1) else 0) n
  rw [← Finset.sum_filter (s := Finset.range n),
    show (Finset.range n).filter ((k : ℕ) ≤ ·) = Finset.Ico (k : ℕ) n by ext; simp [and_comm],
    Finset.sum_Ico_eq_sub _ k.2.le, Finset.sum_range_sub', Finset.sum_range_sub', hn] at this
  convert this using 1
  abel
end ProjectionDecomposition

theorem exists_glb_finite_approx (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Filtration2.IsOpposite α α') (t : ℝ) :
    ∃ (q : M.toSubmoduleModel.endomorphismAlgebra) (y : M.F), q * q = q ∧ (∀ w, w ∈ toSubmodule2 (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ toSubmodule2 (y.step 0) ↔ q.1 w = 0) ∧ Filtration2.CancelsOnSteps α α' y ∧
      (∀ u u', Filtration2.IsOpposite u u' → Filtration2.CancelsOnSteps u u' α → Filtration2.CancelsOnSteps u u' α' → Filtration2.CancelsOnSteps u u' y) ∧
      ∀ x, Filtration2.CancelsOnSteps α α' x → ∀ b, (x.step b).BoundedTensorSublattice q.1 := by
  let c := primePowerCell p h 0 (1 - t) 1
  obtain ⟨π, idem, -, -, im, -, -, keep⟩ := c.exists_idempotent_of_opposite
  have st : ∀ x, Filtration2.CancelsOnSteps α α' x → ∀ b, (x.step b).BoundedTensorSublattice (π 1).1 := fun x hx b =>
    invariant_iff_map_le.2 ((keep _).1 (rounded_pair_cancels_on_steps h 0 (1 - t) 1 hx b) 1)
  have hR : c.R = 1 := (exists_cellDecomposition h (inv_prime_pow_ne_zero p 0) (1 - t) (1 * p ^ 0)).choose_spec.1.trans (by simp)
  have z₁ : c.z.step (0 + 1 : ℤ) = α.step t := by
    rw [rounded_pair_z_eq_normalize_trunc, normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp
  have low := c.boundedBy_dual.2.1
  have hP : ∀ w, w ∈ toSubmodule2 (α.step t) ↔ (π 1).1 w = w := fun w => by
    rw [← mem_idempotent_range_iff (idem 1), im, ← z₁, show c.z'.step (-(1 : ℤ)) = ⊤ by simpa [hR] using low]
    simp
  have compl := isCompl_step_one_sub_ceil c 0
  rw [z₁, neg_zero, Int.cast_zero] at compl
  exact ⟨π 1, c.z', idem 1, hP, mem_complement_iff_proj_eq_zero hP (fun w => (hP _).2 (LinearMap.congr_fun
    (congrArg Subtype.val (idem 1)) w)) compl (st _ (cancels_on_steps_of_discretization h 0 (1 - t) 1).2 0), (cancels_on_steps_of_discretization h 0 (1 - t) 1).2,
    fun u u' hu h₁ h₂ => (cancels_on_rounded_pair h 0 (1 - t) 1 hu h₁ h₂).2, st⟩

structure GaussianRayAgreement (e : LocalModels.CellDecomposition M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I] extends ProjectionDecomposition M I where
  m : I → ℤ
  a : I → ℝ
  hMBound9 : ∀ k, |m k| ≤ e.R
  a_mem_Icc : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  gradedPiece_eq_image : ∀ k, toProjectionDecomposition.E {l | m l = m k} = gradedPiece e (m k)
  eval_pairing_cancels : ∀ n S, Filtration2.IsCellSplit e.z e.z' S → S.mapEnd (toProjectionDecomposition.P {l | m l = n}) ≤ S
  le : ∀ s, toProjectionDecomposition.E {k | s ≤ a k} ≤ (α.truncate2 ϱ).step s
  good : ∀ t ∈ Γ, toProjectionDecomposition.E {k | t ≤ a k} = (α.truncate2 ϱ).step t
  bounded_images_form_sublattice : ∀ x : M.F, Filtration2.CancelsOnSteps e.z e.z' x → Filtration2.CancelsOnSteps α α' x → ∀ t A, (x.step t).BoundedTensorSublattice (toProjectionDecomposition.p A)

theorem exists_graded_piece_decomposition (e : LocalModels.CellDecomposition M) : ∃ F : ProjectionDecomposition M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = gradedPiece e k) ∧ ∀ k S, Filtration2.IsCellSplit e.z e.z' S → S.BoundedTensorSublattice (F.pr k).1 := by
  obtain ⟨π, idem, trace_zero_on_real_span, sum, im, -, -, keep⟩ := e.exists_idempotent_of_opposite
  refine ⟨⟨fun k => π k, fun k => idem k, fun k l h => trace_zero_on_real_span k l fun e => h (Subtype.ext e), ?_⟩, fun k => ?_,
    fun k S hS => invariant_iff_map_le.2 ((keep S).1 hS k)⟩
  · rw [Finset.sum_coe_sort _ π, sum]
  · rw [ProjectionDecomposition.E, ProjectionDecomposition.P_singleton]; exact im k

theorem exists_truncated_step_projections (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Filtration2.IsOpposite α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toSubmoduleModel.endomorphismAlgebra, (∀ t, SubmoduleModel.Sub.mapEnd (q t) ⊤ = (α.truncate2 ϱ).step t) ∧ (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧ (∀ x, Filtration2.CancelsOnSteps α α' x → ∀ t b, (x.step b).BoundedTensorSublattice (q t).1) ∧
      ∀ (e : LocalModels.CellDecomposition M) (u : M.toSubmoduleModel.endomorphismAlgebra), Filtration2.CancelsOnSteps e.z e.z' α → Filtration2.CancelsOnSteps e.z e.z' α' →
        (∀ S, Filtration2.IsCellSplit e.z e.z' S → S.BoundedTensorSublattice u.1) → ∀ t, Commute u (q t) := by
  choose q y idem im ker hy hy' st using exists_glb_finite_approx p h
  have self : Filtration2.CancelsOnSteps α α' α := (h.compatible_iff_inner_add_eq_zero α).2 (compatible_self_of_box_eq_zero h)
  have comm : ∀ s t, Commute (q s) (q t) := fun s t =>
    commute_of_invariant_range_kernel (idem t) (im t) (ker t) (st s α self t) (st s _ (hy t) 0)
  have mul : ∀ s t, s ≤ t → q s * q t = q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (im s _).1 (toSubmodule_mono (α.anti hst) ((im t _).2 (LinearMap.congr_fun (congrArg Subtype.val (idem t)) w))))
  let q' : ℝ → M.toSubmoduleModel.endomorphismAlgebra := fun t => if t ≤ -ϱ then 1 else if t ≤ ϱ then q t else 0
  have cases : ∀ t, q' t = 1 ∨ q' t = q t ∨ q' t = 0 := fun t => by simp only [q']; split_ifs <;> simp
  have mul' : ∀ s t, s ≤ t → q' s * q' t = q' t ∧ q' t * q' s = q' t := fun s t hst => by
    simp only [q']
    split_ifs <;> first | (exfalso; linarith) | simp [mul s t hst, (comm t s).eq]
  refine ⟨q', fun t => ?_, fun t ht => ite_eq_left ht, fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩
  · have one_sub_projector_idempotent := (mul' t t le_rfl).1
    refine SubmoduleModel.Sub.ext fun x => (mem_idempotent_range_iff one_sub_projector_idempotent (w := x ())).trans ?_
    simp only [q', Filtration2.step_truncate, NNReal.coe_natCast]
    split_ifs
    · exact iff_of_true rfl trivial
    · exact (im t _).symm
    · exact eq_comm.trans mem_bot_toSubmodule_iff.symm
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst, (mul' s t hst).1]
    · rw [max_eq_left hst, (mul' t s hst).2]
  · rcases cases t with e | e | e <;> rw [e]
    exacts [fun _ hw => hw, st t x hx b, fun _ _ => Submodule.zero_mem _]
  · rcases cases t with e' | e' | e' <;> rw [e']
    exacts [Commute.one_right u, commute_of_invariant_range_kernel (idem t) (im t) (ker t) (hu _ (h₁ t))
      (hu _ (hy' t _ _ e.of_equiv2 h₁ h₂ 0)), Commute.zero_right u]

theorem exists_finite_chain_decomposition {q : ℝ → M.toSubmoduleModel.endomorphismAlgebra} {ϱ : ℝ} (hRhoBound : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : ProjectionDecomposition M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin T.card ↪o ℝ, Set.range t = T := ⟨_, T.range_orderEmbOfFin rfl⟩
  have mem : ∀ i, t i ∈ Set.Icc (-ϱ) ϱ := fun i => by
    have : t i ∈ insert (-ϱ) hΓ.toFinset := hT ▸ Finset.mem_coe.1 (ht ▸ Set.mem_range_self i)
    rcases Finset.mem_insert.1 this with e | e
    · rw [e]; exact Set.left_mem_Icc.2 (neg_le_self hRhoBound)
    · exact (hΓ.mem_toFinset.1 e).2
  have surj : ∀ s ∈ insert (-ϱ) hΓ.toFinset, ∃ i, t i = s := fun s hs =>
    show s ∈ Set.range t from ht ▸ Finset.mem_coe.2 (hT ▸ hs)
  obtain ⟨i₀, hi₀⟩ := surj _ (Finset.mem_insert_self _ _)
  let Q : ℕ → M.toSubmoduleModel.endomorphismAlgebra := fun i => if h : i < T.card then q (t ⟨i, h⟩) else 0
  have hQValues : ∀ i : Fin T.card, Q i = q (t i) := fun i => dite_eq_left i.2
  have hQZero : ∀ i, ¬i < T.card → Q i = 0 := fun i hi => dite_eq_right hi
  have hQZero2 : Q 0 = 1 := (hQValues ⟨0, i₀.pos⟩).trans (one _ (hi₀ ▸ t.monotone (Nat.zero_le _)))
  have hQMul : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    by_cases hi : i < T.card
    · by_cases hj : j < T.card
      · rw [hQValues ⟨i, hi⟩, hQValues ⟨j, hj⟩, mul, ← t.monotone.map_max]; exact (hQValues _).symm
      · rw [hQZero j hj, hQZero (max i j) (by omega), mul_zero]
    · rw [hQZero i hi, hQZero (max i j) (by omega), zero_mul]
  refine ⟨_, ProjectionDecomposition.ofProjectionChain Q T.card hQZero2 (hQZero _ (lt_irrefl _)) hQMul, t, mem,
    fun s hs => surj s (Finset.mem_insert_of_mem (hΓ.mem_toFinset.2 hs)), fun i => ?_, fun i => ?_⟩
  · simp only [t.le_iff_le]
    rw [ProjectionDecomposition.projection_chain_P_tail, hQValues]
  · by_cases hi : (i : ℕ) + 1 < T.card
    · exact ⟨_, _, .inl (congrArg₂ (· - ·) (hQValues i) (hQValues ⟨_, hi⟩))⟩
    · exact ⟨_, 0, .inr ((congrArg₂ (· - ·) (hQValues i) (hQZero _ hi)).trans (sub_zero _))⟩

theorem local_model_log_estimate (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Filtration2.IsOpposite α α') (ϱ : ℕ) (e : LocalModels.CellDecomposition M)
    (h₁ : Filtration2.CancelsOnSteps e.z e.z' α) (h₂ : Filtration2.CancelsOnSteps e.z e.z' α') {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (GaussianRayAgreement e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hF'⟩ := exists_graded_piece_decomposition e
  obtain ⟨q, im, one, mul, st, comm⟩ := exists_truncated_step_projections p h ϱ
  obtain ⟨n, G, t, mem, surj, hG, hG'⟩ := exists_finite_chain_decomposition ϱ.cast_nonneg one mul hΓ
  have hPrCommute : ∀ k i, Commute (F.pr k) (G.pr i) := fun k i => by
    have c := comm e _ h₁ h₂ (hF' k)
    obtain ⟨s, s', e' | e'⟩ := hG' i <;> rw [e']
    exacts [(c s).sub_right (c s'), c s]
  have left := F.product_P_preimage_fst G hPrCommute
  have right := F.product_P_preimage_snd G hPrCommute
  have pr : ∀ k, (F.abelianProd G hPrCommute).pr k = F.pr k.1 * G.pr k.2 := fun _ => rfl
  generalize F.abelianProd G hPrCommute = H at left right pr
  have cut : ∀ i, H.E {k | t i ≤ t k.2} = (α.truncate2 ϱ).step (t i) := fun i => by
    rw [← im, ← hG, ← right]; rfl
  refine ⟨_, _, ⟨⟨H, fun k => k.1, fun k => t k.2, fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2), fun k => mem _,
    fun k => ?_, fun n S hS => ?_, fun s => ?_, fun s hs => ?_, fun x hx hx' b => H.invariant_proj_of_invariant_coords fun k => ?_⟩⟩⟩
  · rw [← hF, ProjectionDecomposition.E, ProjectionDecomposition.E, ← left]
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  · have := F.invariant_proj_of_invariant_coords (fun k => hF' k S hS) {l | (l : ℤ) = n}
    rw [ProjectionDecomposition.p, ← left] at this
    exact invariant_iff_map_le.1 this
  · refine H.E_le_of_singletons fun k hk => le_trans (ProjectionDecomposition.E_mono ?_) ((cut k.2).le.trans ((α.truncate2 ϱ).anti hk))
    rintro l rfl
    exact le_refl (t l.2)
  · by_cases hs' : s ∈ Set.Icc (-ϱ : ℝ) ϱ
    · obtain ⟨i, rfl⟩ := surj s ⟨hs, hs'⟩
      exact cut i
    · rw [Filtration2.step_truncate, NNReal.coe_natCast]
      rcases not_and_or.1 hs' with h' | h'
      · rw [ite_eq_left (not_le.1 h').le]
        exact H.E_eq_top_of_forall_mem fun k => (not_le.1 h').le.trans (mem _).1
      · rw [ite_eq_right fun h'' => h' (h''.trans (neg_le_self ϱ.cast_nonneg)), ite_eq_right h']
        exact H.E_eq_bot_of_forall_not_mem fun k hk => h' (le_trans hk (mem _).2)
  · have sq : ∀ s, ∀ w ∈ toSubmodule2 (x.step b), (q s).1 w ∈ toSubmodule2 (x.step b) := fun s => invariant_iff_maps_mem.1 (st x hx' s b)
    refine invariant_iff_maps_mem.2 fun w hw => pr k ▸ invariant_iff_maps_mem.1 (hF' k.1 _ (hx b)) _ ?_
    obtain ⟨s, s', e' | e'⟩ := hG' k.2 <;> rw [e']
    exacts [Submodule.sub_mem _ (sq s w hw) (sq s' w hw), sq s w hw]
end AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
