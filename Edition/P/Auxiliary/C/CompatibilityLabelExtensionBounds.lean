/- Reading edition
Bounds the exponential valuation cost of adding nearby copies of labels and combines these
estimates to control reindexed and linearly mixed compatibility blocks.
-/

module

public import P.Auxiliary.K.KernelPairingTransformations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem WeightedTensor.ex_attach_copies_le (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.attachCopies v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · rw [WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => hM.elim (c (z (Sum.inl v₀))))]
    exact mul_nonneg (WeightedTensor.ex_nonneg F G a) (Real.exp_pos _).le
  have h := WeightedTensor.ex_copy_label_le F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => m₀) v₀ c)
    (fun x _ u hu v hVMem => by rw [mem_singleton.1 hu, mem_singleton.1 hVMem]) (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  have h₁ : halfSupportIntegral (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) ≤ Real.pi * R := by
    refine (halfSupport_le_of_close _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [halfSupport_const, zero_add])
    rintro (⟨v, hVMem⟩ | p)
    · simpa [mem_singleton.1 hVMem] using hR
    · exact hq p
  have h₂ := halfSupport_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := WeightedTensor.ex_nonneg F G a
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

def WeightedTensorFamily.attachColorCopies (e : WeightedTensorFamily A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) : WeightedTensorFamily C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  coordinateInstance := Sum.rec e.coordinateInstance fun _ => inferInstance
  T γ z := ratIndicator (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w0 := e.w0

omit [Fintype A] [Fintype C] in
theorem WeightedTensorFamily.totalWeight_attachColorCopies (e : WeightedTensorFamily A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) (z) :
    (e.attachColorCopies π c q).totalWeight z = e.totalWeight fun l => z (.inl l) := by
  refine congrArg (· + e.w0) ((Fintype.sum_sum_type fun l => (e.attachColorCopies π c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

theorem WeightedTensor.totalWeight_attachCopies (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (z) :
    (a.attachCopies v₀ c q).totalWeight z = a.totalWeight fun v => z (.inl v) := by
  refine congrArg (· + a.w0) ((Fintype.sum_sum_type fun l => (a.attachCopies v₀ c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

omit [Fintype A] in
private theorem attach_color_copies_reaches_origin_copies (s : ℝ) (t : WeightedTensorFamily B) (e : WeightedTensorFamily A) (π : C →
    A) (c : C → M) (q : Q → EuclideanPlane) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) : (contract2 s t (e.attachColorCopies π c q) k).Reaches
      ((contract2 s t (e.attachColorCopies π c fun _ : Unit => 0) k).attachCopies (M := M) (.inr (.inr ())) (fun x => x) q) := by
  refine WeightedTensor.Reaches.of_local_factorization (Sum.elim (Sum.map id (Sum.map id fun _ => q₀)) fun p =>
      .inr (.inr p)) ?_ (fun _ _ => 1)
    (fun | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id)
    (fun z => ?_) fun z _ => ?_
  · rintro ((l | l | l) | p)
    exacts [rfl, rfl, h₀.symm, rfl]
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((ite_eq_rat_indicator_mul _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
      (sum_congr rfl fun γ _ => (mul_left_comm ..).trans (congrArg _ ((mul_assoc ..).symm.trans ?_))))))
    refine congrArg (· * _) ((rat_indicator_and _ _).symm.trans (congrArg ratIndicator (propext ?_)))
    exact ⟨fun h p => (h.1 p).trans (h.2 ()), fun h => ⟨fun p => (h p).trans (h q₀).symm, fun _ => h q₀⟩⟩
  · refine ((kernel_pair_totalWeight ..).trans (Eq.symm ((WeightedTensor.totalWeight_attachCopies ..).trans
      ((kernel_pair_totalWeight ..).trans ?_)))).le
    exact congrArg₂ (· + ·) rfl ((WeightedTensorFamily.totalWeight_attachColorCopies ..).trans
        (WeightedTensorFamily.totalWeight_attachColorCopies e π c q fun l => z (.inr l)).symm)

omit [Fintype A] in
theorem ex_attach_copies_le_origin (s : ℝ) (t : WeightedTensorFamily B) (e : WeightedTensorFamily A) (π : C → A) (c : C →
    M) (q : Q → EuclideanPlane) {q₀ : Q} (h₀ : q q₀ = 0)
    (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) : (contract2 s t (e.attachColorCopies π c q) k).ex F G ≤
      (contract2 s t (e.attachColorCopies π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((attach_color_copies_reaches_origin_copies s t e π c q h₀ k).ex_le F hG).trans
    (WeightedTensor.ex_attach_copies_le F (M := M) (contract2 s t (e.attachColorCopies π c fun _ : Unit =>
        0) k) (.inr (.inr ())) (fun x => x) q hR
      (fun p => (dist_zero_right _).trans_le (hq p)) hG)

omit [Fintype A] in
open Classical in
theorem WeightedTensorFamily.matrix_block_reindex_loc (a : ι → WeightedTensorFamily A) (f : P → ι) :
    (matrixBlock fun p => a (f p)).Loc ((matrixBlock a).attachColorCopies (Prod.map f id) Prod.fst (matrixBlock a).d) := by
  let n (p : P) (y : ∀ l, (a (f p)).X l) : ∀ l, ((matrixBlock a).attachColorCopies (Prod.map f id) Prod.fst (matrixBlock a).d).X l :=
    Sum.rec (copyIndex a (f p) y) fun _ => p
  let φ (x : ∀ l, ((matrixBlock a).attachColorCopies (Prod.map f id) Prod.fst (matrixBlock a).d).X l) : ∀ o,
      (matrixBlock fun p => a (f p)).X o :=
    Option.rec (x (.inr none)) fun q =>
      if x (.inr (some ⟨f q.1, q.2⟩)) = q.1 then x (.inl (some ⟨f q.1, q.2⟩)) else none
  have hφ (p y) : φ (n p y) = copyIndex (fun p => a (f p)) p y := (eq_copy_index_iff _).2
    ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (copy_index_same y l)⟩
  refine Loc.of_finite_expansion (fun ω => n ω.1) (fun ω => (a (f ω.1)).T ω.2) (fun ω x => ?_)
    (indicator_mem_of_local_forall (matrixBlock fun p => a (f p)).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, matrix_block_tensor_expansion]) fun ω x y _ h => ?_
  · refine (congrArg _ (matrix_block_tensor_expansion ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ =>
      (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((rat_indicator_and _ _).symm.trans (congrArg ratIndicator (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | q
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (p : P) (c : Option _) => if p = q.1 then c else none)
          (h' (.inr (some ⟨f q.1, q.2⟩)) rfl) (h' (.inl (some ⟨f q.1, q.2⟩)) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (rat_indicator_ne_zero_iff.1 h).trans (hφ _ _)
    exact ((totalWeight_copyIndex (a := fun p => a (f p)) y).trans ((totalWeight_attachColorCopies ..).trans
        (totalWeight_copyIndex y)).symm).le

omit [Fintype B] in
theorem WeightedTensorFamily.origin_copy_reindex_loc (a : ι → WeightedTensorFamily A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((matrixBlock a).attachColorCopies (Prod.map f id) Prod.fst fun _ : Unit => 0).contract fun β α =>
        c α.1 * k β (Prod.map f id α)).Loc
      ((matrixBlock a).contract k) := by
  refine Loc.of_weighted_pullback (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * ratIndicator (x (.inl none) = f (x (.inr ()))))
    (DependsOnLabel.mem_localKernelMonoid (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, h (.inl none) rfl]) (fun β x => ?_)
    fun _ x _ => (totalWeight_attachColorCopies (matrixBlock a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  refine Eq.trans ?_ (congrArg _ (matrix_block_sum_eq_selected_sum a (k β) _).symm)
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single (α := P) (x (.inr ())) fun p hp => ?_).trans ?_)
  · exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left (rat_indicator_of_false fun h => hp (h ()).symm) _)
  refine (sum_congr rfl fun ω _ => ?_).trans (mul_sum ..).symm
  refine (congrArg _ ((congrArg (· * _) (rat_indicator_of_true fun _ => rfl)).trans (one_mul _))).trans ?_
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [rat_indicator_of_true h, mul_one, mul_assoc, h]
    rfl
  · rw [rat_indicator_of_false h, mul_zero, zero_mul]
    exact mul_eq_zero_of_right _ (matrix_block_tensor_zero_of_tag_ne h)

theorem ex_reindexed_matrix_block_le (s : ℝ) (t : WeightedTensorFamily B) (a : ι → WeightedTensorFamily A) (f : P → ι) (c : P →
    ℚ) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (contract2 s t (WeightedTensorFamily.matrixBlock fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (contract2 s t (WeightedTensorFamily.matrixBlock a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  refine ((kernel_pair_forward_of_loc (WeightedTensorFamily.Loc.refl2 t) (WeightedTensorFamily.matrix_block_reindex_loc a
      f) _).reaches.ex_le F hG).trans
    ((ex_attach_copies_le_origin F s t _ _ _ (WeightedTensorFamily.matrixBlock a).d (q₀ := none) rfl _ hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((kernel_pair_forward_of_contract_loc t (WeightedTensorFamily.origin_copy_reindex_loc a f c
          k)).reaches.ex_le F hG) (Real.exp_pos _).le))
  rintro (_ | ⟨i, l⟩)
  · exact norm_zero.trans_le hR
  · exact ha i l

theorem ex_mixed_matrix_block_le (s : ℝ) (t : WeightedTensorFamily B) (a : ι → WeightedTensorFamily A) (a' : ι' → WeightedTensorFamily A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').Reaches (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R)
    (hG : 0 < G) : (contract2 s t (WeightedTensorFamily.matrixBlock a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (contract2 s t (WeightedTensorFamily.matrixBlock a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  let k' : B → P × A → ℚ := fun β α => q α.1.1.1 α.1.1.2 * k β (α.1.1.1, α.2)
  have e : (contract2 s t (WeightedTensorFamily.matrixBlock a') fun β α => ∑ i, k β (i, α.2) * q i α.1) =
      contract2 s t ((WeightedTensorFamily.matrixBlock a').comap2 (Prod.map (fun p : P => p.1.2) id)) k' := by
    refine (kernel_pair_comap s t (WeightedTensorFamily.matrixBlock a') id _ fun f => sum_congr rfl fun β _ => ?_).symm
    have hP (g : ι × ι' → ℚ) : ∑ p : P, q p.1.1 p.1.2 * g p.1 = ∑ p : ι × ι', q p.1 p.2 * g p := by
      rw [← sum_subtype (univ.filter fun p : ι × ι' => q p.1 p.2 ≠ 0) (by simp) fun p => q p.1 p.2 * g p]
      exact sum_filter_of_ne fun _ _ => left_ne_zero_of_mul
    calc _ = ∑ p : P, q p.1.1 p.1.2 * ∑ ω, k β (p.1.1, ω) * f β (p.1.2, ω) := by
          simp only [Fintype.sum_prod_type, mul_sum, k', mul_assoc, Prod.map, id]
      _ = _ := by
          rw [hP fun p => ∑ ω, k β (p.1, ω) * f β (p.2, ω), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
          refine sum_congr rfl fun i' _ => ?_
          simp only [mul_sum, sum_mul]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h₁ := (kernel_pair_forward_of_loc (s := s) (WeightedTensorFamily.Loc.refl2 t)
      (WeightedTensorFamily.matrix_block_comap_loc_reindexed a' fun p : P => p.1.2) k').reaches
  have h₂ := kernel_pair_mono (s := s) (Relation.ReflTransGen.refl (a := t)) (WeightedTensorFamily.matrix_block_mono2 fun p : P => h _ _ p.2) k'
  have h₃ := ex_reindexed_matrix_block_le F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
  have h₄ : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Fintype.card_subtype_le _))
  have h₅ := WeightedTensor.ex_nonneg F G (contract2 s t (WeightedTensorFamily.matrixBlock a) k)
  rw [e]
  refine ((h₁.trans h₂).ex_le F hG).trans (h₃.trans ?_)
  gcongr

end AuxiliaryTheory.PlanarValuation
