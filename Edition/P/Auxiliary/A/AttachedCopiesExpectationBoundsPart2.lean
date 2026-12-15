/- Reading edition
Bounds the expectation of tensors with attached colored copies or reindexed matrix blocks
by the original expectation times exp(πR·log|M|/G), using that upper stacked weights are
unchanged by the shifted step.
-/

module

public import P.Auxiliary.C.ContractedTensorShiftAndSymmetryPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q]
  [DecidableEq Q] [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem WeightedTensor.ex_attach_copies_le (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.diagonalColorTensor v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
  · have hT : (a.diagonalColorTensor v₀ c q).T = 0 := funext fun z => (hM.false (c (z (.inl v₀)))).elim
    rw [WeightedTensor.ex_eq_zero_of_eq_zero F G hT]
    exact mul_nonneg (a.ex_nonneg F G) (Real.exp_pos _).le
  classical
  have h := a.ex_copy_label_le F {v₀} (Function.update (fun _ _ => m) v₀ c)
    (fun _ _ u hu v hvMemSingleton => by rw [mem_singleton.1 hu, mem_singleton.1 hvMemSingleton])
    (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (a.ex_nonneg F G))
  have h1 := halfSupport_le_of_close (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) (fun _ => a.y v₀)
    hR (by
      rintro (⟨v, hvMemSingleton⟩ | p)
      · simp [mem_singleton.1 hvMemSingleton, hR]
      · simpa [dist_comm] using hq p)
  rw [halfSupport_const] at h1
  have := halfSupport_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have : 0 ≤ Real.log (Fintype.card M) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨m⟩))
  gcongr
  linarith

def Compatibility.component2 (e : Compatibility A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) : Compatibility C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  coordinateInstance := Sum.rec e.coordinateInstance fun _ => inferInstance
  T γ z := ratIndicator (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w0 := e.w0

omit [Fintype A] [Fintype C] in
theorem Compatibility.upper_stack_shifted_step (e : Compatibility A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) (z) :
    (e.component2 π c q).UpperStack z = e.UpperStack fun l => z (.inl l) := by
  simp only [Compatibility.UpperStack]
  erw [Fintype.sum_sum_type]
  simp [Compatibility.component2]

theorem WeightedTensor.upper_stack_attach_copies (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (z) :
    (a.diagonalColorTensor v₀ c q).UpperStack z = a.UpperStack fun v => z (.inl v) := by
  simp only [WeightedTensor.UpperStack]
  erw [Fintype.sum_sum_type]
  simp [WeightedTensor.diagonalColorTensor]

omit [Fintype A] in
private theorem shifted_step_le_origin_copies (s : ℝ) (t : Compatibility B) (e : Compatibility A) (π : C → A) (c : C → M)
    (q : Q → EuclideanPlane) {q₀ : Q} (h₀ : q q₀ = 0) (k : B → C → ℚ) :
    (contract2 s t (e.component2 π c q) k).Reaches ((contract2 s t (e.component2 π c fun _ : Unit => 0) k).diagonalColorTensor (M := M)
      (.inr (.inr ())) (fun x => x) q) := by
  classical
  refine WeightedTensor.Reaches.of_local_factorization (Sum.elim (Sum.elim Sum.inl
      (Sum.elim (Sum.inr ∘ Sum.inl) fun _ => .inr (.inr q₀))) (Sum.inr ∘ Sum.inr))
    ?_ (fun _ _ => 1) ?_ (fun z => ?_) (fun z _ => ?_)
  · rintro ((l | l | ⟨⟩) | p) <;> simp [contract2, Compatibility.component2, WeightedTensor.diagonalColorTensor, h₀]
  · rintro ((l | l | ⟨⟩) | p) x <;> exact x
  ·
    rw [prod_const_one, one_mul]
    refine Eq.trans ?_ (ite_eq_rat_indicator_mul (p := ∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) _).symm
    have key : ∀ α, ratIndicator (∀ p, z (.inr (.inr p)) = c α) =
        ratIndicator (∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) *
          ratIndicator (∀ _ : Unit, z (.inr (.inr q₀)) = c α) := by
      intro α
      rw [← rat_indicator_and]
      congr 1
      exact propext ⟨fun H => ⟨fun p => (H p).trans (H q₀).symm, fun _ => H q₀⟩,
        fun H p => (H.1 p).trans (H.2 ())⟩
    simp only [contract2, Compatibility.component2, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mul_sum]
    exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by erw [key α]; ac_rfl
  · erw [WeightedTensor.upper_stack_attach_copies, kernel_pair_upper_stack, kernel_pair_upper_stack, Compatibility.upper_stack_shifted_step, Compatibility.upper_stack_shifted_step]
    exact le_rfl

omit [Fintype A] in
theorem ex_shifted_step_le_origin (s : ℝ) (t : Compatibility B) (e : Compatibility A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) :
    (contract2 s t (e.component2 π c q) k).ex F G ≤
      (contract2 s t (e.component2 π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((shifted_step_le_origin_copies s t e π c q h₀ k).ex_le F hG).trans
    (WeightedTensor.ex_attach_copies_le F _ _ _ q hR (fun p => by simpa [contract2, Compatibility.component2] using hq p) hG)

omit [Fintype A] in
open Classical in
theorem Compatibility.matrix_block_reindex_loc (a : ι → Compatibility A) (f : P → ι) :
    (matrixBlock fun p => a (f p)).Loc ((matrixBlock a).component2 (Prod.map f id) Prod.fst (matrixBlock a).d) := by
  let φ (x' : ∀ l, ((matrixBlock a).component2 (Prod.map f id) Prod.fst (matrixBlock a).d).X l) :
      ∀ o, (matrixBlock fun p => a (f p)).X o :=
    Option.rec (motive := fun o => (matrixBlock fun p => a (f p)).X o) (x' (.inr none)) fun r =>
      if x' (.inr (some ⟨f r.1, r.2⟩)) = r.1 then x' (.inl (some ⟨f r.1, r.2⟩)) else none
  have hφ (p : P) (y : ∀ l, (a (f p)).X l) :
      φ (Sum.rec (copyIndex a (f p) y) fun _ => p) = copyIndex _ p y := by
    refine (eq_copy_index_iff (a := fun p => a (f p)) (i := p) y).2 ⟨rfl, fun j l hj => ?_, fun l => ?_⟩
    · exact ite_eq_right_iff.2 fun h => (hj h.symm).elim
    · exact (ite_eq_left_iff.2 fun h => (h rfl).elim).trans (copy_index_same y l)
  refine Loc.of_finite_expansion (P := fun ω : P × A => ∀ l, (a (f ω.1)).X l)
    (fun ω y => Sum.rec (copyIndex a (f ω.1) y) fun _ => ω.1) (fun ω y => (a (f ω.1)).T ω.2 y)
    (fun ω x' => ?_) (K := fun x x' => ratIndicator (x = φ x')) ?_ (fun ω x => ?_) fun ω x y _ hK => ?_
  · change ratIndicator _ * (matrixBlock a).T (f ω.1, ω.2) _ = _
    erw [matrix_block_tensor_expansion, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← rat_indicator_and]
    congr 2
    exact propext ⟨fun h => funext (Sum.rec (fun l => congrFun h.2 l) h.1),
      by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩
  · refine indicator_mem_of_local_forall (fun j => (matrixBlock fun p => a (f p)).d j) (fun j x x' => x j = φ x' j)
      (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun _ _ => funext_iff
    rcases j with _ | ⟨p, l⟩
    · simp only [φ, h none rfl, h' (.inr none) rfl]
    · simp only [φ, h _ rfl, h' (.inr (some ⟨f p, l⟩)) rfl, h' (.inl (some ⟨f p, l⟩)) rfl]
  · rw [matrix_block_tensor_expansion]
    exact sum_congr rfl fun y _ => by rw [hφ]
  · rw [rat_indicator_ne_zero_iff, hφ] at hK
    subst hK
    erw [upper_stack_copy_index, upper_stack_shifted_step]
    exact (upper_stack_copy_index (a := a) y).ge

omit [Fintype B] in
theorem Compatibility.origin_shift_reindex_loc (a : ι → Compatibility A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((matrixBlock a).component2 (Prod.map f id) Prod.fst fun _ : Unit => 0).ratio_scalar_descends
      fun β α => c α.1 * k β (Prod.map f id α)).Loc ((matrixBlock a).ratio_scalar_descends k) := by
  classical
  refine Loc.of_weighted_pullback (fun x l => x (.inl l)) (fun l x₁ x₂ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * ratIndicator (x (.inl none) = f (x (.inr ()))))
    (DependsOnLabel.mem_hom_iff_intertwines (z := 0) fun x₁ x₂ _ _ h _ => by simp only [h (.inl none) rfl, h (.inr ()) rfl])
    (fun β x => ?_) fun β x _ => (upper_stack_shifted_step (matrixBlock a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  change ∑ α : P × A, c α.1 * k β (Prod.map f id α) * (ratIndicator (∀ u : Unit, x (.inr u) = α.1) *
      (matrixBlock a).T (Prod.map f id α) fun l => x (.inl l)) =
    c (x (.inr ())) * ratIndicator (x (.inl none) = f (x (.inr ()))) *
      ∑ ω, k β ω * (matrixBlock a).T ω fun l => x (.inl l)
  erw [matrix_block_sum_eq_selected_sum, Fintype.sum_prod_type, Fintype.sum_eq_single (show P from x (.inr ()))
    fun p hp => sum_eq_zero fun α _ => by rw [rat_indicator_of_false fun h => hp (h ()).symm]; ring]
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [rat_indicator_of_true h, mul_one, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [rat_indicator_of_true fun _ => rfl]
    simp only [h, one_mul, mul_assoc]
    rfl
  · rw [rat_indicator_of_false h, mul_zero, zero_mul]
    refine sum_eq_zero fun α _ => ?_
    rw [Prod.map_apply, matrix_block_tensor_zero_of_tag_ne (ω := (f (x (.inr ())), id α)) (z := fun l => x (.inl l)) h]
    ring

theorem ex_reindexed_matrix_block_le (s : ℝ) (t : Compatibility B) (a : ι → Compatibility A) (f : P → ι) (c : P → ℚ)
    (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (contract2 s t (Compatibility.matrixBlock fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (contract2 s t (Compatibility.matrixBlock a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  classical
  have hq : ∀ o, ‖(Compatibility.matrixBlock a).d o‖ ≤ R := by
    rintro (_ | ⟨i, l⟩)
    · simpa [Compatibility.matrixBlock] using hR
    · exact ha i l
  refine ((kernel_pair_forward_of_contract_loc t ((Compatibility.matrix_block_reindex_loc a f).ratio_scalar_descends _)).commutant_bound_of_pow_sub.ex_le F hG).trans ?_
  refine (ex_shifted_step_le_origin F s t _ _ _ _ (q₀ := none) rfl _ hR hq hG).trans ?_
  gcongr
  exact (kernel_pair_forward_of_contract_loc t (Compatibility.origin_shift_reindex_loc a f c k)).commutant_bound_of_pow_sub.ex_le F hG

theorem ex_mixed_matrix_block_le (s : ℝ) (t : Compatibility B) (a : ι → Compatibility A) (a' : ι' → Compatibility A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').Reaches (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (contract2 s t (Compatibility.matrixBlock a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (contract2 s t (Compatibility.matrixBlock a) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  have ext (Φ : ι × ι' → ℚ) (hΦ : ∀ x, q x.1 x.2 = 0 → Φ x = 0) : ∑ x : P, Φ x.1 = ∑ x, Φ x :=
    (sum_subtype (univ.filter fun x : ι × ι' => q x.1 x.2 ≠ 0) (by simp) Φ).symm.trans
      (sum_filter_of_ne fun x _ hx h0 => hx (hΦ x h0))
  have hc := kernel_pair_comap s t (Compatibility.matrixBlock a') id (Prod.map (fun p : P => p.1.2) id)
    (k' := fun β α => q α.1.1.1 α.1.1.2 * k β (Prod.map (fun p : P => p.1.1) id α))
    (k := fun β α => ∑ i, k β (i, α.2) * q i α.1) fun g => sum_congr rfl fun β _ => by
      simp only [Fintype.sum_prod_type, Prod.map_apply, id, sum_mul]
      refine (ext (fun x => ∑ a, q x.1 x.2 * k β (x.1, a) * g β (x.2, a))
        fun x h0 => by simp [h0]).trans ?_
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  have hLogCardPLe : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Fintype.card_subtype_le _)
  rw [← hc]
  calc _ ≤ _ := (kernel_pair_forward_of_contract_loc _ ((Compatibility.matrix_block_comap_loc_reindexed a' fun p : P => p.1.2).ratio_scalar_descends _)).commutant_bound_of_pow_sub.ex_le F hG
    _ ≤ _ := (kernel_pair_mono .refl (Compatibility.matrix_block_mono2 fun p : P => h _ _ p.2) _).ex_le F hG
    _ ≤ _ := ex_reindexed_matrix_block_le F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLogCardPLe (mul_nonneg Real.pi_pos.le hR)) hG.le)) (WeightedTensor.ex_nonneg F G _)

end AuxiliaryTheory.PlanarValuation
