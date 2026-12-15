/- Reading edition
Defines fiber sum tensors along coordinate maps, log quotient sizes of setoids and
refinement of setoid families on a finite set, proving monotonicity and comparison lemmas
for the resulting quotient values.
-/

module

public import P.Auxiliary.S.SymmetricTaggingValuationGainPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Measure2
open Flat (halfSupportIntegral)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def fiberSumTensor (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ :=
  ∑ x, if ∀ p, z p = f p x then w x else 0

theorem ite_eq_of_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

open Classical in
theorem rat_restricts_of_fiber_relations [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : RatRestricts S (fiberSumTensor w f) := by
  classical
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, localApply, fiberSumTensor, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun p => f p x) (fun b _ hb => if_neg fun e => hb (funext e)) (by simp)]
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul, eq_self_iff_true, implies_true,
    ↓reduceIte]
  exact ite_eq_of_iff (forall_congr' fun p =>
    ⟨fun hp => ⟨x, rfl, hp⟩, fun ⟨x', e, hp⟩ => hR p _ x' x e hp⟩)

omit [DecidableEq P] in
theorem exists_preimage_of_fiber_sum_ne_zero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : fiberSumTensor w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  unfold fiberSumTensor at h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun hc => hx (if_neg hc)⟩

omit [DecidableEq P] in
theorem fiber_sum_ne_zero_of_injective {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0)
    (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    fiberSumTensor w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro H
  have h := congrFun H fun p => f p x
  rw [fiberSumTensor, sum_eq_single x (fun b _ hb => if_neg fun e => hb (hf x b e).symm) (by simp)] at h
  exact hx (by simpa using h)

theorem fiber_sum_val_le_of_factorization {Q : Type} (F : TensorValuation Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)]
    (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨
      ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (mkLabeled (fiberSumTensor w f') y') ≤ F.val (mkLabeled (fiberSumTensor w f) y) := by
  classical
  have hπ : ∀ p', ∃ p, (∀ x x', f' p' x = f' p' x') ∨
      (y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') := fun p' =>
    (h p').elim (fun hc => ⟨Classical.arbitrary P, Or.inl hc⟩)
      fun ⟨p, hp⟩ => ⟨p, Or.inr hp⟩
  choose π hπ using hπ
  have h1 : F.val (mkLabeled (fiberSumTensor w f') (y ∘ π)) ≤ F.val (mkLabeled (fiberSumTensor w f) y) := by
    rw [← F.push' π]
    refine F.upper_companion (rat_restricts_of_fiber_relations w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x)
      ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans ((hπ p').elim (fun hc => hc x x') fun hk => hk.2 x x' hx)
    · simp only [AuxiliaryTheory.push, fiberSumTensor]
      exact sum_congr rfl fun x _ => ite_eq_of_iff
        ⟨fun H _ p' hp => hp ▸ H p', fun H p' => H _ p' rfl⟩
  have h2 := F.val_le_move_all (fiberSumTensor w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' =>
    (exists_preimage_of_fiber_sum_ne_zero hz).elim fun x hx => mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  refine h2.trans ((add_le_add h1 (sum_nonpos fun p' _ => ?_)).trans_eq (add_zero _))
  rcases hπ p' with hc | ⟨hy, -⟩
  · obtain h0 | h0 :=
      Nat.le_one_iff_eq_zero_or_eq_one.1
        ((card_le_one (s := univ.image (f' p'))).2 (by simpa using hc))
    all_goals simp [h0]
  · simp [hy, F.d_self]

scoped instance quotientFintype (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def logQuotientCard (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def quotientValue (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlane) (κ : P → Setoid Ω) : ℝ :=
  G.val (mkLabeled (fiberSumTensor w fun p => Quotient.mk (κ p)) y)

def refineOn (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω :=
  if p ∈ N then κ p ⊓ σ else κ p

def imageHalfSupportIntegral (y : P → EuclideanPlane) (S : Finset P) : ℝ := halfSupportIntegral2 (y '' S)

theorem log_quotient_card_antitone {s s' : Setoid Ω} (h : s ≤ s') : logQuotientCard s' ≤ logQuotientCard s := by
  have hc : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective
      (Quotient.lift (Quotient.mk s') fun _ _ e => Quotient.sound (h e))
        fun q => Quotient.inductionOn q fun a => ⟨Quotient.mk s a, rfl⟩
  unfold logQuotientCard
  rcases (Nat.card (Quotient s')).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hc)

omit [Fintype Ω] [Fintype P] in
theorem refine_on_of_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    refineOn κ N σ p = κ p ⊓ σ :=
  if_pos h

omit [Fintype Ω] [Fintype P] in
theorem refine_on_of_not_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    refineOn κ N σ p = κ p :=
  if_neg h

omit [Fintype Ω] [Fintype P] in
theorem refine_on_le (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) :
    refineOn κ N σ p ≤ κ p := by
  unfold refineOn
  split_ifs <;> simp

omit [Fintype Ω] [Fintype P] in
theorem le_refine_on {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p)
    (h' : p ∈ N → s ≤ σ) :
    s ≤ refineOn κ N σ p := by
  unfold refineOn
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem refine_on_empty (κ : P → Setoid Ω) (σ : Setoid Ω) : refineOn κ ∅ σ = κ :=
  funext fun p => refine_on_of_not_mem κ σ (notMem_empty p)

omit [Fintype Ω] [Fintype P] in
theorem refine_on_insert (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    refineOn κ (insert q N) σ = refineOn (refineOn κ N σ) {q} σ := by
  funext p
  unfold refineOn
  split_ifs <;> simp_all [inf_assoc]

omit [Fintype P] [DecidableEq P] in
theorem half_support_restrict_eq_volume (y : P → EuclideanPlane) (S : Finset P) : (halfSupportIntegral fun v : S => y v) = imageHalfSupportIntegral y S := by
  rw [halfSupport_eq_halfPerimeter, imageHalfSupportIntegral, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem volume_le_half_support_of_mem_hull {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane}
    (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    imageHalfSupportIntegral y S ≤ halfSupportIntegral y' := by
  rw [← half_support_restrict_eq_volume]
  exact halfSupport_mono_hull _ _ fun v => h v v.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem half_support_le_volume_of_covered {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane} (h : ∀ i, ∃ p ∈ S, y p = y' i) :
    halfSupportIntegral y' ≤ imageHalfSupportIntegral y S := by
  rw [← half_support_restrict_eq_volume]
  refine halfSupport_mono_hull _ _ fun i => subset_convexHull ℝ _ ?_
  obtain ⟨p, hp, e⟩ := h i
  exact ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem quotient_value_le_of_factorization [Nonempty P] {y : P → EuclideanPlane} {y' : P' → EuclideanPlane} {κ : P → Setoid Ω}
    {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : quotientValue G w y' κ' ≤ quotientValue G w y κ := by
  refine fiber_sum_val_le_of_factorization G.toTensorValuation w _ _ y y' fun p' => (h p').imp (fun hp x x' => ?_) fun ⟨p, hy, hk⟩ =>
      ⟨p, hy, fun x x' e => Quotient.sound (hk (Quotient.exact e))⟩
  beta_reduce
  rw [hp]
  exact Quotient.sound trivial

theorem quotient_value_antitone [Nonempty P] (y : P → EuclideanPlane) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    quotientValue G w y κ' ≤ quotientValue G w y κ :=
  quotient_value_le_of_factorization G w fun p => Or.inr ⟨p, rfl, h p⟩

theorem fiber_sum_val_eq_kernel_value [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → EuclideanPlane) :
    G.val (mkLabeled (fiberSumTensor w f) y) = quotientValue G w y fun p => Setoid.ker (f p) :=
  le_antisymm
    (fiber_sum_val_le_of_factorization G.toTensorValuation w _ f y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.exact e⟩)
    (fiber_sum_val_le_of_factorization G.toTensorValuation w f _ y y fun p => Or.inr ⟨p, rfl, fun _ _ e => Quotient.sound e⟩)

theorem quotient_value_nonpos_of_single (y : P → EuclideanPlane) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) :
    quotientValue G w y κ ≤ 0 := by
  refine (quotient_value_le_of_factorization G w (y := fun _ : Unit => y u) (κ := fun _ => κ u) fun p => ?_).trans_eq
    (G.preservesRelation2 _ _ fun _ _ => rfl)
  rcases eq_or_ne p u with rfl | hp
  exacts [Or.inr ⟨(), rfl, le_rfl⟩, Or.inl (h p hp)]

end AuxiliaryTheory.PlanarValuation.Measure2
