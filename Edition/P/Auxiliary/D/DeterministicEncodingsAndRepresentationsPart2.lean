/- Reading edition
Defines deterministic encodings of tensor blocks and proves that block, product, pair and
matrix-pair encodings give weighted representations with additive weights and
determination at prescribed planar points.
-/

module

public import P.Auxiliary.W.WeightedRepresentationToolkitPart2
public import P.Auxiliary.A.AttachRefinementExpectationBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit

variable {A B ι κ : Type}

def IsDeterministic2 (e : Compatibility A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem deterministic_of_one_and_support {e : Compatibility A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1)
    (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) : IsDeterministic2 e ψ := by
  intro ω z
  split_ifs with hz
  · exact hz ▸ h1 ω
  · exact not_not.1 fun h => hz (h0 ω z h)

theorem IsDeterministic2.one2 {e : Compatibility A} {ψ : A → ∀ l, e.X l} (h : IsDeterministic2 e ψ) (ω : A) : e.T ω (ψ ω) = 1 := by
  rw [h, ite_eq_left rfl]

theorem IsDeterministic2.eq {e : Compatibility A} {ψ : A → ∀ l, e.X l} (h : IsDeterministic2 e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) :
    z = ψ ω :=
  not_not.1 fun hCondFalse => hz (by rw [h, ite_eq_right hCondFalse])

section tell
variable {e : Compatibility A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type)
  [∀ p, Fintype (M p)] (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane)

def extendedEncoding (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.extend_labels2 M component2 q).X l :=
  Sum.rec (ψ ω) fun p => component2 p ω

theorem IsDeterministic2.extend_labels2 (h : IsDeterministic2 e ψ) : IsDeterministic2 (e.extend_labels2 M component2 q) (extendedEncoding M component2 q ψ) := by
  refine deterministic_of_one_and_support (fun ω => (ite_eq_left fun _ => rfl).trans (h.one2 ω)) fun ω z hz => ?_
  by_cases hp : ∀ p, z (.inr p) = component2 p ω
  · have e1 := h.eq ((ite_eq_left hp).symm.trans_ne hz)
    funext v
    cases v with
    | inl l => exact congrFun e1 l
    | inr p => exact hp p
  · exact absurd (ite_eq_right hp) hz

theorem upper_stack_extended_encoding (ω : A) : (e.extend_labels2 M component2 q).UpperStack (extendedEncoding M component2 q ψ ω) = e.UpperStack (ψ ω) := by
  simp only [Compatibility.UpperStack]
  erw [Fintype.sum_sum_type]
  simp [Compatibility.extend_labels2, extendedEncoding]
end tell

section matrixBlock
variable [Fintype ι] {a : ι → Compatibility A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def blockEncoding (a : ι → Compatibility A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (Compatibility.matrixBlock a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem block_encoding_same (i : ι) (ω : A) (l : (a i).L) :
    blockEncoding a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem block_encoding_other {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) :
    blockEncoding a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem deterministic_matrix_block (h : ∀ i, IsDeterministic2 (a i) (ψ i)) : IsDeterministic2 (Compatibility.matrixBlock a) (blockEncoding a ψ) := by
  refine deterministic_of_one_and_support (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans <| (ite_eq_left fun j l hj => block_encoding_other hj ω l).trans <|
      (sum_eq_single (ψ i ω) ?_ (by simp)).trans <|
      (ite_eq_left fun l => block_encoding_same i ω l).trans ((h i).one2 ω)
    refine fun x _ hx => ite_eq_right fun hl => hx (funext fun l => ?_)
    exact (Option.some.inj ((block_encoding_same i ω l).symm.trans (hl l))).symm
  · simp only [Compatibility.matrixBlock, WeightedTensor.embedBranch] at hz
    split_ifs at hz with h1 h2
    · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
      have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun h3 => hx (ite_eq_right h3)
      obtain rfl := (h i).eq ((ite_eq_left h3).symm.trans_ne hx)
      funext o
      rcases o with _ | ⟨j, l⟩
      · exact h1
      · by_cases hj : j = i
        · subst hj
          rw [h3 l, block_encoding_same]
        · rw [h2 j l hj, block_encoding_other hj]
    all_goals exact absurd rfl hz

theorem upper_stack_block_encoding (i : ι) (ω : A) : (Compatibility.matrixBlock a).UpperStack (blockEncoding a ψ (i, ω)) = (a i).UpperStack (ψ i ω) := by
  simp only [Compatibility.UpperStack]
  erw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i]
  · simp [Compatibility.matrixBlock, blockEncoding, add_comm]
  · exact fun j _ hj => sum_eq_zero fun y _ =>
      congrArg (fun o => Option.elim o 0 ((a j).wt y)) (block_encoding_other hj ω y)
  · exact fun h => absurd (mem_univ i) h

theorem block_encoding_eq_imp_index_and_value {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : blockEncoding a ψ (i, ω) (some ⟨i, l⟩) = blockEncoding a ψ s' (some ⟨i, l⟩)) :
    i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  rw [block_encoding_same] at h
  by_cases hi : i = j
  · subst hi
    rw [block_encoding_same] at h
    exact ⟨rfl, Option.some.inj h⟩
  · rw [block_encoding_other hi] at h
    cases h

theorem block_encoding_eq_of_fiber_imp {a' : ι → Compatibility A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L}
    {l' : (a' j).L} (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : blockEncoding a' ψ' s (some ⟨j, l'⟩) = blockEncoding a' ψ' s' (some ⟨j, l'⟩)) :
    blockEncoding a ψ s (some ⟨j, l⟩) = blockEncoding a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨h1, h2⟩ := block_encoding_eq_imp_index_and_value h
    dsimp only at h1 h2
    subst h1
    rw [block_encoding_same, block_encoding_same, hl _ _ h2]
  · have hi' : j ≠ i' := by
      rintro rfl
      rw [block_encoding_other hi, block_encoding_same] at h
      cases h
    rw [block_encoding_other hi, block_encoding_other hi']
end matrixBlock

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : Compatibility B} {u : Compatibility A} {χ : B → ∀ l, t.X l}
  {ψ : A → ∀ l, u.X l}

def weightedProductEncoding (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) :
    ∀ v, (contract2 s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem weighted_product_representation (k : B → A → ℚ) (ht : IsDeterministic2 t χ) (hu : IsDeterministic2 u ψ) :
    HasWeightedRepresentation (contract2 s t u k) (fun σ => k σ.1 σ.2) (weightedProductEncoding s k χ ψ) := by
  intro z
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  have e : z = weightedProductEncoding s k χ ψ (β, α) ↔
      (fun l => z (.inl l) : ∀ l, t.X l) = χ β ∧ (fun l => z (.inr l) : ∀ l, u.X l) = ψ α := by
    refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext fun v => ?_⟩
    cases v with
    | inl l => exact congrFun h1 l
    | inr l => exact congrFun h2 l
  refine (congrArg₂ (fun x y => k β α * x * y) (ht β _) (hu α _)).trans ?_
  by_cases h1 : (fun l => z (.inl l) : ∀ l, t.X l) = χ β
  · by_cases h2 : (fun l => z (.inr l) : ∀ l, u.X l) = ψ α
    · rw [ite_eq_left (e.2 ⟨h1, h2⟩)]
      exact (congrArg₂ (fun x y => k β α * x * y) (ite_eq_left h1) (ite_eq_left h2)).trans (by simp)
    · rw [ite_eq_right fun h => h2 (e.1 h).2]
      exact (congrArg (k β α * _ * ·) (ite_eq_right h2)).trans (mul_zero _)
  · rw [ite_eq_right fun h => h1 (e.1 h).1]
    exact (congrArg (fun x => k β α * x * _) (ite_eq_right h1)).trans (by simp)

theorem kernel_pair_upper_stack (k : B → A → ℚ) (σ : B × A) :
    (contract2 s t u k).UpperStack (weightedProductEncoding s k χ ψ σ) = t.UpperStack (χ σ.1) + u.UpperStack (ψ σ.2) := by
  simp only [WeightedTensor.UpperStack, Compatibility.UpperStack]
  erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _
end link

section pair
variable [Fintype A] (s : ℝ) {t u : Compatibility A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def pairEncoding (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (pair2 s t u).X v :=
  Sum.rec (χ ω) (ψ ω)

open Classical in
theorem pair_representation (ht : IsDeterministic2 t χ) (hu : IsDeterministic2 u ψ) :
    HasWeightedRepresentation (pair2 s t u) (fun _ => 1) (pairEncoding s χ ψ) := by
  refine HasWeightedRepresentation.up ?_ _
  have h := (weighted_product_representation s (fun β α => if β = α then 1 else 0) ht hu).restrict2
    (f := fun ω : A => (ω, ω)) (fun _ _ e => congrArg Prod.fst e)
    fun σ hσ => ite_eq_right fun e => hσ ⟨σ.1, Prod.ext rfl e⟩
  have e : (fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ (fun ω => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem upper_stack_pair_encoding (ω : A) :
    (pair2 s t u).UpperStack (pairEncoding s χ ψ ω) =
      t.UpperStack (χ ω) + u.UpperStack (ψ ω) - s * Real.log (Fintype.card A) := by
  refine (upper_stack_up _ _ _).trans ?_
  rw [sub_eq_add_neg]
  exact congrArg (· + _) (kernel_pair_upper_stack s _ (ω, ω))
end pair

section matrixPair
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → Compatibility A} {a : ι → Compatibility A}
  (m : Matrix κ ι ℚ) {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def matrixPairEncoding (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (matrixPair s b a m).X v := Sum.rec (blockEncoding b χ (σ.1.1, σ.2)) (blockEncoding a ψ (σ.1.2, σ.2))

open Classical in
theorem matrix_pair_representation (hb : ∀ k, IsDeterministic2 (b k) (χ k)) (ha : ∀ i, IsDeterministic2 (a i) (ψ i)) :
    HasWeightedRepresentation (matrixPair s b a m) (fun σ => m σ.1.1 σ.1.2) (matrixPairEncoding s m χ ψ) := by
  refine HasWeightedRepresentation.up ?_ _
  have h := (weighted_product_representation s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (deterministic_matrix_block hb)
    (deterministic_matrix_block ha)).restrict2 (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
      (congrArg (·.1.2) e))
    fun σ hσ => ite_eq_right fun e => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl e)⟩
  have e : (fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      (fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem matrix_pair_upper_stack (σ : (κ × ι) × A) : (matrixPair s b a m).UpperStack (matrixPairEncoding s m χ ψ σ) =
    (b σ.1.1).UpperStack (χ _ σ.2) + (a σ.1.2).UpperStack (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  refine (upper_stack_up _ _ _).trans ?_
  rw [sub_eq_add_neg]
  refine congrArg (· + _) ((kernel_pair_upper_stack s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))).trans ?_)
  rw [upper_stack_block_encoding, upper_stack_block_encoding]

theorem matrix_pair_determines_right {M : Type} {component2 : A → M} {p : EuclideanPlane}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → component2 ω = component2 ω') :
    DeterminesAt (matrixPair s b a m) (matrixPairEncoding s m χ ψ) p fun σ => (σ.1.2, component2 σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.2
  obtain ⟨e1, e2⟩ := block_encoding_eq_imp_index_and_value (a := a) (ψ := ψ) (ω := σ.2) (s' := (σ'.1.2, σ'.2)) (l := l)
    (H (.inr (some ⟨σ.1.2, l⟩)) hp)
  exact Prod.ext e1 (hl _ _ e2)

theorem matrix_pair_determines_shifted_left {M : Type} {component2 : A → M} {p : EuclideanPlane}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → component2 ω = component2 ω') :
    DeterminesAt (matrixPair s b a m) (matrixPairEncoding s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, component2 σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.1
  obtain ⟨e1, e2⟩ := block_encoding_eq_imp_index_and_value (a := b) (ψ := χ) (ω := σ.2) (s' := (σ'.1.1, σ'.2)) (l := l)
    (H (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + !₂[0, s]) hp))
  exact Prod.ext e1 (hl _ _ e2)
end matrixPair

end AuxiliaryTheory.PlanarValuation.GaussianLimit
