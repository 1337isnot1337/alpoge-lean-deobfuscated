/- Reading edition
Shows that expectations of contracted tensor pairs are multiplicative under products and
stacked families, with matching factorizations of the exponential cardinality normalizers
and vanishing over empty index types.
-/

module

public import P.Auxiliary.C.CompatibilityRadiusReachesRelationPart2
public import P.Auxiliary.T.TaggedMatrixLimitPropertiesPart2
public import P.Auxiliary.A.AttachedFamilyEvaluationPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorExtension
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P]
  (F : Flat) (s G : ℝ)

private theorem pairing_mul_tensor_factor (t : Compatibility B) (u : Compatibility A) (t' : Compatibility B') (u' : Compatibility A')
    (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (contract2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) *
          u'.T α fun l => z (.inr (.inr l)) := by
  simp only [contract2, Compatibility.mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem pairing_mul_ex (t : Compatibility B) (u : Compatibility A) (t' : Compatibility B') (u' : Compatibility A') (k : B → A → ℚ)
    (k' : B' → A' → ℚ) :
    (contract2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (contract2 s t u k).ex F G * (contract2 s t' u' k').ex F G := by
  rw [← WeightedTensor.ex_mul F]
  refine WeightedTensor.ex_eq_of_mutual_reachability F G ?_ ?_ <;>
    refine WeightedTensor.Reaches.of_local_factorization (Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr))
      (by rintro ((_ | _) | (_ | _)) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with (_ | _) | (_ | _) <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact pairing_mul_tensor_factor ..
    | exact Eq.symm (pairing_mul_tensor_factor s t u t' u' k k' _)
    | (erw [StackedPowers.upper_stack_mul, kernel_pair_upper_stack, kernel_pair_upper_stack, kernel_pair_upper_stack, Compatibility.upper_stack_mul, Compatibility.upper_stack_mul]
       exact add_add_add_comm ..)

theorem exp_neg_log_card_prod [Nonempty A] [Nonempty B] :
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) *
      Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [← Real.exp_add, Fintype.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  congr 1
  ring

theorem pair_ex_eq_zero_of_isEmpty [IsEmpty A] (t u : Compatibility A) : (pair2 s t u).ex F G = 0 :=
  WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun _ => Fintype.sum_empty _)

theorem pair_eq_shifted_diagonal (t u : Compatibility A) :
    pair2 s t u = (contract2 s t u fun β α => ratIndicator (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem matrixPair_eq_pairing_up {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Compatibility A) (a : ι → Compatibility A)
    (m : Matrix κ ι ℚ) :
    matrixPair s b a m = (contract2 s (Compatibility.matrixBlock b) (Compatibility.matrixBlock a) fun β α => ratIndicator (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (contract2 s (Compatibility.matrixBlock b) (Compatibility.matrixBlock a) k).up (-(s * Real.log (Fintype.card A))))
    (funext fun _ => funext fun _ => ite_eq_rat_indicator_mul _)

theorem pair_ex_mul (t u : Compatibility A) (t' u' : Compatibility B) :
    (pair2 s (t.mul t') (u.mul u')).ex F G = (pair2 s t u).ex F G * (pair2 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [pair_ex_eq_zero_of_isEmpty F s G, pair_ex_eq_zero_of_isEmpty F s G t u, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [pair_ex_eq_zero_of_isEmpty F s G, pair_ex_eq_zero_of_isEmpty F s G t' u', mul_zero]
  have hk : (fun β α : A × B => ratIndicator (β = α)) = fun β α => ratIndicator (β.1 = α.1) * ratIndicator (β.2 = α.2) :=
    funext fun _ => funext fun _ => (congrArg ratIndicator (propext Prod.ext_iff)).trans (rat_indicator_and _ _)
  rw [pair_eq_shifted_diagonal, pair_eq_shifted_diagonal, pair_eq_shifted_diagonal, WeightedTensor.ex_up, WeightedTensor.ex_up, WeightedTensor.ex_up, hk,
    pairing_mul_ex F s G t u t' u' (fun β α => ratIndicator (β = α)) fun β α => ratIndicator (β = α), exp_neg_log_card_prod]
  ring

theorem stack_ex_eq_prod (Y : P → WeightedTensor) : (StackedPowers.stack Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · rw [WeightedTensor.ex_eq_exp_of_ne_zero F G (StackedPowers.stack_tensor_ne_zero h), StackedPowers.value_stack_eq_sum F Y h,
      Finset.sum_div, Real.exp_sum]
    exact prod_congr rfl fun p _ => (WeightedTensor.ex_eq_exp_of_ne_zero F G (h p)).symm
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    rw [WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun hp _)),
      prod_eq_zero (mem_univ p) (WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G hp)]

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, Compatibility (ℬ p)) (u : ∀ p, Compatibility (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem pairing_stack_tensor_factor (z) :
    (contract2 s (Compatibility.stack t) (Compatibility.stack u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) *
      (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  simp only [contract2, Compatibility.stack]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]

private theorem upperStack_pairing_stack (K) (z) : (contract2 s (Compatibility.stack t) (Compatibility.stack u) K).UpperStack z =
    ∑ p, ((t p).UpperStack (fun l => z (.inl ⟨p, l⟩)) + (u p).UpperStack fun l => z (.inr ⟨p, l⟩)) :=
  (kernel_pair_upper_stack ..).trans <|
    (congrArg₂ (· + ·) (Compatibility.upper_stack_stack ..) (Compatibility.upper_stack_stack ..)).trans sum_add_distrib.symm

private theorem upperStack_stack_pairings (z) : (StackedPowers.stack fun p => contract2 s (t p) (u p) (k p)).UpperStack z =
    ∑ p, ((t p).UpperStack (fun l => z ⟨p, .inl l⟩) + (u p).UpperStack fun l => z ⟨p, .inr l⟩) :=
  (StackedPowers.upper_stack_stack ..).trans (sum_congr rfl fun _ _ => kernel_pair_upper_stack ..)

theorem pairing_stack_ex : (contract2 s (Compatibility.stack t) (Compatibility.stack u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (contract2 s (t p) (u p) (k p)).ex F G := by
  rw [← stack_ex_eq_prod]
  refine WeightedTensor.ex_eq_of_mutual_reachability F G
    (WeightedTensor.Reaches.of_local_factorization (fun v => v.2.map (Sigma.mk v.1) (Sigma.mk v.1) :
        (Σ p, (t p).L ⊕ (u p).L) → (Σ p, (t p).L) ⊕ (Σ p, (u p).L))
      (by rintro ⟨_, _ | _⟩ <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _ | _⟩ <;> exact x) (fun z => ?_) fun z _ => le_of_eq ?_)
    (WeightedTensor.Reaches.of_local_factorization (Sum.elim (fun v => ⟨v.1, .inl v.2⟩) fun v => ⟨v.1, .inr v.2⟩ :
        (Σ p, (t p).L) ⊕ (Σ p, (u p).L) → Σ p, (t p).L ⊕ (u p).L)
      (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_)
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact pairing_stack_tensor_factor ..
    | exact Eq.symm (pairing_stack_tensor_factor s t u k _)
    | (simp only [upperStack_pairing_stack, upperStack_stack_pairings] <;> rfl)

theorem exp_neg_log_card_pi (h : ∀ p, Nonempty (𝒜 p)) :
    Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod,
    Real.log_prod fun p _ => Nat.cast_ne_zero.2 (@Fintype.card_ne_zero _ _ (h p)),
    ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem pair_ex_stack (t u : ∀ p, Compatibility (𝒜 p)) :
    (pair2 s (Compatibility.stack t) (Compatibility.stack u)).ex F G = ∏ p, (pair2 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · have hk : (fun β α : (∀ p, 𝒜 p) => ratIndicator (β = α)) = fun β α => ∏ p, ratIndicator (β p = α p) :=
      funext fun _ => funext fun _ => (congrArg ratIndicator (propext funext_iff)).trans (rat_indicator_forall _)
    rw [pair_eq_shifted_diagonal, WeightedTensor.ex_up, hk, pairing_stack_ex F s G t u fun p β α => ratIndicator (β = α),
      exp_neg_log_card_pi s G h, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [pair_eq_shifted_diagonal, WeightedTensor.ex_up]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have : IsEmpty (𝒜 p) := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := isEmpty_pi.2 ⟨p, this⟩
    rw [pair_ex_eq_zero_of_isEmpty F s G,
      prod_eq_zero (mem_univ p) (pair_ex_eq_zero_of_isEmpty F s G (t p) (u p))]

end AuxiliaryTheory.PlanarValuation.TensorExtension
