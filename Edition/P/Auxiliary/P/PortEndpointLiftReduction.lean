/- Reading edition
Defines port endpoints, shifted variables and lifted points for a lift of permutations,
counts how lifted sums double original sums, and transfers local product expansions
through the lift.
-/

module

public import P.Auxiliary.B.BoundedEqualityExpansionTransforms

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteGroupSums
variable {H D : Type} [Fintype H] [Fintype D] [AddCommGroup H]

def portEndpoint (p : Option (Bool × H)) (b : Bool) : Bool × H ⊕ Bool :=
  p.elim (.inr b) fun s => cond b (.inr s.1) (.inl s)

lemma equality_reduction {𝓦 : LocalFunctionFamily} {Λ : Type} {z : ℕ} (cl : Bool → Fin z → Λ) (s : H → ℕ) :
    HasLocalFactorNetwork (11 * ∑ f, s f) portEndpoint (fun p => p.elim (∑ f, s f) fun t => s t.2)
      fun x : Bool × H ⊕ Bool → Λ → 𝓦.W =>
      indicator2 (∀ t : Σ f, {j : Fin z // j < s f},
        x (.inl (false, t.1)) (cl false t.2) = x (.inl (true, t.1)) (cl true t.2)) := by
  have hSigmaCardLeSum : card (Σ f, {j : Fin z // j < s f}) ≤ ∑ f, s f := by
    rw [Fintype.card_sigma]; exact sum_le_sum fun f _ => card_fin_prefix_le
  refine ((((CanRouteEqualities.incidentEdge (en := portEndpoint (H := H))
    (a := fun t : Σ f, {j : Fin z // j < s f} => .inl (false, t.1))
    (fun t => some (some (false, t.1))) fun _ => ⟨false, true, rfl, rfl⟩).trans
    (CanRouteEqualities.incidentEdge (fun _ => some none) fun _ => ⟨false, true, rfl, rfl⟩)).trans
    (CanRouteEqualities.incidentEdge (fun t => some (some (true, t.1))) fun _ => ⟨true, false, rfl, rfl⟩)) Λ
    (cl false ·.2) (cl true ·.2)).mono ?_ ?_
  · omega
  have hf : ∀ f, countSatisfying (fun t : Σ f, {j : Fin z // j < s f} => t.1 = f) ≤ s f := fun f =>
    (count_eq_card_subtype _).trans_le ((Fintype.card_congr (Equiv.sigmaSubtype f)).trans_le card_fin_prefix_le)
  rintro (_ | ⟨_ | _, f⟩)
  · simpa using hSigmaCardLeSum
  all_goals simpa using hf f

variable {X X' : Type} [Fintype X] [Fintype X']

def sidePermutation (π' : D → Equiv.Perm X') (s : D × Bool) : Equiv.Perm X' := cond s.2 (π' s.1) 1
def liftShift (π' : D → Equiv.Perm X') (v : D → X' → H) (o : X') (s : D × Bool) : H :=
  cond s.2 (v s.1 ((π' s.1)⁻¹ o)) 0
def liftedPoint (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (o : X')
    (p : (D × Bool) × H) : X :=
  ε ((sidePermutation π' p.1)⁻¹ o, p.2 - liftShift π' v o p.1)

lemma sum_liftedPoint (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (φ : D → X → ℕ) :
    ∑ o, ∑ p : (D × Bool) × H, φ p.1.1 (liftedPoint π' ε v o p) = 2 * ∑ k, ∑ x, φ k x := by
  have e : ∀ k b, ∑ o, ∑ h, φ k (liftedPoint π' ε v o ((k, b), h)) = ∑ x, φ k x := fun k b => by
    rw [← ε.sum_comp, Fintype.sum_prod_type]
    exact Fintype.sum_equiv (sidePermutation π' (k, b))⁻¹ _ _ fun o =>
      Fintype.sum_equiv (Equiv.subRight (liftShift π' v o (k, b))) _ _ fun _ => rfl
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_bool, two_mul]
  rw [sum_comm, e, sum_comm, e]

lemma lift_state (port : D × Bool ↪ H) {𝒜 : ExpansionContext} {R Λ : Type} [Fintype R] [Fintype Λ]
    {π : D → Equiv.Perm X}
    {π' : D → Equiv.Perm X'} {ε : X' × H ≃ X} {v : D → X' → H} (hL : Lift π π' ε v) {c c₁ N B : ℕ}
    {TaggedIndex : (R → F) → Prop} {V : (R → F) → (𝒜.ExtraInput → 𝒜.W) → LaurentPoly} {cl : D → Bool → Fin 𝒜.z → Λ}
    {n : D → X → (R → F) → ℕ} (ho : ∀ k o, IsCheapDecodable 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω)
    (hz : ∀ k o ω, 11 * ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z) (hB : ∀ ω, TaggedIndex ω → ∑ k, ∑ x, n k x ω ≤ B)
    (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V fun ω a => indicator2 (∀ k x (j : Fin 𝒜.z), j < n k x ω →
      a (normalize_permutation_endpoints π k false x) (cl k false j) = a (normalize_permutation_endpoints π k true x) (cl k true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (ce : D → Bool → Fin 𝒜.z → Λ')
      (ci : X' → (D × Bool) × H → Bool → Fin 𝒜.z → Λ'),
      HasLocalProductExpansion 𝒜 (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6))
        (N + (2 * card H + 2) * (11 * B)) TaggedIndex V
        fun ω (a : X → Λ' → 𝒜.W) => indicator2 ((∀ k o (j : Fin 𝒜.z), j < ∑ f, n k (ε (o, f)) ω →
          a (ε (o, port (k, false))) (ce k false j) =
            a (ε (π' k o, port (k, true))) (ce k true j)) ∧
          ∀ o p (j : Fin 𝒜.z), j < n p.1.1 (liftedPoint π' ε v o p) ω →
            a (ε (o, selectPort port p false)) (ci o p false j) =
              a (ε (o, selectPort port p true)) (ci o p true j)) := by
  have hs : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z := fun k o ω => by have := hz k o ω; omega
  have s := HasLocalProductExpansion.rw (Q := D) (Index9 := Bool × H ⊕ Bool) (P := Option (Bool × H)) (en := portEndpoint)
    (shareChannel := fun _ _ => 1) (N' := 11 * B)
    (fun k v o => Sum.elim (fun s => normalize_permutation_endpoints π k s.1 (ε (o, s.2))) (fun b =>
      ε (normalize_permutation_endpoints π' k b o, port (k, b))) v)
    (fun k v o o' e => by
      rcases v with ⟨b, f⟩ | b
      exacts [congrArg Prod.fst (ε.injective (conditional_perm_injective π k b e)),
        conditional_perm_injective π' k b (congrArg Prod.fst (ε.injective e))])
    ho (fun k s x => indicator2 (∀ t : Σ f, {j : Fin 𝒜.z // j < s f},
      x (.inl (false, t.1)) (cl k false t.2) = x (.inl (true, t.1)) (cl k true t.2)))
    (fun k s p => p.elim (∑ f, s f) fun t => s t.2) (fun k s => 11 * ∑ f, s f)
    (fun k o ω => ⟨fun p => by
      rcases p with _ | t
      exacts [hs k o ω,
        (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ t.2)).trans (hs k o ω)]
    , hz k o ω, equality_reduction (cl k) _⟩)
    (fun ω hω => by
      have e : ∀ k, ∑ o, ∑ f, n k (ε (o, f)) ω = ∑ x, n k x ω := fun k => by
        rw [← ε.sum_comp, Fintype.sum_prod_type]
      simp only [← mul_sum, e]; have := hB ω hω; omega)
    (h.congr fun ω a => by
      simp only [one_mul, prod_boolIndicator]
      refine bool_indicator_congr ⟨fun H k x j hj => ?_, fun H k o t => H k _ t.2 t.2.2⟩
      obtain ⟨⟨o, f⟩, rfl⟩ := ε.surjective x
      exact H k o ⟨f, j, hj⟩)
  refine ⟨_, inferInstance, fun k b j => .inr ((k, .inr b), .inl (none, j)),
    fun o p b j => .inr ((p.1.1, cond b (.inr p.1.2) (.inl (p.1.2, p.2 - liftShift π' v o p.1))),
      .inl (some (p.1.2, p.2 - liftShift π' v o p.1), j)),
    (s.mono (by simp [Fintype.card_sum]; omega) (by simp [Fintype.card_sum])).congr fun ω a => ?_⟩
  simp only [one_mul]
  refine bool_indicator_congr ⟨fun ⟨H1, H2⟩ k o p j hj => ?_, fun H => ⟨fun k o j hj => H k o none j hj,
    fun o p j hj => ?_⟩⟩
  · rcases p with _ | ⟨b, f⟩
    · exact H1 k o j hj
    have := H2 (normalize_permutation_endpoints π' k b o) ((k, b), f + cond b (v k o) 0) j
      (by cases b <;> simpa [liftedPoint, sidePermutation, liftShift, normalize_permutation_endpoints] using hj)
    cases b <;> simpa [liftedPoint, sidePermutation, liftShift, selectPort, portEndpoint, normalize_permutation_endpoints, hL.1] using this
  · obtain ⟨⟨k, b⟩, h⟩ := p
    have := H k ((sidePermutation π' (k, b))⁻¹ o) (some (b, h - liftShift π' v o (k, b))) j hj
    cases b <;> simpa [sidePermutation, liftShift, normalize_permutation_endpoints, selectPort, portEndpoint, hL.1] using this

end FiniteGroupSums

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
