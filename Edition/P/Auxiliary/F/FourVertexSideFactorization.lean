/- Reading edition
Splits sums and products over four-vertex squares into two sides. Shows that a four-vertex
contraction of bounded cube functions factors into two bounded side factors whose shared
auxiliary variable type has controlled size.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2
public import P.Auxiliary.A.AdmissibleParameterExistence
public import P.Auxiliary.B.BoundedCubeFunctionClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable {V K : Type} [CommRing K]

def assembleSideValues (row : Bool) (a b : Bool → V) : Fin 4 → V :=
  ![a true, cond row b a false, b true, cond row a b false]

lemma prod_four_eq_prod_sides (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (sideVertex row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, Fintype.prod_bool, sideVertex] <;> ring

def orderedPairs (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma opposite_side_delta_at_edge (row sd b c : Bool) (cut int : Bool → V) :
    orderedPairs row cut int (sharedEdgeIndex (sideVertex row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_four_eq_sum_cut_internal [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (orderedPairs row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : (Bool → V) × (Bool → V) => orderedPairs row p.1 p.2) ?_ _ _
    fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2
    ⟨fun u => (fun b => u (cond row (cond b 1 0) (cond b 3 2)),
    fun b => u (cond row (cond b 3 2) (cond b 1 0))), fun p => ?_, fun u => ?_⟩
  · cases row <;> ext b <;> cases b <;> rfl
  · funext i; fin_cases i <;> cases row <;> rfl

lemma sum_eq_sum_option_prod {A B : Type} [Fintype V] [Fintype A] [Fintype B]
    (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p o => o.elim p.1 fun q => p.2 q.1 q.2,
    fun z => (z none, fun a b => z (some (a, b))), fun _ => rfl,
    fun z => funext fun o => by cases o <;> rfl⟩ _ _ fun _ => rfl

lemma exists_reindex_sum_of_support {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (isChosen : O → Prop)
    (h : card {o // isChosen o} = card M) : ∃ gatherAt : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ isChosen o → z o = 0) →
        ∑ z, f z = ∑ θ : M → V, f fun o => (gatherAt o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  let gatherAt : O → Option M := fun o => if hc : isChosen o then some (e ⟨o, hc⟩) else none
  refine ⟨gatherAt, fun f hf => Eq.symm (Fintype.sum_of_injective (fun θ o => (gatherAt o).elim 0 θ)
    (fun θ θ' hθ => funext fun m => by simpa [gatherAt, (e.symm m).2] using congrFun hθ (e.symm m))
    _ f (fun z hz => ?_) fun _ => rfl)⟩
  by_contra h0
  refine hz ⟨fun m => z (e.symm m), funext fun o => ?_⟩
  by_cases hc : isChosen o
  · simp [gatherAt, hc]
  · simp [gatherAt, hc, hf z h0 o hc]

lemma prod_sum_eq_sum_prod_of_unique_index {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') :
    ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  by_cases hz : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c₀, v₀, h₀⟩ := hz
    have hc (c v) (hc : c ≠ c₀) : Φ c v = 0 := by_contra fun h' => hc (h c c₀ v v₀ h' h₀)
    rw [Fintype.sum_eq_single c₀ fun c hc' => prod_eq_zero (mem_univ v₀) (hc c v₀ hc')]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c₀ fun c => hc c v
  · push_neg at hz
    simp [hz, zero_pow, Fintype.card_ne_zero]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool}
  {ψ : (Fin 4 → Fin 4 → LatticeExpression l) → LaurentPoly}

def HasBoundedSideFactorization (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → LatticeExpression l) → LaurentPoly) :
    Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → LatticeExpression l) → LaurentPoly, (∀ sd, IsBoundedCubeFunction D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (sideVertex row sd p.1) p.2) θ)

lemma HasBoundedSideFactorization.mono {s' : ℕ} (h : HasBoundedSideFactorization D j s row M ψ) (hs : s ≤ s') : HasBoundedSideFactorization D j s' row M ψ := by
  obtain ⟨B, hB, hψ⟩ := h
  exact ⟨B, fun sd => (hB sd).mono hs, hψ⟩

lemma HasBoundedSideFactorization.combinedTensor (h : HasBoundedSideFactorization D j s row M ψ) :
    IsBoundedCubeFunction D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → LatticeExpression l =>
      ψ fun v t => a (v, t) := by
  obtain ⟨B, hB, hψ⟩ := h
  refine ((IsBoundedCubeFunction.sum2 (B := M) (IsBoundedCubeFunction.abelianProd (J := Bool) fun sd => (hB sd).comp
    (t := fun y : Fin 4 × Fin 4 ⊕ M → LatticeExpression l =>
      Sum.elim (fun p => y (.inl (sideVertex row sd p.1, p.2))) fun m => y (.inr m))
    fun i => ?_)).mono (by simp)).congr fun a => hψ _
  rcases i with p | m <;> exact IsCoordinateOrZero.coord3 _

lemma HasBoundedSideFactorization.of_bounded_tensor_card_eight (h : IsBoundedCubeFunction D j s fun a : Fin 4 × Fin 4 → LatticeExpression l => ψ fun v t => a (v, t))
    (hM : card M = 8) :
    HasBoundedSideFactorization D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  refine ⟨fun sd y => cond sd (indicator2 (∀ m, y (.inr m) = y (.inl (q.symm m))))
      (ψ (assembleSideValues row (fun b t => y (.inl (b, t))) fun b t => y (.inr (q (b, t))))),
    fun sd => ?_, fun x => ?_⟩
  · cases sd
    · refine (h.comp (t := fun (y : Bool × Fin 4 ⊕ M → LatticeExpression l) p =>
        assembleSideValues row (fun b t => y (.inl (b, t))) (fun b t => y (.inr (q (b, t)))) p.1 p.2)
        fun i => ?_).mono (by omega)
      rcases i with ⟨v, t⟩
      fin_cases v <;> cases row <;> exact IsCoordinateOrZero.coord3 _
    · exact (IsBoundedCubeFunction.eq _ _).mono (by simp [hM])
  · simp [indicator2, ← funext_iff]
    exact congrArg ψ (by funext v; fin_cases v <;> cases row <;> rfl)

abbrev VertexInputIndex := Option (Fin 4 ⊕ Bool × Fin 5)
def evaluate2 {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : VertexInputIndex → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def fourVertexContraction (B : Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly) (x : Fin 4 → Fin 4 → LatticeExpression l) : LaurentPoly :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → LatticeExpression l, ∏ v, B v (evaluate2 θ (x v) fun c => u (sharedEdgeIndex v c))

def sideContraction (B : Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly) (row sd : Bool) (x : Bool × Fin 4 → LatticeExpression l)
    (z : Option (Bool × Fin 5) → LatticeExpression l) : LaurentPoly :=
  ∑ i : Fin 5 → LatticeExpression l, ∏ b, B (sideVertex row sd b)
    (evaluate2 (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly}

omit [Val] in
lemma four_vertex_eq_sum_prod_sides (row : Bool) (x : Fin 4 → Fin 4 → LatticeExpression l) :
    fourVertexContraction B x = ∑ z, ∏ sd, sideContraction B row sd (fun p => x (sideVertex row sd p.1) p.2) z := by
  simp only [fourVertexContraction, sideContraction, Fintype.prod_sum]
  simp_rw [sum_four_eq_sum_cut_internal row, prod_four_eq_prod_sides row, opposite_side_delta_at_edge]
  rw [sum_eq_sum_option_prod]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => ?_
  exact Finset.sum_congr (by congr!) fun _ _ => rfl

lemma side_contraction_bound (hB : ∀ v, IsBoundedCubeFunction D j s (B v)) (gatherAt : Option (Bool × Fin 5) → Option M)
    (row sd : Bool) :
    IsBoundedCubeFunction D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → LatticeExpression l =>
      sideContraction B row sd (fun p => a (.inl p)) fun o => (gatherAt o).elim 0 fun m => a (.inr m) := by
  refine ((IsBoundedCubeFunction.sum2 (B := Fin 5) (IsBoundedCubeFunction.abelianProd (J := Bool) fun b => (hB (sideVertex row sd b)).comp
    (t := fun y : (Bool × Fin 4 ⊕ M) ⊕ Fin 5 → LatticeExpression l =>
      evaluate2 ((gatherAt none).elim 0 fun m => y (.inl (.inr m)))
      (fun t => y (.inl (.inl (b, t)))) fun c => if c = row then fun q => y (.inr q)
        else fun q => (gatherAt (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m)))
    fun i => ?_)).mono (by simp)).congr fun a => rfl
  rcases i with _ | (t | ⟨_ | _, q⟩) <;> cases row <;>
    first | exact IsCoordinateOrZero.coord3 _ | exact IsCoordinateOrZero.opt _ _

omit [Val] in
lemma shared_input_zero_off_support {isActiveSlot : Fin 5 → Prop}
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ isActiveSlot q → y (some (.inr (!row, q))) = 0)
    {x z} (h : sideContraction B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ isActiveSlot q) :
    z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (fun h' => hi (prod_eq_zero (mem_univ (!t)) h')) q hq
  cases row <;> cases t <;> simpa [evaluate2] using this

lemma HasBoundedSideFactorization.cut2 (hB : ∀ v, IsBoundedCubeFunction D j s (B v)) (isActiveSlot : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ isActiveSlot q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, isActiveSlot p.2} = card M) :
    HasBoundedSideFactorization D j (5 * 2 ^ l + 2 * s) row M (fourVertexContraction B) := by
  obtain ⟨gatherAt, hrd⟩ := exists_reindex_sum_of_support (V := LatticeExpression l) (K := LaurentPoly) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, isActiveSlot p.2) (by convert hM)
  refine ⟨_, fun sd => side_contraction_bound hB gatherAt row sd,
    fun x => (four_vertex_eq_sum_prod_sides row x).trans (hrd _ fun z hz o hc => ?_)⟩
  rcases o with _ | ⟨t, q⟩
  · simp at hc
  · have hf : sideContraction B row false (fun p => x (sideVertex row false p.1) p.2) z ≠ 0 := fun h' =>
      hz (by simp [Fintype.prod_bool, h'])
    exact shared_input_zero_off_support h0 hf t (by simpa using hc)

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
