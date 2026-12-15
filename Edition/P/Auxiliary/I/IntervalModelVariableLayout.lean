/- Reading edition
Organizes auxiliary variables of an interval model into query and block channels, proves
regrouped coordinates depend on single inputs, splits sums over components, and assembles
consistency, sign and size results for the combined polynomial.
-/

module
public import P.Auxiliary.F.FiberCountAndBinaryCodeGadgets

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace ValuationTheory
open DecodeBudget

section vars
variable (Q B R X CodeBit RowIndex AuxInput GateInput : Type)
abbrev AuxVar := Q × R ⊕ Q × (Bool ⊕ CodeBit) ⊕ B × (Bool ⊕ CodeBit) ⊕ B × (R ⊕ X) ⊕ Q × RowIndex × GateInput ⊕ B × AuxInput × GateInput
abbrev CoordIndex := Q × X ⊕ AuxVar Q B R X CodeBit RowIndex AuxInput GateInput
variable {Q B R X CodeBit RowIndex AuxInput GateInput}
def inputVar (q : Q) : R ⊕ X → CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def queryTagVar (q : Q) (t : Bool ⊕ CodeBit) : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput := .inr (.inr (.inl (q, t)))
def blockTagVar (b : B) (t : Bool ⊕ CodeBit) : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput := .inr (.inr (.inr (.inl (b, t))))
def blockInputVar (b : B) (i : R ⊕ X) : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput := .inr (.inr (.inr (.inr (.inl (b, i)))))
def queryGateVar (q : Q) (i : RowIndex × GateInput) : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def blockGateVar (b : B) (i : AuxInput × GateInput) : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def gatherAt {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : BinaryVector T → ι → F) (j : BinaryVector T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X CodeBit RowIndex AuxInput GateInput N : Type} {T : ℕ}

def portValue (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma extendInput_injective [Val] (e : R ↪ N) : (portValue (X := X) e).Injective := by
  intro p q h
  funext i
  rcases i with r | i
  · simpa [portValue, e.injective.extend_apply] using congrFun h (.inl (e r))
  · simpa [portValue] using congrFun h (.inr i)
lemma dependsOnOneCoord_extendInput [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    DependsOnOneCoord fun z : ι → F => portValue e (fun i => z (v i)) n := by
  rcases n with m | i
  · exact dependsOnOneCoord_extend e (fun r => v (.inl r)) m
  · exact ⟨v (.inr i), id, fun _ => rfl⟩

def outputMatrix (e : R ↪ N) (z : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput → F) :
    (Q ⊕ B) × ((Bool ⊕ CodeBit) ⊕ N ⊕ X) ⊕ (Q × RowIndex ⊕ B × AuxInput) × GateInput → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (queryTagVar q t)) (portValue e fun i => z (inputVar q i)) p.2)
      fun b => Sum.elim (fun t => z (blockTagVar b t)) (portValue e fun i => z (blockInputVar b i)) p.2)
    fun p => p.1.elim (fun q => z (queryGateVar q.1 (q.2, p.2))) fun b => z (blockGateVar b.1 (b.2, p.2))
lemma dependsOnOneCoord_regroup [Val] (e : R ↪ N) (k) : DependsOnOneCoord fun z : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput → F => outputMatrix e z k := by
  rcases k with ⟨q | b, (t | n)⟩ | ⟨⟨q, j⟩ | ⟨b, j⟩, w⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput) := ⟨queryTagVar q (.inl true)⟩
    exact dependsOnOneCoord_extendInput e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput) := ⟨blockTagVar b (.inl true)⟩
    exact dependsOnOneCoord_extendInput e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · exact ⟨_, id, fun _ => rfl⟩

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype CodeBit] [Fintype RowIndex] [Fintype AuxInput] [Fintype GateInput]

def prodRows {RowIndex : Type} [Fintype RowIndex] (E : (GateInput → F) → LaurentPoly) (w : RowIndex × GateInput → F) : LaurentPoly := ∏ j, E fun i => w (j, i)

lemma both_prodGates_eq (e : R ↪ N) (E : (GateInput → F) → LaurentPoly) (z : BinaryVector T → CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput → F) :
    both globalFlaggedConsistency (prodGates E) (fun g => outputMatrix e (z g)) =
      indicator2 (RankMatching (gatherAt queryTagVar z) (gatherAt blockTagVar z) (fun j => portValue e (gatherAt inputVar z j)) fun j => portValue e (gatherAt blockInputVar z j)) *
        ((∏ j, prodRows E (gatherAt queryGateVar z j)) * ∏ j, prodRows E (gatherAt blockGateVar z j)) := by
  unfold both globalFlaggedConsistency prodGates
  rw [pairing_indicator_eq]
  congr 1
  · apply bool_indicator_congr
    rw [taggedPairing_iff_on_components (ι := Unit) (fun _ => (Equiv.prodSumDistrib (BinaryVector T) Q B).symm) (fun _ => Equiv.injective _)
      (fun j _ => ⟨(), Equiv.prodSumDistrib _ _ _ j, by simp⟩) (fun _ _ _ _ _ => rfl), forall_const]
    unfold RankMatching
    apply iff_of_eq
    congr 1 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [prodRows, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def intervalFactor (cd : ℕ → CodeBit → F) (component2 : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ RowIndex × GateInput → F) → LaurentPoly)
    (R₁ : ((R ⊕ X) ⊕ AuxInput × GateInput → F) → LaurentPoly) (z : BinaryVector T → CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput → F) : LaurentPoly :=
  indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (fun r => gatherAt inputVar z q (.inl r)) j ≤ σ) *
    combinedTensor cd R₀ R₁ (fun q => ¬ Good σ₁ component2 fun r => gatherAt inputVar z q (.inl r)) (gatherAt inputVar z) (gatherAt queryTagVar z) (gatherAt blockTagVar z) (gatherAt blockInputVar z)
      (gatherAt queryGateVar z) (gatherAt blockGateVar z)

variable {cd : ℕ → CodeBit → F} {component2 : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ RowIndex × GateInput → F) → LaurentPoly}
  {R₁ : ((R ⊕ X) ⊕ AuxInput × GateInput → F) → LaurentPoly}

lemma isSign_intervalModel (h₀ : ∀ x, IsSign (R₀ x)) (h₁ : ∀ x, IsSign (R₁ x)) (z : BinaryVector T → CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput → F) :
    IsSign (intervalFactor cd component2 σ σ₁ R₀ R₁ z) := by
  unfold intervalFactor combinedTensor unselectedFactor selectedFactor
  refine IsSign.mul (IsSign.indicator2 _) (IsSign.mul (IsSign.indicator2 _) (IsSign.mul (IsSign.abelianProd fun j => ?_) (IsSign.abelianProd fun j => ?_)))
  · exact IsSign.mul (IsSign.indicator2 _) (IsSign.ite_guard (IsSign.indicator2 _) (h₀ _))
  · exact IsSign.ite_guard (h₁ _) (IsSign.indicator2 _)

lemma sum_split_assignments {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → LaurentPoly) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_assignments_sum_type]
  exact sum_curry_prod (fun a : G → S × Λ → F => ∑ b : G → A → F, f fun g => Sum.elim (a g) (b g))

private def mk (κ : BinaryVector T × Q → R → F) (c : BinaryVector T × Q → Bool ⊕ CodeBit → F) (c' : BinaryVector T × B → Bool ⊕ CodeBit → F)
    (y : BinaryVector T × B → R ⊕ X → F) (w : BinaryVector T × Q → RowIndex × GateInput → F) (w' : BinaryVector T × B → AuxInput × GateInput → F) :
    BinaryVector T → AuxVar Q B R X CodeBit RowIndex AuxInput GateInput → F := fun g =>
  Sum.elim (fun l => κ (g, l.1) l.2) <| Sum.elim (fun l => c (g, l.1) l.2) <| Sum.elim (fun l => c' (g, l.1) l.2) <|
    Sum.elim (fun l => y (g, l.1) l.2) <| Sum.elim (fun l => w (g, l.1) l.2) fun l => w' (g, l.1) l.2

private lemma sum_aux_vars_split (Φ : (BinaryVector T → AuxVar Q B R X CodeBit RowIndex AuxInput GateInput → F) → LaurentPoly) :
    ∑ u, Φ u = ∑ κ, ∑ c, ∑ c', ∑ y, ∑ w, ∑ w', Φ (mk κ c c' y w w') := by
  rw [sum_split_assignments]; refine sum_congr rfl fun κ _ => ?_
  rw [sum_split_assignments]; refine sum_congr rfl fun c _ => ?_
  rw [sum_split_assignments]; refine sum_congr rfl fun c' _ => ?_
  rw [sum_split_assignments]; refine sum_congr rfl fun y _ => ?_
  rw [sum_split_assignments]; refine sum_congr rfl fun w _ => ?_
  exact sum_curry_prod _

theorem sum_intervalModel_eq (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (BinaryVector T × B))
    (hcd : ∀ a < card (BinaryVector T × B), ∀ b < card (BinaryVector T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (GateInput → F) → LaurentPoly} (hE : E 0 = 1) {V : (R → F) → (X → F) → LaurentPoly}
    (h₀ : ∀ κ, Good σ₁ component2 κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * prodRows E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * prodRows E w) (x : BinaryVector T → Q × X → F) :
    ∑ u : BinaryVector T → AuxVar Q B R X CodeBit RowIndex AuxInput GateInput → F, intervalFactor cd component2 σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both globalFlaggedConsistency (prodGates E) (fun g => outputMatrix e (Sum.elim (x g) (u g))) =
      ∑ κ : BinaryVector T × Q → R → F, indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have hw : ∀ (J : Type) [Fintype J], prodRows (GateInput := GateInput) (RowIndex := J) E 0 = 1 := fun J _ => prod_eq_one fun _ _ => hE
  rw [sum_aux_vars_split]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ (c : BinaryVector T × Q → Bool ⊕ CodeBit → F) (c' : BinaryVector T × B → Bool ⊕ CodeBit → F) (y : BinaryVector T × B → R ⊕ X → F)
      (w : BinaryVector T × Q → RowIndex × GateInput → F) (w' : BinaryVector T × B → AuxInput × GateInput → F), gatherAt inputVar (fun g => Sum.elim (x g) (mk κ c c' y w w' g)) =
      fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i) := by
    intro c c' y w w'; funext j l; rcases l with r | i <;> rfl
  trans indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ σ) * ∑ c, ∑ c' : BinaryVector T × B → Bool ⊕ CodeBit → F, ∑ y, ∑ w, ∑ w',
    combinedTensor cd R₀ R₁ (fun q => ¬ Good σ₁ component2 (κ q)) (fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i)) c c' y w w' *
      (indicator2 (RankMatching c c' (fun j => portValue e (Sum.elim (κ j) fun i => x j.1 (j.2, i))) fun j => portValue e (y j)) *
        ((∏ j, prodRows E (w j)) * ∏ j, prodRows E (w' j)))
  · simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun w' _ => ?_
    rw [both_prodGates_eq, intervalFactor, hp, mul_assoc]
    rfl
  · by_cases hB : ∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ σ
    · rw [sum_combinedTensor_eq_product (count_growth_failures_le hl hσ hB) hcd R₀ R₁ (hw RowIndex) (hw AuxInput) (extendInput_injective e)]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      split_ifs with h
      · exact (h₀ _ h _).symm
      · exact (h₁ _ _).symm
    · simp only [bool_indicator_of_false hB, zero_mul]

theorem intervalModel_circuit_bound {w x s₀ s₁ : ℕ} (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : CodeBit ≃ Fin w)
    (h₀ : hasPlainSizeBound s₀ R₀) (h₁ : hasPlainSizeBound s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    hasSizeWithAdvice (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (RowIndex × GateInput) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (AuxInput × GateInput)))))) (x * T ^ 2)
      (intervalFactor (T := T) (Q := Q) (B := B) (centeredMatrixOfCode e) component2 σ σ₁ R₀ R₁) := by
  subst hw
  have hCodeCard : card (BinaryVector T) = 2 ^ T := by simp
  have hCodeBitCard : card CodeBit = T + T := by simpa using Fintype.card_congr e
  have h5 : 100 * T ≤ T ^ 5 := by
    have : 100 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT 4)
    rw [pow_succ]; exact Nat.mul_le_mul_right T this
  have hA : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have hCardSumSuccLePow : card Q + card B + 1 ≤ 2 ^ T :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (h3.trans h4)
  have lit : ∀ {ι : Type} (i : ι), DependsOnOneCoord fun v : ι → F => v i := fun i => ⟨i, id, fun _ => rfl⟩
  have hb := hasFamilySizeWithAdvice.of_dist_le2 (I := Unit) (shifted_auxiliary_fiber_sum_bound (σ := σ) hl hR (κ := fun (v : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput → F) q r => v (inputVar q (.inl r)))
    fun q r => lit _)
  have hc : hasSizeWithAdvice (x * T ^ 4) (x * T ^ 2) fun z : BinaryVector T → CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput → F =>
      indicator2 (IsIntervalEncoding (centeredMatrixOfCode e) (gatherAt queryTagVar z) (gatherAt blockTagVar z)) := by
    refine (hasFamilySizeWithAdvice.basis2 (I := Unit) (κ := Q × (Bool ⊕ CodeBit) ⊕ B × (Bool ⊕ CodeBit)) hT
      (f := fun _ y => indicator2 (IsIntervalEncoding (centeredMatrixOfCode e) (fun (j : BinaryVector T × Q) t => y (j.1, .inl (j.2, t)))
        fun (j : BinaryVector T × B) t => y (j.1, .inr (j.2, t))))
      (fun _ => ?_) ?_ h4).reindex2 (Sum.elim (fun p => queryTagVar p.1 p.2) fun p => blockTagVar p.1 p.2)
    · rcases isEmpty_or_nonempty (Q ⊕ B) with hE | hE
      · have : IsEmpty Q := ⟨fun q => hE.false (.inl q)⟩
        have : IsEmpty B := ⟨fun b => hE.false (.inr b)⟩
        exact @hasSizeBound.mono Val.empty2 _ _ _ _ _ (@representable_one Val.empty2 _ _) le_rfl fun y =>
          (bool_indicator_of_true ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
      · have : Nonempty (BinaryVector T × (Q × (Bool ⊕ CodeBit) ⊕ B × (Bool ⊕ CodeBit))) := by
          obtain ⟨q | b⟩ := hE
          exacts [⟨(0, .inl (q, .inl true))⟩, ⟨(0, .inr (b, .inl true))⟩]
        refine @of_size_le Val.empty2 _ _ _ _ (@auxiliary_binary_code_relation Val.empty2 _ (BinaryVector T × Q) (BinaryVector T × B) _ _ _ _ _ _ e ?_ ?_ _ _ (fun _ _ => lit _)
          (fun _ _ => lit _)) ?_
        · simp only [Fintype.card_prod, hCodeCard, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        · simp only [Fintype.card_prod, hCodeCard, pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        · simp only [Fintype.card_prod, hCodeCard]
          calc 10 * (2 ^ T * card Q + 2 ^ T * card B + 1) * (T + T + 1)
              = (2 ^ T * card Q + 2 ^ T * card B + 1) * (10 * (T + T + 1)) := by ring
            _ ≤ 2 ^ T * (card Q + card B + 1) * T ^ 5 := Nat.mul_le_mul (by nlinarith) (by omega)
            _ = 2 ^ T * ((card Q + card B + 1) * T ^ 5) := by ring
            _ ≤ x * 2 ^ T := by rw [mul_comm x]; exact Nat.mul_le_mul_left _ h3
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hCodeBitCard]
      have : (card Q + card B) * (2 + (T + T)) < (card Q + card B + 1) * T ^ 5 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      nlinarith
  have hq : ∀ q : Q, hasSizeBound (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (RowIndex × GateInput) + 10 * s₀))
      fun v : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput → F => indicator2 (v (queryTagVar q (.inl true)) = 1 ↔ ¬ Good σ₁ component2 fun r => v (inputVar q (.inl r))) *
        unselectedFactor R₀ (v (queryTagVar q (.inl true))) (fun i => v (inputVar q i)) fun i => v (queryGateVar q i) := by
    intro q
    have : Nonempty (CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput) := ⟨queryTagVar q (.inl true)⟩
    have hCardRLtPowSucc : card R < 2 ^ (T + 1) := by
      have : 0 < card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      rw [pow_succ]; nlinarith
    exact hasSizeBound.mul (auxiliary_growth_failure_iff (σ := σ₁) hl hCardRLtPowSucc (κ := fun v r => v (inputVar q (.inl r))) (fun r => lit _) (lit (queryTagVar q (.inl true))))
      (auxiliary_eval_with_fixed_inputs h₀ (lit (queryTagVar q (.inl true))) (fun i => lit (inputVar q i)) fun i => lit (queryGateVar q i))
  have hbq : ∀ b : B, hasSizeBound (10 * s₁ + 10 * (card (R ⊕ X) + card (AuxInput × GateInput)))
      fun v : CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput → F => selectedFactor R₁ (v (blockTagVar b (.inl true))) (fun i => v (blockInputVar b i)) fun i => v (blockGateVar b i) := by
    intro b
    have : Nonempty (CoordIndex Q B R X CodeBit RowIndex AuxInput GateInput) := ⟨blockTagVar b (.inl true)⟩
    exact auxiliary_eval_with_parameters h₁ (lit (blockTagVar b (.inl true))) (fun i => lit (blockInputVar b i)) fun i => lit (blockGateVar b i)
  have hf := hasFamilySizeWithAdvice.compare_of_coordinate_dependence (I := Unit) (T := T) (hasSizeBound.mul (prod_uniform hq) (prod_uniform hbq))
  refine (hb.mul (hc.mul hf)).mono le_rfl (by simp) fun _ z => ?_
  rw [intervalFactor, combinedTensor, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end ValuationTheory

end
end AuxiliaryTheory.SignedSumProduct
