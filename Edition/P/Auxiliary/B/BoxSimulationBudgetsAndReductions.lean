/- Reading edition
Defines five-component resource budgets, a box simulation predicate for polynomial-valued
functions and exact reductions, then proves monotonicity, transitivity, composition,
product and tensor-regrouping rules for these simulations.
-/

module

public import P.Auxiliary.P.PairingInvolutionConsistency
public import P.Auxiliary.B.BatchedBoxRepresentationsPart2
public import P.Auxiliary.A.AdmissibleParameterExistence
import P.Auxiliary.A.ArrayTestsAndKernelTransformations
import P.Auxiliary.W.WeightPushforwardAndRankBounds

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

variable {ι κ κ' : Type} {T : ℕ}

structure BoxBudget where
  f670928 : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add BoxBudget := ⟨fun p q => ⟨p.f670928 + q.f670928, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def BoxBudget.Le (p q : BoxBudget) : Prop := p.f670928 ≤ q.f670928 ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def join2 {S : Type} (z : BinaryVector T → ι → F) (a b : BinaryVector T → S → F) : BinaryVector T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (Frame2 : Frame) (h i : ℕ) (p : BoxBudget) [Fintype ι] (f : (BinaryVector T → ι → F) → LaurentPoly) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (BinaryVector T → ι ⊕ Bool × S → F) → LaurentPoly),
    card S ≤ p.S ∧ hasSizeWithAdvice p.s p.α B ∧
    (∀ x, norm2 Frame2.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ VarsInRange 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + Frame2.s ≤ h →
      kernelApprox Frame2 h i p.f670928 c (fun z (a b : BinaryVector T → S → F) => f z * indicator2 (a = b))
        fun z a b => B (join2 z a b)

def ExactReduction (s α a : ℕ) (f : (BinaryVector T → ι → F) → LaurentPoly) (g : (BinaryVector T → κ → F) → LaurentPoly) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BinaryVector T → ι ⊕ A → F) → LaurentPoly) (r : (ι ⊕ A → F) → κ → F),
    card A ≤ a ∧
    @hasSizeWithAdvice Val.empty2 _ _ s α L ∧ (∀ x, IsSign (L x)) ∧ (∀ k, DependsOnOneCoord (r · k)) ∧
    ∀ x, f x = ∑ u : BinaryVector T → A → F,
      L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def flaggedConsistencyProduct {Q J CodeBit Kv : Type} [Fintype Q] (x : BinaryVector T → Q × J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) : LaurentPoly :=
  ∏ g, ∏ q, pairConsistencyIndicator fun p => x g (q, p)
def deductionProduct {Q J CodeBit Kv : Type} [Fintype Q] (x : BinaryVector T → Q × J × (CodeBit ⊕ Kv) → F) : LaurentPoly :=
  ∏ g, ∏ q, Deduction2 fun p => x g (q, p)
def globalFlaggedConsistency {J CodeBit Kv : Type} (x : BinaryVector T → J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) : LaurentPoly :=
  pairConsistencyIndicator (J := BinaryVector T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (BinaryVector T → ι → F) → LaurentPoly) (g : (BinaryVector T → κ → F) → LaurentPoly) (x : BinaryVector T → ι ⊕ κ → F) : LaurentPoly :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (Frame2 : Frame) (T h i : ℕ) (p : BoxBudget)
def FlaggedBoxBound (W N τ v : ℕ) : Prop :=
  ∀ (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card CodeBit ≤ τ → card Kv ≤ v →
    Box Frame2 h i p (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
def DeductionBoxBound (W N b : ℕ) : Prop := ∀ (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card CodeBit + card Kv ≤ b →
    Box Frame2 h i p (deductionProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
def GlobalFlaggedBoxBound (N τ v : ℕ) : Prop := ∀ (J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv],
  card J ≤ N → card CodeBit ≤ τ → card Kv ≤ v →
    Box Frame2 h i p (globalFlaggedConsistency (T := T) (J := J) (CodeBit := CodeBit) (Kv := Kv))
end

def FrameSetup (V : Val) (Frame2 : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  Frame2.Flat i₀ i₁ h ∧ Frame2.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧
    ∃ C₀ C₀' β φ, UniformFourVertexRepresentation (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.Has2 j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ Frame2.D

private lemma BoxBudget.add_eq_mk (p q : BoxBudget) :
    p + q = ⟨p.f670928 + q.f670928, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

section
variable {s s' α α' a a' : ℕ} {f : (BinaryVector T → ι → F) → LaurentPoly} {g : (BinaryVector T → κ → F) → LaurentPoly}
  {k : (BinaryVector T → κ' → F) → LaurentPoly}
lemma ExactReduction.mono (H : ExactReduction s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') :
    ExactReduction s' α' a' f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  letI := Val.empty2
  exact ⟨A, _, L, r, hA.trans h3, hL.mono h1 h2 fun _ _ => rfl, hs, hr, e⟩
lemma ExactReduction.trans (H : ExactReduction s α a f g) (H' : ExactReduction s' α' a' g k) :
    ExactReduction (s + s') (α + α') (a + a') f k := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  letI := Val.empty2
  have hφ : ∀ j, DependsOnOneCoord ((fun y : ι ⊕ A ⊕ A' → F =>
      Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)) · j) := fun
    | .inl j => (hr j).reindex2 _
    | .inr b => DependsOnOneCoord.coord3 (Sum.inr (Sum.inr b) : ι ⊕ A ⊕ A')
  have hX : ∀ (x : ι → F) (u : A → F) (u' : A' → F),
      Sum.elim x (Sum.elim u u') ∘ Sum.map id .inl = Sum.elim x u := fun x u u' => by
    funext j; rcases j with _ | _ <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun z => L (fun g => z g ∘ Sum.map id .inl) *
      L' fun g => Sum.elim (r (z g ∘ Sum.map id .inl)) ((z g ∘ Sum.inr) ∘ Sum.inr),
    fun y => r' (Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)),
    by rw [Fintype.card_sum]; omega, (hL.reindex2 _).mul (hL'.comp _ hφ), fun x => (hs _).mul (hs' _),
    fun j => depends_on_one_coord_comp2 (hr' j) hφ, fun x => ?_⟩
  rw [e, sum_assignments_sum_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [e', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [hX, mul_assoc]
  rfl
lemma ExactReduction.comp (r : (ι → F) → κ → F) (hr : ∀ j, DependsOnOneCoord (r · j)) :
    ExactReduction 0 0 0 (fun x => g fun h => r (x h)) g := by
  letI := Val.empty2
  refine ⟨Empty, inferInstance, fun x => ∏ g : BinaryVector T, (1 : LaurentPoly), fun y => r (y ∘ Sum.inl), by simp,
    hasFamilySizeWithAdvice.compare_of_coordinate_dependence representable_one, fun _ => IsSign.abelianProd fun _ => IsSign.one2, fun k => (hr k).reindex2 _, fun x => ?_⟩
  simp [Fintype.sum_unique]
variable [V : Val] [Fintype ι] [Fintype κ] {Frame2 : Frame} {h i i₁ : ℕ} {p q : BoxBudget}
private lemma Box.mono_of_span_eq (H : Box Frame2 h i p f) (e : p.Le q) (he : q.f670928 = p.f670928) : Box Frame2 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  have hc : p.cm * 2 ^ T ≤ q.cm * 2 ^ T := Nat.mul_le_mul_right _ e.2.1
  exact ⟨S, _, B, hS.trans e.2.2.2.2, hB.mono e.2.2.1 e.2.2.2.1 fun _ _ => rfl, fun x =>
    ⟨(hn x).1.trans (pow_le_pow_right₀ (by norm_num) hc), he ▸ (hn x).2⟩,
    fun c hc' => he ▸ hR c (by omega)⟩
lemma Box.mono (H : Box Frame2 h i p f) (e : p.Le q) (hF : Frame2.Flat i (i + q.f670928) h) :
    Box Frame2 h i q f := by
  have e1 := e.1
  refine Box.mono_of_span_eq (p := {p with f670928 := q.f670928}) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by dsimp only; omega)⟩,
    fun c hc => ?_⟩
  have hk : q.f670928 = p.f670928 + (q.f670928 - p.f670928) := by omega
  show kernelApprox Frame2 h i q.f670928 c _ _
  rw [hk]
  exact (hR c hc).trans (kernelApprox.trivial_extension2 (hF.sub2 (by omega) (by omega) (by omega)) fun z a b => (hn _).2)
lemma Box.congr {f'} (H : Box Frame2 h i p f) (e : ∀ x, f' x = f x) : Box Frame2 h i p f' := by
  rwa [show f' = f from funext e]
lemma Box.of_dist_le2 (H : @hasSizeWithAdvice Val.empty2 _ _ s α f) (hf : ∀ x, IsSign (f x)) :
    Box Frame2 h i ⟨0, 0, s, α, 0⟩ f := by
  refine ⟨Empty, inferInstance, fun z => f fun g i => z g (.inl i), by simp, (hasFamilySizeWithAdvice.of_trivial_valuation H).reindex2 _,
    fun x => ⟨by simpa using (hf _).norm_from_zero_le, (hf _).f670928⟩, fun c _ =>
      (kernelApprox.refl2 (fun z (a b : BinaryVector T → Empty → F) => f z)).congr
        (fun z a b => by simp [Subsingleton.elim a b]) fun _ _ _ => rfl⟩

section
variable {S S' : Type}
private def leftAuxInclusion : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma join_comp_left_aux_inclusion (z : BinaryVector T → ι → F) (a b : BinaryVector T → S ⊕ S' → F) (g : BinaryVector T) :
    join2 z a b g ∘ leftAuxInclusion = join2 z (splitArrayEquiv _ S S' a).1 (splitArrayEquiv _ S S' b).1 g := by
  funext j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
omit V in
private lemma join_right_aux_restriction (w : BinaryVector T → κ → F) (z : BinaryVector T → ι → F) (a b : BinaryVector T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => join2 z a b g (.inr (p.1, .inr p.2))) =
      join2 w (splitArrayEquiv _ S S' a).2 (splitArrayEquiv _ S S' b).2 := by
  funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

lemma Box.of_auxiliary_sum {S A : Type} [Fintype S] [Fintype A] {e m : ℕ}
    (L : (BinaryVector T → (ι ⊕ Bool × S) ⊕ A → F) → LaurentPoly)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, DependsOnOneCoord (r · j)) (hL : hasSizeWithAdvice s α L)
    (hn : ∀ x, norm2 Frame2.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ VarsInRange 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + Frame2.s ≤ h →
      kernelApprox Frame2 h i e c (fun z (a b : BinaryVector T → S → F) => f z * indicator2 (a = b))
      fun z a b => ∑ u : BinaryVector T → A → F, L (fun g => Sum.elim (join2 z a b g) (u g)) *
        g fun h => r (Sum.elim (join2 z a b h) (u h))) (H' : Box Frame2 h (i + e) p g) :
    Box Frame2 h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS', hB, hn', hR⟩ := H'
  have hφ : ∀ j, DependsOnOneCoord ((fun y : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F =>
      Sum.elim (r (y ∘ Sum.map leftAuxInclusion id)) fun q : Bool × S' => y (.inl (.inr (q.1, .inr q.2))))
        · j) := fun
    | .inl j => (hr j).reindex2 _
    | .inr q => DependsOnOneCoord.coord3 (Sum.inl (.inr (q.1, .inr q.2)) : (ι ⊕ Bool × (S ⊕ S')) ⊕ A)
  have e1 : (m + card A + p.cm) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T + p.cm * 2 ^ T := by ring
  have e2 : (m + card A) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T := by ring
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : BinaryVector T → A → F,
      L (fun g => Sum.elim (x g) (u g) ∘ Sum.map leftAuxInclusion id) *
      B fun g => Sum.elim (r (Sum.elim (x g) (u g) ∘ Sum.map leftAuxInclusion id))
        fun q => x g (.inr (q.1, .inr q.2)),
    by simp only [BoxBudget.add_eq_mk, Fintype.card_sum]; omega,
    ((hL.reindex2 _).mul (hB.comp _ hφ)).sum2.mono (by simp only [BoxBudget.add_eq_mk]; omega)
      (by simp only [BoxBudget.add_eq_mk]; omega) fun _ _ => rfl,
    fun x => ⟨?_, VarsInRange.sum2 fun u _ => ((hn _).2.mono le_rfl (by simp only [BoxBudget.add_eq_mk]; omega)).mul
      ((hn' _).2.mono le_rfl (by simp only [BoxBudget.add_eq_mk]; omega))⟩, fun c hc => ?_⟩
  · refine (norm_sum_le2 _ _).trans ((sum_norm_binary_array_le (m := m + p.cm) fun u =>
      (norm_mul_le_pow_add (hn _).1 (hn' _).1).trans_eq (by rw [add_mul])).trans_eq ?_)
    simp only [BoxBudget.add_eq_mk]
    rw [Nat.add_right_comm m]
  have hc' : c + (m + card A + p.cm) * 2 ^ T + Frame2.s ≤ h := by simpa only [BoxBudget.add_eq_mk] using hc
  have h1 := ((H c (by omega)).tensorPow_regroup (BinaryVector T → S' → F)).reindex_endpoints (splitArrayEquiv (BinaryVector T) S S')
  have h2 := ((hR (c + (m + card A) * 2 ^ T) (by omega)).weighted_sum_reindex2
    (fun z (a b : BinaryVector T → S → F) (u : BinaryVector T → A → F) => L fun g => Sum.elim (join2 z a b g) (u g))
    (fun z a b u g => r (Sum.elim (join2 z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_norm_binary_array_le fun _ => (hn _).1).reindex_endpoints (splitArrayEquiv (BinaryVector T) S S')
  refine (h1.trans (h2.congr (fun z a b => by simp only [Finset.sum_mul, mul_assoc])
    fun _ _ _ => rfl)).congr
    (fun z a b => by rw [array_eq_indicator_split, mul_assoc]) fun z a b => ?_
  have hX : ∀ g (u : A → F), Sum.elim (join2 z a b g) u ∘ Sum.map leftAuxInclusion id =
      Sum.elim (join2 z (splitArrayEquiv _ S S' a).1 (splitArrayEquiv _ S S' b).1 g) u := fun g u => by
    funext j; rcases j with (_ | ⟨_ | _, _⟩) | _ <;> rfl
  simp only [hX]
  rfl
lemma Box.use (H : ExactReduction s α a f g) (H' : Box Frame2 h i p g) :
    Box Frame2 h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine Box.mono_of_span_eq (Box.of_auxiliary_sum (S := Empty) (e := 0) (m := 0)
    (fun x => L fun g => x g ∘ Sum.map Sum.inl id)
    (fun y => r (y ∘ Sum.map Sum.inl id)) (fun j => (hr j).reindex2 _) ((hasFamilySizeWithAdvice.of_trivial_valuation hL).reindex2 _)
    (fun x => ⟨by simpa using (hs _).norm_from_zero_le, (hs _).f670928⟩)
    (fun c _ => (kernelApprox.refl2 _).congr (fun z a b => ?_) fun _ _ _ => rfl) H') ?_ ?_
  · have hX : ∀ g (u : A → F), Sum.elim (join2 z a b g) u ∘ Sum.map Sum.inl id = Sum.elim (z g) u :=
        fun g u => by
      funext j; rcases j with _ | _ <;> rfl
    simp only [hX]
    rw [e, Subsingleton.elim a b]
    simp
  · simp only [BoxBudget.Le, BoxBudget.add_eq_mk, Fintype.card_empty]; omega
  · simp only [BoxBudget.add_eq_mk]; omega
lemma Box.both (H : Box Frame2 h i p f) (H' : Box Frame2 h (i + p.f670928) q g) (hf : ∀ x, IsSign (f x))
    (hg : ∀ x, IsSign (g x)) (hF : Frame2.Flat i (i + (p.f670928 + q.f670928)) h) :
    Box Frame2 h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine Box.mono_of_span_eq (Box.of_auxiliary_sum (A := Empty) (S := S) (e := p.f670928) (m := p.cm)
    (fun x => B fun g => (x g ∘ Sum.inl) ∘ Sum.map Sum.inl id) (fun y k => y (.inl (.inl (.inr k))))
    (fun k => DependsOnOneCoord.coord3 _) (hB.reindex2 _) (fun x => hn _)
    (fun c hc => ((hR c hc).reindex_mul_scalar (fun z g i => z g (.inl i))
      (M := fun z => g fun g' k => z g' (.inr k))
      fun _ => hg _).congr (fun z a b => ?_) fun z a b => ?_) H') ?_ ?_
  all_goals first
    | (simp only [SignedSumProduct.both]; exact mul_right_comm _ _ _)
    | (simp only [BoxBudget.Le, BoxBudget.add_eq_mk, Fintype.card_empty]; omega)
    | (simp only [BoxBudget.add_eq_mk]; done)
    | (rw [Fintype.sum_unique]; congr 2; funext g j; rcases j with _ | _ <;> rfl)
lemma Box.tensorPow_regroup (H : Box Frame2 h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (BinaryVector T → ι ⊕ Bool × S → F) → LaurentPoly, hasSizeWithAdvice (p.s + card S) p.α B ∧
    (∀ x, norm2 Frame2.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ VarsInRange 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + Frame2.s ≤ h →
      kernelApprox Frame2 h i p.f670928 c (fun z (a b : BinaryVector T → S → F) => f z * indicator2 (a = b))
        fun z a b => B (join2 z a b) := by
  obtain ⟨S₀, _, B, hCardLe, hB, hn, hR⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (hCardLe.trans hS)
  let E : (BinaryVector T → S → F) ≃ (BinaryVector T → S₀ → F) × (BinaryVector T → {s // s ∉ Set.range em} → F) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowCongr ((Equiv.sumCongr em.toEquivRange
      (Equiv.refl _)).trans (Equiv.sumCompl _)).symm (Equiv.refl F)).trans (splitArrayEquiv _ _ _)
  refine ⟨fun x => B (fun g => x g ∘ Sum.map id (Prod.map id em)) *
      indicator2 ((fun g (s : {s // s ∉ Set.range em}) => x g (.inr (false, s.1))) =
        fun g s => x g (.inr (true, s.1))),
    ((hB.reindex2 _).mul (shifted_coordinate_equality _ _)).mono
      (by have := Fintype.card_subtype_le (· ∉ Set.range em); omega) le_rfl fun _ _ => rfl,
    fun x => ⟨(norm_mul_le_pow_add (hn _).1 ((norm_indicator_le_one _).trans_eq (pow_zero (2 : ℝ)).symm)).trans_eq
      (by rw [add_zero]), (hn _).2.mul (IsSign.indicator2 _).f670928⟩,
    fun c hc => (((hR c hc).tensorPow_regroup (BinaryVector T → {s // s ∉ Set.range em} → F)).reindex_endpoints E).congr
      (fun z a b => ?_) fun z a b => ?_⟩
  · simp only [E, Equiv.trans_apply]
    rw [mul_assoc, ← array_eq_indicator_split, EmbeddingLike.apply_eq_iff_eq]
  · dsimp only
    congr 2
    funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

end
end AuxiliaryTheory.SignedSumProduct
