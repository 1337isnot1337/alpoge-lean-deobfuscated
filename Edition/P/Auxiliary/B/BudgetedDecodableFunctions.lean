/- Reading edition
Defines functions computable by decoding a small circuit-checked bit encoding under size
and cost budgets, and proves closure under monotonicity, maps, pairing, stacking, sums,
counting and guarded conditionals.
-/

module

public import P.Auxiliary.S.SmallCircuitsForArithmeticChecks
public import P.Auxiliary.C.ControlledApproximationOfKernelChains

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
attribute [local instance] Val.empty2
structure BaseFamily (l : ℕ) where
  squareCoords : Type
  RelationInput : squareCoords → Type
  [one_le_I_two : Fintype squareCoords] [alpha_add_three_le_two_pow_I_two : ∀ k, Fintype (RelationInput k)]
  base : ∀ k, (RelationInput k → LatticeExpression l) → LaurentPoly
attribute [instance] BaseFamily.one_le_I_two BaseFamily.alpha_add_three_le_two_pow_I_two
def BaseFamily.FieldInequalityAt {l} (𝓜 : BaseFamily l) (Λ : Type) (f : (Λ → LatticeExpression l) → LaurentPoly) : Prop :=
  ∃ (k : 𝓜.squareCoords) (arg : 𝓜.RelationInput k → Option Λ) (sh : 𝓜.RelationInput k → BinaryVector l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def IsSmallEncodable {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ hasGraphSizeBound S μ
def IsSaturated2 {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace DecodeBudget
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def CoordPolynomial (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ hasGraphSizeBound S μ
lemma CoordPolynomial.mono (h : CoordPolynomial M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : CoordPolynomial M' S' ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, d, a.trans h1, b, of_size_le c h2⟩
lemma CoordPolynomial.map (h : CoordPolynomial M S ν) (g : N → α) : CoordPolynomial M S fun ω => g (ν ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, g ∘ d, a, fun ω => congrArg g (b ω), c⟩
lemma CoordPolynomial.comp (h : CoordPolynomial M S ν) (r : R → R') : CoordPolynomial M S fun ω => ν fun i => ω (r i) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, _, d, a, fun ω => b _, reindex_vars c (Sum.map r id)⟩
lemma CoordPolynomial.const (n : N) : CoordPolynomial 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => n, by simp, fun _ => rfl,
    congr_fun2 representable_one fun _ => by simp [funext_iff]⟩
lemma CoordPolynomial.pi_family [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, CoordPolynomial M S (ν i)) :
    CoordPolynomial (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun u i => dec i fun k => u ⟨i, k⟩, ?_,
    fun ω => funext fun i => h2 i ω, congr_fun2 (indicator_forall fun i => reindex_vars (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff, Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
lemma CoordPolynomial.pair2 {ν' : (R → F) → α} (h : CoordPolynomial M S ν) (h' : CoordPolynomial M' S' ν') :
    CoordPolynomial (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  obtain ⟨I', _, μ', d', a', b', c'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω), fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)), by rw [Fintype.card_sum, pow_add]; gcongr, fun ω => by simp [b, b'],
    congr_fun2 (indicator_and (reindex_vars c (Sum.map id .inl)) (reindex_vars c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
lemma CoordPolynomial.sum2 [Fintype ι] (h : CoordPolynomial M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    CoordPolynomial (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => binaryDecode _ (∑ j, f j (ν ω) ((r j).elim 0 ω)), binaryEncode, by simp,
    fun ω => (binaryEncode_binaryDecode (hw _ _)).symm, ?_⟩
  have k := hasGraphSizeBound.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (reindex_vars c (Sum.map Sum.inl id))
    (circuit_substitute_encoded (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p := fun x v => binaryEncode (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _)
      (indicator_forall fun j => circuit_comp_coords (K := Option (I ⊕ Fin (w + 1))) (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _]
          · exact DependsOnOneCoord.coord3 _)
        fun u => indicator2 (binaryEncode (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (circuit_sum_encodings (fun _ _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _))
  refine congr_fun2 (of_size_le k ?_) fun x => bool_indicator_congr ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ _ (_ + (w + 1)), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have h3 : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M ≤ M * t := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_right t a
    rw [mul_assoc (400 * _)]
    generalize M * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ binaryEncode_binaryDecode (hw _ _), eq_binaryDecode_of_encode_eq⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : ValueContext (Fin z) z}
lemma budget_mono (h : c ≤ c') : Γ.budget c ≤ Γ.budget c' := context_capacity_le h
lemma mul_budget_le (n) : n * Γ.budget c ≤ Γ.budget (n + c) := mul_budget_le_budget_add n
lemma add_le_budget {a b} (h : a ≤ Γ.budget c) (h' : b ≤ Γ.budget c') : a + b ≤ Γ.budget (2 + (c + c')) := add_le_budget_of_le h h'
lemma pow_le_budget : z ^ c ≤ Γ.budget c := pow_le_budget2
def IsCheapDecodable (Γ : ValueContext (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := CoordPolynomial (z ^ (c + 2)) (Γ.budget c) ν
def IsBudgetDecodable (Γ : ValueContext (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := CoordPolynomial (Γ.budget c) (Γ.budget c) ν
lemma IsCheapDecodable.mono (h : IsCheapDecodable Γ c ν) (hc : c ≤ c') : IsCheapDecodable Γ c' ν := CoordPolynomial.mono h (pow_mono_exponent (by omega)) (budget_mono hc)
lemma IsBudgetDecodable.mono (h : IsBudgetDecodable Γ c ν) (hc : c ≤ c') : IsBudgetDecodable Γ c' ν := CoordPolynomial.mono h (budget_mono hc) (budget_mono hc)
lemma IsCheapDecodable.of_cheap_decodable (h : IsCheapDecodable Γ c ν) : IsBudgetDecodable Γ (c + 2) ν := CoordPolynomial.mono h pow_le_budget (budget_mono (by omega))
lemma IsBudgetDecodable.up (h : IsBudgetDecodable Γ c ν) : IsBudgetDecodable (Γ.up c) 0 ν :=
  CoordPolynomial.mono h (by simp [ValueContext.up, ValueContext.budget]) (by simp [ValueContext.up, ValueContext.budget])
lemma IsCheapDecodable.map (h : IsCheapDecodable Γ c ν) (g : N → α) : IsCheapDecodable Γ c fun ω => g (ν ω) := CoordPolynomial.map h g
lemma IsCheapDecodable.congr (h : IsCheapDecodable Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : IsCheapDecodable Γ c ν' := by rwa [funext e]
lemma IsCheapDecodable.comp (h : IsCheapDecodable Γ c ν) (r : R → R') : IsCheapDecodable Γ c fun ω => ν fun i => ω (r i) := CoordPolynomial.comp h r
lemma IsCheapDecodable.const (n : N) : IsCheapDecodable Γ c fun _ : R → F => n := (CoordPolynomial.const n).mono (pow_mono_exponent (c := 0) zero_le) zero_le
lemma IsCheapDecodable.pi_family [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, IsCheapDecodable Γ c (ν i)) :
    IsCheapDecodable Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (CoordPolynomial.pi_family h).mono (by rw [← pow_mul]; exact pow_mono_exponent (by nlinarith)) ((mul_budget_le _).trans (budget_mono (by nlinarith)))
lemma IsCheapDecodable.pair2 {ν' : (R → F) → α} (h : IsCheapDecodable Γ c ν) (h' : IsCheapDecodable Γ c' ν') :
    IsCheapDecodable Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (CoordPolynomial.pair2 h h').mono ((mul_le_pow_add le_rfl le_rfl).trans (pow_mono_exponent (by omega))) (add_le_budget le_rfl le_rfl)
lemma IsCheapDecodable.sum' [Fintype ι] (h : IsCheapDecodable Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ) (hι : Condition z c' ι) {m : ℕ}
    (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    CoordPolynomial (2 * m) (Γ.budget (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have k : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  refine (CoordPolynomial.sum2 h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((add_le_budget le_rfl ((mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (self_le_pow_self 400)
    (add_le_pow_add_succ hι (pow_mono_exponent (c := 0) le_rfl))) le_rfl) (k.trans (mul_le_pow_add (self_le_pow_self 2) hm))).trans pow_le_budget)).trans (budget_mono (by omega)))
lemma IsCheapDecodable.left_independent_input_proof [Fintype ι] (h : IsCheapDecodable Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : Condition z c' ι) :
    IsCheapDecodable Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} := by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (pow_mono_exponent (c := 0) zero_le)).mono
    ((mul_le_pow_add (self_le_pow_self 2) le_rfl).trans (pow_mono_exponent (by omega))) le_rfl
lemma IsCheapDecodable.eval_coord (r : R) : IsCheapDecodable Γ 412 fun ω => ω r :=
  (((IsCheapDecodable.const (c := 0) ()).left_independent_input_proof (fun _ : Unit => r) (fun _ _ t => t = 1) (Condition.constantLift _)).map
    fun n => (n : F)).congr fun ω => by
      have : ∀ a : F, a = ((if a = 1 then 1 else 0 : ℕ) : F) := by decide
      rw [card_filter, Fintype.sum_unique]; convert this _
lemma IsCheapDecodable.up {n : (R → F) → ℕ} (h : IsCheapDecodable Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    IsCheapDecodable (Γ.up c') 0 n := by
  have := hz.out
  refine IsCheapDecodable.congr ((h.sum' (fun _ : Unit => none) (fun _ n _ => min n z) (Condition.constantLift _) (m := z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((budget_mono hc).trans (by simp [ValueContext.up, ValueContext.budget]))) (by simp [hn])
lemma IsBudgetDecodable.ite_guard {p : (R → F) → Prop} (h : IsBudgetDecodable Γ c ν) (hp : IsCheapDecodable Γ c' p) (g : N → α) (d : α) :
    IsBudgetDecodable Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have := (((hp.sum' (fun _ : Unit => none) (fun _ n _ => if n then 1 else 0) (Condition.constantLift _) (m := 1)
    (pow_mono_exponent (c := 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).pair2 h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((mul_budget_le 2).trans (budget_mono (by omega : _ ≤ c + 2 * c' + 414)))
    ((add_le_budget le_rfl le_rfl).trans (budget_mono (by simp; omega : _ ≤ c + 2 * c' + 414)))
  simpa [IsBudgetDecodable] using this

end DecodeBudget
end
end AuxiliaryTheory.SignedSumProduct
