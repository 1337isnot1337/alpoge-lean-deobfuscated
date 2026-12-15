/- Reading edition
Defines functions computable through a small encoded intermediate with a size bound and
proves closure under monotonicity, mapping, reindexing, constants, stacking, pairing,
weighted sums, counting and guarded conditionals, with explicit budget arithmetic.
-/

module

public import P.Auxiliary.C.CircuitIndicatorsForBinaryEncodings
public import P.Auxiliary.K.KernelContractionControlledApprox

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
lemma CoordPolynomial.mono (h : CoordPolynomial M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : CoordPolynomial M' S' ν :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, dec, a.trans h1, b, of_size_le c h2⟩
lemma CoordPolynomial.map (h : CoordPolynomial M S ν) (g : N → α) : CoordPolynomial M S fun ω => g (ν ω) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, g ∘ dec, a, fun ω => congrArg g (b ω), c⟩
lemma CoordPolynomial.comp (h : CoordPolynomial M S ν) (r : R → R') : CoordPolynomial M S fun ω => ν fun i => ω (r i) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h
  ⟨I, i, fun ω => μ fun j => ω (r j), dec, a, fun _ => b _, reindex_vars c (Sum.map r id)⟩
lemma CoordPolynomial.const (n : N) : CoordPolynomial 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => nofun, fun _ => n, by simp, fun _ => rfl,
    congr_fun2 representable_one fun _ => bool_indicator_of_true (funext nofun)⟩
lemma CoordPolynomial.pi_family [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, CoordPolynomial M S (ν i)) :
    CoordPolynomial (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  unfold CoordPolynomial at h; choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun b i => dec i fun a => b ⟨i, a⟩,
    ?_, fun ω => funext fun i => h2 i ω, ?_⟩
  · rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
    exact (prod_le_pow_card _ _ _ fun i _ => h1 i).trans_eq (by simp)
  · refine congr_fun2 (indicator_forall fun i => reindex_vars (h3 i) (Sum.map id (Sigma.mk i))) fun x => bool_indicator_congr ?_
    simp [funext_iff, Sigma.forall]
lemma CoordPolynomial.pair2 {ν' : (R → F) → α} (h : CoordPolynomial M S ν) (h' : CoordPolynomial M' S' ν') :
    CoordPolynomial (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  obtain ⟨I', _, μ', hFirstPart, hFirstBound, h2', hTLe⟩ := h'
  refine ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω),
    fun b => (dec (b ∘ Sum.inl), hFirstPart (b ∘ Sum.inr)), ?_, fun ω => Prod.ext (h2 ω) (h2' ω), ?_⟩
  · rw [Fintype.card_sum, pow_add]; exact Nat.mul_le_mul h1 hFirstBound
  · exact congr_fun2 (indicator_and (reindex_vars h3 (Sum.map id Sum.inl)) (reindex_vars hTLe (Sum.map id Sum.inr)))
      fun x =>
      bool_indicator_congr (by simp [funext_iff, Sum.forall])
lemma CoordPolynomial.sum2 [Fintype ι] (h : CoordPolynomial M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    CoordPolynomial (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  refine ⟨Fin (w + 1), inferInstance, _, binaryEncode, by simp, fun ω => (binaryEncode_binaryDecode (hw _ _)).symm, ?_⟩
  have hg : hasGraphSizeBound S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (Sum.inl i) :=
    reindex_vars hμ (Sum.map Sum.inl id)
  have hStrict (x : (R ⊕ Fin (w + 1)) ⊕ I → F) j :
      f j (dec fun i => x (Sum.inr i)) ((r j).elim 0 fun i => x (Sum.inl (Sum.inl i))) <
        2 ^ (w + 1) :=
    (single_le_sum (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw _ fun _ => _)
  refine congr_fun2 (of_size_le (hasGraphSizeBound.use hg <| circuit_substitute_encoded (G := ι) hStrict
    (p := fun x V => binaryEncode (fun k => x (Sum.inl (Sum.inr k))) = ∑ j, V j)
    (indicator_forall fun j => circuit_comp_coords (K := Option (I ⊕ Fin (w + 1)))
      (g := fun y k => k.elim ((r j).elim 0 fun i => y (Sum.inl (Sum.inl (Sum.inl i))))
        (Sum.elim (fun i => y (Sum.inl (Sum.inr i))) fun k => y (Sum.inr (j, k))))
      (by rintro (_ | _ | _) <;> (try cases r j) <;> first | exact DependsOnOneCoord.coord3 _ | exact DependsOnOneCoord.const 0)
      fun z => indicator2 (binaryEncode (fun k => z (some (Sum.inr k))) =
        f j (dec fun i => z (some (Sum.inl i))) (z none)))
    (circuit_sum_encodings (fun _ _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _)) ?_) fun x => ?_
  · have h1 := Nat.lt_two_pow_self (n := card I)
    have h2 := Nat.lt_two_pow_self (n := w + 1)
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_add]
    generalize 2 ^ card I = a at *; generalize 2 ^ (w + 1) = t at *; generalize card ι = n
    have := Nat.le_mul_of_pos_left t (show 0 < M by omega)
    nlinarith [Nat.mul_le_mul_left n (Nat.mul_le_mul_right t hI), Nat.mul_le_mul_left n this,
      Nat.mul_le_mul_left n h2, Nat.le_mul_of_pos_right M (show 0 < t by omega)]
  · simp only [hν]
    exact bool_indicator_congr ⟨fun e => (congrArg binaryEncode e).trans (binaryEncode_binaryDecode (hw _ _)), eq_binaryDecode_of_encode_eq⟩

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
lemma IsCheapDecodable.congr (h : IsCheapDecodable Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : IsCheapDecodable Γ c ν' := by
  rwa [show ν' = ν from funext e]
lemma IsCheapDecodable.comp (h : IsCheapDecodable Γ c ν) (r : R → R') : IsCheapDecodable Γ c fun ω => ν fun i => ω (r i) := CoordPolynomial.comp h r
lemma IsCheapDecodable.const (n : N) : IsCheapDecodable Γ c fun _ : R → F => n :=
  (CoordPolynomial.const n).mono (Nat.one_le_pow _ _ (by have := hz.out; omega)) (Nat.zero_le _)
lemma IsCheapDecodable.pi_family [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, IsCheapDecodable Γ c (ν i)) :
    IsCheapDecodable Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (CoordPolynomial.pi_family h).mono (by rw [← pow_mul]; exact pow_mono_exponent (by nlinarith)) ((mul_budget_le _).trans (budget_mono (by nlinarith)))
lemma IsCheapDecodable.pair2 {ν' : (R → F) → α} (h : IsCheapDecodable Γ c ν) (h' : IsCheapDecodable Γ c' ν') :
    IsCheapDecodable Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (CoordPolynomial.pair2 h h').mono (by rw [← pow_add]; exact pow_mono_exponent (by omega)) (add_le_budget le_rfl le_rfl)
lemma IsCheapDecodable.sum' [Fintype ι] (h : IsCheapDecodable Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ)
    (hι : Condition z c' ι) {m : ℕ} (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m)
    (h0 : 0 < m) :
    CoordPolynomial (2 * m) (Γ.budget (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by
    have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  exact (CoordPolynomial.sum2 h r f (Nat.log 2 m) fun n b =>
    (hw n b).trans_lt (Nat.lt_pow_succ_log_self one_lt_two m)).mono h2 <|
    (add_le_budget le_rfl ((mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (self_le_pow_self 400) (add_le_pow_add_succ hι (pow_zero z).ge)) le_rfl)
    (h2.trans (mul_le_pow_add (self_le_pow_self 2) hm))).trans pow_le_budget)).trans (budget_mono (by omega))
lemma IsCheapDecodable.left_independent_input_proof [Fintype ι] (h : IsCheapDecodable Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : Condition z c' ι) :
    IsCheapDecodable Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} :=
  IsCheapDecodable.congr ((h.sum' (fun j => some (r j)) (fun j n b => if p j n b then 1 else 0) hι le_rfl
    (fun n b => by simpa using (card_filter_le _ _).trans hι) (by have := hz.out; positivity)).mono
    ((mul_le_pow_add (self_le_pow_self 2) le_rfl).trans (pow_mono_exponent (by omega))) le_rfl) fun _ => card_filter _ _
lemma IsCheapDecodable.eval_coord (r : R) : IsCheapDecodable Γ 412 fun ω => ω r := by
  refine IsCheapDecodable.congr ((((IsCheapDecodable.const (c := 0) ()).left_independent_input_proof (c' := 0) (fun _ : Unit => r)
    (fun _ _ t => t = 1) (by simp [Condition])).map fun k : ℕ => (k : F)).mono (by omega)) fun ω => ?_
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) (ω r) with e | e <;> simp [e]
lemma IsCheapDecodable.up {n : (R → F) → ℕ} (h : IsCheapDecodable Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    IsCheapDecodable (Γ.up c') 0 n := by
  have := hz.out
  refine IsCheapDecodable.congr ((h.sum' (c' := 1) (m := z) (fun _ : Unit => none) (fun _ k _ => min k z)
    (by simp [Condition]; omega) (by simp) (by simp) (by omega)).mono (by rw [zero_add, sq]; nlinarith)
    ((budget_mono (by omega)).trans (by simp [ValueContext.up, ValueContext.budget]))) fun ω => by simp [min_eq_left (hn ω)]
lemma IsBudgetDecodable.ite_guard {p : (R → F) → Prop} (h : IsBudgetDecodable Γ c ν) (hp : IsCheapDecodable Γ c' p) (g : N → α) (d : α) :
    IsBudgetDecodable Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have hs := hp.sum' (c' := 0) (fun _ : Unit => none) (fun _ q _ => if q then 1 else 0)
    (by simp [Condition])
    (by simp) (fun q _ => by by_cases hq : q <;> simp [hq]) one_pos
  rw [show (fun ω => if p ω then g (ν ω) else d) = fun ω =>
    if (∑ _ : Unit, if p ω then 1 else 0) = 1 then g (ν ω) else d from
    funext fun ω => by simp]
  exact ((hs.pair2 h).map fun q => if q.1 = 1 then g q.2 else d).mono
    ((mul_budget_le 2).trans (budget_mono (by omega)))
    ((add_le_budget le_rfl le_rfl).trans (budget_mono (by omega)))

end DecodeBudget
end
end AuxiliaryTheory.SignedSumProduct
