/- Reading edition
Defines deterministic configurations given by a selection function and pushforward along
maps, proving closure under basic operations and that injective pushforwards preserve
reachability and rescale expectations by a cardinality factor.
-/

module

public import P.Auxiliary.C.CompatibilityRadiusReachesRelationPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {A B ι κ : Type}

structure IsDeterministic (e : Compatibility A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : Compatibility B) (φ : B → A) : Compatibility A := { e with T := Function.extend φ e.T 0 }

open Classical in
private def deterministicCoupling (e : Compatibility B) (e' : Compatibility A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    LocalKernel ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset EuclideanPlane)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

theorem push_refines_of_deterministic {e : Compatibility B} {e' : Compatibility A} {φ : B → A} (hφ : Function.Injective φ)
    {ψ : B → ∀ l, e.X l} (he : IsDeterministic e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0)
    (hBase4 : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (hLiftExists4 : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) →
      ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hDetermined8 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w0 ≤ e'.w0) : (push e φ).Reaches e' := by
  classical
  have key : ∀ α x x', (∏ z, (deterministicCoupling e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 →
      ∃ β, α = φ β ∧ x' = ψ' β := by
    intro α x x' h
    obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul h)
      ⟨0, mem_insert_self _ _⟩ (mem_univ _))).1
    exact hLiftExists4 α x' β₀ (right_ne_zero_of_mul h) hβ₀
  refine .single ⟨hd, deterministicCoupling e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => not_not.1 fun h =>
        hx' (by obtain ⟨β', h1, rfl⟩ := key _ x x' h; rw [hφ h1]), hBase4, mul_one]
      simp only [push, hφ.extend_apply]
      by_cases hx : x = ψ β
      · subst hx
        rw [he.one]
        refine (prod_eq_one fun _ _ => ?_).symm
        exact if_pos ⟨β, fun _ _ => rfl, fun _ _ => rfl⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        rw [he.zero β x hx]
        refine (prod_eq_zero (mem_univ ((deterministicCoupling e e' ψ ψ').p l)) ?_).symm
        simp only [deterministicCoupling]
        refine if_neg ?_
        rintro ⟨β', h1, h2⟩
        exact hl ((h1 l rfl).trans (hDetermined8 l β β' h2).symm)
    · rw [show (push e φ).T α x = 0 from congrFun (Function.extend_apply' _ _ _ hα) x]
      exact (sum_eq_zero fun x' _ => not_not.1 fun h =>
        hα ((key α x x' h).imp fun _ h1 => h1.1.symm)).symm
  · simpa [Compatibility.UpperStack, push, hwt, sum_eq_zero fun l _ => he.wt l (x l)] using hw

theorem IsDeterministic.eq_of_T_ne_zero {e : Compatibility A} {ψ} (h : IsDeterministic e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  not_not.1 fun hNotMem => hx (h.zero ω x hNotMem)

theorem refines_of_deterministic {e e' : Compatibility A} {ψ ψ'} (he : IsDeterministic e ψ) (hOneLeE4 : IsDeterministic e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hDetermined8 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w0 ≤ e'.w0) : e.Reaches e' := by
  have := push_refines_of_deterministic Function.injective_id he ψ' hOneLeE4.wt hOneLeE4.one
    (fun α _ _ hx _ => ⟨α, rfl, hOneLeE4.eq_of_T_ne_zero hx⟩) hd hDetermined8 hw
  rwa [push, Function.extend_id] at this

namespace IsDeterministic
variable {e : Compatibility A} {ψ : A → ∀ l, e.X l} {e' : Compatibility B} {ψ' : B → ∀ l, e'.X l}

theorem basis2 (A : Type) [Fintype A] : IsDeterministic (Compatibility.basis2 A) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ x hx => if_neg fun h => hx (funext fun _ => h), fun _ _ => rfl⟩

theorem up (h : IsDeterministic e ψ) (c : ℝ) : IsDeterministic (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem reflect2 (h : IsDeterministic e ψ) : IsDeterministic e.reflect2 ψ := ⟨h.one, h.zero, h.wt⟩
theorem scale_transfer_props (h : IsDeterministic e ψ) (t : ℝ) : IsDeterministic (e.scale_transfer_props t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem comap2 (h : IsDeterministic e ψ) (f : B → A) : IsDeterministic (e.comap2 f) fun β => ψ (f β) :=
  ⟨fun β => h.one (f β), fun β => h.zero (f β), h.wt⟩

theorem mul (h : IsDeterministic e ψ) (h' : IsDeterministic e' ψ') :
    IsDeterministic (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := not_not.1 fun h0 => hx <| funext fun
    | .inl l => congrFun (h.eq_of_T_ne_zero (left_ne_zero_of_mul h0)) l
    | .inr l => congrFun (h'.eq_of_T_ne_zero (right_ne_zero_of_mul h0)) l
  wt
    | .inl l, x => h.wt l x
    | .inr l, x => h'.wt l x

theorem stack {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, Compatibility (A p)}
    {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, IsDeterministic (e p) (ψ p)) : IsDeterministic (Compatibility.stack e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one (ω p)
  zero ω x hx := by
    obtain ⟨⟨p, l⟩, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ p) ((h p).zero (ω p) _ fun hq => hl (congrFun hq l))
  wt l := (h l.1).wt l.2

end IsDeterministic

private theorem block_push_T_apply (a : ι → Compatibility B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ)
    (i : ι) (β : B) :
    (Compatibility.matrixBlock fun i => push (a i) φ).T (i, φ β) = (Compatibility.matrixBlock a).T (i, β) := by
  funext z
  simp only [Compatibility.matrixBlock, push, hφ.extend_apply]

private theorem push_eq_zero_of_not_mem_range (a : ι → Compatibility B) [Fintype ι] {φ : B → A} {p : ι × A}
    (hp : p ∉ Set.range (Prod.map id φ)) (z) : (Compatibility.matrixBlock fun i => push (a i) φ).T p z = 0 := by
  obtain ⟨i, α⟩ := p
  simp [Compatibility.matrixBlock, push, Function.extend_apply' (f := φ) _ _ α fun ⟨β, h⟩ => hp ⟨(i, β), by simp [h]⟩,
    WeightedTensor.embedBranch]

theorem ex_eq_exp_card_mul_push [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → Compatibility B) (a : ι → Compatibility B) (m : Matrix κ ι ℚ) :
    (matrixPair s b a m).ex F G =
      Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (matrixPair s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  set P' := matrixPair s (fun k => push (b k) φ) (fun i => push (a i) φ) m
  have hT : P'.T = (matrixPair s b a m).T := by
    funext z
    simp only [P', matrixPair, WeightedTensor.up, contract2]
    refine (Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => sum_eq_zero fun _ _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
        (push_eq_zero_of_not_mem_range b h _)) _) fun ⟨k, β⟩ => ?_).symm
    refine Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => mul_eq_zero_of_right _ (push_eq_zero_of_not_mem_range a h _)) fun ⟨i, α⟩ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (by split_ifs <;> simp_all [hφ.eq_iff])
      (congrFun (block_push_T_apply b hφ k β) _).symm) (congrFun (block_push_T_apply a hφ i α) _).symm
  have h : P' = ((matrixPair s b a m).withTensor2 P'.T).up
      (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [P', matrixPair, WeightedTensor.up, WeightedTensor.withTensor2, contract2, Compatibility.matrixBlock, push]
    congr 1
    ring
  rw [h, hT, WeightedTensor.ex_up, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
    one_mul]
  rfl

end AuxiliaryTheory.PlanarValuation.Transfer2
