/- Reading edition
Defines point expansions of a tensor as weighted sums of indicator functions and shows
they are preserved by products and block matrices, enabling comparison of tensors through
coordinate dependence.
-/

module

public import P.Auxiliary.C.ContractedTensorShiftAndSymmetry

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Compatibility
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)]
  [∀ ω, Fintype (P' ω)]

def HasPointExpansion (e : Compatibility A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, ratIndicator (x = n ω p) * c ω p

theorem HasPointExpansion.self (e : Compatibility A) : e.HasPointExpansion (fun _ y => y) e.T :=
  fun ω x => (sum_indicator_eq_mul_rev x (e.T ω)).symm

def join2 (e : Compatibility A) (f : Compatibility B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l :=
  Sum.rec x y

theorem upper_stack_join (e : Compatibility A) (f : Compatibility B) (x y) :
    (e.mul f).UpperStack (join2 e f x y) = e.UpperStack x + f.UpperStack y :=
  upper_stack_mul e f _

theorem HasPointExpansion.mul {e : Compatibility A} {f : Compatibility B} {n c n' c'} (h : e.HasPointExpansion (P := P) n c)
    (h' : f.HasPointExpansion (P := P') n' c') :
    (e.mul f).HasPointExpansion (P := fun ω => P ω.1 × P' ω.2)
      (fun ω p => join2 e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h ω.1 _) (h' ω.2 _)).trans ?_
  beta_reduce
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm, ← rat_indicator_and]
  exact congrArg (· * _) (congrArg ratIndicator (propext ⟨fun H => funext (Sum.rec (congrFun H.1)
    (congrFun H.2)), fun H => H ▸ ⟨rfl, rfl⟩⟩))

theorem HasPointExpansion.matrixBlock [Fintype ι] {a : ι → Compatibility A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).HasPointExpansion (P := P i) (n i) (c i)) :
    (matrixBlock a).HasPointExpansion (P := fun ω => P ω.1 ω.2) (fun ω p => copyIndex a ω.1 (n ω.1 ω.2 p))
      fun ω => c ω.1 ω.2 := fun ω z =>
  (matrix_block_tensor_expansion a ω z).trans <| by
    simp_rw [h ω.1 ω.2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ =>
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (sum_indicator_eq_mul2 _ _)

theorem HasPointExpansion.compare_of_coordinate_dependence {e e' : Compatibility A} {m n c} (h : e.HasPointExpansion (P := P) m c) (h' : e'.HasPointExpansion n c)
    (hDetermined15 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') →
      m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.UpperStack (m ω p) ≤ e'.UpperStack (n ω p)) : e.Loc e' := by
  let R l (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have key : ∀ x ω p, (∀ l, R l x (n ω p)) ↔ x = m ω p := fun x ω p =>
    ⟨fun H => funext fun l => let ⟨ω', p', hn, hx⟩ := H l; hx.trans (hDetermined15 l ω p ω' p' hn).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  have hR : ∀ l, DependsOnLabel e.d e'.d (e.d l) (R l) := fun l _ _ _ _ hx hx' => by
    simp +contextual only [R, hx l rfl, hx']
  exact Loc.of_finite_expansion n c h' (indicator_mem_of_local_forall e.d R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [h ω x, key])
    fun ω x p _ hK => (key x ω p).1 (rat_indicator_ne_zero_iff.1 hK) ▸ hw ω p

end AuxiliaryTheory.PlanarValuation.Compatibility
