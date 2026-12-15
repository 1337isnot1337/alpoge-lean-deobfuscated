/- Reading edition
Shows that for a tensor invariant under a transitive group action and depending only on a
vertex subset, tagging by a compatible coloring raises valuation by a logarithmic
orbit-size term.
-/

module

public import P.Auxiliary.W.WeightedTensorValuationLawsPart3
public import P.Auxiliary.H.HalfPerimeterSupportIntegralsPart2
import P.Auxiliary.R.RealGrowthAndStepLemmas
import P.Auxiliary.F.FlatValuationLabelExtensionBoundPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
open TensorLabelExtension
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem eq_of_agree_on_used_coordinates {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v}
    (h : ∀ v ∈ S, x v = x' v) : T x = T x' := by
  have key (D : Finset V) : Disjoint D S → T (D.piecewise x' x) = T x := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D _ ih =>
      rw [disjoint_insert_left, piecewise_insert]; exact fun hD => (hS a hD.1 _ _).trans (ih hD.2)
  rw [← key Sᶜ disjoint_compl_left]
  congr 1 with v; by_cases hWitness : v ∈ S <;> simp [hWitness, h]

theorem equivariant_coordinate_value_gain (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ)
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S)
    (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane) (q : V) :
    F.val (mkLabeled T y) + ((halfSupportIntegral fun v : (insert q S : Finset V) => y v) - halfSupportIntegral fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (mkLabeled (copyColorToTag {u} q c T) y) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x ≠ 0 := by by_contra! e; exact h0 (funext e)
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self q S⟩⟩
  let h : V → S := fun v => if hWitness : v ∈ S then ⟨v, hWitness⟩ else ⟨u, hu⟩
  have hh : ∀ v (hWitness : v ∈ S), h v = ⟨v, hWitness⟩ := fun v hWitness => by simp [h, hWitness]
  have hT' : push h T ≠ 0 := fun e => hx₀ (congrFun e fun _ => x₀)
  have key := val_add_g_diff_le_copy_label F hT' (u := ⟨u, hu⟩) (c := fun x => c u (x u))
    (fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g _, fun a => hc g (a u)⟩)
    (fun s : S => y s) (y q)
  rw [F.g_eq_of_range_eq (y' := fun v : (insert q S : Finset V) => y v)
    (by ext; simp [Option.exists, or_and_right, exists_or]), F.g_eq_half_support_integral, F.g_eq_half_support_integral] at key
  refine (add_le_add (F.val_le_of_factorization Subtype.val T (push h T) (fun _ _ => 1)
    (fun s => Function.update x₀ s) (fun z => by
      rw [prod_const_one, one_mul]; exact eq_of_agree_on_used_coordinates hS fun v hWitness => by rw [hh v hWitness]; simp) y)
    le_rfl).trans (key.trans ?_)
  let k : Option S → V := fun o => o.elim q Subtype.val
  have hk : y ∘ k = extendLabels (y q) fun s : S => y s := funext fun o => by cases o <;> rfl
  rw [← hk, ← F.push' k]
  refine F.mono _ _ y (RatRestricts.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun x => ?_) ?_
  · simp only [push, copyLabel, copyColorToTag, mem_singleton, forall_eq, hh u hu, k, Option.elim]
    exact if_congr Iff.rfl (eq_of_agree_on_used_coordinates hS fun v hWitness => by rw [hh v hWitness]) rfl
  · refine fun e => hx₀ ?_
    simpa [push, copyLabel, k] using congrFun e fun _ _ => (x₀, c u (x₀ u))

end AuxiliaryTheory.PlanarValuation
