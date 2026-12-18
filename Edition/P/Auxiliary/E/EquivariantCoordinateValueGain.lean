/- Reading edition
For G-invariant T ≠ 0 depending only on S, copying an equivariant color at u ∈ S to q raises
flat valuation by at least the half-support integral jump times log |I| for finite transitive I.
-/

module

public import P.Auxiliary.W.WeightedTensorValuationLaws
public import P.Auxiliary.P.PlanarHalfPerimeterFacts
import P.Auxiliary.L.LogarithmicErrorsAndTelescoping
import P.Auxiliary.F.FlatValuationLabelExtensionBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
open TensorLabelExtension
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem eq_of_agree_on_used_coordinates {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key : ∀ D : Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D hvNotMem ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases hvMem : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using hvMem), h v hvMem]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using hvMem)]

theorem equivariant_coordinate_value_gain (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane) (q : V) :
    F.val (mkLabeled T y) + ((halfSupportIntegral fun v : (insert q S : Finset V) => y v) - halfSupportIntegral fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (mkLabeled (copyColorToTag {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if hvMem : v ∈ S then ⟨v, hvMem⟩ else ⟨u, hu⟩
  have hh : ∀ v (hvMem : v ∈ S), h v = ⟨v, hvMem⟩ := fun v hvMem => dite_eq_left hvMem
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : HasLabelSymmetry G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := val_add_g_diff_le_copy_label F (push_ne_zero h0 h) hG (fun v => y v) (y q)
  have before : F.val (mkLabeled T y) ≤ F.val (mkLabeled (push h T) fun v : S => y v) := by
    refine F.val_le_of_factorization (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine eq_of_agree_on_used_coordinates hS fun v hvMem => ?_
    rw [hh v hvMem]
    exact (Function.update_self ..).symm
  have after : F.val (mkLabeled (copyLabel (push h T) ⟨u, hu⟩ c') (extendLabels (y q) fun v : S => y v)) ≤
      F.val (mkLabeled (copyColorToTag {u} q c T) y) := by
    have hy : (extendLabels (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.val_le_of_ratRestricts (RatRestricts.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, copyLabel, copyColorToTag, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (eq_of_agree_on_used_coordinates hS fun v hvMem => by rw [hh v hvMem]) rfl
  have hg : F.g (extendLabels (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.g_eq_of_range_eq (by ext b; simp [Option.exists])
  rw [← F.g_eq_half_support_integral, ← F.g_eq_half_support_integral, ← hg]
  linarith

end AuxiliaryTheory.PlanarValuation
