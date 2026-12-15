/- Reading edition
Expresses tensor valuations and coordinate support sizes through quotient partitions on
the support and establishes their ordering and symmetry properties under the induced group
action.
-/

module

public import P.Auxiliary.S.SpreadGainAndChainedConfigurations
public import P.Auxiliary.S.SetoidRefinementValueBounds

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
open Flat (halfSupportIntegral)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev PartitionPathRenaming (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def int_matrix_ext_of_mod_mul_vec (T : (∀ v, X v) → ℚ) (x : PartitionPathRenaming T) : ℚ := T x.1

def coordinateSetoid (T : (∀ v, X v) → ℚ) (v : V) : Setoid (PartitionPathRenaming T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem support_nonempty2 (hT : T ≠ 0) : Nonempty (PartitionPathRenaming T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem support_weight_ne_zero (hT : T ≠ 0) : int_matrix_ext_of_mod_mul_vec T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem eq_of_all_coordinate_relations {x x' : PartitionPathRenaming T} (h : ∀ v, coordinateSetoid T v x x') : x = x' := Subtype.ext (funext h)

private theorem fiber_sum_support_eq_full {P : Type} [Fintype P] (π : P → V) :
    (fiberSumTensor (int_matrix_ext_of_mod_mul_vec T) fun p x => x.1 (π p)) = fiberSumTensor T fun p x => x (π p) := by
  classical
  funext z
  rw [fiberSumTensor, fiberSumTensor, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem val_eq_support_quotient_value [Nonempty V] (y : V → EuclideanPlane) : G.val (mkLabeled T y) = quotientValue G (int_matrix_ext_of_mod_mul_vec T) y (coordinateSetoid T) := by
  have h : (fiberSumTensor T fun v x => x v) = T := funext fun z => by
    rw [fiberSumTensor, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← fiber_sum_support_eq_full fun v => v, fiber_sum_val_eq_kernel_value]
  rfl

theorem replicated_val_eq_quotient_value [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → EuclideanPlane) :
    G.val (mkLabeled (replicate3 T A) y) = quotientValue G (int_matrix_ext_of_mod_mul_vec T) y fun p => coordinateSetoid T p.1 := by
  have h : replicate3 T A = fiberSumTensor T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => ite_eq_of_iff Iff.rfl
  rw [h, ← fiber_sum_support_eq_full Prod.fst, fiber_sum_val_eq_kernel_value]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem log_support_size_eq_log_quotient (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : logFiberCard T v = logQuotientCard (coordinateSetoid T v) := by
  classical
  rw [logFiberCard, logQuotientCard, coordinateSetoid, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def supportMulAction (h : ChainedSymmetricConfig T ξ Y Γ ρ) : MulAction Γ (PartitionPathRenaming T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem left_setoid_le_edge_setoid (h : ChainedSymmetricConfig T ξ Y Γ ρ) (e : E) : coordinateSetoid T (.inl false) ≤ coordinateSetoid T (.inr e) :=
  fun x x' hx => h.reindex_pullback x.1 x'.1 x.2 x'.2 hx e

theorem edge_setoid_mono (h : ChainedSymmetricConfig T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : coordinateSetoid T (.inr e) ≤ coordinateSetoid T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem support_weight_smul (h : ChainedSymmetricConfig T ξ Y Γ ρ) (g : Γ) (x : PartitionPathRenaming T) :
    letI := supportMulAction h; int_matrix_ext_of_mod_mul_vec T (g • x) = int_matrix_ext_of_mod_mul_vec T x := h.inv g x.1

theorem coordinate_setoid_invariant (h : ChainedSymmetricConfig T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := supportMulAction h; IsInvariant2 Γ (coordinateSetoid T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem coordinate_quotient_transitive (h : ChainedSymmetricConfig T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := supportMulAction h; IsTransitiveMod Γ (coordinateSetoid T v) := by
  let := supportMulAction h
  have end' : ∀ s, IsTransitiveMod Γ (coordinateSetoid T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (left_setoid_le_edge_setoid h e)]

end chain

end AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
