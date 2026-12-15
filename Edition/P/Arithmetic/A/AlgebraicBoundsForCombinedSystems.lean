/- Reading edition
Transfers algebraic size bounds across equivalent parameter index sets and derives bounds
for coordinates of a combined regular polynomial system.
-/

module
public import P.Arithmetic.C.CombinedSystemsAndFieldModelCriteria

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.DerivationFrame
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field
open Fintype (card)

namespace CombinedSystemSize

theorem bounded_mono126 {g g' : ℕ} {α : Type} {P : MvPolynomial α ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_rename26 {g : ℕ} {α β : Type} {f : α → β} (hf : Function.Injective f) {P : MvPolynomial α ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem algOfSize_reindex_equiv {g : ℕ} {τ τ' K : Type} [CommRing K] {y : τ → K} {y' : τ' → K} {x : K}
    (e : τ' ≃ τ) (hy : ∀ p, y' p = y (e p)) (hx : AlgOfSize2 g y x) : AlgOfSize2 g y' x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, ?_, bounded_rename26 hinj hb, ?_⟩
  · exact fun h => hH (rename_injective _ hinj (by rw [h, map_zero]))
  · rw [aeval_rename]
    convert hz using 3
    funext o
    cases o with
    | none => rfl
    | some t => simp [hy]

def combinedFreeIndex {σ : Type} (ν : Type) (S : SumProductState σ) : S.U ⊕ S.T → combinedFreeIndices3 ν S :=
  Sum.elim (fun u => ⟨.inl u, Finset.inl_mem_disjSum.2 u.2⟩)
    fun t => ⟨.inr (.inl t), Finset.inr_mem_disjSum.2 (Finset.mem_map_of_mem _ t.2)⟩

theorem combinedFreeIndex_bijective {σ : Type} (ν : Type) (S : SumProductState σ) : Function.Bijective (combinedFreeIndex ν S) := by
  constructor
  · refine Function.Injective.of_comp (f := Subtype.val) ?_
    have hValComp : Subtype.val ∘ combinedFreeIndex ν S = Sum.map Subtype.val (Sum.inl ∘ Subtype.val) := by
      funext p
      rcases p with p | p <;> rfl
    rw [hValComp]
    exact Sum.map_injective.2 ⟨Subtype.val_injective, Sum.inl_injective.comp Subtype.val_injective⟩
  · rintro ⟨x, hx⟩
    rcases Finset.mem_disjSum.1 hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hb
      exact ⟨.inr ⟨t, ht⟩, rfl⟩

theorem combined_equation_bounded {g : ℕ} {σ ν : Type} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {S : SumProductState σ}
    (hρ : ∀ i, Bounded2 g (ρ i)) (hS : S.Size2 g) (i : S.γ ⊕ (σ ⊕ ν)) : Bounded2 g (combinedEquations ρ S i) := by
  rcases i with j | i | k
  · exact bounded_rename26 Sum.inl_injective (hS.2.1 j)
  · refine bounded_rename26 ?_ (hS.2.2 i)
    rintro (a | a) (b | b) h <;> simp_all
  · exact bounded_rename26 Sum.inr_injective (hρ k)

end CombinedSystemSize

open CombinedSystemSize in
theorem combined_system_algebraic_bounds : CombinedSystemAlgebraicBounds := by
  intro G hG g σ ν K _ _ _ _ _ _ ρ S w hcard hρ hS hwSpec hDisj
  refine ⟨fun j => ?_, fun l => ?_⟩
  · exact hG (2 * g) S.γ K S.U S.H (w ∘ .inl) (by have := hS.1; omega)
      (fun j _ => bounded_mono126 (by omega) (hS.2.1 j)) hDisj j
  · have hsize := hG (2 * g) (S.γ ⊕ (σ ⊕ ν)) K (combinedFreeIndices3 ν S) (combinedEquations ρ S) w
      (by rw [Fintype.card_sum]; have := hS.1; omega)
      (fun i _ => bounded_mono126 (by omega) (combined_equation_bounded hρ hS i)) hwSpec l
    refine algOfSize_reindex_equiv (Equiv.ofBijective _ (combinedFreeIndex_bijective ν S)) ?_ hsize
    rintro (p | p) <;> rfl

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.DerivationFrame
