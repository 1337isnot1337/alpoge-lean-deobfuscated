/- Reading edition
Uses free translation actions to show fibers have equal size, then counts wraparound
events in the grouped residue space to bound exceptional tuples.
-/

module
public import P.Zeta.G.GroupedDigitShift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.CoreAssembly2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

section DimensionTheory4

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

theorem card_fiber_eq_card_zero_fiber (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) (y : Y) :
    (Finset.univ.filter fun x => π x = y).card = (Finset.univ.filter fun x => π x = 0).card := by
  symm
  refine Finset.card_bij' (fun x _ => T y x) (fun x _ => T (-y) x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hπ, hx, zero_add]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hπ, hx, add_neg_cancel]
  · intro x _
    exact hT y x
  · intro x _
    have h := hT (-y) x
    rwa [neg_neg] at h

theorem card_eq_mul_zero_fiber (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) :
    Fintype.card X = Fintype.card Y * (Finset.univ.filter fun x => π x = 0).card := by
  rw [← Finset.card_univ (α := X),
    Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (by intro x _; simp),
    Finset.sum_congr rfl (fun y _ => card_fiber_eq_card_zero_fiber π T hπ hT y), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

theorem card_preimage_eq_mul (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) (S : Finset Y) :
    (Finset.univ.filter fun x => π x ∈ S).card =
      S.card * (Finset.univ.filter fun x => π x = 0).card := by
  have h : ∀ y ∈ S, ((Finset.univ.filter fun x => π x ∈ S).filter fun x => π x = y).card =
      (Finset.univ.filter fun x => π x = 0).card := by
    intro y hy
    rw [← card_fiber_eq_card_zero_fiber π T hπ hT y, Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hy, h⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := S) (by intro x hx; simpa using hx),
    Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

end DimensionTheory4

def coordPair2 {G : Type} {κ m N N₁ : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (q : GroupedIndex G κ m → ℕ) (α : GroupedIndex G κ m)
    (p : (∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁)) : ZMod N × ZMod N₁ :=
  ((p.2.1 α.1.1).2 (α.1.2, α.2), p.2.2 α)

def translateAt {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (q : GroupedIndex G κ m → ℕ)
    (α : GroupedIndex G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁)) :
    (∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁) :=
  (p.1, fun h => ((p.2.1 h).1, (p.2.1 h).2 +
      if h = α.1.1 then (Pi.single (α.1.2, α.2) y.1 : CoordIndex2 κ m → ZMod N) else 0),
    p.2.2 + (Pi.single α y.2 : GroupedIndex G κ m → ZMod N₁))

theorem coordPair_translate {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    (q : GroupedIndex G κ m → ℕ) (α : GroupedIndex G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁)) :
    coordPair2 𝓔 q α (translateAt 𝓔 q α y p) = coordPair2 𝓔 q α p + y := by
  rcases y with ⟨t, s⟩
  simp [coordPair2, translateAt]

theorem translate_neg_cancel2 {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    (q : GroupedIndex G κ m → ℕ) (α : GroupedIndex G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁)) :
    translateAt 𝓔 q α (-y) (translateAt 𝓔 q α y p) = p := by
  rcases y with ⟨t, s⟩
  rcases p with ⟨Z, γ, D⟩
  simp only [translateAt, Prod.fst_neg, Prod.snd_neg]
  refine Prod.ext rfl (Prod.ext (funext fun h => ?_) ?_)
  · by_cases hh : h = α.1.1
    · subst hh
      simp [Pi.single_neg]
    · simp [hh]
  · simp [Pi.single_neg]

theorem card_wraparound_pairs_le3 {N N₁ : ℕ} [NeZero N] [NeZero N₁] :
    (Finset.univ.filter fun y : ZMod N × ZMod N₁ => N ≤ y.1.val + y.2.val).card ≤ N₁ * N₁ := by
  calc (Finset.univ.filter fun y : ZMod N × ZMod N₁ => N ≤ y.1.val + y.2.val).card
      ≤ ((Finset.univ : Finset (ZMod N₁)) ×ˢ Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn (fun y => (y.2, N - 1 - y.1.val)) ?_ ?_
        · intro y hy
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_setOf_eq] at hy
          have h2 := ZMod.val_lt y.2
          simp only [Finset.coe_product, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_range, Set.mem_prod, Set.mem_univ, Finset.coe_range, Set.mem_Iio]
          omega
        · intro y1 _ y2 _ h
          simp only [Prod.mk.injEq] at h
          have h1 := ZMod.val_lt y1.1
          have h2 := ZMod.val_lt y2.1
          exact Prod.ext (ZMod.val_injective N (by omega)) h.1
    _ = N₁ * N₁ := by simp [ZMod.card]

theorem liftResidues_shift_eq {G : Type} {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    {q : GroupedIndex G κ m → ℕ} (Z : ∀ α : GroupedIndex G κ m, ZMod (q α)) (γ : G → weightedSimplex 𝓔 N) (D : GroupedIndex G κ m → ZMod N₁)
    (h : ∀ α : GroupedIndex G κ m, ((γ α.1.1).2 (α.1.2, α.2)).val + (D α).val < N) :
    liftResidues 𝓔 N (liftAdd (q := fun _ => N₁) Z D) γ = liftResidues 𝓔 N Z (shiftedTable 𝓔 N N₁ γ D) := by
  funext α
  have hValEq : ((γ α.1.1).2 (α.1.2, α.2) + (((D α).val : ℕ) : ZMod N)).val =
      ((γ α.1.1).2 (α.1.2, α.2)).val + (D α).val := by
    rw [ZMod.val_add, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show (D α).val < N by have := h α; omega), Nat.mod_eq_of_lt (h α)]
  simp only [liftResidues, shiftedTable, GradedFlag.addLift, liftAdd, residualShiftAct, gridLiftInt, Prod.mk.eta]
  rw [hValEq]
  push_cast
  ring

theorem card_filter_bad_shifts_le {G : Type} [Fintype G] [DecidableEq G] {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁]
    (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (q : GroupedIndex G κ m → ℕ) [∀ α, NeZero (q α)] {τ : ℝ}
    (hτ : ((Fintype.card (GroupedIndex G κ m) * N₁ : ℕ) : ℝ) ≤ τ * N) :
    ((Finset.univ.filter fun p : (∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁) =>
        liftResidues 𝓔 N (liftAdd (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          liftResidues 𝓔 N p.1 (shiftedTable 𝓔 N N₁ p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (∀ α : GroupedIndex G κ m, ZMod (q α)) * Fintype.card (G → weightedSimplex 𝓔 N) *
        Fintype.card (GroupedIndex G κ m → ZMod N₁)) := by
  letI : DecidableEq ((∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁)) :=
    Classical.decEq _
  set S : Finset (ZMod N × ZMod N₁) := Finset.univ.filter fun y => N ≤ y.1.val + y.2.val with hS
  have hsub : (Finset.univ.filter fun p : (∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) ×
        (GroupedIndex G κ m → ZMod N₁) =>
        liftResidues 𝓔 N (liftAdd (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          liftResidues 𝓔 N p.1 (shiftedTable 𝓔 N N₁ p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun α : GroupedIndex G κ m => Finset.univ.filter fun p => coordPair2 𝓔 q α p ∈ S := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra hNonzero
    push_neg at hNonzero
    apply hp
    apply liftResidues_shift_eq
    intro α
    have h := hNonzero α
    simpa [hS, coordPair2] using h
  have hY : Fintype.card (ZMod N × ZMod N₁) = N * N₁ := by simp [ZMod.card]
  have hF : ∀ α : GroupedIndex G κ m, (Finset.univ.filter fun p => coordPair2 𝓔 q α p ∈ S).card * N ≤
      N₁ * Fintype.card ((∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁)) := by
    intro α
    have h1 := card_preimage_eq_mul (coordPair2 (N := N) (N₁ := N₁) 𝓔 q α) (translateAt 𝓔 q α)
      (coordPair_translate 𝓔 q α) (translate_neg_cancel2 𝓔 q α) S
    have h2 := card_eq_mul_zero_fiber (coordPair2 (N := N) (N₁ := N₁) 𝓔 q α) (translateAt 𝓔 q α)
      (coordPair_translate 𝓔 q α) (translate_neg_cancel2 𝓔 q α)
    have h3 : S.card ≤ N₁ * N₁ := card_wraparound_pairs_le3
    rw [hY] at h2
    rw [h1, h2]
    set F := (Finset.univ.filter fun p => coordPair2 (N := N) (N₁ := N₁) 𝓔 q α p = 0).card
    calc S.card * F * N ≤ N₁ * N₁ * F * N := by gcongr
      _ = N₁ * (N * N₁ * F) := by ring
  have hU := Finset.card_biUnion_le (s := Finset.univ)
    (t := fun α : GroupedIndex G κ m => Finset.univ.filter fun p => coordPair2 𝓔 q α p ∈ S)
  have hsum : (∑ α : GroupedIndex G κ m, (Finset.univ.filter fun p => coordPair2 𝓔 q α p ∈ S).card) * N ≤
      Fintype.card (GroupedIndex G κ m) * (N₁ * Fintype.card ((∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) ×
        (GroupedIndex G κ m → ZMod N₁))) := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ _α : GroupedIndex G κ m, N₁ * Fintype.card ((∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) ×
          (GroupedIndex G κ m → ZMod N₁)) := Finset.sum_le_sum fun α _ => hF α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hb := (Nat.mul_le_mul_right N ((Finset.card_le_card hsub).trans hU)).trans hsum
  have hX : (Fintype.card ((∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁)) : ℝ) =
      Fintype.card (∀ α : GroupedIndex G κ m, ZMod (q α)) * Fintype.card (G → weightedSimplex 𝓔 N) *
        Fintype.card (GroupedIndex G κ m → ZMod N₁) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  rw [← hX]
  have hR : ((Finset.univ.filter fun p : (∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) ×
        (GroupedIndex G κ m → ZMod N₁) =>
        liftResidues 𝓔 N (liftAdd (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          liftResidues 𝓔 N p.1 (shiftedTable 𝓔 N N₁ p.2.1 p.2.2)).card : ℝ) * N ≤
      (Fintype.card (GroupedIndex G κ m) : ℝ) * (N₁ * Fintype.card ((∀ α : GroupedIndex G κ m, ZMod (q α)) ×
        (G → weightedSimplex 𝓔 N) × (GroupedIndex G κ m → ZMod N₁))) := by
    exact_mod_cast hb
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcx : (0 : ℝ) ≤ Fintype.card ((∀ α : GroupedIndex G κ m, ZMod (q α)) × (G → weightedSimplex 𝓔 N) ×
      (GroupedIndex G κ m → ZMod N₁)) := Nat.cast_nonneg _
  push_cast at hτ
  have hMulLe := mul_le_mul_of_nonneg_right hτ hcx
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end CoreAssembly2

end ZetaTheory.BlockIndex3
