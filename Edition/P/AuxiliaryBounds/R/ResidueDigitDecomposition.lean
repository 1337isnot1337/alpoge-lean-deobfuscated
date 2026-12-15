/- Reading edition
Decodes integer coordinate vectors into a residue modulo m, a quotient digit and remaining
coordinates, proving injectivity and reduction formulas, then decomposes nondegenerate
variables into independent residue and digit parts.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.AuxiliaryBounds.D.DigitSplittingIndependentLift

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.FiniteProbability AuxiliaryTheory.PrimeCoordinates.Locality

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def isResidueApprox [NeZero m] (f : O → ZMod m) (τ : ℝ) (E : σ → SampleDomain → ZMod m) (V : σ → SampleDomain → O) : Prop :=
  Uniform2 (fun o α => E α o) ∧ ∀ α, prob (fun o => E α o ≠ f (V α o)) ≤ τ

namespace DigitDecomposition

theorem determined_by_of_eq_comp2 {Γ Δ : Type} {Y : SampleDomain → Δ} {Z : SampleDomain → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    determinedBy Y Z :=
  fun ω ω' hz => by rw [h ω, h ω', hz]

abbrev RemainingCoords (D : Type) (j₀ : D) (n : ℕ) : Type := {j // j ≠ j₀} → ZMod n

def split (j₀ : D) (n : ℕ) : ResidueVector D n ≃ ZMod n × RemainingCoords D j₀ n where
  toFun x := (x j₀, fun j => x j.1)
  invFun p j := if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp [j.2]

def piProdEquiv2 {Γ Δ Λ : σ → Type} (e : ∀ α, Γ α × Δ α ≃ Λ α) :
    ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Λ α) where
  toFun p α := e α (p.1 α, p.2 α)
  invFun y := (fun α => ((e α).symm (y α)).1, fun α => ((e α).symm (y α)).2)
  left_inv p := by
    refine Prod.ext (funext fun α => ?_) (funext fun α => ?_) <;> simp
  right_inv y := by
    funext α
    simp

def tailResidue (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) {n : ℕ} (r : RemainingCoords D j₀ n) : ZMod m :=
  ρ (∑ j : {j // j ≠ j₀}, ((r j).val : ℤ) • b j.1)

def digitDecode (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × RemainingCoords D j₀ n)) : ResidueVector D n :=
  (split j₀ n).symm ((((u⁻¹ * (p.1 - tailResidue b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) : ℕ) : ZMod n), p.2.2)

theorem val_add_mul_lt2 [NeZero m] {n : ℕ} (a : ZMod m) (k : Fin (n / m)) : a.val + m * (k : ℕ) < n := by
  have h1 : a.val < m := ZMod.val_lt a
  have h2 : (k : ℕ) + 1 ≤ n / m := k.2
  calc a.val + m * (k : ℕ) < m + m * (k : ℕ) := by omega
    _ = m * ((k : ℕ) + 1) := by ring
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

theorem digitDecode_head_val [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × RemainingCoords D j₀ n)) :
    (digitDecode b ρ j₀ u n p j₀).val = (u⁻¹ * (p.1 - tailResidue b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) := by
  simp only [digitDecode, split, Equiv.coe_fn_symm_mk, dite_true]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (val_add_mul_lt2 _ _)]

theorem digitDecode_tail (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × RemainingCoords D j₀ n)) (j : {j // j ≠ j₀}) : digitDecode b ρ j₀ u n p j.1 = p.2.2 j := by
  simp [digitDecode, split, j.2]

theorem digitDecode_injective [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (n : ℕ) : Function.Injective (digitDecode b ρ j₀ u n) := by
  rintro ⟨e, k, r⟩ ⟨e', k', r'⟩ h
  have hr : r = r' := funext fun j => by
    have h1 := digitDecode_tail b ρ j₀ u n (e, k, r) j
    have h2 := digitDecode_tail b ρ j₀ u n (e', k', r') j
    rw [h] at h1
    exact h1.symm.trans h2
  subst hr
  have hCoordValEq := congrArg (fun x : ResidueVector D n => (x j₀).val) h
  simp only [digitDecode_head_val] at hCoordValEq
  set a := (u⁻¹ * (e - tailResidue b ρ j₀ r) : ZMod m)
  set a' := (u⁻¹ * (e' - tailResidue b ρ j₀ r) : ZMod m)
  have hm : 0 < m := NeZero.pos m
  have ha : a.val = a'.val := by
    have := congrArg (· % m) hCoordValEq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have hk : (k : ℕ) = k' := by
    have := congrArg (· / m) hCoordValEq
    simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  have ha' : a = a' := ZMod.val_injective m ha
  have he : e = e' := by
    have := congrArg (fun x => (u : ZMod m) * x) ha'
    simp only [a, a', ← mul_assoc, Units.mul_inv, one_mul] at this
    exact sub_left_injective this
  rw [he, Fin.ext hk]

theorem reduce_integerLift_digitDecode [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (hu : ρ (b j₀) = u) (n : ℕ) (p : ZMod m × (Fin (n / m) × RemainingCoords D j₀ n)) :
    ρ (lift2 b (digitDecode b ρ j₀ u n p)) = p.1 := by
  have hs : ∑ j : {j // j ≠ j₀}, (((digitDecode b ρ j₀ u n p) j.1).val : ℤ) • b j.1 =
      ∑ j : {j // j ≠ j₀}, ((p.2.2 j).val : ℤ) • b j.1 :=
    Finset.sum_congr rfl fun j _ => by rw [digitDecode_tail]
  unfold lift2
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, hs, map_add, digitDecode_head_val, map_zsmul, hu, zsmul_eq_mul]
  change _ + tailResidue b ρ j₀ p.2.2 = _
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, Units.mul_inv,
    one_mul, sub_add_cancel]

theorem eq_digitDecode_of_val_eq [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) {n : ℕ}
    [NeZero n] (x : ResidueVector D n) (a : ZMod m) (k : Fin (n / m))
    (h : ((x j₀).val : ℤ) = (a.val : ℤ) + (m : ℤ) * ((k : ℕ) : ℤ)) :
    x = digitDecode b ρ j₀ u n ((u : ZMod m) * a + tailResidue b ρ j₀ (fun j => x j.1), k, fun j => x j.1) := by
  have h' : (x j₀).val = a.val + m * (k : ℕ) := by exact_mod_cast h
  apply (split j₀ n).injective
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [digitDecode, Equiv.apply_symm_apply, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    change x j₀ = _
    rw [← h', ZMod.natCast_zmod_val]
  · simp only [digitDecode, Equiv.apply_symm_apply]
    rfl

def affineResidueEquiv (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ) :
    (ZMod m × Fin (n / m)) × RemainingCoords D j₀ n ≃ ZMod m × (Fin (n / m) × RemainingCoords D j₀ n) where
  toFun p := ((u : ZMod m) * p.1.1 + tailResidue b ρ j₀ p.2, (p.1.2, p.2))
  invFun y := (((u⁻¹ : (ZMod m)ˣ) * (y.1 - tailResidue b ρ j₀ y.2.2), y.2.1), y.2.2)
  left_inv p := by
    obtain ⟨⟨a, k⟩, r⟩ := p
    simp [← mul_assoc]
  right_inv y := by
    obtain ⟨e, k, r⟩ := y
    simp [← mul_assoc]

end DigitDecomposition

open DigitDecomposition in
theorem exists_residue_digit_decomposition [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → SampleDomain → ResidueVector D (q α)}
    (hX : Uniform2 fun o α => X α o) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → SampleDomain → ZMod m) (Q : (α : σ) → SampleDomain → Θ α) (dec : (α : σ) → ZMod m × Θ α → ResidueVector D (q α)),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α e θ, ρ (lift2 b (dec α (e, θ))) = e) ∧
        Uniform2 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, prob (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  obtain ⟨j₀, hRhoUnit⟩ := hρ
  set u := hRhoUnit.unit
  have hu : ρ (b j₀) = (u : ZMod m) := hRhoUnit.unit_spec.symm
  let φ := (piProdEquiv2 fun α => (split j₀ (q α)).symm).symm
  let jointX : SampleDomain → ((α : σ) → ResidueVector D (q α)) := fun o α => X α o
  let slice : SampleDomain → ((α : σ) → ZMod (q α)) := fun o α => X α o j₀
  let remainingCoords : SampleDomain → ((α : σ) → RemainingCoords D j₀ (q α)) := fun o α j => X α o j.1
  have hφ : ∀ o, φ (jointX o) = (slice o, remainingCoords o) := fun o => rfl
  have hSlicePairNondeg : Uniform2 (pair2 slice remainingCoords) := nondegenerate_comp_equiv hX φ
  obtain ⟨hSliceNondeg, hRemainingNondeg, hSliceIndepRemaining⟩ := nondegenerate_pair_iff.1 hSlicePairNondeg
  have hPairIndepZ : Indep (pair2 slice remainingCoords) Z :=
    hXZ.mono (determined_by_of_eq_comp2 (fun x => φ x) fun o => (hφ o).symm) (factors_through_self Z)
  have h1 : Indep Z (pair2 remainingCoords slice) :=
    (hPairIndepZ.mono (determined_by_of_eq_comp2 (fun p => (p.2, p.1)) fun _ => rfl) (factors_through_self Z)).symm
  have hSliceIndepPair : Indep slice (pair2 Z remainingCoords) := (Indep.box_assoc2 h1 hSliceIndepRemaining.symm).1.symm
  have hPairLoc : Loc (pair2 Z remainingCoords) := loc_comp_binary hDataZ hRemainingNondeg.1 Prod.mk
  obtain ⟨E', Q', hCoupledNondeg, hind, hpr⟩ := exists_independent_residue_decoder hSliceNondeg hPairLoc hSliceIndepPair hm
  let coupledPair : SampleDomain → ((α : σ) → ZMod m × Fin (q α / m)) := fun o α => (E' α o, Q' α o)
  let T : SampleDomain → ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m) × ((α : σ) → Fin (q α / m)) :=
    fun o => ((fun α => slice o α), (fun α => E' α o), (fun α => Q' α o))
  have hCoupledIndepRemaining : Indep coupledPair remainingCoords :=
    hind.mono (determined_by_of_eq_comp2 (fun t α => (t.2.1 α, t.2.2 α)) fun _ => rfl) (snd_factors_through_pair Z remainingCoords)
  have hCoupledPairNondeg : Uniform2 (pair2 coupledPair remainingCoords) := nondegenerate_pair_iff.2 ⟨hCoupledNondeg, hRemainingNondeg, hCoupledIndepRemaining⟩
  have hTR : Indep (pair2 T remainingCoords) Z := by
    have h2 : Indep T (pair2 remainingCoords Z) :=
      hind.mono (factors_through_self T) (determined_by_of_eq_comp2 (fun p => (p.2, p.1)) fun _ => rfl)
    have h3 : Indep remainingCoords Z :=
      hXZ.mono (determined_by_of_eq_comp2 (fun x α j => x α j.1) fun _ => rfl) (factors_through_self Z)
    exact (Indep.box_assoc2 h2 h3).1
  let ψ := piProdEquiv2 fun α => affineResidueEquiv b ρ j₀ u (q α)
  refine ⟨fun α => Fin (q α / m) × RemainingCoords D j₀ (q α), fun α => inferInstance, fun α => inferInstance,
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩, 0)⟩,
    fun α o => (u : ZMod m) * E' α o + tailResidue b ρ j₀ (remainingCoords o α), fun α o => (Q' α o, remainingCoords o α),
    fun α => digitDecode b ρ j₀ u (q α), fun α => digitDecode_injective b ρ j₀ u (q α),
    fun α e θ => reduce_integerLift_digitDecode b ρ j₀ u hu (q α) (e, θ), ?_, ?_, fun α => ?_⟩
  · exact nondegenerate_comp_equiv hCoupledPairNondeg ψ
  · refine hTR.mono (determined_by_of_eq_comp2 (fun p => (φ.symm (p.1.1, p.2),
      fun α => (u : ZMod m) * p.1.2.1 α + tailResidue b ρ j₀ (p.2 α), fun α => (p.1.2.2 α, p.2 α))) fun o => ?_)
      (factors_through_self Z)
    refine Prod.ext ?_ rfl
    exact (φ.symm_apply_apply (jointX o)).symm
  · refine le_trans (prob_mono fun o hMismatch => ?_) (hpr α)
    intro hB
    exact hMismatch (eq_digitDecode_of_val_eq b ρ j₀ u (X α o) (E' α o) (Q' α o) hB)

end ZeroEstimates.Field
