/- Reading edition
Expands a ring homomorphism applied to an integral lift as a coordinate sum, isolates one
basis coordinate, and constructs independent uniform residues and digit splittings with
failure probability at most the modulus ratio.
-/

module
public import P.ZeroEstimates.M.ModularBasisEvaluationMap
public import P.AuxiliaryBounds.D.DigitSplittingIndependentLift
public import P.AuxiliaryBounds.R.ResidueQuotientSplitting
public import P.PrimeCoordinates.M.ModularDigitCouplingsAndShears
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem exists_is_unit_basis_image {P n : ℕ} (hP : P.Prime) (hMEq8 : m = P ^ n) (hn : n ≠ 0)
    (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : ∃ j, IsUnit (ρ (b j)) := by
  subst hMEq8
  haveI : NeZero (P ^ n) := ⟨pow_ne_zero _ hP.ne_zero⟩
  haveI : Fact (1 < P ^ n) := ⟨Nat.one_lt_pow hn hP.one_lt⟩
  by_contra h
  push_neg at h
  have hdvd : ∀ x : ZMod (P ^ n), ¬ IsUnit x → ∃ y, x = (P : ZMod (P ^ n)) * y := by
    intro x hx
    have hnc : ¬ (x.val).Coprime (P ^ n) := fun hc =>
      hx (by rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime _ _).2 hc)
    have hPDvd : P ∣ x.val := by
      by_contra hnd
      exact hnc (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hP).2 hnd).symm)
    obtain ⟨k, hk⟩ := hPDvd
    exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk]; push_cast; ring⟩
  choose y hy using fun j => hdvd _ (h j)
  have h1 : (1 : ZMod (P ^ n)) = ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * ρ (b j) := by
    conv_lhs => rw [← map_one ρ, ← b.sum_repr (1 : O)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
  have h2 : (1 : ZMod (P ^ n)) = P * ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j]
    ring
  have h0 : (1 : ZMod (P ^ n)) = 0 := by
    calc (1 : ZMod (P ^ n)) = 1 ^ n := (one_pow n).symm
      _ = (P : ZMod (P ^ n)) ^ n * (∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j) ^ n := by
          rw [← mul_pow, ← h2]
      _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact one_ne_zero h0

theorem residue_integerLift_eq_sum {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : ResidueVector D q) :
    ρ (lift2 b x) = ∑ j, (((x j).val : ℕ) : ZMod m) * ρ (b j) := by
  show ρ (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

namespace ResidueApproximation2

theorem residue_integerLift_split_coord {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (x : ResidueVector D q) :
    ρ (lift2 b x) = (((x j₀).val : ℕ) : ZMod m) * ρ (b j₀) +
      ∑ i : {i // i ≠ j₀}, (((x i.1).val : ℕ) : ZMod m) * ρ (b i.1) := by
  rw [residue_integerLift_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ j₀]

end ResidueApproximation2

theorem exists_residue_approx_indep {q : ℕ} [NeZero m] [NeZero q] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {X : SampleDomain → ResidueVector D q} (hX : Uniform2 X) {Δ : Type}
    {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hXZ : Indep X Z) (hm : m ≤ q) :
    ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ Indep E Z ∧ prob (fun ω => E ω ≠ ρ (lift2 b (X ω))) ≤ (m : ℝ) / q := by
  obtain ⟨j₀, hu⟩ := hρ
  have hPairNondeg : Uniform2 (pair2 (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) :=
    Locality.nondegenerate_comp_equiv hX (Equiv.piSplitAt j₀ fun _ => ZMod q)
  obtain ⟨hY, _, hIndepPart⟩ := nondegenerate_pair_iff.1 hPairNondeg
  have hSplitXZIndep : Indep (pair2 (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) Z :=
    hXZ.mono (fun ω ω' h => congrArg (fun x : ResidueVector D q => (x j₀, fun i : {i // i ≠ j₀} => x i.1)) h)
      (Locality.factors_through_self Z)
  have hIntegrable := (Indep.box_assoc2 hSplitXZIndep.symm hIndepPart).2
  obtain ⟨E', hEPrime, hEachNondeg, hSumLe⟩ := FiniteProbability.exists_subquotient_orderHom hm hY hIntegrable
  have hs := Indep.shearMatrix hEPrime hEachNondeg fun w : Δ × ({i // i ≠ j₀} → ZMod q) =>
    (Units.mulRight hu.unit).trans
      (Equiv.addRight (∑ i : {i // i ≠ j₀}, (((w.2 i).val : ℕ) : ZMod m) * ρ (b i.1)))
  refine ⟨_, hs.1, hs.2.mono (Locality.factors_through_self _) (Locality.fst_factors_through_pair _ _), ?_⟩
  refine (FiniteProbability.prob_mono fun ω hω => ?_).trans hSumLe
  intro heq
  apply hω
  rw [ResidueApproximation2.residue_integerLift_split_coord b ρ j₀, ← heq]
  simp [IsUnit.unit_spec]

theorem exists_digit_split_family {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → SampleDomain → ResidueVector D (q α)} (hX : Uniform2 fun o α => X α o)
    {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → SampleDomain → ResidueVector D m) (Q : (α : σ) → SampleDomain → (D → Fin (q α / m))),
      Uniform2 (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, prob (fun o => lift2 (b α) (X α o) ≠
          lift2 (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α :=
  ResidueSplit.exists_residue_quotient_split b hX hDataZ hXZ hm

end ZeroEstimates.Field
