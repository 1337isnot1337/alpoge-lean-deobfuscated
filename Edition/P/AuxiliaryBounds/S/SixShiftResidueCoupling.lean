/- Reading edition
Constructs nondegenerate residues approximating the sixth shift and its auxiliary
variable, then bounds the disagreement probability for every shift from zero through six.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.AuxiliaryBounds.M.ModularSamplingProbabilities
public import P.AuxiliaryBounds.M.ModularSamplingWithFallback

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem exists_indep_six_shift_residues {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound] {X : SampleDomain → ZMod q₁} {Y : SampleDomain → ZMod modBound}
    (hXY : Uniform2 (pair2 X Y)) (m : ℕ) [NeZero m] (hm₁ : m ≤ q₁) (hmLe3 : m ≤ modBound) :
    ∃ E₆ E' : SampleDomain → ZMod m, Uniform2 (pair2 E₆ E') ∧
      Indep E' (pair2 (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) E₆) ∧
      prob (fun ω => E₆ ω ≠ project2 m (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) ω) ≤ (m : ℝ) / q₁ ∧
      prob (fun ω => E' ω ≠ project2 m (lift2 Y) ω) ≤ (m : ℝ) / modBound := by
  classical
  obtain ⟨hX, hY, hIndepXY⟩ := nondegenerate_pair_iff.1 hXY
  set Z : SampleDomain → ZMod q₁ := shift2 X fun ω => 6 * lift2 Y ω with hZDef
  have hZProps : Uniform2 Z ∧ Indep Z Y := by
    exact Indep.shearMatrix hX hIndepXY fun y : ZMod modBound => Equiv.addRight (((6 : ℤ) * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₁)
  obtain ⟨indepFamily, hNondegF, hIndepF⟩ := exists_nondegenerate_indep (ZMod m) hXY.1
  obtain ⟨F', hF', hIndepFPrime⟩ := exists_nondegenerate_indep (ZMod m) (hXY.1.pair2 hNondegF.1)
  have hA : Uniform2 (pair2 (pair2 Z Y) indepFamily) := by
    refine nondegenerate_pair_iff.2 ⟨nondegenerate_pair_iff.2 ⟨hZProps.1, hY, hZProps.2⟩, hNondegF, ?_⟩
    refine (hIndepF.symm).mono ?_ (Locality.factors_through_self _)
    intro ω ω' e
    simp only [pair2, Prod.mk.injEq] at e ⊢
    simp [hZDef, shift2, lift2, e.1, e.2]
  have hB : Uniform2 (pair2 (pair2 (pair2 Z Y) indepFamily) F') := by
    refine nondegenerate_pair_iff.2 ⟨hA, hF', ?_⟩
    refine (hIndepFPrime.symm).mono ?_ (Locality.factors_through_self _)
    intro ω ω' e
    simp only [pair2, Prod.mk.injEq] at e ⊢
    simp [hZDef, shift2, lift2, e.1.1, e.1.2, e.2]
  let eqv : ((ZMod q₁ × ZMod modBound) × ZMod m) × ZMod m ≃ (ZMod modBound × ZMod m) × (ZMod q₁ × ZMod m) :=
    { toFun := fun x => ((x.1.1.2, x.2), (x.1.1.1, x.1.2))
      invFun := fun y => (((y.2.1, y.1.1), y.2.2), y.1.2)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hC : Uniform2 (pair2 (pair2 Y F') (pair2 Z indepFamily)) := by
    have := Locality.nondegenerate_comp_equiv hB eqv
    exact this
  obtain ⟨hFirst, hPointAux, hind⟩ := nondegenerate_pair_iff.1 hC
  obtain ⟨-, -, hIndepPoint⟩ := nondegenerate_pair_iff.1 hPointAux
  obtain ⟨-, -, hIndepFirst2⟩ := nondegenerate_pair_iff.1 hFirst
  have hψ : ∀ c : ZMod m, ∃ v, v < m ∧ ((v : ℕ) : ZMod m) = c ∧ ∀ v', v' < m → ((v' : ℕ) : ZMod m) = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    rw [← e, ZMod.val_natCast_of_lt hv']
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set E₆ := ModularSampling.sampleWithFallback m (q₁ / m) (fun v : ℕ => (v : ZMod m)) Z indepFamily with hNonzero18
  set E' := ModularSampling.sampleWithFallback m (modBound / m) (fun v : ℕ => (v : ZMod m)) Y F' with hRenamed
  have u₆ : Uniform2 E₆ := ModularSampling.nondegenerate_sample_with_fallback (ZMod.card m) (Nat.mul_div_le q₁ m) hψ hZProps.1 hNondegF hIndepPoint
  have u' : Uniform2 E' := ModularSampling.nondegenerate_sample_with_fallback (ZMod.card m) (Nat.mul_div_le modBound m) hψ hY hF' hIndepFirst2
  have f₆ : determinedBy (pair2 (lift2 Z) E₆) (pair2 Z indepFamily) := by
    intro ω ω' e
    simp only [pair2, Prod.mk.injEq] at e ⊢
    simp [hNonzero18, ModularSampling.sampleWithFallback, lift2, e.1, e.2]
  have f' : determinedBy E' (pair2 Y F') := by
    intro ω ω' e
    simp only [pair2, Prod.mk.injEq] at e
    simp [hRenamed, ModularSampling.sampleWithFallback, e.1, e.2]
  have hIndepESix : Indep E' (pair2 (lift2 Z) E₆) := hind.mono f' f₆
  have hIndepSym : Indep E₆ E' := (hIndepESix.mono (Locality.factors_through_self _) (Locality.snd_factors_through_pair (lift2 Z) E₆)).symm
  refine ⟨E₆, E', nondegenerate_pair_iff.2 ⟨u₆, u', hIndepSym⟩, hIndepESix, ?_, ?_⟩
  · refine (ModularSampling.prob_mono11 (B := fun ω => m * (q₁ / m) ≤ (Z ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [hNonzero18, ModularSampling.sample_with_fallback_of_lt hlt]
      simp [project2, lift2, ZMod.natCast_mod]
    · rw [ModularSampling.prob_le_val hZProps.1 (Nat.mul_div_le q₁ m)]
      have h1 : q₁ - m * (q₁ / m) < m := by
        have := Nat.mod_lt q₁ hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le
  · refine (ModularSampling.prob_mono11 (B := fun ω => m * (modBound / m) ≤ (Y ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [hRenamed, ModularSampling.sample_with_fallback_of_lt hlt]
      simp [project2, lift2, ZMod.natCast_mod]
    · rw [ModularSampling.prob_le_val hY (Nat.mul_div_le modBound m)]
      have h1 : modBound - m * (modBound / m) < m := by
        have := Nat.mod_lt modBound hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < modBound := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne modBound)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le

theorem shift_residue_error_le_of_le_six {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound] {X : SampleDomain → ZMod q₁} {Y : SampleDomain → ZMod modBound}
    (hXY : Uniform2 (pair2 X Y)) {m : ℕ} [NeZero m] {E₆ E' : SampleDomain → ZMod m} (v : ℕ) (hWitness : v ≤ 6) :
    prob (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ project2 m (lift2 (shift2 X fun ω => (v : ℤ) * lift2 Y ω)) ω) ≤
      prob (fun ω => E₆ ω ≠ project2 m (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) ω) +
        prob (fun ω => E' ω ≠ project2 m (lift2 Y) ω) + 12 * (modBound : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, -⟩ := nondegenerate_pair_iff.1 hXY
  have hcast : ∀ (a : ZMod q₁) (y c : ℕ), a.val + c * y < q₁ →
      (a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁)).val = a.val + c * y := by
    intro a y c h
    have e : a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁) = ((a.val + c * y : ℕ) : ZMod q₁) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt h]
  have key : ∀ ω, E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ project2 m (lift2 (shift2 X fun ω => (v : ℤ) * lift2 Y ω)) ω →
      (E₆ ω ≠ project2 m (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) ω ∨ E' ω ≠ project2 m (lift2 Y) ω) ∨
        q₁ - 6 * modBound ≤ (X ω).val := by
    intro ω h
    by_contra hc
    simp only [not_or, ne_eq, not_not, not_le] at hc
    obtain ⟨⟨h₆, h'⟩, hlt⟩ := hc
    apply h
    have hy : (Y ω).val < modBound := ZMod.val_lt _
    have hvy : v * (Y ω).val ≤ 6 * (Y ω).val := Nat.mul_le_mul_right _ hWitness
    have hw : (X ω).val + 6 * (Y ω).val < q₁ := by omega
    have hwv : (X ω).val + v * (Y ω).val < q₁ := by omega
    have v6 : (shift2 X (fun ω => 6 * lift2 Y ω) ω).val = (X ω).val + 6 * (Y ω).val := by
      show (X ω + ((6 * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      simpa only [Nat.cast_ofNat] using hcast (X ω) (Y ω).val 6 hw
    have hValEq : (shift2 X (fun ω => (v : ℤ) * lift2 Y ω) ω).val = (X ω).val + v * (Y ω).val := by
      show (X ω + (((v : ℤ) * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      exact hcast (X ω) (Y ω).val v hwv
    rw [h₆, h']
    show (((shift2 X (fun ω => 6 * lift2 Y ω) ω).val : ℤ) : ZMod m) -
        ((6 - v : ℕ) : ZMod m) * (((Y ω).val : ℤ) : ZMod m) =
      (((shift2 X (fun ω => (v : ℤ) * lift2 Y ω) ω).val : ℤ) : ZMod m)
    rw [v6, hValEq]
    push_cast [Nat.cast_sub hWitness]
    ring
  have hW : prob (fun ω => q₁ - 6 * modBound ≤ (X ω).val) ≤ 12 * (modBound : ℝ) / q₁ := by
    rw [ModularSampling.prob_le_val hX (Nat.sub_le q₁ (6 * modBound))]
    have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    rw [div_le_div_iff_of_pos_right hq]
    have h12 : q₁ - (q₁ - 6 * modBound) ≤ 12 * modBound := by omega
    exact_mod_cast h12
  exact (ModularSampling.prob_mono11 key).trans ((ModularSampling.prob_or_le_add2 _ _).trans
    (add_le_add (ModularSampling.prob_or_le_add2 _ _) hW))

end ZeroEstimates
