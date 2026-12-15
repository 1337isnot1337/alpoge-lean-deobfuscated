/- Reading edition
Uses a restricted ramification bound to count classes modulo ℓ-th powers whose valuation
orders are divisible by ℓ away from m. Applies the count to the ℓ-torsion in a class
group.
-/

import P.AdditionalResults.U.UniformNumberFieldCountingBounds
import P.ExplicitBounds.K.KummerRootSubfields
import P.ExplicitBounds.K.KummerExtensionRamification
import P.ExplicitBounds.K.KummerRadicalCountBound
import P.ExplicitBounds.D.DiscriminantStatementDefinitions
import P.ExplicitBounds.T.TorsionClassGenerators

section

namespace ArithBounds.CountingFieldsBounds2.UniformCountConsequences
open CountingFields2
open _root_.NumberField Module

def UniformValuationRestrictedPowerClassBound (C : ℕ → ℕ) : Prop :=
    ∀ g l : ℕ, 0 < l → l ≤ g → ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K ≤ g → 0 < m →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ FieldCounting.DiscriminantTools.HasPowerValuationsAwayFrom m l (z i)) → (∀ i j, (∃ y : K, z i = z
        j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C g * (m : ℝ) ^ (1 / (g + 1) : ℝ)

theorem scaled_rpow_le {g l m : ℕ} (hl : 0 < l) (hlg : l ≤ g) (hm : 0 < m) :
    ((l * m : ℕ) : ℝ) ^ (1 / ((g ^ 2 : ℕ) + 1) : ℝ) ≤ (g + 1) * (m : ℝ) ^ (1 / (g + 1) : ℝ) := by
  have hOneLeL : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg : (g : ℝ) ≤ (g ^ 2 : ℕ) := by exact_mod_cast Nat.le_self_pow two_ne_zero g
  have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hLLeG : (l : ℝ) ≤ g := by exact_mod_cast hlg
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hm1 ?_) (by positivity) (by positivity)
  · refine (Real.rpow_le_self_of_one_le hOneLeL ?_).trans (by linarith)
    rw [div_le_one (by positivity)]
    linarith
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem local_power_count_of_unramified {C : ℕ → ℕ} (h : FieldsUnramifiedOutsideBound C) : UniformValuationRestrictedPowerClassBound
    (scaledQuadraticConstant C) := by
  intro g l hl hlg K ι _ _ _ m z hd hm hD hz hdist
  classical
  have := NumberField.isAlgebraic K
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure ℚ) := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure ℚ) (z i)) hl
  let Φ : ι → EmbeddedNumberField :=
      fun i => FieldCounting.DiscriminantTools.KummerRootSubfields.radicalSubfield hl (z i) (hθ i)
  let T := Finset.univ.image Φ
  have hFiberCardBound : ∀ b ∈ T, (Finset.univ.filter fun i => Φ i = b).card ≤ (g + 1) ^ g := fun b hb => by
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hb
    exact (FieldCounting.DiscriminantTools.KummerRootSubfields.card_radical_subfield_fiber_le2
        FieldCounting.DiscriminantTools.kummer_count_bound_holds hl (fun i => (hz i).1) hdist hθ i₀).trans
      ((Nat.pow_le_pow_right hl hlg).trans (Nat.pow_le_pow_left (hlg.trans (Nat.le_succ g)) g))
  have hcard : Fintype.card ι ≤ T.card * (g + 1) ^ g := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image Φ Finset.univ]
    exact Finset.sum_le_card_nsmul _ _ _ hFiberCardBound
  have hsub : ∀ e ∈ Finset.range (g ^ 2 + 1),
      ((T.filter fun F : EmbeddedNumberField => finrank ℚ F.1 = e).card : ℝ) ≤
      C (g ^ 2) * ((g + 1) * (m : ℝ) ^ (1 / (g + 1) : ℝ)) := by
    intro e he
    obtain ⟨hfin, hle⟩ := h (g ^ 2) e (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)) (l * m)
        (Nat.mul_pos hl hm)
    refine le_trans ?_ (hle.trans
        (mul_le_mul_of_nonneg_left (scaled_rpow_le hl hlg hm) (Nat.cast_nonneg _)))
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun F hF => ?_) hfin)
    obtain ⟨hFMem, hFFilter⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hFMem
    exact ⟨hFFilter, FieldCounting.DiscriminantTools.KummerRootSubfields.prime_dvd_discr_radical_subfield_dvd_mul
        FieldCounting.DiscriminantTools.kummer_discr_primes_holds hl (hz i).1 (hz i).2 hD (hθ i)⟩
  have hmaps : (T : Set EmbeddedNumberField).MapsTo (fun F : EmbeddedNumberField => finrank ℚ F.1)
      (Finset.range (g ^ 2 + 1)) := by
    intro F hF
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hF)
    exact Finset.mem_range.2 (Nat.lt_succ_of_le
        ((FieldCounting.DiscriminantTools.KummerRootSubfields.finrank_root_subfield_le hl (hθ i)).trans
      ((Nat.mul_le_mul hd hlg).trans (sq g).ge)))
  have hT : (T.card : ℝ) ≤ (g + 1) ^ 2 * (C (g ^ 2) * ((g + 1) * (m : ℝ) ^ (1 / (g + 1) : ℝ))) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ hsub).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    push_cast
    nlinarith
  have h1 : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * ((g : ℝ) + 1) ^ g := by exact_mod_cast hcard
  refine (h1.trans (mul_le_mul_of_nonneg_right hT (by positivity))).trans (le_of_eq ?_)
  rw [scaledQuadraticConstant]
  push_cast
  ring

theorem torsion_bound_of_local_power_count {C : ℕ → ℕ} (h : UniformValuationRestrictedPowerClassBound C) : ClassGroupTorsionBound C := by
  intro g l hl hlg K _ _ hd
  classical
  have hbound := h g l hl hlg K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (FieldCounting.DiscriminantTools.ClassGroupTorsion.gen l c)) hd
        (Int.natAbs_pos.mpr (discr_ne_zero K))
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using FieldCounting.DiscriminantTools.ClassGroupTorsion.gen_ne_zero l c,
        FieldCounting.DiscriminantTools.ClassGroupTorsion.generator_has_power_valuations _ l c⟩)
    (fun i j h => FieldCounting.DiscriminantTools.ClassGroupTorsion.eq_of_gen_ratio_pow l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end ArithBounds.CountingFieldsBounds2.UniformCountConsequences
