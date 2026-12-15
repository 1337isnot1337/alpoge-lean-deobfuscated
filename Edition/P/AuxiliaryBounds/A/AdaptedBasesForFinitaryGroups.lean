/- Reading edition
Studies reduction modulo p of finitary linear automorphisms over ℤ/p^(j+1), characterizing
adapted bases of subspaces, showing their existence, closure under joins and meets, and
relating two adapted bases by a unit matrix.
-/

module

public import P.AuxiliaryBounds.L.LiftSumsAndCorrectionTerms

public import P.PrimeCoordinates.F.FinitarySupportedSubmodules

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.MixedLift
export _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift (finitaryDilatransvection finitaryDilatransvection_apply eq_sum_single_of_mem_range exists_common_coordinate_change finrank_toFamily supportedOn_dilatransvection)
export _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift (supportedOn_inv map_mem_of_supportedOn supportedOn_mono2 supportedOn_mul isUnit_permuted_coordinate_matrix map_range_eq_of_supportedOn)
export _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift (survives_mem_subFamily single_mem_toFamily toFamily2 toFamily_eq_span_single)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.MixedLift
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (exists_surjective_group_reduction)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : LinearGroup p j} {s s' : Finset ℕ}
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)}

namespace MixedLift
open _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift

theorem two_le_of_prime (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def weightLevelSet : LinearGroup p j →* finitaryLinearGroup (ZMod p) := (exists_surjective_group_reduction (p := p) (n := j)).choose

private theorem weight_level_set_surjective_and_compatible : Function.Surjective (weightLevelSet (p := p) (j := j)) ∧
    (∀ (g : LinearGroup p j) a, (weightLevelSet g).1 (reduceCoeffs a) = reduceCoeffs (g.1 a)) ∧
    ∀ h m, finitaryLinearGroup.Support2 h m → ∃ g : LinearGroup p j, weightLevelSet g = h ∧ finitaryLinearGroup.Support2 g m :=
  (exists_surjective_group_reduction (p := p) (n := j)).choose_spec

theorem weight_level_set_apply_reduce_coeffs (g : LinearGroup p j) (a : PrimePowerCoordSpace p j) : (weightLevelSet g).1 (reduceCoeffs a) = reduceCoeffs (g.1 a) :=
  weight_level_set_surjective_and_compatible.2.1 g a

theorem nonempty_lift_int {h : finitaryLinearGroup (ZMod p)} (hh : finitaryLinearGroup.Support2 h d) :
    ∃ g : LinearGroup p j, weightLevelSet g = h ∧ finitaryLinearGroup.Support2 g d :=
  weight_level_set_surjective_and_compatible.2.2 h d hh

theorem slot_compression_zero_nat_cast3 (n : ℕ) : slotCompression p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [slotCompression, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p j.succ_ne_zero)]

theorem slot_compression_zero_val (x : ZMod p) : slotCompression p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [slot_compression_zero_nat_cast3, ZMod.natCast_zmod_val]

theorem reduce_coeffs_apply (a : PrimePowerCoordSpace p j) (l : ℕ) : reduceCoeffs a l = slotCompression p 0 (a l) := rfl

theorem reduce_coeffs_basis (l : ℕ) : reduceCoeffs (basisVector l : PrimePowerCoordSpace p j) = Finsupp.single l 1 := by
  ext m; rw [reduce_coeffs_apply, basisVector, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact_mod_cast slot_compression_zero_nat_cast3 (p := p) (j := j) 1
  · exact_mod_cast slot_compression_zero_nat_cast3 (p := p) (j := j) 0

theorem reduce_coeffs_add (a b : PrimePowerCoordSpace p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b := by
  ext l; simp only [reduce_coeffs_apply, Finsupp.add_apply, digit_zero_add]

theorem reduce_coeffs_smul (c : ZMod (p ^ (j + 1))) (a : PrimePowerCoordSpace p j) :
    reduceCoeffs (c • a) = slotCompression p 0 c • reduceCoeffs a := by
  ext l; simp only [reduce_coeffs_apply, Finsupp.smul_apply, smul_eq_mul, digit_zero_mul]

private theorem reduce_coeffs_sub (a b : PrimePowerCoordSpace p j) : reduceCoeffs (a - b) = reduceCoeffs a - reduceCoeffs b :=
  eq_sub_of_add_eq (by rw [← reduce_coeffs_add, sub_add_cancel])

theorem reduce_coeffs_surjective : Function.Surjective (reduceCoeffs : PrimePowerCoordSpace p j → CoordSpace p) := fun x =>
  ⟨x.mapRange (fun c => (c.val : ZMod (p ^ (j + 1)))) (by simp), by
    ext l; rw [reduce_coeffs_apply, Finsupp.mapRange_apply, slot_compression_zero_val]⟩

theorem reduce_coeffs_mem_of_support_subset {a : PrimePowerCoordSpace p j} (h : a.support ⊆ s) : reduceCoeffs a ∈ toFamily2 (ZMod p) s :=
  survives_mem_subFamily.2 (Finsupp.support_mapRange.trans h)

theorem weight_level_set_apply_single_one (g : LinearGroup p j) (l : ℕ) :
    (weightLevelSet g).1 (Finsupp.single l 1) = reduceCoeffs (basisImage g l) := by
  rw [← reduce_coeffs_basis, weight_level_set_apply_reduce_coeffs]

theorem reduce_coeffs_survives_ne_zero (g : LinearGroup p j) (l : ℕ) : reduceCoeffs (basisImage g l) ≠ 0 := by
  rw [← weight_level_set_apply_single_one, LinearEquiv.map_ne_zero_iff]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem supported_on_weight_level_set (hg : finitaryLinearGroup.Support2 g d) : finitaryLinearGroup.Support2 (weightLevelSet g) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [weight_level_set_apply_single_one, basisImage, hg.1 l hl, ← basisVector, reduce_coeffs_basis]
  · rw [weight_level_set_apply_single_one]
    exact Finsupp.support_mapRange.trans (hg.2 l hl)

theorem firstCoordsSubmodule_mono {d d' : ℕ} (h : d ≤ d') : initialCoordSubspace p d ≤ initialCoordSubspace p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

private theorem span_reduced_survives_eq_map (g : LinearGroup p j) (s : Finset ℕ) :
    Submodule.span (ZMod p) ((fun l => reduceCoeffs (basisImage g l)) '' s) =
      (toFamily2 (ZMod p) s).map (weightLevelSet g).1.toLinearMap := by
  rw [toFamily_eq_span_single, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => (weight_level_set_apply_single_one g l).symm)

theorem is_adapted_basis_iff_eq_map : IsReducedSpan g s d baseSubmodule ↔
    finitaryLinearGroup.Support2 g d ∧ s ⊆ Finset.range d ∧ baseSubmodule = (toFamily2 (ZMod p) s).map (weightLevelSet g).1.toLinearMap := by
  rw [IsReducedSpan, span_reduced_survives_eq_map]

theorem is_adapted_basis_range_first_coords (hg : finitaryLinearGroup.Support2 g d) : IsReducedSpan g (Finset.range d) d (initialCoordSubspace p d) :=
  is_adapted_basis_iff_eq_map.2 ⟨hg, subset_rfl, (map_range_eq_of_supportedOn (supported_on_weight_level_set hg)).symm⟩

theorem is_adapted_basis_empty_bot (hg : finitaryLinearGroup.Support2 g d) : IsReducedSpan g ∅ d ⊥ :=
  ⟨hg, Finset.empty_subset _, by rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]⟩

theorem is_adapted_basis_singleton_span (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) :
    IsReducedSpan g {i} d (Submodule.span (ZMod p) {reduceCoeffs (basisImage g i)}) :=
  ⟨hg, Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi), by
    rw [Finset.coe_singleton, Set.image_singleton]⟩

end MixedLift

open MixedLift

namespace IsReducedSpan

theorem finrank_eq_card2 (h : IsReducedSpan g s d baseSubmodule) : Module.finrank (ZMod p) baseSubmodule = s.card := by
  obtain ⟨-, -, rfl⟩ := is_adapted_basis_iff_eq_map.1 h
  rw [LinearEquiv.finrank_map_eq, finrank_toFamily]

theorem mono (h : IsReducedSpan g s d baseSubmodule) {d' : ℕ} (hd : d ≤ d') : IsReducedSpan g s d' baseSubmodule :=
  ⟨supportedOn_mono2 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩

theorem sup2 (h : IsReducedSpan g s d baseSubmodule) (h' : IsReducedSpan g s' d otherSubmodule) :
    IsReducedSpan g (s ∪ s') d (baseSubmodule ⊔ otherSubmodule) :=
  ⟨h.1, Finset.union_subset h.2.1 h'.2.1, by
    rw [h.2.2, h'.2.2, Finset.coe_union, Set.image_union, Submodule.span_union]⟩

theorem inf2 (h : IsReducedSpan g s d baseSubmodule) (h' : IsReducedSpan g s' d otherSubmodule) :
    IsReducedSpan g (s ∩ s') d (baseSubmodule ⊓ otherSubmodule) := by
  obtain ⟨hg, hs, rfl⟩ := is_adapted_basis_iff_eq_map.1 h
  obtain ⟨-, -, rfl⟩ := is_adapted_basis_iff_eq_map.1 h'
  refine is_adapted_basis_iff_eq_map.2 ⟨hg, Finset.inter_subset_left.trans hs, ?_⟩
  rw [← Submodule.map_inf _ (weightLevelSet g).1.injective, toFamily2, toFamily2, toFamily2, Finset.coe_inter,
    Finsupp.supported_inter]

theorem move (h : IsReducedSpan g s d baseSubmodule) (hg : finitaryLinearGroup.Support2 g' d)
    (e : ∀ a, reduceCoeffs a ∈ baseSubmodule ↔ reduceCoeffs (g'.1 a) ∈ otherSubmodule) : IsReducedSpan (g' * g) s d otherSubmodule := by
  refine ⟨supportedOn_mul hg h.1, h.2.1, ?_⟩
  have key : otherSubmodule = baseSubmodule.map (weightLevelSet g').1.toLinearMap := by
    ext w
    rw [Submodule.mem_map_equiv]
    obtain ⟨a, ha⟩ := reduce_coeffs_surjective (j := j) ((weightLevelSet g').1.symm w)
    have hw : w = reduceCoeffs (g'.1 a) := by rw [← weight_level_set_apply_reduce_coeffs, ha, LinearEquiv.apply_symm_apply]
    rw [← ha, e a, hw]
  rw [key, h.2.2, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => weight_level_set_apply_reduce_coeffs g' (basisImage g l))

end IsReducedSpan

theorem exists_common_adapted_basis_sup_inf {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)} {d : ℕ} (h : baseSubmodule ≤ initialCoordSubspace p d)
    (h' : otherSubmodule ≤ initialCoordSubspace p d) :
    ∃ (g : LinearGroup p j) (s s' : Finset ℕ), IsReducedSpan g s d baseSubmodule ∧ IsReducedSpan g s' d otherSubmodule ∧
      IsReducedSpan g (s ∪ s') d (baseSubmodule ⊔ otherSubmodule) ∧ IsReducedSpan g (s ∩ s') d (baseSubmodule ⊓ otherSubmodule) := by
  obtain ⟨k, s, s', hk, hs, hs', rfl, rfl⟩ := exists_common_coordinate_change h h'
  obtain ⟨g, rfl, hg⟩ := nonempty_lift_int (j := j) hk
  have hA := is_adapted_basis_iff_eq_map.2 ⟨hg, hs, rfl⟩; have hA' := is_adapted_basis_iff_eq_map.2 ⟨hg, hs', rfl⟩
  exact ⟨g, s, s', hA, hA', hA.sup2 hA', hA.inf2 hA'⟩

theorem exists_adapted_basis {baseSubmodule : Submodule (ZMod p) (CoordSpace p)} {d : ℕ} (h : baseSubmodule ≤ initialCoordSubspace p d) :
    ∃ (g : LinearGroup p j) (s : Finset ℕ), IsReducedSpan g s d baseSubmodule :=
  let ⟨g, s, _, hA, _⟩ := exists_common_adapted_basis_sup_inf (j := j) h h; ⟨g, s, hA⟩

namespace MixedLift
open _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift

private theorem finite_dimensional_to_family (s : Finset ℕ) : FiniteDimensional (ZMod p) (toFamily2 (ZMod p) s) :=
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (s : Set ℕ)).symm

attribute [local instance] finite_dimensional_to_family

theorem exists_adapted_basis_with_vector (h : baseSubmodule ≤ initialCoordSubspace p d) {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0)
    (hSupportSub3 : a.support ⊆ Finset.range d) :
    ∃ (g : LinearGroup p j) (s : Finset ℕ) (i : ℕ), IsReducedSpan g s d baseSubmodule ∧ i < d ∧ basisImage g i = a := by
  obtain ⟨g₀, s, s', hA, hA', -, -⟩ :=
    exists_common_adapted_basis_sup_inf (j := j) h ((Submodule.span_singleton_le_iff_mem _ _).2 (reduce_coeffs_mem_of_support_subset hSupportSub3))
  obtain ⟨i, rfl⟩ : ∃ i, s' = {i} := by
    rw [← Finset.card_eq_one, ← hA'.finrank_eq_card2, finrank_span_singleton ha]
  have hi : i < d := Finset.mem_range.1 (hA'.2.1 (Finset.mem_singleton_self i))
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, c • reduceCoeffs (basisImage g₀ i) = reduceCoeffs a := by
    have h2 := hA'.2.2; rw [Finset.coe_singleton, Set.image_singleton] at h2
    exact Submodule.mem_span_singleton.1 (h2 ▸ Submodule.mem_span_singleton_self _)
  set v : PrimePowerCoordSpace p j := (g₀⁻¹).1 a with hWitness
  have hav : g₀.1 v = a := g₀.1.apply_symm_apply a
  have hbv : reduceCoeffs v = c • Finsupp.single i 1 := by
    rw [hWitness, ← weight_level_set_apply_reduce_coeffs, ← hc, map_smul, weight_level_set_apply_reduce_coeffs, ← reduce_coeffs_basis]
    congr 2
    exact g₀.1.symm_apply_apply _
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact ha hc.symm
  have hDigitZeroEqC : slotCompression p 0 (v i) = c := by simpa [reduce_coeffs_apply] using congrArg (· i) hbv
  set w : PrimePowerCoordSpace p j := v - basisVector i with hw
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (PrimePowerCoordSpace p j) := Finsupp.lapply i with hMapDef7
  have hunit : IsUnit (1 + ψ w) := by
    rw [hMapDef7, Finsupp.lapply_apply, hw, Finsupp.sub_apply, basisVector, Finsupp.single_eq_same,
      add_sub_cancel]
    exact (isUnit_iff_digit_zero_ne_zero _).2 (hDigitZeroEqC ▸ hc0)
  have hPsiZeroOffI : ∀ l, l ≠ i → ψ (Finsupp.single l 1) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (Ne.symm hl)
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨i + 1, fun n hn => hPsiZeroOffI n (by omega)⟩
  have hWMemRangeFamily : w ∈ toFamily2 (ZMod (p ^ (j + 1))) (Finset.range d) := Submodule.sub_mem _
    (map_mem_of_supportedOn (supportedOn_inv hA.1) (survives_mem_subFamily.2 hSupportSub3)) (single_mem_toFamily (Finset.mem_range.2 hi))
  set m : LinearGroup p j := finitaryDilatransvection ψ w hunit hψ
  have hm : finitaryLinearGroup.Support2 m d := supportedOn_dilatransvection hunit hψ (fun l hl => hPsiZeroOffI l (by omega)) hWMemRangeFamily
  have hMApply : ∀ x, m.1 x = x + ψ x • w := finitaryDilatransvection_apply hunit hψ
  have hbw : reduceCoeffs w = (c - 1) • Finsupp.single i 1 := by
    rw [hw, reduce_coeffs_sub, hbv, reduce_coeffs_basis, sub_smul, one_smul]
  have hReducedMapPreservesFamily : ∀ x ∈ toFamily2 (ZMod p) s, (weightLevelSet m).1 x ∈ toFamily2 (ZMod p) s := by
    intro x hx
    obtain ⟨b, rfl⟩ := reduce_coeffs_surjective (j := j) x
    rw [weight_level_set_apply_reduce_coeffs, hMApply, reduce_coeffs_add, reduce_coeffs_smul, hbw]
    refine Submodule.add_mem _ hx ?_
    by_cases his : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (single_mem_toFamily his))
    · have hReducedCoeffZero : reduceCoeffs b i = 0 := Finsupp.notMem_support_iff.1 fun h => his (survives_mem_subFamily.1 hx h)
      have : slotCompression p 0 (ψ b) = 0 := by rw [hMapDef7, Finsupp.lapply_apply, ← reduce_coeffs_apply, hReducedCoeffZero]
      rw [this, zero_smul]; exact Submodule.zero_mem _
  have hMapFamilyEq : (toFamily2 (ZMod p) s).map (weightLevelSet m).1.toLinearMap = toFamily2 (ZMod p) s :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 hReducedMapPreservesFamily)
      (by rw [LinearEquiv.finrank_map_eq])
  refine ⟨g₀ * m, s, i, is_adapted_basis_iff_eq_map.2 ⟨supportedOn_mul hA.1 hm, hA.2.1, ?_⟩, hi, ?_⟩
  · rw [(is_adapted_basis_iff_eq_map.1 hA).2.2]
    conv_lhs => rw [← hMapFamilyEq]
    rw [← Submodule.map_comp, map_mul]
    rfl
  · show g₀.1 (m.1 (basisVector i)) = a
    rw [hMApply, show ψ (basisVector i) = 1 from Finsupp.single_eq_same, one_smul, hw, add_sub_cancel, hav]

private theorem card_filter_fin_mem_eq {d : ℕ} {s : Finset ℕ} (h : s ⊆ Finset.range d) :
    (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s).card = s.card :=
  Finset.card_bij (fun α _ => (α : ℕ)) (fun _ hα => (Finset.mem_filter.1 hα).2)
    (fun _ _ _ _ e => Fin.ext e)
    (fun l hl => ⟨⟨l, Finset.mem_range.1 (h hl)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩)

private theorem exists_perm_mem_iff_of_card_eq {d : ℕ} {s s' : Finset ℕ} (h : s ⊆ Finset.range d)
    (h' : s' ⊆ Finset.range d) (hc : s.card = s'.card) :
    ∃ π : Equiv.Perm (Fin d), ∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s := by
  classical
  have e1 : Fintype.card {α : Fin d // (α : ℕ) ∈ s} =
      Fintype.card {α : Fin d // (α : ℕ) ∈ s'} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_fin_mem_eq h, card_filter_fin_mem_eq h', hc]
  have e2 : Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s} = Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s'} :=
    by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, e1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq e1) (Fintype.equivOfCardEq e2), fun α => ?_⟩
  by_cases hα : (α : ℕ) ∈ s
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e1 ⟨α, hα⟩).2
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e2 ⟨α, hα⟩).2

theorem exists_matrix_coordinate_vectors (h : IsReducedSpan g s d baseSubmodule) (h' : IsReducedSpan g' s' d baseSubmodule) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧
      (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → slotCompression p 0 (M α β) = 0) ∧
      ∀ α, basisImage g' (π α) = ∑ β, M α β • basisImage g β := by
  obtain ⟨π, hπ⟩ := exists_perm_mem_iff_of_card_eq h.2.1 h'.2.1 (h.finrank_eq_card2.symm.trans h'.finrank_eq_card2)
  have hIn : finitaryLinearGroup.Support2 (g⁻¹ * g') d := supportedOn_mul (supportedOn_inv h.1) h'.1
  refine ⟨π, _, isUnit_permuted_coordinate_matrix hIn π, hπ, fun α β hα hβ => ?_, fun α => ?_⟩
  · have hmem : reduceCoeffs (basisImage g' (π α)) ∈ baseSubmodule :=
      h'.2.2 ▸ Submodule.subset_span ⟨_, Finset.mem_coe.2 ((hπ α).2 hα), rfl⟩
    obtain ⟨y, hy, hYEQImage⟩ := (is_adapted_basis_iff_eq_map.1 h).2.2 ▸ hmem
    have hReducedImageEqY : reduceCoeffs ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) = y := by
      show reduceCoeffs ((g⁻¹).1 (basisImage g' (π α))) = y
      rw [← weight_level_set_apply_reduce_coeffs, ← hYEQImage, LinearEquiv.coe_coe, map_inv]
      exact (weightLevelSet g).1.symm_apply_apply y
    show reduceCoeffs ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) β = 0
    rw [hReducedImageEqY]
    exact Finsupp.notMem_support_iff.1 fun hb => hβ (survives_mem_subFamily.1 hy hb)
  · have hx := eq_sum_single_of_mem_range
      (map_mem_of_supportedOn hIn (single_mem_toFamily (R := ZMod (p ^ (j + 1))) (Finset.mem_range.2 (π α).2)))
    calc basisImage g' (π α) = g.1 ((g⁻¹ * g').1 (basisVector (π α))) := (g.1.apply_symm_apply _).symm
      _ = _ := by
        conv_lhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ => map_smul _ _ _

theorem exists_sparse_adapted_basis_ker {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) :
    ∃ (g : LinearGroup p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, basisImage g l = basisVector l) ∧ basisImage g i = basisVector i ∧
    (∀ l, (basisImage g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d →
      IsReducedSpan g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ initialCoordSubspace p d) := by
  classical
  obtain ⟨hPhiCondition, hfin⟩ := hφ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  set t := (Finset.range N).filter fun l => φ (Finsupp.single l 1) ≠ 0 with ht
  have hmem : ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 := fun l => by
    rw [ht, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨not_le.1 fun hl => h (hN l hl), h⟩⟩
  obtain ⟨i, hi⟩ : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    refine hPhiCondition (Finsupp.basisSingleOne.ext fun l => ?_)
    rw [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
    exact not_not.1 fun h => by simpa [h0] using (hmem l).2 h
  have hPhiSingleNeZero : φ (Finsupp.single i 1) ≠ 0 := (hmem i).1 hi
  set c : ℕ → ZMod (p ^ (j + 1)) := Function.update (fun l =>
    ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : ZMod (p ^ (j + 1)))) i 0
  have hci : c i = 0 := Function.update_self ..
  have hCOffI : ∀ l, l ≠ i →
      c l = ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : _) :=
    fun l hl => Function.update_of_ne hl ..
  have hc0 : ∀ l, l ∉ t → c l = 0 := fun l hl => by
    rw [hCOffI l fun h => hl (h ▸ hi), not_not.1 (mt (hmem l).2 hl), neg_zero, zero_div,
      ZMod.val_zero, Nat.cast_zero]
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (PrimePowerCoordSpace p j) := Finsupp.linearCombination _ c with hMapDef7
  have hψs : ∀ l, ψ (Finsupp.single l 1) = c l := fun l => by
    rw [hMapDef7, Finsupp.linearCombination_single, one_smul]
  have hunit : IsUnit (1 + ψ (basisVector i)) := by rw [basisVector, hψs, hci, add_zero]; exact isUnit_one
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨N, fun n hn => by
      rw [hψs, hc0 n fun h => (hmem n).1 h (hN n hn)]⟩
  set g : LinearGroup p j := finitaryDilatransvection ψ (basisVector i) hunit hψ
  have hfr : ∀ l, basisImage g l = basisVector l + c l • basisVector i := fun l => by rw [basisImage, finitaryDilatransvection_apply, basisVector, hψs]
  have hGAtIEq : basisImage g i = basisVector i := by rw [hfr, hci, zero_smul, add_zero]
  have hsupp : ∀ l, (basisImage g l).support ⊆ {l, i} := fun l => by
    rw [hfr]
    refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
    · exact Finsupp.support_single_subset.trans (by simp)
    · exact Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp))
  refine ⟨g, i, t, hi, hmem, fun l hl => ?_, hGAtIEq, hsupp, fun d htd => ?_⟩
  · rw [hfr, hc0 l hl, zero_smul, add_zero]
  have hILtD : i < d := Finset.mem_range.1 (htd hi)
  have hIn : finitaryLinearGroup.Support2 g d := supportedOn_dilatransvection hunit hψ
    (fun l hl => by rw [hψs, hc0 l fun h => by have := Finset.mem_range.1 (htd h); omega])
    (single_mem_toFamily (Finset.mem_range.2 hILtD))
  refine ⟨hIn, Finset.erase_subset _ _, ?_⟩
  have : FiniteDimensional (ZMod p) (initialCoordSubspace p d) := finite_dimensional_to_family _
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨l, hl, rfl⟩
    have hl' := Finset.mem_erase.1 (Finset.mem_coe.1 hl)
    refine ⟨?_, reduce_coeffs_mem_of_support_subset ((hsupp l).trans ?_)⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [hfr, reduce_coeffs_add, reduce_coeffs_smul, reduce_coeffs_basis, basisVector, reduce_coeffs_basis, hCOffI l hl'.1, slot_compression_zero_val, map_add,
        map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [Finset.insert_subset_iff, Finset.mem_range.1 hl'.2, hILtD]
  · have hlt : LinearMap.ker φ ⊓ initialCoordSubspace p d < initialCoordSubspace p d := lt_of_le_of_ne inf_le_right fun h =>
      hPhiSingleNeZero (show Finsupp.single i (1 : ZMod p) ∈ LinearMap.ker φ ⊓ initialCoordSubspace p d by
        rw [h]; exact single_mem_toFamily (Finset.mem_range.2 hILtD)).1
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank (ZMod p) (initialCoordSubspace p d) = d := by
      rw [show initialCoordSubspace p d = toFamily2 (ZMod p) (Finset.range d) from rfl, finrank_toFamily, Finset.card_range]
    rw [span_reduced_survives_eq_map, LinearEquiv.finrank_map_eq, finrank_toFamily,
      Finset.card_erase_of_mem (Finset.mem_range.2 hILtD), Finset.card_range]
    omega

end MixedLift

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
