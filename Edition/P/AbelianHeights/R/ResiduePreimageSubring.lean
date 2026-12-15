/- Reading edition
Relates reduction to residues on the valuation subring, defines the subring of integral
elements whose residues lie in a given subfield, and establishes the assumed residue
transcendence statement in characteristic zero.
-/

module
public import P.AbelianHeights.R.ResidueTranscendenceAndGaussValuations
import P.AbelianHeights.G.GaussValuationFromDerivationFrame

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant
open Dual IsLocalRing Polynomial
open scoped NNReal

namespace ResidueTranscendenceBasis

variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

theorem reduce_coe_eq_residue (y : w.valuationSubring) : residueOrZero3 w (y : Φ) = residue w.valuationSubring y := by
  unfold residueOrZero3
  rw [dif_pos ((Valuation.mem_valuationSubring_iff w _).1 y.2)]

theorem is_unit_iff_valuation_eq_one4 (y : w.valuationSubring) : IsUnit y ↔ w y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : w ((u : w.valuationSubring) : Φ) * w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Φ) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one, map_one]
    refine le_antisymm ((Valuation.mem_valuationSubring_iff w _).1 (u : w.valuationSubring).2) ?_
    calc (1 : ℝ≥0) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff w _).1 (↑u⁻¹ : w.valuationSubring).2)
  · intro h
    have hy0 : (y : Φ) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    exact isUnit_iff_exists_inv.2 ⟨⟨(y : Φ)⁻¹, (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hy0)⟩

theorem residue_eq_zero_iff4 (y : w.valuationSubring) : residue w.valuationSubring y = 0 ↔ w y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_valuation_eq_one4]
  exact ⟨fun h => lt_of_le_of_ne ((Valuation.mem_valuationSubring_iff w _).1 y.2) h, ne_of_lt⟩

def residuePreimageSubring2 (k : Subfield (ResidueField w.valuationSubring)) : Subring Φ :=
  (k.toSubring.comap (residue w.valuationSubring)).map w.valuationSubring.subtype

variable {w}

theorem mem_residuePreimageSubring {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} :
    x ∈ residuePreimageSubring2 w k ↔ ∃ _ : w x ≤ 1, residueOrZero3 w x ∈ k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Valuation.mem_valuationSubring_iff w _).1 y.2, ?_⟩
    show residueOrZero3 w (y : Φ) ∈ k
    rw [reduce_coe_eq_residue]
    exact hy
  · rintro ⟨h, hk⟩
    refine ⟨⟨x, (Valuation.mem_valuationSubring_iff w _).2 h⟩, ?_, rfl⟩
    show residue w.valuationSubring ⟨x, _⟩ ∈ k
    rw [← reduce_coe_eq_residue]
    exact hk

theorem inv_mem_regularSubalgebra {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} (hx : x ∈ residuePreimageSubring2 w k)
    (h : w x = 1) : x⁻¹ ∈ residuePreimageSubring2 w k := by
  obtain ⟨y, hy, rfl⟩ := hx
  change w (y : Φ) = 1 at h
  have hy0 : (y : Φ) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have h1 : (y : Φ)⁻¹ ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])
  refine ⟨⟨_, h1⟩, ?_, rfl⟩
  have e : residue w.valuationSubring ⟨_, h1⟩ = (residue w.valuationSubring y)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one (residue w.valuationSubring)]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hy0)
  show residue w.valuationSubring ⟨_, h1⟩ ∈ k
  rw [e]
  exact k.inv_mem hy

end ResidueTranscendenceBasis

open ResidueTranscendenceBasis in
public theorem residue_transcendence_basis_holds : ResidueTranscendenceBasis := by
  intro F Φ _ _ _ _ c s w g T hT f hf
  haveI : CharZero Φ := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers3 Φ).injective
  set k := Subfield.closure (Set.range (residueOrZero3 w ∘ c ∘ T))
  have hValAlg : ∀ x : AlgebraicNumbers3, w (algebraMap AlgebraicNumbers3 Φ x) = s.v x := fun x => by
    rw [← c.commutes]; exact hT.place.const x
  have hint : ∀ n : ℤ, w (n : Φ) = s.v (n : AlgebraicNumbers3) := fun n => by rw [← hValAlg, map_intCast (algebraMap AlgebraicNumbers3 Φ) n]
  have hValNat : ∀ n : ℕ, w (n : Φ) = s.v (n : AlgebraicNumbers3) := fun n => by rw [← hValAlg, map_natCast (algebraMap AlgebraicNumbers3 Φ) n]
  have auxiliaryValue2 : ∀ Y : MvPolynomial (Fin g) ℤ,
      w (c (MvPolynomial.aeval T Y)) = Y.support.sup fun d => s.v (Y.coeff d : AlgebraicNumbers3) := by
    intro Y
    have h := hT.auxiliaryValue2 (Y.map (algebraMap ℤ AlgebraicNumbers3))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.support_map_of_injective _ (algebraMap ℤ AlgebraicNumbers3).injective_int] at h
    refine h.trans ?_
    congr 1
  have hTMem : ∀ i, c (T i) ∈ residuePreimageSubring2 w k := fun i =>
    mem_residuePreimageSubring.2 ⟨hT.frame.mem i, Subfield.subset_closure ⟨i, rfl⟩⟩
  have hq : ∀ m n : ℤ, n ≠ 0 → s.v (m : AlgebraicNumbers3) ≤ s.v (n : AlgebraicNumbers3) → (m : Φ) * (n : Φ)⁻¹ ∈ residuePreimageSubring2 w k := by
    intro m n hn hmn
    set r : ℚ := m / n with hr
    have hValNe14 : s.v (n : AlgebraicNumbers3) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hn)
    have hr1 : s.v (r : AlgebraicNumbers3) ≤ 1 := by
      rw [hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, map_div₀]
      exact (div_le_one (pos_iff_ne_zero.2 hValNe14)).2 hmn
    have hden : s.v ((r.den : ℕ) : AlgebraicNumbers3) = 1 := by
      by_cases hp : s.p ∣ r.den
      · exfalso
        have hnum : ¬ s.p ∣ r.num.natAbs := fun h => Nat.not_coprime_of_dvd_of_dvd s.prime.one_lt h hp r.reduced
        have v1 : s.v (r.num : AlgebraicNumbers3) = 1 := by
          rcases Int.natAbs_eq r.num with h | h
          · conv_lhs => rw [h]
            rw [Int.cast_natCast]
            exact GaussValuationFrame.val_nat_eq_one_of_not_dvd s hnum
          · conv_lhs => rw [h]
            rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
            exact GaussValuationFrame.val_nat_eq_one_of_not_dvd s hnum
        have v2 : s.v ((r.den : ℕ) : AlgebraicNumbers3) < 1 := by
          obtain ⟨k', hk'⟩ := hp
          rw [hk', Nat.cast_mul, map_mul]
          exact (mul_le_of_le_one_right' (GaussValuationFrame.valuation_nat_cast_le_one18 s k')).trans_lt s.lt
        have v3 : s.v ((r.den : ℕ) : AlgebraicNumbers3) ≠ 0 :=
          (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz)
        rw [Rat.cast_def, map_div₀, v1] at hr1
        exact not_lt.2 ((div_le_one (pos_iff_ne_zero.2 v3)).1 hr1) v2
      · exact GaussValuationFrame.val_nat_eq_one_of_not_dvd s hp
    have e : (m : Φ) * (n : Φ)⁻¹ = (r.num : Φ) * ((r.den : ℕ) : Φ)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Rat.cast_def, hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    rw [e]
    exact mul_mem (intCast_mem _ _) (inv_mem_regularSubalgebra (natCast_mem _ _) (by rw [hValNat, hden]))
  have hM : ∀ (Y : MvPolynomial (Fin g) ℤ) (n₀ : ℤ), n₀ ≠ 0 → (∀ d, s.v (Y.coeff d : AlgebraicNumbers3) ≤ s.v (n₀ : AlgebraicNumbers3)) →
      c (MvPolynomial.aeval T Y) * (n₀ : Φ)⁻¹ ∈ residuePreimageSubring2 w k := by
    intro Y n₀ hn hY
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
    refine Subring.sum_mem _ fun d _ => ?_
    have e : c (algebraMap ℤ F (Y.coeff d) * ∏ i, T i ^ d i) * (n₀ : Φ)⁻¹ =
        ((Y.coeff d : Φ) * (n₀ : Φ)⁻¹) * ∏ i, c (T i) ^ d i := by
      simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
      ring
    rw [e]
    exact mul_mem (hq _ _ hn (hY d)) (prod_mem fun i _ => pow_mem (hTMem i) _)
  have hClosurePoly : ∀ y ∈ Subring.closure (Set.range T), ∃ Y : MvPolynomial (Fin g) ℤ, MvPolynomial.aeval T Y = y := by
    intro y hy
    have h : y ∈ Algebra.adjoin ℤ (Set.range T) := by
      rw [Algebra.adjoin_int]; exact hy
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    exact (AlgHom.mem_range _).1 h
  have hK : ∀ κ ∈ Subfield.closure (Set.range T), w (c κ) ≤ 1 → c κ ∈ residuePreimageSubring2 w k := by
    intro κ hκ hKappaNe
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hκ
    rcases eq_or_ne z 0 with rfl | hZNonneg3
    · rw [div_zero, map_zero]; exact zero_mem _
    obtain ⟨Y, rfl⟩ := hClosurePoly y hy
    obtain ⟨Z, rfl⟩ := hClosurePoly z hz
    have hZNe : Z ≠ 0 := by rintro rfl; exact hZNonneg3 (map_zero _)
    obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image Z.support (fun d => s.v (Z.coeff d : AlgebraicNumbers3))
      (MvPolynomial.support_nonempty.2 hZNe)
    have hCoeffNe : Z.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
    have hValNe14 : s.v (Z.coeff d₀ : AlgebraicNumbers3) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hCoeffNe)
    have wz : w (c (MvPolynomial.aeval T Z)) = s.v (Z.coeff d₀ : AlgebraicNumbers3) := by
      rw [auxiliaryValue2]
      exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun d => s.v (Z.coeff d : AlgebraicNumbers3)) hd₀)
    have hValLe : w (c (MvPolynomial.aeval T Y)) ≤ s.v (Z.coeff d₀ : AlgebraicNumbers3) := by
      rw [map_div₀, map_div₀, wz] at hKappaNe
      exact (div_le_one (pos_iff_ne_zero.2 hValNe14)).1 hKappaNe
    have hYCoeffLe : ∀ d, s.v (Y.coeff d : AlgebraicNumbers3) ≤ s.v (Z.coeff d₀ : AlgebraicNumbers3) := by
      intro d
      by_cases hd : d ∈ Y.support
      · exact (Finset.le_sup (f := fun d => s.v (Y.coeff d : AlgebraicNumbers3)) hd).trans ((auxiliaryValue2 Y).symm.le.trans hValLe)
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have hZCoeffLe : ∀ d, s.v (Z.coeff d : AlgebraicNumbers3) ≤ s.v (Z.coeff d₀ : AlgebraicNumbers3) := by
      intro d
      by_cases hd : d ∈ Z.support
      · exact hmax d hd
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have hCoeffCast : (Z.coeff d₀ : Φ) ≠ 0 := fun h => hValNe14 (by rw [← hint, h, map_zero])
    have hcz : c (MvPolynomial.aeval T Z) ≠ 0 := by
      intro h; rw [h, map_zero] at wz; exact hValNe14 wz.symm
    have hu : w (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹) = 1 := by
      rw [map_mul, map_inv₀, wz, hint, mul_inv_cancel₀ hValNe14]
    have e : c (MvPolynomial.aeval T Y / MvPolynomial.aeval T Z) = (c (MvPolynomial.aeval T Y) * (Z.coeff d₀ : Φ)⁻¹) *
        (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e]
    exact mul_mem (hM Y _ hCoeffNe hYCoeffLe) (inv_mem_regularSubalgebra (hM Z _ hCoeffNe hZCoeffLe) hu)
  obtain ⟨q, hqc, hqSpec, hqEval⟩ := hT.unitLift f hf
  have hcf : c f ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 hf
  set t : w.valuationSubring := ⟨c f, hcf⟩
  obtain ⟨qLift, hqLift⟩ : q.map (c : F →+* Φ) ∈ Polynomial.lifts w.valuationSubring.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    exact ⟨⟨c (q.coeff i), (Valuation.mem_valuationSubring_iff w _).2 (hqc i).2⟩, rfl⟩
  have hMapEq24 : qLift.map w.valuationSubring.subtype = q.map (c : F →+* Φ) := hqLift
  have e0 : ((qLift.eval t : w.valuationSubring) : Φ) = c (q.eval f) := by
    show w.valuationSubring.subtype (qLift.eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hMapEq24]
    change Polynomial.eval ((c : F →+* Φ) f) (q.map (c : F →+* Φ)) = (c : F →+* Φ) (q.eval f)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have e1 : (((derivative qLift).eval t : w.valuationSubring) : Φ) = c (q.derivative.eval f) := by
    show w.valuationSubring.subtype ((derivative qLift).eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hMapEq24]
    change Polynomial.eval ((c : F →+* Φ) f) (derivative (q.map (c : F →+* Φ))) = (c : F →+* Φ) (q.derivative.eval f)
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  set qResidue := qLift.map (residue w.valuationSubring)
  have hResidueRoot : qResidue.eval (residue w.valuationSubring t) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, residue_eq_zero_iff4, e0]
    exact hqSpec
  have hResidueNe : qResidue ≠ 0 := by
    intro h
    have h' : (derivative qResidue).eval (residue w.valuationSubring t) = 0 := by rw [h]; simp
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, residue_eq_zero_iff4, e1] at h'
    exact (lt_irrefl (1 : ℝ≥0)) (hqEval ▸ h')
  obtain ⟨p', hp'⟩ : qResidue ∈ Polynomial.lifts (algebraMap k (ResidueField w.valuationSubring)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hc : ((qLift.coeff i : w.valuationSubring) : Φ) = c (q.coeff i) := by
      have := congrArg (fun p => Polynomial.coeff p i) hMapEq24
      simpa [coeff_map] using this
    have hm := mem_residuePreimageSubring.1 (hK _ (hqc i).1 (hqc i).2)
    rw [← hc, reduce_coe_eq_residue] at hm
    obtain ⟨-, hm⟩ := hm
    exact ⟨⟨_, hm⟩, by rw [coeff_map]; rfl⟩
  have hp'' : p'.map (algebraMap k (ResidueField w.valuationSubring)) = qResidue := hp'
  refine ⟨p', fun h => hResidueNe (by rw [← hp'', h, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp'', show residueOrZero3 w (c f) = residue w.valuationSubring t from
    reduce_coe_eq_residue w t]
  exact hResidueRoot

end ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant
