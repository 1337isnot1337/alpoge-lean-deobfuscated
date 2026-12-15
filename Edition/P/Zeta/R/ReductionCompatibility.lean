/- Reading edition
Compatibility facts for reductions modulo prime powers, including interpolation of
approximation hypotheses, modulus independence of size conditions, and cancellation of a
correction term under reduction.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ReductionCompat2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approx_sq_of_zero_and_four {E : ZeroDensityData2 L} {m r e : ℕ} (h0 : E.AdmissibleModulus m r (E.P ^ e))
    (h4 : E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4)) : E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 2) := by
  obtain ⟨a1, a2, -⟩ := h0
  obtain ⟨-, -, a3⟩ := h4
  have hUpsilonPos : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hle : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hUpsilonPos 2)
  refine ⟨a1.trans (by exact_mod_cast hle), a2.trans hle, Or.inl ?_⟩
  have h23 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hUpsilonPos (by norm_num))
  rcases a3 with a3 | a3
  · exact h23.trans ((Nat.le_mul_of_pos_right _ hUpsilonPos).trans a3)
  · exact h23.trans a3.le

theorem size_params_mod_change {E : ZeroDensityData2 L} {m q q' : ℕ} {a b : GaloisWeightFamily L} (ha : E.SizeParams m a q) (hb : E.SizeParams m b q') :
    E.SizeParams m a q' :=
  ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.2.2.2⟩

theorem reduction_apply_eq_nat_cast (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [ZeroDensityData2.upper_companion, coordReduce, repr_integerLift]
  push_cast
  rfl

theorem nat_cast_val_eq_cast_hom {n q : ℕ} [NeZero q] (h : n ∣ q) (x : ZMod q) :
    ((x.val : ℕ) : ZMod n) = ZMod.castHom h (ZMod n) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem reduce_eq_castHom2 (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} [NeZero q] (d : E.P ^ r ∣ q) (X : SampleDomain → ResidueVector E.w.D q)
    (o : SampleDomain) (j : E.w.D) : E.upper_companion r X o j = ZMod.castHom d (ZMod (E.P ^ r)) (X o j) := by
  rw [reduction_apply_eq_nat_cast, nat_cast_val_eq_cast_hom d]

theorem reduce_correction_cancel (E : ZeroDensityData2 L) {r e : ℕ} (hr : r ≤ e) {q₂ modQ q₀ modH : ℕ} [NeZero q₂] [NeZero modQ]
    (h₂ : E.P ^ e ∣ q₂) (h₄ : E.P ^ e ∣ modQ)
    (X : SampleDomain → ResidueVector E.w.D q₂) (Y : SampleDomain → ResidueVector E.w.D q₀) (H' : SampleDomain → ResidueVector E.w.D modH) :
    E.upper_companion r (E.addLiftedResidues (E.liftWithHighMod r (fun ω j => -X ω j) H' modQ) (E.addLiftedResidues X Y)) = E.upper_companion r Y := by
  have hPowRDvdPowE : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hr
  have d₂ : E.P ^ r ∣ q₂ := hPowRDvdPowE.trans h₂
  have hPowRDvd : E.P ^ r ∣ modQ := hPowRDvdPowE.trans h₄
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [reduce_eq_castHom2 E r hPowRDvd, reduction_apply_eq_nat_cast]
  simp only [ZeroDensityData2.addLiftedResidues, ZeroDensityData2.liftWithHighMod, map_add, map_natCast]
  rw [nat_cast_val_eq_cast_hom d₂, map_add, map_natCast, reduce_eq_castHom2 E r d₂, map_neg]
  push_cast
  have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  abel

end ZetaTheory.ZeroDensityData2.ReductionCompat2

end
