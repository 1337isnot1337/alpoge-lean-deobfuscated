/- Reading edition
Constructs a coordinatewise modular subtraction equivalence, shows that shifting by a
negative integer lift preserves nondegeneracy and matches element shifts along a basis,
and bounds the prime-power modulus ratio.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.A.AffineLiftPartitionStability
public import P.ZeroEstimates.I.IntegerLiftShiftProbability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.NegLiftShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {D : Type} [Fintype D] [DecidableEq D]

def subCastValEquiv (q s : ℕ) : ResidueVector D q × ResidueVector D s ≃ ResidueVector D q × ResidueVector D s where
  toFun p := (fun j => p.1 j - (((p.2 j).val : ℕ) : ZMod q), p.2)
  invFun p := (fun j => p.1 j + (((p.2 j).val : ℕ) : ZMod q), p.2)
  left_inv p := by ext j <;> simp
  right_inv p := by ext j <;> simp

theorem nondegenerate_sub_cast_val {q s : ℕ} [NeZero q] [NeZero s] {X : SampleDomain → ResidueVector D q} {Y : SampleDomain → ResidueVector D s}
    (h : Uniform2 (pair2 X Y)) : Uniform2 (fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)) := by
  have h2 := nondegenerate_comp_equiv h (subCastValEquiv q s)
  exact nondegenerate_fst_of_pair (E' := fun ω => Y ω) h2

omit [DecidableEq D] in
theorem basis_repr_integerLift {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {s : ℕ} (x : ResidueVector D s) (j : D) :
    bs.repr (ZeroEstimates.Field.lift2 bs x) j = ((x j).val : ℤ) := by
  unfold ZeroEstimates.Field.lift2
  rw [Module.Basis.repr_sum_self]

omit [DecidableEq D] in
theorem sub_val_eq_shift_neg_lift {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {q s : ℕ} (x : ResidueVector D q) (d : ResidueVector D s) :
    (fun j => x j - (((d j).val : ℕ) : ZMod q)) = shiftByElement bs x (-(ZeroEstimates.Field.lift2 bs d)) := by
  funext j
  simp [shiftByElement, coordReduce, basis_repr_integerLift, sub_eq_add_neg]

theorem card_mul_pow_div_le_tau_div_eight {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : ZeroDensityData2 L) {m r q : ℕ}
    (hS : E.AdmissibleModulus m r q) (hc : 1 ≤ E.depth6) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 8 := by
  obtain ⟨⟨⟨-, hWidthBound⟩, hValid⟩, -⟩ := E.width_params_exist
  obtain ⟨-, -, hTPowLeBeta, hBetaLeLo, -⟩ := hValid
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) hT
  have h1 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ hOneLeT (by omega)) hTPowLeBeta
  have hBetaPos : 0 < E.g.β := by linarith
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h2 : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ hOneLeBetaT (by omega)) hBetaLeLo
  have h3 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    simpa [ZeroDensityData2.Υ, ZeroDensityData2.P] using this
  have hUpsilonPos : 0 < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hP2 : 2 ≤ E.P := le_trans (by norm_num) E.primeBound
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have hPowLe := E.pow_le
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have h := Nat.lt_pow_self (n := Fintype.card E.w.D) (by omega : 1 < E.P)
      exact_mod_cast h.le
    exact le_trans this (by simpa [ZeroDensityData2.P] using hPowLe)
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hS.2.1
  have hPPowRPos : 0 < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (by omega) r
    exact_mod_cast this
  have hTauNonneg : 0 ≤ E.sc.τ := E.sc.tauPos.le
  have hBetaTFourthLeUpsilonSq : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have ha : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have hInvBetaPowLe : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
    mul_le_mul hWidthBound hBetaTFourthLeUpsilonSq (by positivity) hTauNonneg
  have hInvBetaPowEq : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by
    field_simp
  have hTPowLeBetaPow : E.sc.T ^ 3 * E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    nlinarith [pow_pos (by positivity : (0:ℝ) < E.sc.T) 4]
  have hEightTLeTPow : 8 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T ^ 4 := by
    have hEightLeTPowSix : (8 : ℝ) ≤ E.sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    nlinarith
  have key : (Fintype.card E.w.D : ℝ) * 8 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by linarith
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q
      ≤ (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by field_simp
    _ ≤ E.sc.τ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact key

end ZetaTheory.ZeroDensityData2.NegLiftShift

end
