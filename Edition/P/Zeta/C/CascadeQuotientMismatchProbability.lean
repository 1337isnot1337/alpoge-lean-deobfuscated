/- Reading edition
Establishes modular division identities showing that dividing a coupled cascade variable
by the base recovers the quotient variable without wraparound, and uses a coordinatewise
boundary bound and union bound to control mismatch probability. The name
nondegenerate_coord_family states uniformity of one coordinate family, not a
separate nondegeneracy condition.
-/

module

public import P.Zeta.C.CascadeBasicArithmeticAndDigitBounds
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ZetaTheory.Local2.ModularCascade.Quot

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade

namespace AuxiliaryResults

theorem zmod_val_div_cast_eq_of_ediv {P M N : ℕ} [NeZero N] (hP : 0 < P) (hN : N = P * M) {Y q : ℤ} (hY : Y / P = q) :
    ((((Y : ZMod N).val / P : ℕ)) : ZMod M) = (q : ZMod M) := by
  subst hN
  have hPIntNeZero : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have hWitness : (((Y : ZMod (P * M)).val : ℕ) : ℤ) = Y % ((P * M : ℕ) : ℤ) := ZMod.val_intCast Y
  rw [← Int.cast_natCast, Int.natCast_div, hWitness, ← hY, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 : Y / (P : ℤ) = Y % ((P * M : ℕ) : ℤ) / P + M * (Y / ((P * M : ℕ) : ℤ)) := by
    have e : Y = Y % ((P * M : ℕ) : ℤ) + (P : ℤ) * (M * (Y / ((P * M : ℕ) : ℤ))) := by
      rw [Int.emod_def]
      push_cast
      ring
    conv_lhs => rw [e]
    exact Int.add_mul_ediv_left _ _ hPIntNeZero
  rw [h1]
  exact ⟨Y / ((P * M : ℕ) : ℤ), by ring⟩

theorem zmod_val_intCast_eq_of_lt {n : ℕ} [NeZero n] {z : ℤ} (h0 : 0 ≤ z) (h1 : z < n) :
    (((z : ZMod n).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem prob_exists_mem_le_sum {ι : Type} (s : Finset ι) (B : ι → SampleDomain → Prop) :
    prob (fun ω => ∃ i ∈ s, B i ω) ≤ ∑ i ∈ s, prob (B i) := by
  have h : {ω | ∃ i ∈ s, B i ω} = ⋃ i ∈ s, {ω | B i ω} := by
    ext ω
    simp
  unfold prob
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

variable {S : ScaleConditions} {D : Type} [Fintype D] [DecidableEq D] (L : Construction3 S D)

theorem baseVal_nonneg (j : ℕ) (ω : SampleDomain) (c : D) : 0 ≤ L.baseVal3 j ω c := by
  unfold Construction3.baseVal3
  split_ifs <;> positivity

theorem succ_eq_val_coord (j : ℕ) (hj : j < S.r) (ω : SampleDomain) (c : D) :
    L.baseVal3 (j + 1) ω c = ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by
  rw [Construction3.baseVal3, dif_neg (Nat.succ_ne_zero j), dif_pos (by omega)]
  rfl

theorem castDiv_XPrime_eq_H_of_no_wrap (j : ℕ) (ω : SampleDomain) (c : D) (h0 : 0 ≤ L.baseVal3 (j + 1) ω c + alternatingSign (j + 1) * L.T (j + 1) ω c)
    (h1 : L.baseVal3 (j + 1) ω c + alternatingSign (j + 1) * L.T (j + 1) ω c < S.N (j + 1)) :
    divValMap S.P (S.carryModulus j) (L.X' j ω) c = L.H j ω c := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast DigitParameters.base_pos S
  obtain ⟨t, ht⟩ : ∃ t, t = digitValue S.P j (L.baseVal3 j ω c) (L.T j ω c) := ⟨_, rfl⟩
  have hdvd : (S.P : ℤ) ∣ L.T j ω c - t := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [ht, Int.sub_emod, DigitParameters.digit_emod_eq, sub_self, Int.zero_emod]
  have hT' : L.T (j + 1) ω c = (L.T j ω c - t) / S.P := by
    rw [ht]
    rfl
  have hTRecur : L.T j ω c = t + S.P * L.T (j + 1) ω c := by
    rw [hT', Int.mul_ediv_cancel' hdvd]
    ring
  have hsg : alternatingSign (j + 1) = - alternatingSign j := by simp [alternatingSign, pow_succ]
  have hcell : (L.baseVal3 j ω c + alternatingSign j * t) / S.P = L.baseVal3 j ω c / S.P := by
    rw [ht]
    exact DigitParameters.add_signed_digit_ediv S j _ _
  have hWitness : (((L.X (j + 1) ω c).val : ℕ) : ℤ) = L.baseVal3 (j + 1) ω c + alternatingSign (j + 1) * L.T (j + 1) ω c :=
    zmod_val_intCast_eq_of_lt (n := S.N (j + 1)) h0 h1
  have hv' : (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) =
      ((L.baseVal3 (j + 1) ω c + alternatingSign (j + 1) * L.T (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [← Int.cast_natCast, hWitness]
  have hY : L.baseVal3 j ω c + alternatingSign j * L.T j ω c + (S.P : ℤ) * (L.baseVal3 (j + 1) ω c + alternatingSign (j + 1) * L.T (j + 1) ω c) =
      L.baseVal3 j ω c + alternatingSign j * t + S.P * L.baseVal3 (j + 1) ω c := by
    rw [hTRecur, hsg]
    ring
  have hX' : L.X' j ω c = ((L.baseVal3 j ω c + alternatingSign j * t + S.P * L.baseVal3 (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [show L.X' j ω c = L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) from rfl,
      hv', ← hY]
    show ((L.baseVal3 j ω c + alternatingSign j * L.T j ω c : ℤ) : ZMod (S.N j)) + _ = _
    push_cast
    ring
  have hq : (L.baseVal3 j ω c + alternatingSign j * t + S.P * L.baseVal3 (j + 1) ω c) / S.P = L.baseVal3 j ω c / S.P + L.baseVal3 (j + 1) ω c := by
    rw [Int.add_mul_ediv_left _ _ hP.ne', hcell]
  show ((((L.X' j ω c).val / S.P : ℕ)) : ZMod (S.carryModulus j)) =
    ((L.baseVal3 j ω c / S.P + L.baseVal3 (j + 1) ω c : ℤ) : ZMod (S.carryModulus j))
  rw [hX']
  exact zmod_val_div_cast_eq_of_ediv (DigitParameters.base_pos S) (DigitParameters.N_eq_P_mul_quot S j) hq

theorem nondegenerate_coord_family (j : ℕ) (hj : j < S.r) (c : D) : Uniform2 fun ω => L.A ω ⟨j, hj⟩ c := by
  let f : (ResidueVector D S.Ω × ResidueVector D S.totalVGram × ((i : Fin S.r) → ResidueVector D (S.N (i + 1))) × (Fin S.r → ResidueVector D S.sizeBound3)) →+
      ZMod (S.N (j + 1)) :=
    { toFun := fun x => x.2.2.1 ⟨j, hj⟩ c, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨(0, 0, Pi.single (M := fun i : Fin S.r => ResidueVector D (S.N (i + 1))) ⟨j, hj⟩ (Pi.single c y), 0), by simp [f]⟩
  exact Uniform2.comp L.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom f hf)

theorem prob_A_near_boundary_le (j : ℕ) (hj : j < S.r) (c : D) :
    prob (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) ≤
      2 * (S.Ω : ℝ) / S.N (j + 1) := by
  rw [Locality.prob_uniform_pred (nondegenerate_coord_family L j hj c)
    (fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω)]
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  have hN : (0 : ℝ) < S.N (j + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [div_le_div_iff_of_pos_right hN]
  have hcard : (Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card ≤
      2 * S.Ω := by
    calc _ ≤ (Finset.range S.Ω ∪ Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := by
          apply Finset.card_le_card_of_injOn ZMod.val
          · intro y hy
            have := ZMod.val_lt y
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
            simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
              Set.mem_Ico, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          · intro y _ y' _ h
            exact ZMod.val_injective _ h
      _ ≤ (Finset.range S.Ω).card + (Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := Finset.card_union_le _ _
      _ ≤ 2 * S.Ω := by
          rw [Finset.card_range, Nat.card_Ico]
          omega
  have hFilterCardLe : ((Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card : ℝ) ≤
      2 * S.Ω := by exact_mod_cast hcard
  convert hFilterCardLe

end AuxiliaryResults

open AuxiliaryResults

variable {S : ScaleConditions} {D : Type} [Fintype D] [DecidableEq D] (L : Construction3 S D)

theorem prob_castDiv_XPrime_ne_H_le (j : ℕ) (hj : j < S.r) :
    prob (fun ω => divValMap S.P (S.carryModulus j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
  have hsub : ∀ ω, divValMap S.P (S.carryModulus j) (L.X' j ω) ≠ L.H j ω → ∃ c ∈ (Finset.univ : Finset D),
      (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω := by
    intro ω hMismatch
    by_contra hno
    simp only [Finset.mem_univ, true_and, not_exists, not_or, not_lt, not_le] at hno
    apply hMismatch
    funext c
    obtain ⟨hA1, hA2⟩ := hno c
    have hOmegaLeAVal : (S.Ω : ℤ) ≤ ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by exact_mod_cast hA1
    have hAValAddOmegaLt : ((L.A ω ⟨j, hj⟩ c).val : ℤ) + S.Ω < S.N (j + 1) := by exact_mod_cast hA2
    have hs : |alternatingSign (j + 1) * L.T (j + 1) ω c| ≤ S.Ω := by
      rw [abs_mul, show |alternatingSign (j + 1)| = 1 by simp [alternatingSign], one_mul]
      exact DigitParameters.abs_T_le_Omega L (j + 1) ω c
    obtain ⟨hs1, hsUpper⟩ := abs_le.mp hs
    apply castDiv_XPrime_eq_H_of_no_wrap L j ω c <;> rw [succ_eq_val_coord L j hj ω c] <;> linarith
  calc prob (fun ω => divValMap S.P (S.carryModulus j) (L.X' j ω) ≠ L.H j ω)
      ≤ prob (fun ω => ∃ c ∈ (Finset.univ : Finset D),
          (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) := FiniteProbability.prob_mono hsub
    _ ≤ ∑ c : D, prob (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) :=
        prob_exists_mem_le_sum _ (fun c ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω)
    _ ≤ ∑ _c : D, 2 * (S.Ω : ℝ) / S.N (j + 1) := Finset.sum_le_sum fun c _ => prob_A_near_boundary_le L j hj c
    _ = 2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ZetaTheory.Local2.ModularCascade.Quot
