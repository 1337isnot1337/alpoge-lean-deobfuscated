/- Reading edition
Defines integer lifts, carry vectors of integer matrix actions modulo q, and low and high
digit splits, proving lift identities and that carries are predictable from high digits
except with small probability.
-/

module

public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Zeta.M.ModularBoundaryAndQuotientBounds

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory.PrimeCoordinates

variable {J : Type} [Fintype J] [DecidableEq J]

def integerRepresentatives2 {q : ℕ} (Z : J → ZMod q) : J → ℤ := fun j => ((Z j).val : ℤ)

def carryVector (q : ℕ) (g : Matrix J J ℤ) (Z : J → ZMod q) : J → ℤ :=
  fun j => ((g.mulVec (integerRepresentatives2 Z)) j - integerRepresentatives2 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j) / (q : ℤ)

def lowResidues (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod q'' := fun j => ((Z j).val : ZMod q'')

def highDigits (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod m := fun j => (((Z j).val / q'' : ℕ) : ZMod m)

theorem lift_mulVec_eq_sub_carry (q : ℕ) [NeZero q] (g : Matrix J J ℤ) (Z : J → ZMod q) :
    integerRepresentatives2 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) = g.mulVec (integerRepresentatives2 Z) - (q : ℤ) • carryVector q g Z := by
  funext j
  have hd : (q : ℤ) ∣ (g.mulVec (integerRepresentatives2 Z)) j - integerRepresentatives2 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [integerRepresentatives2, Matrix.mulVec, dotProduct, Matrix.map_apply]
  simp only [carryVector, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' hd]
  ring

theorem lift_eq_low_add_high (q'' m : ℕ) [NeZero q''] [NeZero m] (Z : J → ZMod (q'' * m)) :
    integerRepresentatives2 Z = integerRepresentatives2 (lowResidues q'' m Z) + (q'' : ℤ) • integerRepresentatives2 (highDigits q'' m Z) := by
  funext j
  simp only [integerRepresentatives2, lowResidues, highDigits, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hZValLt := (Z j).val_lt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hZValLt)]
  exact_mod_cast (Nat.mod_add_div _ _).symm

theorem nondegenerate_low_high (q'' m : ℕ) [NeZero q''] [NeZero m] {Z : SampleDomain → J → ZMod (q'' * m)} (hDataZ : Uniform2 Z) :
    Uniform2 (pair2 (fun ω => lowResidues q'' m (Z ω)) fun ω => highDigits q'' m (Z ω)) := by
  classical
  have hinj : Function.Injective (fun z : J → ZMod (q'' * m) => (lowResidues q'' m z, highDigits q'' m z)) := by
    intro z z' h
    simp only [Prod.mk.injEq] at h
    have hl := lift_eq_low_add_high q'' m z
    have hl' := lift_eq_low_add_high q'' m z'
    rw [h.1, h.2, ← hl'] at hl
    funext j
    have := congrFun hl j
    simp only [integerRepresentatives2, Nat.cast_inj] at this
    exact ZMod.val_injective _ this
  have hbij : Function.Bijective (fun z : J → ZMod (q'' * m) => (lowResidues q'' m z, highDigits q'' m z)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [ZMod.card, mul_pow]
  exact ModularBoundaryEstimates.nondegenerate_comp_bijective2 hDataZ hbij

theorem carry_eq_of_no_wrap (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ) (Z : J → ZMod (q'' * m)) (j : J)
    (hNotBoundary : ¬ (((g.map (Int.cast : ℤ → ZMod m)).mulVec (highDigits q'' m Z) j).val < ∑ k, (g j k).natAbs ∨
      m ≤ ((g.map (Int.cast : ℤ → ZMod m)).mulVec (highDigits q'' m Z) j).val + ∑ k, (g j k).natAbs)) :
    carryVector (q'' * m) g Z j = (g.mulVec (integerRepresentatives2 (highDigits q'' m Z))) j / (m : ℤ) := by
  set x := (g.map (Int.cast : ℤ → ZMod m)).mulVec (highDigits q'' m Z) j with hxDef
  set S : ℕ := ∑ k, (g j k).natAbs with hSEq3
  set A : ℤ := (g.mulVec (integerRepresentatives2 (lowResidues q'' m Z))) j with hADef
  set B : ℤ := (g.mulVec (integerRepresentatives2 (highDigits q'' m Z))) j with hBDef
  have hq : (0 : ℤ) < q'' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q'')
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : ((x.val : ℕ) : ℤ) = B % m := by
    rw [← ZMod.val_intCast]
    congr 2
    simp [hxDef, hBDef, Matrix.mulVec, dotProduct, integerRepresentatives2, Matrix.map_apply]
  have hS : ((S : ℕ) : ℤ) = ∑ k, |g j k| := by
    simp [hSEq3]
  have hA : |A| ≤ (S : ℤ) * q'' := by
    calc |A| ≤ ∑ k, |g j k * ((lowResidues q'' m Z k).val : ℤ)| := by
          simp only [hADef, Matrix.mulVec, dotProduct, integerRepresentatives2]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |g j k| * (q'' : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h0 := (lowResidues q'' m Z k).val_lt
          have h1 : |((lowResidues q'' m Z k).val : ℤ)| ≤ q'' := by
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast h0.le
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (S : ℤ) * q'' := by rw [← Finset.sum_mul, hS]
  have hxValBounds : S ≤ x.val ∧ x.val + S < m := by omega
  have h1 : (S : ℤ) ≤ B % m := by rw [← hx]; exact_mod_cast hxValBounds.1
  have h2 : B % m + S < m := by rw [← hx]; exact_mod_cast hxValBounds.2
  have hL : g.mulVec (integerRepresentatives2 Z) j = A + (q'' : ℤ) * B := by
    rw [lift_eq_low_add_high q'' m Z, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [hADef, hBDef]
  have hc := congrFun (lift_mulVec_eq_sub_carry (q'' * m) g Z) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  have hLiftMulVecNonneg : (0 : ℤ) ≤ integerRepresentatives2 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j := by
    simp only [integerRepresentatives2]
    exact Int.natCast_nonneg _
  have hR1 : integerRepresentatives2 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j < ((q'' * m : ℕ) : ℤ) := by
    simp only [integerRepresentatives2]
    exact_mod_cast ZMod.val_lt _
  have hqm : (0 : ℤ) < ((q'' * m : ℕ) : ℤ) := by push_cast; positivity
  have hQuotientEqDiv : carryVector (q'' * m) g Z j = g.mulVec (integerRepresentatives2 Z) j / ((q'' * m : ℕ) : ℤ) := by
    set c := carryVector (q'' * m) g Z j
    have hcMulModulusLeMulVec : c * ((q'' * m : ℕ) : ℤ) ≤ g.mulVec (integerRepresentatives2 Z) j := by linarith
    have hMulVecLtSuccMulModulus : g.mulVec (integerRepresentatives2 Z) j < (c + 1) * ((q'' * m : ℕ) : ℤ) := by linarith
    have e1 := (Int.le_ediv_iff_mul_le hqm).mpr hcMulModulusLeMulVec
    have e2 := (Int.ediv_lt_iff_lt_mul hqm).mpr hMulVecLtSuccMulModulus
    exact le_antisymm e1 (Int.lt_add_one_iff.mp e2)
  rw [hQuotientEqDiv, hL]
  push_cast
  exact ModularBoundaryEstimates.div_add_mul_eq_div_of_interior hq hm hA h1 h2

theorem exists_carry_predictor (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ)
    (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) (H : ℝ) (hH : ∀ j, ∑ k, ((|g j k| : ℤ) : ℝ) ≤ H)
    {Z : SampleDomain → J → ZMod (q'' * m)} (hDataZ : Uniform2 Z) :
    ∃ c : (J → ZMod m) → J → ℤ,
      prob (fun ω => carryVector (q'' * m) g (Z ω) ≠ c (highDigits q'' m (Z ω))) ≤ 4 * Fintype.card J * H / m := by
  classical
  set gMod := g.map (Int.cast : ℤ → ZMod m) with hgm
  let S : J → ℕ := fun j => ∑ k, (g j k).natAbs
  let boundaryResidues : J → Finset (ZMod m) := fun j =>
    Finset.univ.filter (fun x => x.val < S j ∨ m ≤ x.val + S j)
  refine ⟨fun h j => (g.mulVec (integerRepresentatives2 h)) j / (m : ℤ), ?_⟩
  have hY : Uniform2 (fun ω => gMod.mulVec (highDigits q'' m (Z ω))) :=
    ModularBoundaryEstimates.nondegenerate_comp_bijective2 (Locality.nondegenerate_snd_of_pair (nondegenerate_low_high q'' m hDataZ))
      (ModularBoundaryEstimates.mulVec_bijective_of_unit_mod_mul q'' m g hg)
  have key : ∀ ω, carryVector (q'' * m) g (Z ω) ≠ (fun j => (g.mulVec (integerRepresentatives2 (highDigits q'' m (Z ω)))) j / (m : ℤ)) →
      ∃ j, gMod.mulVec (highDigits q'' m (Z ω)) j ∈ boundaryResidues j := by
    intro ω hOmega
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    apply hOmega
    funext j
    have := imported_bound_spec j
    simp only [boundaryResidues, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact carry_eq_of_no_wrap q'' m g (Z ω) j this
  have hcard : ∀ j, ((boundaryResidues j).card : ℝ) ≤ 4 * H := by
    intro j
    have h1 : (boundaryResidues j).card ≤ 2 * S j := ModularBoundaryEstimates.card_boundary_residues_le m (S j)
    have h2 : (S j : ℝ) ≤ H := by
      have := hH j
      simpa [S, Nat.cast_sum, Nat.cast_natAbs] using this
    have h3 : ((boundaryResidues j).card : ℝ) ≤ 2 * (S j : ℝ) := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ S j := Nat.cast_nonneg _
    linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  calc prob (fun ω => carryVector (q'' * m) g (Z ω) ≠ (fun h j => (g.mulVec (integerRepresentatives2 h)) j / (m : ℤ)) (highDigits q'' m (Z ω)))
      ≤ prob (fun ω => ∃ j, gMod.mulVec (highDigits q'' m (Z ω)) j ∈ boundaryResidues j) := ModularBoundaryEstimates.prob_mono18 key
    _ ≤ ∑ j, prob (fun ω => gMod.mulVec (highDigits q'' m (Z ω)) j ∈ boundaryResidues j) := ModularBoundaryEstimates.measure_finset_exists_le_sum _
    _ = ∑ j, ((boundaryResidues j).card : ℝ) / m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ModularBoundaryEstimates.prob_mem_finset_eq_card_div_card (ModularBoundaryEstimates.nondegenerate_eval9 hY j) (boundaryResidues j), ZMod.card]
    _ ≤ ∑ _j : J, 4 * H / m := Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hcard j) hm.le
    _ = 4 * Fintype.card J * H / m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ZetaTheory.GridApproximation
