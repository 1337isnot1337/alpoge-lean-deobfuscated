import P.M46214
import P.M44118

/-!
# The terminal contradiction for large abc triples

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M03901.
This file depends on the original project. The names below are local aliases
for its declarations, so the proof can use the same definitions throughout.

Suppose a positive coprime triple a + b = c violates the logarithmic bound.
A weighted integer point encodes the triple. Prime selection gives p ∤ bc
and forces every polynomial in the final submodule to vanish at that point.
The certificate puts a particular polynomial in the submodule. Its value is

  (b^(p^m) * (a^(p^m) + b^(p^m)))^(2κ + 1).

In characteristic p, the sum in parentheses is c^(p^m). Neither b nor c
vanishes modulo p, which contradicts the predicted vanishing.
-/

namespace RationalAbcReading.Original

open MvPolynomial

-- Witt coordinates and evaluation in P.M36453, P.M44118 and P.M58801.
open w357961.w560388.w846893 renaming
  ev → evalWitt,
  w664217 → integerWittPoint,
  w199037 → frobeniusLift,
  w317477 → wittVariables,
  w695311 → evalWitt_X,
  w657135 → integerWittPoint_coeff_zero

-- The coefficient field is the algebraic closure of ℤ/pℤ (P.M13756).
open w357961.w080701 renaming
  w702044 → ResidueClosure

-- The radical and the logarithmic height of an integer (P.M71087 and P.M56484).
open w351061 renaming
  w856042 → radical
open w439130 renaming
  v023688 → integerLogHeight,
  v285448 → PrimeSelectionBound

-- The polynomials, weights and hypotheses of P.M41697, exported by P.M46214.
open w439130.w564828 renaming
  w937576 → PointIndex,
  w877358 → StageIndex,
  v748800 → relationPoly,
  v485645 → stageFactor,
  v495401 → stageExponent,
  w911179 → stageWeight,
  w391297 → minimumSize,
  w838412 → HasCertificate,
  w747859 → SecondStageMembership,
  w881079 → PolynomialBounds,
  w551207 → DegreeBalance,
  w177155 → PointAndWeights

-- Project 11 · P.M03901 · lines 10–21
-- The zeroth coefficient of an integer Witt vector is its integer cast into K.
-- Checking the variables therefore identifies the two evaluation maps.
private theorem evalWitt_frobeniusLift {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    evalWitt K (fun _ : ι => m + 1) (integerWittPoint p K z) (frobeniusLift p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (evalWitt K (fun _ : ι => m + 1) (integerWittPoint p K z)).comp (frobeniusLift p _ K) = aeval
      (fun l => (z l : K) ^ p ^ m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, frobeniusLift, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [wittVariables, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (evalWitt_X (integerWittPoint p K z) _).trans (integerWittPoint_coeff_zero z l)
  exact DFunLike.congr_fun h f

-- Project 11 · P.M03901 · lines 23–83
-- First take a ≤ b, as required by the construction of the integer point.
private theorem contradiction_of_ordered_triple (hPoly : PolynomialBounds) (hPoint : PointAndWeights) (hMember : SecondStageMembership)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
        (hG : DegreeBalance j r m D N)
    (hk : minimumSize r N κ ≤ k) (hB : 2 ≤ B) (hC : HasCertificate r m D N κ)
    (hSelect : PrimeSelectionBound (PointIndex r) (Fin 3) (StageIndex r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (hCoprime : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (hSmallRad : Real.log (radical (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  have hL : 2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  -- The point construction requires c ≥ 4. The cutoff gives log c ≥ 2.
  have hcFour : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < c := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  -- Extract the integer point and its admissible weights from the failed bound.
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hPoint j r m D N κ k a b c hj hr hDN hG hk ha hab
      hCoprime hc hcFour hSmallRad
  -- The size hypothesis covers the degrees of the relation and factor polynomials.
  have hSize : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold minimumSize at hk
    linarith
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hSize
  have hBounds := hPoly r k B (4 * Real.log c) hSize (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  -- Use bc as the nonzero integer that the chosen prime must avoid.
  have hbcNe : ((b : ℤ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have hbcHeight : integerLogHeight ((b : ℤ) * c) ≤ k * (4 * Real.log c) := by
    have e : max 1 |(((b : ℤ) * c : ℤ) : ℝ)| = (b : ℝ) * c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold integerLogHeight
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  -- Apply prime selection with height parameter J = 4 log c and two stages.
  obtain ⟨p, hp, hpAvoidsBC, hkp, hVanish⟩ := hSelect (4 * Real.log c) z (relationPoly r) (stageFactor r)
      (stageExponent r m D κ) τ
    (stageWeight D N κ τ) ((b : ℤ) * c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨hBounds.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨hBounds.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    hbcNe hbcHeight
  -- The terminal polynomial lies in the vanishing submodule at this prime.
  have hTerminal := hMember p r m D N κ k τ hC hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have hZero := hVanish _ hTerminal
  rw [evalWitt_frobeniusLift] at hZero
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at hZero
  -- Both b and c survive reduction. Frobenius changes the sum into c^(p^m).
  have hpb : ¬ (p : ℤ) ∣ b := fun h => hpAvoidsBC (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => hpAvoidsBC (dvd_mul_of_dvd_right h _)
  have hbNonzero : ((b : ℤ) : ResidueClosure p) ≠ 0 := mt
      (CharP.intCast_eq_zero_iff (ResidueClosure p) p _).1 hpb
  have hSumNonzero : ((a : ℤ) : ResidueClosure p) ^ p ^ m +
      ((b : ℤ) : ResidueClosure p) ^ p ^ m ≠ 0 := by
    have e : (a : ℤ) + b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (ResidueClosure p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hbNonzero) hSumNonzero) hZero

-- Project 11 · P.M03901 · lines 85–92
-- P.M41697, line 115, packages the three inputs and the radical conclusion.
-- Exchange a and b if necessary. Their product and sum remain unchanged.
theorem radical_bound_of_membership : w403962.w233010.w854193.w001040 := by
  intro hPoly hPoint hMember j r m D N κ k B hj hr hm hDN hG hk hB hC hSelect a b c ha hb hCoprime hc hBc
  by_contra hFail
  have hSmallRad := not_lt.1 hFail
  rcases le_total a b with hab | hba
  · exact contradiction_of_ordered_triple hPoly hPoint hMember hj hr hm hDN hG hk hB hC hSelect ha hab hCoprime hc hBc hSmallRad
  · refine contradiction_of_ordered_triple hPoly hPoint hMember hj hr hm hDN hG hk hB hC hSelect hb hba hCoprime.symm (by omega) hBc ?_
    rwa [mul_comm b a]

end RationalAbcReading.Original
