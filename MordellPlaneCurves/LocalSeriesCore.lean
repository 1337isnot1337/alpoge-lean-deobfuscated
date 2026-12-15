import MordellPlaneCurves.ValuationCore

/-!
# Local Laurent series residues and local algebraic extensions

Standalone reading translation of project 11 local residue and algebraic extension modules:
- `P.M99870` (lines 1–25): local Laurent remainder iteration, uniformizer residue, and
  parameter-relative residue `residue`
- `P.M46908` (lines 1–209): linearity, vanishing on regular differentials, and power formula
  for `residue`
- `P.M31810` (lines 1–119): change of variables, logarithmic derivative residue, and vanishing on
  exact differentials
- `P.M99148` (lines 1–42): morphism from `k⟮x⟯` to `F` and separation inheritance
- `P.M26334` (lines 1–352): root-multiplicity degree bounds, residue polynomials, minimal
  polynomial integrality, and local derivative bounds in finite extensions
-/

noncomputable section

namespace MordellPlaneCurvesReading

open _root_.MordellPlaneCurvesReading.FunctionField IntermediateField Polynomial
open scoped WithZero

-- Project 11 · P.M99870 · lines 10–25
section ResidueDefs

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

-- Project 11 · P.M99870 · w028238
omit [IsAlgClosed k] [HasParameter k F] in
/-- Iterated Laurent remainder of `g` at `P` obtained by subtracting the residue class and dividing
by `P.u`. -/
def laurentCoeffTail (P : Place k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (laurentCoeffTail P g n - algebraMap k F (P.ev (laurentCoeffTail P g n))) / P.u

-- Project 11 · P.M99870 · w460630
omit [IsAlgClosed k] [HasParameter k F] in
/-- Coefficient of `P.u⁻¹` in the local Laurent expansion of `g` at `P`. -/
def uniformizerResidue (P : Place k F) (g : F) : k :=
  let N : ℕ := (-P.ord g).toNat + 1
  P.ev (laurentCoeffTail P (g * P.u ^ N) (N - 1))

-- Project 11 · P.M99870 · v711957
variable (k) in
/-- Local residue `Res_P(h dx)` of the differential `h dx` at `P`. -/
def residue (x : F) (P : Place k F) (h : F) : k :=
  uniformizerResidue P (h * dualDerivation k P.u x)

end ResidueDefs

-- Project 11 · P.M46908 · lines 11–209
section ResidueLinearity

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem val_uniformizer_le_one (P : Place k F) : P.1 P.u ≤ 1 := by
  rw [P.uniformizer_spec.1]
  exact WithZero.exp_le_one_iff.2 (by norm_num)

omit [IsAlgClosed k] [HasParameter k F] in
private theorem ev_algebraMap (P : Place k F) (a : k) : P.ev (algebraMap k F a) = a :=
  P.ev_eq_of_residue (by simp)

omit [IsAlgClosed k] [HasParameter k F] in
private theorem val_div_uniformizer_le_one (P : Place k F) {y : F} (hy : P.1 y < 1) :
    P.1 (y / P.u) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hu := P.uniformizer_spec
  have hpos := (P.ord_pos_iff_val_lt_one hy0).2 hy
  rw [← P.ord_nonneg_iff_val_le_one, div_eq_mul_inv, ← zpow_neg_one,
    P.ord_mul hy0 (zpow_ne_zero _ hu.2.2), P.ord_zpow, hu.2.1]
  omega

private theorem val_laurentCoeffTail_le_one (P : Place k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    P.1 (laurentCoeffTail P r n) ≤ 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact val_div_uniformizer_le_one P (P.valuation_sub_ev_lt_one ih)

omit [IsAlgClosed k] [HasParameter k F] in
private theorem laurentCoeffTail_add (P : Place k F) (g : F) (a b : ℕ) :
    laurentCoeffTail P g (a + b) = laurentCoeffTail P (laurentCoeffTail P g a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [laurentCoeffTail, ih]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem laurentCoeffTail_zero (P : Place k F) (n : ℕ) : laurentCoeffTail P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (laurentCoeffTail P 0 n - _) / P.u = 0
    rw [ih, show (0 : F) = algebraMap k F 0 from (map_zero _).symm, ev_algebraMap]
    simp

private theorem laurentCoeffTail_mul_uniformizer (P : Place k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    laurentCoeffTail P (r * P.u) (n + 1) = laurentCoeffTail P r n := by
  have hu := P.uniformizer_spec
  have hlt : P.1 (r * P.u) < 1 := by
    rw [map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) (WithZero.exp_lt_one_iff.2 (by norm_num))
  have h1 : laurentCoeffTail P (r * P.u) 1 = r := by
    change (r * P.u - algebraMap k F (P.ev (r * P.u))) / P.u = r
    rw [(P.ev_eq_zero_iff_lt_one hlt.le).2 hlt, map_zero, sub_zero, mul_div_cancel_right₀ _ hu.2.2]
  rw [add_comm, laurentCoeffTail_add, h1]

private theorem laurentCoeffTail_add_distrib (P : Place k F) {a b : F} (ha : P.1 a ≤ 1)
    (hb : P.1 b ≤ 1) (n : ℕ) :
    laurentCoeffTail P (a + b) n = laurentCoeffTail P a n + laurentCoeffTail P b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (laurentCoeffTail P (a + b) n - _) / P.u =
      (laurentCoeffTail P a n - _) / P.u + (laurentCoeffTail P b n - _) / P.u
    rw [ih, P.ev_add (val_laurentCoeffTail_le_one P ha n) (val_laurentCoeffTail_le_one P hb n),
      map_add]
    ring

private theorem laurentCoeffTail_algebraMap_mul (P : Place k F) (c : k) {a : F} (ha : P.1 a ≤ 1)
    (n : ℕ) :
    laurentCoeffTail P (algebraMap k F c * a) n = algebraMap k F c * laurentCoeffTail P a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (laurentCoeffTail P (algebraMap k F c * a) n - _) / P.u =
      algebraMap k F c * ((laurentCoeffTail P a n - _) / P.u)
    rw [ih, P.ev_mul (valuation_constant_le_one P c) (val_laurentCoeffTail_le_one P ha n),
      ev_algebraMap, map_mul]
    ring

private theorem laurentCoeffTail_shift_invariant (P : Place k F) {g : F} {N : ℕ}
    (hg : P.1 (g * P.u ^ (N + 1)) ≤ 1) (j : ℕ) :
    laurentCoeffTail P (g * P.u ^ (N + j + 1)) (N + j) =
      laurentCoeffTail P (g * P.u ^ (N + 1)) N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hreg : P.1 (g * P.u ^ (N + j + 1)) ≤ 1 := by
      rw [show N + j + 1 = N + 1 + j by omega, pow_add, ← mul_assoc, map_mul, map_pow]
      exact mul_le_one' hg (pow_le_one' (val_uniformizer_le_one P) j)
    rw [show g * P.u ^ (N + (j + 1) + 1) = g * P.u ^ (N + j + 1) * P.u by ring,
      show N + (j + 1) = N + j + 1 by omega, laurentCoeffTail_mul_uniformizer P hreg, ih]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem val_mul_uniformizer_pow_ord_le_one (P : Place k F) (g : F) :
    P.1 (g * P.u ^ ((-P.ord g).toNat + 1)) ≤ 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hu := P.uniformizer_spec
  rw [← P.ord_nonneg_iff_val_le_one, P.ord_mul hg (pow_ne_zero _ hu.2.2), ← zpow_natCast,
    P.ord_zpow, hu.2.1]
  omega

private theorem uniformizerResidue_eq_ev_of_le_one (P : Place k F) {g : F} {M : ℕ}
    (hM : P.1 (g * P.u ^ (M + 1)) ≤ 1) :
    uniformizerResidue P g = P.ev (laurentCoeffTail P (g * P.u ^ (M + 1)) M) := by
  have h0 := val_mul_uniformizer_pow_ord_le_one P g
  change P.ev (laurentCoeffTail P (g * P.u ^ ((-P.ord g).toNat + 1))
    ((-P.ord g).toNat + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  rcases le_total M (-P.ord g).toNat with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, laurentCoeffTail_shift_invariant P hM j]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, laurentCoeffTail_shift_invariant P h0 j]

private theorem uniformizerResidue_eq_zero_of_val_le_one (P : Place k F) {g : F}
    (hg : P.1 g ≤ 1) : uniformizerResidue P g = 0 := by
  have hu := P.uniformizer_spec
  have hlt : P.1 (g * P.u ^ (0 + 1)) < 1 := by
    rw [zero_add, pow_one, map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hg) (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [uniformizerResidue_eq_ev_of_le_one P hlt.le]
  exact (P.ev_eq_zero_iff_lt_one hlt.le).2 hlt

-- Project 11 · P.M46908 · w484795
/-- Additivity of `residue k x P` in the integrand. -/
theorem residue_add {x : F} (_hx : isSeparatingParameter k x) (P : Place k F) (h h' : F) :
    residue k x P (h + h') = residue k x P h + residue k x P h' := by
  set D := dualDerivation k P.u x
  set M := max (-P.ord (h * D)).toNat (-P.ord (h' * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := by
    have := val_mul_uniformizer_pow_ord_le_one P (h * D)
    rw [show M + 1 = (-P.ord (h * D)).toNat + 1 + (M - (-P.ord (h * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (val_uniformizer_le_one P) _)
  have h2 : P.1 (h' * D * P.u ^ (M + 1)) ≤ 1 := by
    have := val_mul_uniformizer_pow_ord_le_one P (h' * D)
    rw [show M + 1 = (-P.ord (h' * D)).toNat + 1 + (M - (-P.ord (h' * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (val_uniformizer_le_one P) _)
  have e : (h + h') * D * P.u ^ (M + 1) = h * D * P.u ^ (M + 1) + h' * D * P.u ^ (M + 1) := by
    ring
  have h3 : P.1 ((h + h') * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e]
    exact P.1.map_add_le h1 h2
  change uniformizerResidue P ((h + h') * D) =
    uniformizerResidue P (h * D) + uniformizerResidue P (h' * D)
  rw [uniformizerResidue_eq_ev_of_le_one P h1, uniformizerResidue_eq_ev_of_le_one P h2,
    uniformizerResidue_eq_ev_of_le_one P h3, e, laurentCoeffTail_add_distrib P h1 h2,
    P.ev_add (val_laurentCoeffTail_le_one P h1 M) (val_laurentCoeffTail_le_one P h2 M)]

-- Project 11 · P.M46908 · w544606
/-- `k`-linearity of `residue k x P` under scalar multiplication. -/
theorem residue_algebraMap_mul {x : F} (_hx : isSeparatingParameter k x) (P : Place k F) (a : k)
    (h : F) : residue k x P (algebraMap k F a * h) = a * residue k x P h := by
  set D := dualDerivation k P.u x
  set M := (-P.ord (h * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := val_mul_uniformizer_pow_ord_le_one P (h * D)
  have e : algebraMap k F a * h * D * P.u ^ (M + 1) =
      algebraMap k F a * (h * D * P.u ^ (M + 1)) := by ring
  have h2 : P.1 (algebraMap k F a * h * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e, map_mul]
    exact mul_le_one' (valuation_constant_le_one P a) h1
  change uniformizerResidue P (algebraMap k F a * h * D) = a * uniformizerResidue P (h * D)
  rw [uniformizerResidue_eq_ev_of_le_one P h1, uniformizerResidue_eq_ev_of_le_one P h2, e,
    laurentCoeffTail_algebraMap_mul P a h1,
    P.ev_mul (valuation_constant_le_one P a) (val_laurentCoeffTail_le_one P h1 M), ev_algebraMap]

-- Project 11 · P.M46908 · w694222
/-- Vanishing of `residue k x P h` when `h * dualDerivation k P.u x` is integral at `P`. -/
theorem residue_eq_zero_of_val_mul_deriv_le_one {x : F} (_hx : isSeparatingParameter k x)
    (P : Place k F) {h : F} (hh : P.1 (h * dualDerivation k P.u x) ≤ 1) :
    residue k x P h = 0 :=
  uniformizerResidue_eq_zero_of_val_le_one P hh

-- Project 11 · P.M46908 · w092040
/-- Residue of `P.u ^ n dP.u` at `P` equals `1` if `n = -1` and `0` otherwise. -/
theorem residue_uniformizer_zpow (P : Place k F) (n : ℤ) :
    residue k P.u P (P.u ^ n) = if n = -1 then 1 else 0 := by
  have hu := P.uniformizer_spec
  change uniformizerResidue P (P.u ^ n * dualDerivation k P.u P.u) = _
  rw [deriv_self_of_separating (uniformizer_is_separating P), mul_one]
  rcases le_or_gt 0 n with hn | hn
  · have hne : n ≠ -1 := by omega
    simp only [hne, ↓reduceIte]
    apply uniformizerResidue_eq_zero_of_val_le_one
    rw [← P.ord_nonneg_iff_val_le_one, P.ord_zpow, hu.2.1]
    omega
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn'
  · have e : P.u ^ (-1 : ℤ) * P.u ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one, zpow_neg_one, inv_mul_cancel₀ hu.2.2]
    simp only [↓reduceIte]
    rw [uniformizerResidue_eq_ev_of_le_one (M := 0) P (by rw [e, map_one]), e]
    change P.ev 1 = 1
    rw [← map_one (algebraMap k F), ev_algebraMap]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
  have e : P.u ^ (-((m : ℤ) + 2)) * P.u ^ (m + 1 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu.2.2]
    push_cast
    rw [show -((m : ℤ) + 2) + (m + 1 + 1) = 0 by ring, zpow_zero]
  have hne : -((m : ℤ) + 2) ≠ -1 := by omega
  simp only [hne, ↓reduceIte]
  rw [uniformizerResidue_eq_ev_of_le_one (M := m + 1) P (by rw [e, map_one]), e, add_comm m 1,
    laurentCoeffTail_add]
  have h1 : laurentCoeffTail P (1 : F) 1 = 0 := by
    change ((1 : F) - algebraMap k F (P.ev 1)) / P.u = 0
    rw [← map_one (algebraMap k F), ev_algebraMap, sub_self, zero_div]
  rw [h1, laurentCoeffTail_zero, ← map_zero (algebraMap k F), ev_algebraMap]

end ResidueLinearity

-- Project 11 · P.M31810 · lines 10–119
section ResidueCalculus

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

-- Project 11 · P.M31810 · w373720
/-- Change-of-variables formula for `residue`: `Res_P(h dt) = Res_P(h (dt/dx) dx)`. -/
theorem residue_change_variable {x t : F} (hx : isSeparatingParameter k x)
    (_ht : isSeparatingParameter k t) (P : Place k F) (h : F) :
    residue k t P h = residue k x P (h * dualDerivation k x t) := by
  unfold residue
  rw [normalized_deriv_chain_rule (uniformizer_is_separating P) hx t]
  congr 1
  ring

private theorem residue_eq_uniformizer_residue {x : F} (hx : isSeparatingParameter k x)
    (P : Place k F) (h : F) :
    residue k x P h = residue k P.u P (h * dualDerivation k P.u x) :=
  residue_change_variable (uniformizer_is_separating P) hx P h

private theorem residue_uniformizer_eq_zero_of_val_le_one (P : Place k F) {g : F}
    (hg : P.1 g ≤ 1) : residue k P.u P g = 0 :=
  residue_eq_zero_of_val_mul_deriv_le_one (uniformizer_is_separating P) P (by
    rw [deriv_self_of_separating (uniformizer_is_separating P), mul_one]
    exact hg)

private theorem residue_uniformizer_algebraMap_mul_zpow (P : Place k F) (a : k) {n : ℤ}
    (hn : n ≠ -1) : residue k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [residue_algebraMap_mul (uniformizer_is_separating P), residue_uniformizer_zpow]
  simp [hn]

private theorem residue_uniformizer_deriv_of_val_mul_pow_le_one (P : Place k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → residue k P.u P (dualDerivation k P.u f) = 0 := by
  have hsep := uniformizer_is_separating P
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact residue_uniformizer_eq_zero_of_val_le_one P (uniformizer_deriv_preserves_integral P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have hinv : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [hinv, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.valuation_sub_ev_lt_one hf
        rw [← P.ord_pos_iff_val_lt_one (mul_ne_zero h0 hu0), P.ord_mul h0 hu0,
          P.uniformizer_spec.2.1] at hlt
        exact (P.ord_nonneg_iff_val_le_one _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : dualDerivation k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow,
        deriv_self_of_separating hsep, smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def,
        map_mul, map_intCast]
      ring
    rw [hfg, map_add, residue_add hsep, ih g hreg, hd,
      residue_uniformizer_algebraMap_mul_zpow P _ (by omega), add_zero]

private theorem residue_uniformizer_deriv_eq_zero (P : Place k F) (f : F) :
    residue k P.u P (dualDerivation k P.u f) = 0 := by
  refine residue_uniformizer_deriv_of_val_mul_pow_le_one P (-P.ord f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.ord_nonneg_iff_val_le_one, P.ord_mul hf (pow_ne_zero _ P.uniformizer_spec.2.2),
      ← zpow_natCast, P.ord_zpow, P.uniformizer_spec.2.1]
    omega

-- Project 11 · P.M31810 · w428978
/-- Residue of the logarithmic derivative `df / f` at `P` equals the order `P.ord f` in `k`. -/
theorem residue_log_deriv {x : F} (hx : isSeparatingParameter k x) (P : Place k F) {f : F}
    (hf : f ≠ 0) : residue k x P (dualDerivation k x f / f) = (P.ord f : k) := by
  have hsep := uniformizer_is_separating P
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  set m := P.ord f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.val_eq_exp_neg_ord hw0, hw, P.ord_mul hf (zpow_ne_zero _ hu0), P.ord_zpow,
      P.uniformizer_spec.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have hlog : dualDerivation k P.u f / f =
      dualDerivation k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, deriv_self_of_separating hsep,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [residue_eq_uniformizer_residue hx, ← mul_div_right_comm, mul_comm,
    ← normalized_deriv_chain_rule hsep hx f, hlog, residue_add hsep, residue_algebraMap_mul hsep,
    residue_uniformizer_zpow, residue_uniformizer_eq_zero_of_val_le_one P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact uniformizer_deriv_preserves_integral P hwv.le

-- Project 11 · P.M31810 · w196754
/-- Residue of an exact differential `df` at `P` vanishes. -/
theorem residue_deriv_eq_zero {x : F} (hx : isSeparatingParameter k x) (P : Place k F) (f : F) :
    residue k x P (dualDerivation k x f) = 0 := by
  rw [residue_eq_uniformizer_residue hx, mul_comm,
    ← normalized_deriv_chain_rule (uniformizer_is_separating P) hx f]
  exact residue_uniformizer_deriv_eq_zero P f

end ResidueCalculus

-- Project 11 · P.M99148 · lines 10–42
section SubfieldMorphism

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

-- Project 11 · P.M99148 · w334683
omit [IsAlgClosed k] [HasParameter k F] in
/-- Canonical function-field morphism `k⟮x⟯ → F` induced by subtype inclusion. -/
def adjoinSimpleMorphism (x : F) : FunctionFieldMorphism k k⟮x⟯ k F :=
  FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)

variable {x : F} (hx : isSeparatingParameter k x)
include hx

-- Project 11 · P.M99148 · w610369
/-- Simple transcendental intermediate field `k⟮x⟯` admits a parameter over `k`. -/
theorem hasParameter_adjoinSimple : HasParameter k k⟮x⟯ := by
  refine HasParameter.sub k⟮x⟯ fun e => hx.1 ?_
  have hmem : x ∈ (⊥ : IntermediateField k F) := e ▸ IntermediateField.mem_adjoin_simple_self k x
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  exact ha ▸ isAlgebraic_algebraMap a

-- Project 11 · P.M99148 · w012463
omit [IsAlgClosed k] [HasParameter k F] in
/-- The generator `AdjoinSimple.gen k x` is a separating parameter in `k⟮x⟯ / k`. -/
theorem isSeparatingParameter_adjoinSimple_gen :
    isSeparatingParameter k (IntermediateField.AdjoinSimple.gen k x) := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).1 ?_, ⟨fun y => ?_⟩⟩
  · rw [AdjoinSimple.algebraMap_gen]
    exact hx.1
  · have hy : y ∈ k⟮AdjoinSimple.gen k x⟯ := by
      have hmap : ((k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯)) = k⟮x⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.coe_val,
          AdjoinSimple.coe_gen]
      have : (y : F) ∈ (k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯) := by
        rw [hmap]
        exact y.2
      obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 this
      exact (Subtype.ext hzy : z = y) ▸ hz
    exact isSeparable_algebraMap (F := k⟮AdjoinSimple.gen k x⟯) ⟨y, hy⟩

end SubfieldMorphism

-- Project 11 · P.M26334 · lines 10–352
section LocalSeriesAndDerivBounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

-- Project 11 · P.M26334 · w700820
omit [IsAlgClosed k] [HasParameter k F] in
/-- Divisibility by `(X - C c) ^ e` from `Q(y - c) = exp (-1)` and `Q(p(y)) ≤ exp (-e)`. -/
theorem X_sub_C_pow_dvd_of_val_aeval_le {Q : Place k F} {y : F} {c : k}
    (hy : Q.1 (y - algebraMap k F c) = WithZero.exp (-1)) {p : k[X]} (hp : p ≠ 0) {e : ℕ}
    (he : Q.1 (aeval y p) ≤ WithZero.exp (-(e : ℤ))) : (X - C c) ^ e ∣ p := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  rw [← le_rootMultiplicity_iff hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hy1 : Q.1 y ≤ 1 := by
    rw [← sub_add_cancel y (algebraMap k F c)]
    exact Q.1.map_add_le (hy ▸ hlt.le) (valuation_constant_le_one Q c)
  have hqc : q.eval c ≠ 0 := fun h => hq (dvd_iff_isRoot.2 h)
  have hqval : Q.1 (aeval y q) = 1 := by
    obtain ⟨r, hr⟩ : X - C c ∣ q - C (q.eval c) := dvd_iff_isRoot.2 (by simp)
    have e1 : aeval y q = algebraMap k F (q.eval c) + (y - algebraMap k F c) * aeval y r := by
      have := congrArg (aeval y) hr
      simp only [map_sub, map_mul, aeval_X, aeval_C] at this
      linear_combination this
    have hc1 : Q.1 (algebraMap k F (q.eval c)) = 1 := Q.2.2 _ hqc
    have hyr : Q.1 ((y - algebraMap k F c) * aeval y r) < 1 := by
      rw [map_mul, hy]
      exact mul_lt_one_of_lt_of_le hlt (valuation_aeval_le_one Q hy1 r)
    rw [e1, Q.1.map_add_eq_of_lt_left (hc1.symm ▸ hyr), hc1]
  have hpval : Q.1 (aeval y p) = WithZero.exp (-(rootMultiplicity c p : ℤ)) := by
    conv_lhs => rw [hpq]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, hy, hqval, mul_one,
      ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [hpval, WithZero.exp_le_exp] at he
  omega

-- Project 11 · P.M26334 · w034211
omit [IsAlgClosed k] [HasParameter k F] in
/-- Sum of vanishing multiplicities at distinct residue values bounds `p.natDegree` below. -/
theorem sum_le_natDegree_of_val_aeval_le (S : Finset (Place k F)) {y : F} {c : Place k F → k}
    (hc : Set.InjOn c S) (hy : ∀ Q ∈ S, Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
    (e : Place k F → ℕ) {p : k[X]} (hp : p ≠ 0)
    (he : ∀ Q ∈ S, Q.1 (aeval y p) ≤ WithZero.exp (-(e Q : ℤ))) :
    ∑ Q ∈ S, e Q ≤ p.natDegree := by
  have hd : ∏ Q ∈ S, (X - C (c Q)) ^ e Q ∣ p :=
    Finset.prod_dvd_of_coprime (fun Q hQ Q' hQ' hne =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id
        fun h => hne (hc hQ hQ' h)).pow)
      fun Q hQ => X_sub_C_pow_dvd_of_val_aeval_le (hy Q hQ) hp (he Q hQ)
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _] at this
  simpa using this

-- Project 11 · P.M26334 · w687178
omit [IsAlgClosed k] [HasParameter k F] in
/-- Strict valuation `< 1` implies valuation `≤ exp (-1)`. -/
theorem val_le_exp_neg_one_of_lt_one (P : Place k F) {f : F} (hf : P.1 f < 1) :
    P.1 f ≤ WithZero.exp (-1) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have := (P.ord_pos_iff_val_lt_one hf0).2 hf
  rw [P.val_eq_exp_neg_ord hf0, WithZero.exp_le_exp]
  omega

-- Project 11 · P.M26334 · w289553
/-- Local Taylor truncation of `a` at order `N` in powers of a uniformizer `w`. -/
theorem exists_poly_truncation_remainder (b : Place k F) {w : F} (hw : b.ord w = 1) (N : ℕ)
    {a : F} (ha : b.1 a ≤ 1) :
    ∃ (p : k[X]) (a' : F), b.1 a' ≤ 1 ∧ a = aeval w p + w ^ N * a' := by
  induction N with
  | zero => exact ⟨0, a, ha, by simp⟩
  | succ N ih =>
    obtain ⟨p, a', ha', e⟩ := ih
    have hw0 : w ≠ 0 := fun h => by simp [h, Place.ord] at hw
    refine ⟨p + C (b.ev a') * X ^ N, (a' - algebraMap k F (b.ev a')) / w, ?_, ?_⟩
    · have h1 := val_le_exp_neg_one_of_lt_one b (b.valuation_sub_ev_lt_one ha')
      rw [map_div₀, b.val_eq_exp_neg_ord hw0, hw]
      exact div_le_one_of_le₀ h1 zero_le
    · rw [e, map_add, map_mul, aeval_C, map_pow, aeval_X, pow_succ]
      field_simp
      ring

-- Project 11 · P.M26334 · w549716
/-- Residue-reduced polynomial in `k[X]` obtained by applying `b.ev` coefficientwise. -/
def residuePoly (b : Place k F) (p : F[X]) : k[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (b.ev (p.coeff i)) * X ^ i

-- Project 11 · P.M26334 · w360812
omit [IsAlgClosed k] [HasParameter k F] in
/-- Coefficients of `residuePoly b p` up to `p.natDegree`. -/
theorem residuePoly_coeff (b : Place k F) (p : F[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    (residuePoly b p).coeff i = b.ev (p.coeff i) := by
  simp only [residuePoly, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, show i < p.natDegree + 1 by omega, ite_true]

-- Project 11 · P.M26334 · w924148
omit [IsAlgClosed k] [HasParameter k F] in
/-- Degree bound `(residuePoly b p).natDegree ≤ p.natDegree`. -/
theorem residuePoly_natDegree_le (b : Place k F) (p : F[X]) :
    (residuePoly b p).natDegree ≤ p.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)

section FiberValuation

variable {x : F} [HasParameter k k⟮x⟯]

-- Project 11 · P.M26334 · w122973
/-- Strict integrality on `k⟮x⟯` below `Q` lifts to valuation `≤ exp (-e(Q))` in `F`. -/
theorem val_coe_le_exp_neg_e (Q : Place k F) {a : k⟮x⟯}
    (ha : ((adjoinSimpleMorphism x).placeMap Q).1 a < 1) :
    Q.1 (a : F) ≤ WithZero.exp (-(adjoinSimpleMorphism x).e Q) := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have h1 := (((adjoinSimpleMorphism x).placeMap Q).ord_pos_iff_val_lt_one a0).2 ha
  have h2 := (adjoinSimpleMorphism x).ord_map Q a
  have he := (adjoinSimpleMorphism x).ramification_index_pos Q
  have hne : (adjoinSimpleMorphism x).φ a ≠ 0 := (_root_.map_ne_zero _).2 a0
  change Q.1 ((adjoinSimpleMorphism x).φ a) ≤ _
  rw [Q.val_eq_exp_neg_ord hne, WithZero.exp_le_exp, h2]
  nlinarith

-- Project 11 · P.M26334 · w591007
/-- Integrality on `k⟮x⟯` below `Q` lifts to valuation `≤ 1` in `F`. -/
theorem val_coe_le_one (Q : Place k F) {a : k⟮x⟯}
    (ha : ((adjoinSimpleMorphism x).placeMap Q).1 a ≤ 1) : Q.1 (a : F) ≤ 1 :=
  (((adjoinSimpleMorphism x).over_iff_image_eq Q _).2 rfl a).2 ha

-- Project 11 · P.M26334 · w936416
/-- Evaluation approximation between `p(y)` and `(residuePoly b p)(y)` up to `exp (-e(Q))`. -/
theorem val_aeval_sub_residuePoly_le (Q : Place k F) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((adjoinSimpleMorphism x).placeMap Q).1 (p.coeff i) ≤ 1) {y : F}
    (hy : Q.1 y ≤ 1) :
    Q.1 (aeval y p - aeval y (residuePoly ((adjoinSimpleMorphism x).placeMap Q) p)) ≤
      WithZero.exp (-(adjoinSimpleMorphism x).e Q) := by
  set b := (adjoinSimpleMorphism x).placeMap Q
  have e : aeval y p - aeval y (residuePoly b p) = ∑ i ∈ Finset.range (p.natDegree + 1),
      ((p.coeff i - algebraMap k k⟮x⟯ (b.ev (p.coeff i)) : k⟮x⟯) : F) * y ^ i := by
    rw [aeval_eq_sum_range, residuePoly, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, ← sub_mul, AddSubgroupClass.coe_sub]
    rfl
  rw [e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (val_coe_le_exp_neg_e Q (b.valuation_sub_ev_lt_one (hp i)))
    (pow_le_one' hy _)).trans_eq (mul_one _)

variable (b : Place k k⟮x⟯) {y : F} {c : Place k F → k}
  (hc : Set.InjOn c ((adjoinSimpleMorphism x).finite_preimage b).toFinset)
  (hy : ∀ Q, (adjoinSimpleMorphism x).placeMap Q = b →
    Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

-- Project 11 · P.M26334 · w084446
omit [HasParameter k F] hc in
/-- Any `y` having residue `c Q` on the fiber above `b` is integral on the fiber. -/
theorem val_le_one_on_fiber (Q : Place k F) (hQ : (adjoinSimpleMorphism x).placeMap Q = b) :
    Q.1 y ≤ 1 := by
  rw [← sub_add_cancel y (algebraMap k F (c Q))]
  refine Q.1.map_add_le ?_ (valuation_constant_le_one Q _)
  rw [hy Q hQ, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

-- Project 11 · P.M26334 · w435692
/-- Degree lower bound from fiber-wise vanishing of `p(y)` when `residuePoly b p ≠ 0`. -/
theorem degree_le_natDegree_of_residuePoly_ne_zero {p : k⟮x⟯[X]} (hp : ∀ i, b.1 (p.coeff i) ≤ 1)
    (hr : residuePoly b p ≠ 0)
    (hval : ∀ Q, (adjoinSimpleMorphism x).placeMap Q = b →
      Q.1 (aeval y p) ≤ WithZero.exp (-(adjoinSimpleMorphism x).e Q)) :
    ((adjoinSimpleMorphism (k := k) x).degree : ℤ) ≤ p.natDegree := by
  set m := adjoinSimpleMorphism (k := k) x
  set S := (m.finite_preimage b).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.placeMap Q = b := (m.finite_preimage b).mem_toFinset
  have key := sum_le_natDegree_of_val_aeval_le S hc (fun Q hQ => hy Q (hS.1 hQ))
    (fun Q => (m.e Q).toNat) hr fun Q hQ => by
      have h1 := hval Q (hS.1 hQ)
      have h2 := val_aeval_sub_residuePoly_le Q (p := p) (by rw [hS.1 hQ]; exact hp)
        (val_le_one_on_fiber b hy Q (hS.1 hQ))
      rw [hS.1 hQ] at h2
      rw [Int.toNat_of_nonneg (m.ramification_index_pos Q).le]
      have := Valuation.map_sub_le Q.1 h1 h2
      rwa [sub_sub_cancel] at this
  rw [← m.finsum_ramification_eq_degree b, finsum_fiber_eq_finset_sum]
  have h3 := residuePoly_natDegree_le b p
  calc ∑ Q ∈ S, m.e Q = ((∑ Q ∈ S, (m.e Q).toNat : ℕ) : ℤ) := by
        push_cast
        exact Finset.sum_congr rfl fun Q _ => (Int.toNat_of_nonneg (m.ramification_index_pos Q).le).symm
    _ ≤ p.natDegree := by exact_mod_cast key.trans h3

-- Project 11 · P.M26334 · w056376
/-- Low-degree polynomials with integral values on the fiber have `b`-integral coefficients. -/
theorem val_coeff_le_one_of_natDegree_lt_degree {p : k⟮x⟯[X]}
    (hdeg : (p.natDegree : ℤ) < (adjoinSimpleMorphism (k := k) x).degree)
    (hval : ∀ Q, (adjoinSimpleMorphism x).placeMap Q = b → Q.1 (aeval y p) ≤ 1) (i : ℕ) :
    b.1 (p.coeff i) ≤ 1 := by
  by_contra hi
  push Not at hi
  obtain ⟨j, hjmem, hj⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => b.1 (p.coeff i)) ⟨0, by simp⟩
  have hmax : ∀ i, b.1 (p.coeff i) ≤ b.1 (p.coeff j) := fun i => by
    by_cases h : i ≤ p.natDegree
    · exact hj i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_le
  set a := p.coeff j
  have ha1 : 1 < b.1 a := hi.trans_le (hmax i)
  have a0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at ha1
    exact not_lt_of_ge zero_le ha1
  set p' := C a⁻¹ * p
  have hp' : ∀ i, b.1 (p'.coeff i) ≤ 1 := fun i => by
    rw [coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax i) zero_le
  have hdeg' : p'.natDegree = p.natDegree := natDegree_C_mul (inv_ne_zero a0)
  have hr : residuePoly b p' ≠ 0 := by
    intro h
    have := residuePoly_coeff b p' (i := j) (by rw [hdeg']; simp at hjmem; omega)
    rw [h, coeff_zero, coeff_C_mul, inv_mul_cancel₀ a0, b.ev_eq_of_residue (a := 1) (by simp)]
      at this
    exact zero_ne_one this
  have hv' : ∀ Q, (adjoinSimpleMorphism x).placeMap Q = b →
      Q.1 (aeval y p') ≤ WithZero.exp (-(adjoinSimpleMorphism x).e Q) := fun Q hQ => by
    have hlt : ((adjoinSimpleMorphism x).placeMap Q).1 a⁻¹ < 1 := by
      rw [hQ, map_inv₀]
      exact inv_lt_one_of_one_lt₀ ha1
    rw [map_mul, aeval_C, map_mul]
    exact (mul_le_mul' (val_coe_le_exp_neg_e Q hlt) (hval Q hQ)).trans_eq (mul_one _)
  have := degree_le_natDegree_of_residuePoly_ne_zero b hc hy hp' hr hv'
  rw [hdeg'] at this
  omega

end FiberValuation

section Generator

variable {x : F} [HasParameter k k⟮x⟯] (b : Place k k⟮x⟯) {y : F} {c : Place k F → k}
  (hc : Set.InjOn c ((adjoinSimpleMorphism x).finite_preimage b).toFinset)
  (hy : ∀ Q, (adjoinSimpleMorphism x).placeMap Q = b →
    Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

-- Project 11 · P.M26334 · w567428
/-- Minimal polynomial of a fiber-separating element has `b`-integral coefficients and degree
equal to `[F : k⟮x⟯]`. -/
theorem minpoly_integral_and_natDegree_eq_degree :
    (∀ i, b.1 ((minpoly k⟮x⟯ y).coeff i) ≤ 1) ∧
      ((minpoly k⟮x⟯ y).natDegree : ℤ) = (adjoinSimpleMorphism (k := k) x).degree := by
  set m := adjoinSimpleMorphism (k := k) x
  have : FiniteDimensional k⟮x⟯ F := finite_dimensional_induced_algebra m
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  set G := minpoly k⟮x⟯ y
  have hGmonic : G.Monic := minpoly.monic hyi
  have hGpos : 0 < G.natDegree := minpoly.natDegree_pos hyi
  have hGdeg : (G.natDegree : ℤ) ≤ m.degree := by
    have h1 : G.natDegree ≤ Module.finrank k⟮x⟯ F := minpoly.natDegree_le y
    have h2 : Module.finrank k⟮x⟯ F = m.degree := finrank_induced_algebra_eq_degree m
    omega
  have hp0 : (X ^ G.natDegree - G).natDegree < G.natDegree := by
    rcases eq_or_ne (X ^ G.natDegree - G) 0 with h | h
    · rw [h, natDegree_zero]
      exact hGpos
    · rw [natDegree_lt_iff_degree_lt h]
      calc (X ^ G.natDegree - G).degree < (X ^ G.natDegree : k⟮x⟯[X]).degree :=
            degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hGmonic.ne_zero])
              (pow_ne_zero _ X_ne_zero) (by rw [leadingCoeff_X_pow, hGmonic.leadingCoeff])
        _ = G.natDegree := degree_X_pow _
  have hc0 := val_coeff_le_one_of_natDegree_lt_degree b hc hy (p := X ^ G.natDegree - G)
    (lt_of_lt_of_le (by exact_mod_cast hp0) hGdeg)
    fun Q hQ => by
      rw [map_sub, minpoly.aeval, sub_zero, map_pow, aeval_X, map_pow]
      exact pow_le_one' (val_le_one_on_fiber b hy Q hQ) _
  have hG : ∀ i, b.1 (G.coeff i) ≤ 1 := fun i => by
    have e : G.coeff i = (X ^ G.natDegree : k⟮x⟯[X]).coeff i - (X ^ G.natDegree - G).coeff i := by
      rw [coeff_sub]
      ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ (hc0 i)
    rw [coeff_X_pow]
    split_ifs <;> simp
  refine ⟨hG, le_antisymm hGdeg (degree_le_natDegree_of_residuePoly_ne_zero b hc hy hG ?_ fun Q _ => ?_)⟩
  · intro h
    have := residuePoly_coeff b G (i := G.natDegree) le_rfl
    rw [h, coeff_zero, hGmonic.coeff_natDegree, b.ev_eq_of_residue (a := 1) (by simp)] at this
    exact zero_ne_one this
  · rw [minpoly.aeval, map_zero]
    exact zero_le

-- Project 11 · P.M26334 · w573296
/-- A fiber-separating element `y` generates `F` over `k⟮x⟯`. -/
theorem adjoin_eq_top_of_distinct_uniformizers : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
  have : FiniteDimensional k⟮x⟯ F :=
    finite_dimensional_induced_algebra (adjoinSimpleMorphism (k := k) x)
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  have h1 : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank hyi, IntermediateField.finrank_top']
    have := (minpoly_integral_and_natDegree_eq_degree b hc hy).2
    have h2 : Module.finrank k⟮x⟯ F = (adjoinSimpleMorphism (k := k) x).degree :=
      finrank_induced_algebra_eq_degree (adjoinSimpleMorphism (k := k) x)
    omega)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyi.isAlgebraic, h1]
  rfl

end Generator

section Derivative

variable {x : F} [HasParameter k k⟮x⟯]

-- Project 11 · P.M26334 · w547328
/-- At a place `Q` where `w ∈ k⟮x⟯` is a local parameter below `Q`, `Q(du a) ≤ Q(du w)` for any
`a ∈ k⟮x⟯` integral below `Q`. -/
theorem val_deriv_coe_le_val_deriv_parameter {w : k⟮x⟯} (hwF : isSeparatingParameter k (w : F))
    (Q : Place k F) (hb : ((adjoinSimpleMorphism x).placeMap Q).ord w = 1) {a : k⟮x⟯}
    (ha : ((adjoinSimpleMorphism x).placeMap Q).1 a ≤ 1) :
    Q.1 (dualDerivation k Q.u (a : F)) ≤ Q.1 (dualDerivation k Q.u (w : F)) := by
  set δ := dualDerivation k Q.u
  set b := (adjoinSimpleMorphism x).placeMap Q
  have hdw0 : δ (w : F) ≠ 0 := (separating_iff_deriv_ne_zero (uniformizer_is_separating Q)).1 hwF
  obtain ⟨p, a', ha', e⟩ := exists_poly_truncation_remainder b hb (Q.ord (δ (w : F))).toNat ha
  set N := (Q.ord (δ (w : F))).toNat
  have hcoe : (a : F) = aeval (w : F) p + (w : F) ^ N * (a' : F) := by
    have := congrArg (IntermediateField.val k⟮x⟯) e
    rwa [map_add, map_mul, map_pow, ← aeval_algHom_apply] at this
  have hreg : Q.1 (a' : F) ≤ 1 := val_coe_le_one Q ha'
  have hw0 : w ≠ 0 := fun h => by simp [h, Place.ord] at hb
  have hw1 : Q.1 (w : F) ≤ WithZero.exp (-1) :=
    (val_coe_le_exp_neg_e Q ((b.ord_pos_iff_val_lt_one hw0).1 (by omega))).trans
      (WithZero.exp_le_exp.2 (by have := (adjoinSimpleMorphism x).ramification_index_pos Q; omega))
  have hwle1 : Q.1 (w : F) ≤ 1 :=
    hw1.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have hwN : Q.1 ((w : F) ^ N) ≤ Q.1 (δ (w : F)) := by
    rw [map_pow, Q.val_eq_exp_neg_ord hdw0]
    calc Q.1 (w : F) ^ N ≤ WithZero.exp (-1) ^ N := pow_le_pow_left₀ zero_le hw1 N
      _ = WithZero.exp (-(N : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
      _ ≤ WithZero.exp (-Q.ord (δ (w : F))) :=
        WithZero.exp_le_exp.2 (by have := Int.self_le_toNat (Q.ord (δ (w : F))); omega)
  have hN : Q.1 (N : F) ≤ 1 := by
    rw [← map_natCast (algebraMap k F)]
    exact valuation_constant_le_one Q _
  rw [hcoe, map_add, Derivation.leibniz, Derivation.map_aeval, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  refine Q.1.map_add_le ?_ (Q.1.map_add_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_mul' (valuation_aeval_le_one Q hwle1 _) le_rfl).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' hwN (uniformizer_deriv_preserves_integral Q hreg)).trans_eq (mul_one _)
  · rw [map_mul, map_mul, map_mul, map_pow]
    calc _ ≤ 1 * (1 * (1 * Q.1 (δ (w : F)))) :=
          mul_le_mul' hreg (mul_le_mul' hN (mul_le_mul' (pow_le_one' hwle1 _) le_rfl))
      _ = _ := by simp

-- Project 11 · P.M26334 · w722503
omit [IsAlgClosed k] [HasParameter k F] [HasParameter k k⟮x⟯] in
/-- Product rule expansion of `δ (p(y)) - p'(y) * δ y` into coefficient derivatives. -/
theorem deriv_aeval_sub_aeval_derivative_mul (δ : Derivation k F F) (p : k⟮x⟯[X]) (y : F) :
    δ (aeval y p) - aeval y (derivative p) * δ y =
      ∑ i ∈ Finset.range (p.natDegree + 1), y ^ i * δ ((p.coeff i : k⟮x⟯) : F) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, map_sum, derivative_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, map_mul (aeval y), map_mul (aeval y), aeval_C, aeval_C,
    map_pow (aeval y), aeval_X, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply,
    map_pow, aeval_X]
  ring

-- Project 11 · P.M26334 · w113943
/-- Bound on `Q(p'(y) * du y)` for a `b`-integral polynomial vanishing at `y`. -/
theorem val_aeval_derivative_mul_deriv_le {w : k⟮x⟯} (hwF : isSeparatingParameter k (w : F))
    (Q : Place k F) (hb : ((adjoinSimpleMorphism x).placeMap Q).ord w = 1) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((adjoinSimpleMorphism x).placeMap Q).1 (p.coeff i) ≤ 1) {y : F}
    (hy : Q.1 y ≤ 1) (hpy : aeval y p = 0) :
    Q.1 (aeval y (derivative p) * dualDerivation k Q.u y) ≤
      Q.1 (dualDerivation k Q.u (w : F)) := by
  have e := deriv_aeval_sub_aeval_derivative_mul (dualDerivation k Q.u) p y
  rw [hpy, map_zero, zero_sub] at e
  rw [← Valuation.map_neg, e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (pow_le_one' hy _)
    (val_deriv_coe_le_val_deriv_parameter hwF Q hb (hp i))).trans_eq (one_mul _)

end Derivative

end LocalSeriesAndDerivBounds

end MordellPlaneCurvesReading
