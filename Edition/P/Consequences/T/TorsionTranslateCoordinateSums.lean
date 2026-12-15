/- Reading edition
Computes x and y coordinates of sums with translates by a p-torsion point on short
Weierstrass curves, and evaluates rational functions at transcendental points to identify
isogeny coordinates with these sums.
-/

module
public import P.Consequences.I.IsogenyXMapDifferentialEquation
public import P.Consequences.T.TranslationInvariantFunctionDenominator

@[expose] public section

namespace ArithmeticResults

open Polynomial WeierstrassCurve
open scoped Classical

private noncomputable def xCoord2 {L : Type} [Field L] {V : WeierstrassCurve L} :
    V.toAffine.Point → L
  | .zero => 0
  | .some a _ _ => a

private noncomputable def pointY {L : Type} [Field L] {V : WeierstrassCurve L} :
    V.toAffine.Point → L
  | .zero => 0
  | .some _ b _ => b

private lemma x_add_add_x_add_neg {L : Type} [Field L] (A B a b e s : L) (hb : b ^ 2 = a ^ 3 + A * a + B)
    (hs : s ^ 2 = e ^ 3 + A * e + B) (hae : a - e ≠ 0) :
    (((b - s) / (a - e)) ^ 2 - a - e) + (((b - -s) / (a - e)) ^ 2 - a - e) =
      2 * e + 2 * ((3 * e ^ 2 + A) / (a - e) + 2 * (e ^ 3 + A * e + B) / (a - e) ^ 2) := by
  have key : (((b - s) / (a - e)) ^ 2 - a - e) + (((b - -s) / (a - e)) ^ 2 - a - e) -
      (2 * e + 2 * ((3 * e ^ 2 + A) / (a - e) + 2 * (e ^ 3 + A * e + B) / (a - e) ^ 2)) =
      (2 * (b ^ 2 - (a ^ 3 + A * a + B)) + 2 * (s ^ 2 - (e ^ 3 + A * e + B))) / (a - e) ^ 2 := by
    field_simp
    ring
  rw [hb, hs, sub_self, sub_self] at key
  simpa [sub_eq_zero] using key

private lemma y_add_add_y_add_neg {L : Type} [Field L] (A B a b e s : L) (hb : b ^ 2 = a ^ 3 + A * a + B)
    (hs : s ^ 2 = e ^ 3 + A * e + B) (hae : a - e ≠ 0) :
    -((b - s) / (a - e) * ((((b - s) / (a - e)) ^ 2 - a - e) - a) + b) +
        -((b - -s) / (a - e) * ((((b - -s) / (a - e)) ^ 2 - a - e) - a) + b) =
      2 * b * (-(3 * e ^ 2 + A) / (a - e) ^ 2 - 4 * (e ^ 3 + A * e + B) / (a - e) ^ 3) := by
  have key : -((b - s) / (a - e) * ((((b - s) / (a - e)) ^ 2 - a - e) - a) + b) +
        -((b - -s) / (a - e) * ((((b - -s) / (a - e)) ^ 2 - a - e) - a) + b) -
      2 * b * (-(3 * e ^ 2 + A) / (a - e) ^ 2 - 4 * (e ^ 3 + A * e + B) / (a - e) ^ 3) =
      (-2 * b * (b ^ 2 - (a ^ 3 + A * a + B)) - 6 * b * (s ^ 2 - (e ^ 3 + A * e + B))) /
        (a - e) ^ 3 := by
    field_simp
    ring
  rw [hb, hs, sub_self, sub_self] at key
  simpa [sub_eq_zero] using key

private noncomputable def ratFuncLift {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) : RatFunc F →ₐ[F] L :=
  RatFunc.liftAlgHom (aeval a) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    ((injective_iff_map_eq_zero (aeval (R := F) a)).mpr fun q hq => by
      by_contra h
      exact ha q h hq))

private lemma ratFuncLift_algebraMap {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) (q : F[X]) :
    ratFuncLift a ha (algebraMap F[X] (RatFunc F) q) = aeval a q := by
  rw [ratFuncLift]
  have h := RatFunc.liftAlgHom_apply_div (φ := aeval a) (hφ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((injective_iff_map_eq_zero (aeval (R := F) a)).mpr fun q hq => by
        by_contra h
        exact ha q h hq)) q 1
  simpa using h

private lemma ratFuncLift_X {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) : ratFuncLift a ha RatFunc.X = a := by
  rw [← RatFunc.algebraMap_X, ratFuncLift_algebraMap, aeval_X]

private lemma ratFuncLift_C {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) (c : F) :
    ratFuncLift a ha (RatFunc.C c) = algebraMap F L c := by
  rw [← RatFunc.algebraMap_C, ratFuncLift_algebraMap, aeval_C]

private lemma eval_eq_num_div_denom {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) (r : RatFunc F) :
    ratFuncLift a ha r = aeval a r.num / aeval a r.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, ratFuncLift_algebraMap, ratFuncLift_algebraMap]

private lemma add_coords_of_ne_x {L : Type} [Field L] {V : WeierstrassCurve L} (h1 : V.a₁ = 0)
    (h2 : V.a₂ = 0) (h3 : V.a₃ = 0) {a b e s : L} (ha : V.toAffine.Nonsingular a b)
    (he : V.toAffine.Nonsingular e s) (hae : a ≠ e) :
    xCoord2 (Affine.Point.some a b ha + Affine.Point.some e s he) =
        ((b - s) / (a - e)) ^ 2 - a - e ∧
      pointY (Affine.Point.some a b ha + Affine.Point.some e s he) =
        -((b - s) / (a - e) * ((((b - s) / (a - e)) ^ 2 - a - e) - a) + b) := by
  rw [Affine.Point.add_of_X_ne hae]
  simp only [xCoord2, pointY, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
    Affine.slope_of_X_ne hae, h1, h2, h3]
  constructor <;> ring

private lemma sum_shift_range_eq {G M : Type} [AddCommGroup G] [AddCommGroup M] (g : G → M) (R S : G)
    (p : ℕ) (hp : p • S = 0) (j : ℕ) :
    ∑ k ∈ Finset.range p, g (R + (j + k) • S) = ∑ k ∈ Finset.range p, g (R + k • S) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have hper : g (R + (j + p) • S) = g (R + (j + 0) • S) := by
      rw [add_nsmul, hp, add_zero, add_zero]
    have h1 := Finset.sum_range_succ (fun k => g (R + (j + k) • S)) p
    have h2 := Finset.sum_range_succ' (fun k => g (R + (j + k) • S)) p
    rw [hper] at h1
    have h3 : ∑ k ∈ Finset.range p, g (R + (j + 1 + k) • S) =
        ∑ k ∈ Finset.range p, g (R + (j + (k + 1)) • S) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_assoc, add_comm 1 k]
    rw [h3]
    have h4 := h1.symm.trans h2
    simp only [add_zero] at h4
    exact (add_right_cancel h4).symm

private lemma sum_Ico_reflect {M : Type} [AddCommMonoid M] (g : ℕ → M) (p : ℕ) :
    ∑ k ∈ Finset.Ico 1 p, g (p - k) = ∑ k ∈ Finset.Ico 1 p, g k := by
  refine Finset.sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    rfl

private lemma exists_coords_of_nsmul {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ}
    {T : W.toAffine.Point} (hT : addOrderOf T = p) {k : ℕ} (hk : k ∈ Finset.Ico 1 p) :
    ∃ e s, ∃ h : W.toAffine.Nonsingular e s, k • T = Affine.Point.some e s h := by
  rw [Finset.mem_Ico] at hk
  have hkTNeZero : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  cases hSmulEq16 : k • T with
  | zero => exact absurd hSmulEq16 hkTNeZero
  | some e s h => exact ⟨e, s, h, rfl⟩

private lemma baseChange_short_coeffs {F : Type} [Field F] {W : WeierstrassCurve F} (L : Type) [Field L]
    [Algebra F L] (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (W.baseChange L).a₁ = 0 ∧ (W.baseChange L).a₂ = 0 ∧ (W.baseChange L).a₃ = 0 ∧
      (W.baseChange L).a₄ = algebraMap F L W.a₄ ∧ (W.baseChange L).a₆ = algebraMap F L W.a₆ := by
  simp [WeierstrassCurve.baseChange, h₁, h₂, h₃]

private lemma short_equation_of_nonsingular2 {L : Type} [Field L] {V : WeierstrassCurve L} (h₁ : V.a₁ = 0)
    (h₂ : V.a₂ = 0) (h₃ : V.a₃ = 0) {a b : L} (h : V.toAffine.Nonsingular a b) :
    b ^ 2 = a ^ 3 + V.a₄ * a + V.a₆ := by
  have h' := (Affine.equation_iff a b).mp h.1
  rw [h₁, h₂, h₃] at h'
  linear_combination h'

private lemma eval_x_translate {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) {L : Type} [Field L] [Algebra F L] {a b : L}
    (hR : (W.baseChange L).toAffine.Nonsingular a b) (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0)
    (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
    xCoord2 (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) +
        xCoord2 (Affine.Point.some a b hR +
          (p - k) • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
      2 * algebraMap F L ((k • T).xRep 0) + 2 * ratFuncLift a ha
        (RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) / (RatFunc.X - RatFunc.C ((k • T).xRep 0)) +
          2 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
            (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2) ∧
    pointY (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) +
        pointY (Affine.Point.some a b hR +
          (p - k) • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
      2 * b * ratFuncLift a ha
        (-RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) /
            (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2 -
          4 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
            (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 3) := by
  obtain ⟨hShortAOne, hL2, hShortAThree, hShortAFour, hShortASix⟩ := baseChange_short_coeffs (W := W) L h₁ h₂ h₃
  obtain ⟨e, s, h, hk'⟩ := exists_coords_of_nsmul hT hk
  have hxk : (k • T).xRep 0 = e := by rw [hk']; simp [Affine.Point.xRep]
  have hkSmulMap : k • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
      Affine.Point.map (W' := W) (Algebra.ofId F L) (Affine.Point.some e s h) := by
    rw [← map_nsmul, hk']
  rw [Affine.Point.map_some] at hkSmulMap
  have hpT : p • Affine.Point.map (W' := W) (Algebra.ofId F L) T = 0 := by
    rw [← map_nsmul, ← hT, addOrderOf_nsmul_eq_zero, map_zero]
  have hkp : k ≤ p := by rw [Finset.mem_Ico] at hk; omega
  have hneg : (p - k) • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
      -(k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) := by
    rw [sub_nsmul _ hkp, hpT, zero_add]
  rw [hneg, hkSmulMap, Affine.Point.neg_some]
  have hae : a ≠ Algebra.ofId F L e := by
    intro hae
    apply ha (X - C e) (X_sub_C_ne_zero e)
    simp [hae]
  obtain ⟨haOneZero, haTwoZero, haThreeZero, haFourMap, haSixMap⟩ := baseChange_short_coeffs (W := W) F h₁ h₂ h₃
  have hs : s ^ 2 = e ^ 3 + W.a₄ * e + W.a₆ := by
    have := short_equation_of_nonsingular2 haOneZero haTwoZero haThreeZero h
    rw [haFourMap, haSixMap] at this
    simpa using this
  have hsL : (Algebra.ofId F L s) ^ 2 =
      (Algebra.ofId F L e) ^ 3 + algebraMap F L W.a₄ * Algebra.ofId F L e +
        algebraMap F L W.a₆ := by
    simp only [Algebra.ofId_apply]
    rw [← map_pow, hs]
    simp
  have hb := short_equation_of_nonsingular2 hShortAOne hL2 hShortAThree hR
  rw [hShortAFour, hShortASix] at hb
  have hSubNeZero : a - Algebra.ofId F L e ≠ 0 := sub_ne_zero.mpr hae
  rw [(add_coords_of_ne_x hShortAOne hL2 hShortAThree hR _ hae).1, (add_coords_of_ne_x hShortAOne hL2 hShortAThree hR _ hae).1,
    (add_coords_of_ne_x hShortAOne hL2 hShortAThree hR _ hae).2, (add_coords_of_ne_x hShortAOne hL2 hShortAThree hR _ hae).2, hxk]
  have hNegYBaseChange : (W.baseChange L).toAffine.negY (Algebra.ofId F L e) (Algebra.ofId F L s) =
      -Algebra.ofId F L s := by
    simp [Affine.negY, h₁, h₃]
  rw [hNegYBaseChange]
  have hXAddNeg := x_add_add_x_add_neg _ _ a b _ _ hb hsL hSubNeZero
  have hYAddNegSum := y_add_add_y_add_neg _ _ a b _ _ hb hsL hSubNeZero
  simp only [map_add, map_sub, map_mul, map_div₀, map_neg, map_pow, map_ofNat, ratFuncLift_C,
    ratFuncLift_X]
  simp only [Algebra.ofId_apply] at hXAddNeg hYAddNegSum ⊢
  constructor
  · linear_combination hXAddNeg
  · linear_combination hYAddNegSum

private lemma eval_isogeny_x_eq_sum {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (hp : 0 < p) {L : Type} [Field L] [Algebra F L] {a b : L}
    (hR : (W.baseChange L).toAffine.Nonsingular a b) (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) :
    ratFuncLift a ha (veluXMap W.a₄ W.a₆ p (fun k => (k • T).xRep 0)) =
        ∑ k ∈ Finset.range p,
            xCoord2 (Affine.Point.some a b hR +
              k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) -
          ∑ k ∈ Finset.Ico 1 p, algebraMap F L ((k • T).xRep 0) ∧
      b * ratFuncLift a ha (ratFuncDerivative3 (veluXMap W.a₄ W.a₆ p (fun k => (k • T).xRep 0))) =
        ∑ k ∈ Finset.range p,
          pointY (Affine.Point.some a b hR +
            k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) := by
  have hTwoNeZero : (2 : L) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap F L)).mpr (two_ne_zero : (2 : F) ≠ 0)
    rwa [map_ofNat] at h
  have hSumIdentity := eval_x_translate W p T h₁ h₂ h₃ hT hR ha
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp, Finset.sum_eq_sum_Ico_succ_bot hp]
  simp only [zero_smul, add_zero, zero_add]
  constructor
  · have hsum : ∑ k ∈ Finset.Ico 1 p,
        xCoord2 (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
        ∑ k ∈ Finset.Ico 1 p, (algebraMap F L ((k • T).xRep 0) + ratFuncLift a ha
          (RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) / (RatFunc.X - RatFunc.C ((k • T).xRep 0)) +
            2 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
              (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2)) := by
      have e1 := sum_Ico_reflect (fun k => xCoord2 (Affine.Point.some a b hR +
        k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) p
      have e2 := Finset.sum_congr rfl fun k hk => (hSumIdentity k hk).1
      rw [Finset.sum_add_distrib, e1, ← two_mul] at e2
      apply mul_left_cancel₀ hTwoNeZero
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum, Finset.sum_add_distrib, veluXMap, map_add, map_sum, ratFuncLift_X]
    simp only [xCoord2]
    ring
  · have hsum : ∑ k ∈ Finset.Ico 1 p,
        pointY (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
        ∑ k ∈ Finset.Ico 1 p, b * ratFuncLift a ha
          (-RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) /
              (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2 -
            4 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
              (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 3) := by
      have e1 := sum_Ico_reflect (fun k => pointY (Affine.Point.some a b hR +
        k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) p
      have e2 := Finset.sum_congr rfl fun k hk => (hSumIdentity k hk).2
      rw [Finset.sum_add_distrib, e1, ← two_mul] at e2
      apply mul_left_cancel₀ hTwoNeZero
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum, derivative_xMap_eq_sum, map_add, map_one, map_sum, mul_add, mul_one,
      Finset.mul_sum]
    simp only [pointY]

private lemma eval_isogeny_y_eq_sum {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (hp : 0 < p) {L : Type} [Field L] [Algebra F L] {a b : L}
    (hR : (W.baseChange L).toAffine.Nonsingular a b) (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) :
    ratFuncLift a ha (xMapDifferentialDefect W.a₄ W.a₆ p (fun k => (k • T).xRep 0)) =
      (∑ k ∈ Finset.range p,
          pointY (Affine.Point.some a b hR +
            k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) ^ 2 -
        ((∑ k ∈ Finset.range p,
            xCoord2 (Affine.Point.some a b hR +
              k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) -
          ∑ k ∈ Finset.Ico 1 p, algebraMap F L ((k • T).xRep 0)) ^ 3 +
          algebraMap F L (veluCoeffA W.a₄ p (fun k => (k • T).xRep 0)) *
            (∑ k ∈ Finset.range p, xCoord2 (Affine.Point.some a b hR +
              k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) -
              ∑ k ∈ Finset.Ico 1 p, algebraMap F L ((k • T).xRep 0)) +
          algebraMap F L (veluCoeffB W.a₄ W.a₆ p (fun k => (k • T).xRep 0))) := by
  obtain ⟨hI, hI'⟩ := eval_isogeny_x_eq_sum W p T h₁ h₂ h₃ hT hp hR ha
  obtain ⟨hShortAOne, hL2, hShortAThree, hShortAFour, hShortASix⟩ := baseChange_short_coeffs (W := W) L h₁ h₂ h₃
  have hb := short_equation_of_nonsingular2 hShortAOne hL2 hShortAThree hR
  rw [hShortAFour, hShortASix] at hb
  simp only [xMapDifferentialDefect, weierstrassCubic2, map_sub, map_add, map_mul, map_pow, ratFuncLift_X, ratFuncLift_C]
  rw [hI]
  linear_combination
    (-(ratFuncLift a ha (ratFuncDerivative3 (veluXMap W.a₄ W.a₆ p (fun k => (k • T).xRep 0)))) ^ 2) * hb +
    (b * ratFuncLift a ha (ratFuncDerivative3 (veluXMap W.a₄ W.a₆ p (fun k => (k • T).xRep 0))) +
      ∑ k ∈ Finset.range p, pointY (Affine.Point.some a b hR +
        k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) * hI'

private lemma point_some_congr_x {L : Type} [Field L] {V : WeierstrassCurve L} {x₁ x₂ y : L}
    (h : V.toAffine.Nonsingular x₁ y) (hx : x₁ = x₂) :
    ∃ h' : V.toAffine.Nonsingular x₂ y, Affine.Point.some x₁ y h = Affine.Point.some x₂ y h' := by
  subst hx
  exact ⟨h, rfl⟩

private lemma isogeny_x_translate_eq {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (j : ℕ) (hj : j ∈ Finset.Ico 1 p) (e s : F)
    (h : (W.baseChange F).toAffine.Nonsingular e s) (hQ : j • T = .some e s h)
    (L : Type) [Field L] [Algebra F L] (x y : L)
    (hxy : y ^ 2 = x ^ 3 + algebraMap F L W.a₄ * x + algebraMap F L W.a₆)
    (hx : ∀ q : F[X], q ≠ 0 → aeval x q ≠ 0)
    (hz : ∀ q : F[X], q ≠ 0 →
      aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) q ≠ 0) :
    aeval x (xMapDifferentialDefect W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).num *
        aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e)
          (xMapDifferentialDefect W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).denom =
      aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e)
          (xMapDifferentialDefect W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).num *
        aeval x (xMapDifferentialDefect W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).denom := by
  have hp : 0 < p := by rw [Finset.mem_Ico] at hj; omega
  have hjLeP : j ≤ p := by rw [Finset.mem_Ico] at hj; omega
  obtain ⟨hShortAOne, hL2, hShortAThree, hShortAFour, hShortASix⟩ := baseChange_short_coeffs (W := W) L h₁ h₂ h₃
  have hP : (W.baseChange L).toAffine.Nonsingular x y := by
    rw [Affine.nonsingular_iff, Affine.equation_iff, hShortAOne, hL2, hShortAThree, hShortAFour, hShortASix]
    refine ⟨by linear_combination hxy, Or.inl ?_⟩
    intro h0
    have hq : (3 * X ^ 2 + C W.a₄ : F[X]) ≠ 0 := by
      intro hq
      have h2 := congrArg (fun q : F[X] => q.coeff 2) hq
      simp at h2
    apply hx _ hq
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat]
    linear_combination -h0
  have hpT : p • Affine.Point.map (W' := W) (Algebra.ofId F L) T = 0 := by
    rw [← map_nsmul, ← hT, addOrderOf_nsmul_eq_zero, map_zero]
  have hjSmulMap : j • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
      Affine.Point.map (W' := W) (Algebra.ofId F L) (Affine.Point.some e s h) := by
    rw [← map_nsmul, hQ]
  rw [Affine.Point.map_some] at hjSmulMap
  have hae : x ≠ Algebra.ofId F L e := by
    intro hae
    apply hx (X - C e) (X_sub_C_ne_zero e)
    simp [hae]
  have hPQ : ∃ y', ∃ h' : (W.baseChange L).toAffine.Nonsingular
      (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) y',
      Affine.Point.some x y hP + (p - j) • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
        Affine.Point.some _ y' h' := by
    rw [sub_nsmul _ hjLeP, hpT, zero_add, hjSmulMap, Affine.Point.neg_some, Affine.Point.add_of_X_ne hae]
    refine ⟨_, point_some_congr_x _ ?_⟩
    rw [Affine.slope_of_X_ne hae]
    simp [Affine.addX, Affine.negY, h₁, h₂, h₃]
  obtain ⟨y', h', hP'⟩ := hPQ
  have hIsogenyYAtP := eval_isogeny_y_eq_sum W p T h₁ h₂ h₃ hT hp hP hx
  have E2 := eval_isogeny_y_eq_sum W p T h₁ h₂ h₃ hT hp h' hz
  have hshift : ∀ g : (W.baseChange L).toAffine.Point → L,
      ∑ k ∈ Finset.range p, g (Affine.Point.some _ y' h' +
          k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
        ∑ k ∈ Finset.range p, g (Affine.Point.some x y hP +
          k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) := by
    intro g
    rw [← hP']
    simp_rw [add_assoc, ← add_nsmul]
    exact sum_shift_range_eq g _ _ p hpT (p - j)
  rw [hshift xCoord2, hshift pointY, ← hIsogenyYAtP, eval_eq_num_div_denom, eval_eq_num_div_denom] at E2
  rw [div_eq_div_iff (hz _ (RatFunc.denom_ne_zero _)) (hx _ (RatFunc.denom_ne_zero _))] at E2
  linear_combination -E2

theorem isogeny_translate_invariance {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (j : ℕ) (hj : j ∈ Finset.Ico 1 p)
    (e s : F) (h : W.toAffine.Nonsingular e s) (hQ : j • T = .some e s h) :
    let N := (xMapDifferentialDefect W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).num
    let M := (xMapDifferentialDefect W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).denom
    ∀ (L : Type) [Field L] [Algebra F L] (x y : L),
        y ^ 2 = x ^ 3 + algebraMap F L W.a₄ * x + algebraMap F L W.a₆ →
        (∀ q : F[X], q ≠ 0 → aeval x q ≠ 0) →
        (∀ q : F[X], q ≠ 0 →
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) q ≠
            0) →
        aeval x N * aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x -
            algebraMap F L e) M =
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) N *
            aeval x M := by
  intro N M L _ _ x y hxy hx hz
  exact isogeny_x_translate_eq W p T h₁ h₂ h₃ hT j hj e s h hQ L x y hxy hx hz

end ArithmeticResults
