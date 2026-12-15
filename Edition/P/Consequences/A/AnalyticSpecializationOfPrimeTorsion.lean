/- Reading edition
Uses polynomial identities for doubling and addition to specialize analytic coordinates of
prime-order torsion points and their invariants in the families at j = 0 and 1728.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions
public import P.Consequences.S.SpecialJTorsionReduction
public import P.Consequences.A.AnalyticGermsToLaurentSeries

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve Filter Topology
open scoped Classical
open AnalyticGermToLaurent

private theorem special_j_family_short {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (specialJFamily j₀ t).a₁ = 0 ∧ (specialJFamily j₀ t).a₂ = 0 ∧ (specialJFamily j₀ t).a₃ = 0 := by
  unfold specialJFamily
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem discriminant_of_short_curve {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem c4_of_short_curve {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h₁, h₂, h₃]
  ring

private def shortTorsionInvariantExpr {R : Type} [CommRing R] (a b : R) (x : ℕ → R) (e : R) (p : ℕ) : R :=
  (-48 * a + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + 2 * a)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, (4 * (x k ^ 3 + a * x k + b))) ^ 2 * e ^ p

private theorem map_short_torsion_invariant_expr {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R) (x : ℕ → R) (e : R) (p : ℕ) :
    φ (shortTorsionInvariantExpr a b x e p) = shortTorsionInvariantExpr (φ a) (φ b) (fun k ↦ φ (x k)) (φ e) p := by
  simp [shortTorsionInvariantExpr, map_sum, map_prod, map_ofNat]

private theorem torsion_invariant_eq_short_expr {K : Type} [Field K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {p : ℕ} (hp : 1 ≤ p) (T : W.toAffine.Point) :
    torsionInvariant W p T = shortTorsionInvariantExpr W.a₄ W.a₆ (fun k ↦ (k • T).xRep 0) W.Δ⁻¹ p := by
  have hb₂ : W.b₂ = 0 := by simp [b₂, h₁, h₂]
  have hB4Eq : W.b₄ = 2 * W.a₄ := by simp [b₄, h₁, h₃]
  have hB6Eq : W.b₆ = 4 * W.a₆ := by simp [b₆, h₃]
  have hs : ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) =
      ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hb₂, hB4Eq]; ring
  have hq : ∏ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • T).xRep 0) =
      ∏ k ∈ Finset.Ico 1 p, (4 * ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆)) :=
    Finset.prod_congr rfl fun k _ ↦ by simp only [importedTwoCubic, hb₂, hB4Eq, hB6Eq]; ring
  rw [torsionInvariant, normalizedTorsionProduct, hs, hq, c4_of_short_curve h₁ h₂ h₃, shortTorsionInvariantExpr, mul_div_assoc, div_div,
    ← pow_succ, Nat.sub_add_cancel hp, div_eq_mul_inv, ← inv_pow, mul_assoc]

private def duplicationXRelation {R : Type} [CommRing R] (a b x₁ x₂ : R) : R :=
  x₂ * (4 * (x₁ ^ 3 + a * x₁ + b)) - (x₁ ^ 4 - 2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2)

private def additionXRelation {R : Type} [CommRing R] (a b u v w z : R) : R :=
  (w + z) * (u - v) ^ 2 - (2 * (u ^ 3 + v ^ 3 + a * (u + v) + 2 * b) - 2 * (u + v) * (u - v) ^ 2)

private theorem map_duplication_x_relation {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b x₁ x₂ : R) : φ (duplicationXRelation a b x₁ x₂) = duplicationXRelation (φ a) (φ b) (φ x₁) (φ x₂) := by
  simp [duplicationXRelation, map_ofNat]

private theorem map_addition_x_relation {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b u v w z : R) :
    φ (additionXRelation a b u v w z) = additionXRelation (φ a) (φ b) (φ u) (φ v) (φ w) (φ z) := by
  simp [additionXRelation, map_ofNat]

private theorem add_ne_zero_and_x_relation {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xRep 0 ≠ Q.xRep 0) :
    P + Q ≠ 0 ∧ additionXRelation W.a₄ W.a₆ (P.xRep 0) (Q.xRep 0) ((P + Q).xRep 0) ((P - Q).xRep 0) = 0 := by
  classical
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  refine ⟨by rw [Affine.Point.add_of_X_ne hx]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_of_X_ne hP' hQ' hx, Affine.Point.xRep_sub_of_X_ne hP' hQ' hx]
  have e₁ := (W.toAffine.equation_iff x₁ y₁).1 hP'.1
  have e₂ := (W.toAffine.equation_iff x₂ y₂).1 hQ'.1
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hx)
  simp only [Matrix.cons_val_zero, additionXRelation]
  rw [← add_div, div_mul_cancel₀ _ hd]
  simp only [h₁, h₂, h₃] at e₁ e₂ ⊢
  linear_combination 2 * e₁ + 2 * e₂

private theorem double_ne_zero_and_x_relation {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {x y : F}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    2 • Affine.Point.some x y h ≠ 0 ∧
      duplicationXRelation W.a₄ W.a₆ x ((2 • Affine.Point.some x y h).xRep 0) = 0 := by
  classical
  have hNonzero : y ≠ W.toAffine.negY x y := by
    simp only [Affine.negY, h₁, h₃, zero_mul, sub_zero]
    intro e
    apply hy
    have hTwoYZero : 2 * y = 0 := by linear_combination e
    exact (mul_eq_zero.1 hTwoYZero).resolve_left h2
  have e := (W.toAffine.equation_iff x y).1 h.1
  simp only [h₁, h₃, h₂] at e
  have hc : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
    simp only [b₂, b₄, b₆, h₁, h₂, h₃]
    ring
  have hc0 : 4 * (x ^ 3 + W.a₄ * x + W.a₆) ≠ 0 := by
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    refine mul_ne_zero h4 ?_
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [two_nsmul]
  refine ⟨by rw [Affine.Point.add_self_of_Y_ne hNonzero]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_self_of_Y_ne h hNonzero]
  simp only [Matrix.cons_val_zero, duplicationXRelation]
  rw [hc, div_mul_cancel₀ _ hc0]
  simp only [b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem x_rep_eq_of_eval_zero_eq {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

private theorem multiple_x_ne_of_order_bounds {F : Type} [Field F] {W : WeierstrassCurve F} {P : W.toAffine.Point}
    {p k : ℕ} (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    (k • P).xRep 0 ≠ P.xRep 0 := by
  intro h
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have hKSmulPNeZero : k • P ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  rcases (Affine.Point.xRep_eq_xRep_iff.1 (x_rep_eq_of_eval_zero_eq hKSmulPNeZero hP0 h)) with h' | h'
  · have : (k - 1) • P = 0 := by
      have : k • P = (k - 1) • P + P := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [this] at h'
      simpa using h'
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have : (k + 1) • P = 0 := by rw [succ_nsmul, h', neg_add_cancel]
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

private theorem prime_order_of_x_relations {W : WeierstrassCurve ℂ} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    (h₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime) (hFiveLeP8 : 5 ≤ p) (x : ℕ → ℂ) {y : ℂ}
    (hS : W.toAffine.Nonsingular (x 1) y) (hy : y ≠ 0)
    (hd : duplicationXRelation W.a₄ W.a₆ (x 1) (x 2) = 0)
    (hs : ∀ k ∈ Finset.Icc 2 (p - 2), additionXRelation W.a₄ W.a₆ (x k) (x 1) (x (k + 1)) (x (k - 1)) = 0)
    (hNonzero : ∀ k ∈ Finset.Icc 2 (p - 2), x k ≠ x 1) (hlast : x (p - 1) = x 1) :
    addOrderOf (Affine.Point.some _ _ hS) = p ∧
      ∀ k, 0 < k → k < p → (k • Affine.Point.some _ _ hS).xRep 0 = x k := by
  have := Fact.mk hp
  set S := Affine.Point.some _ _ hS with hSDef13
  have hS0 : S ≠ 0 := Affine.Point.some_ne_zero _
  have hXRepOne : S.xRep 0 = x 1 := by simp [hSDef13]
  have key : ∀ k, 1 ≤ k → k + 1 ≤ p - 1 → (k • S ≠ 0 ∧ (k • S).xRep 0 = x k) ∧
      ((k + 1) • S ≠ 0 ∧ ((k + 1) • S).xRep 0 = x (k + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⟨by simpa using hS0, by simp [hXRepOne]⟩, ?_⟩
      obtain ⟨hDoubleNeZero, hXRelation⟩ := double_ne_zero_and_x_relation h₁ h₂ h₃ two_ne_zero hS hy
      refine ⟨hDoubleNeZero, ?_⟩
      have e := (W.toAffine.equation_iff (x 1) y).1 hS.1
      simp only [h₁, h₂, h₃] at e
      have hc0 : 4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆) ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        intro h0
        apply hy
        have : y ^ 2 = 0 := by linear_combination e + h0
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      simp only [duplicationXRelation] at hd hXRelation
      have : ((2 • S).xRep 0 - x 2) * (4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆)) = 0 := by
        linear_combination hXRelation - hd
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right hc0
    | succ k hk ih =>
      intro hk'
      obtain ⟨⟨hKNeZero, hkx⟩, ⟨hKTen, hIndRight2⟩⟩ := ih (by omega)
      refine ⟨⟨hKTen, hIndRight2⟩, ?_⟩
      have hmem : k + 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hXRepNeBase : ((k + 1) • S).xRep 0 ≠ S.xRep 0 := by rw [hIndRight2, hXRepOne]; exact hNonzero _ hmem
      obtain ⟨hAddFormula, hsum⟩ := add_ne_zero_and_x_relation h₁ h₂ h₃ hKTen hS0 hXRepNeBase
      have hSumNeZero : (k + 1) • S + S = (k + 1 + 1) • S := (succ_nsmul S (k + 1)).symm
      have hsub : (k + 1) • S - S = k • S := by rw [succ_nsmul, add_sub_cancel_right]
      rw [hSumNeZero, hsub, hIndRight2, hXRepOne, hkx] at hsum
      rw [hSumNeZero] at hAddFormula
      refine ⟨hAddFormula, ?_⟩
      have h' := hs _ hmem
      simp only [Nat.add_sub_cancel] at h'
      simp only [additionXRelation] at hsum h'
      have hSuccSmul : (x (k + 1) - x 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (hNonzero _ hmem))
      have : (((k + 1 + 1) • S).xRep 0 - x (k + 1 + 1)) * (x (k + 1) - x 1) ^ 2 = 0 := by
        linear_combination hsum - h'
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right hSuccSmul
  have hDiffSqNeZero : ∀ k, 0 < k → k < p → k • S ≠ 0 ∧ (k • S).xRep 0 = x k := by
    intro k hk hkp
    by_cases hKUpper7 : k + 1 ≤ p - 1
    · exact (key k hk hKUpper7).1
    · have h := (key (p - 2) (by omega) (by omega)).2
      have hk' : p - 2 + 1 = k := by omega
      rw [hk'] at h
      exact h
  refine ⟨?_, fun k hk hkp ↦ (hDiffSqNeZero k hk hkp).2⟩
  obtain ⟨hAllMultiples, hXRepSpec⟩ := hDiffSqNeZero (p - 1) (by omega) (by omega)
  have hxr : ((p - 1) • S).xRep = S.xRep :=
    x_rep_eq_of_eval_zero_eq hAllMultiples hS0 (by rw [hXRepSpec, hlast, hXRepOne])
  have hsplit : (p - 1) • S = (p - 2) • S + S := by
    rw [← succ_nsmul]
    congr 1
    omega
  have hpS : p • S = 0 := by
    rcases Affine.Point.xRep_eq_xRep_iff.1 hxr with h | h
    · exfalso
      rw [hsplit, add_eq_right] at h
      exact (hDiffSqNeZero (p - 2) (by omega) (by omega)).1 h
    · have : p • S = (p - 1) • S + S := by
        rw [← succ_nsmul]
        congr 1
        omega
      rw [this, h, neg_add_cancel]
  exact addOrderOf_eq_prime hpS hS0

private noncomputable def analyticSpecialJA4 (j₀ : ℤ) : analyticAtZeroRing :=
  if j₀ = 1728 then -27 else -27 * identityGerm

private noncomputable def analyticSpecialJA6 (j₀ : ℤ) : analyticAtZeroRing :=
  if j₀ = 1728 then -54 * identityGerm else -54

private theorem eval_analytic_parameter (t : ℂ) : evalAt2 t identityGerm = t := rfl

private theorem eval_analytic_special_j_a4 (j₀ : ℤ) (t : ℂ) :
    evalAt2 t (analyticSpecialJA4 j₀) = (specialJFamily j₀ t).a₄ := by
  unfold analyticSpecialJA4 specialJFamily
  split_ifs <;> simp [eval_analytic_parameter, map_ofNat]

private theorem eval_analytic_special_j_a6 (j₀ : ℤ) (t : ℂ) :
    evalAt2 t (analyticSpecialJA6 j₀) = (specialJFamily j₀ t).a₆ := by
  unfold analyticSpecialJA6 specialJFamily
  split_ifs <;> simp [eval_analytic_parameter, map_ofNat]

private theorem laurent_analytic_special_j_a4 (j₀ : ℤ) :
    toLaurentSeries2 (analyticSpecialJA4 j₀) = (specialJLaurentCurve ℂ j₀).a₄ := by
  unfold analyticSpecialJA4 specialJLaurentCurve specialJFamily
  split_ifs <;> simp [toLaurent_identityGerm, map_ofNat]

private theorem laurent_analytic_special_j_a6 (j₀ : ℤ) :
    toLaurentSeries2 (analyticSpecialJA6 j₀) = (specialJLaurentCurve ℂ j₀).a₆ := by
  unfold analyticSpecialJA6 specialJLaurentCurve specialJFamily
  split_ifs <;> simp [toLaurent_identityGerm, map_ofNat]

private noncomputable def analyticMultipleX (f : ℕ → ℂ → ℂ) (p : ℕ)
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) (k : ℕ) : analyticAtZeroRing :=
  ⟨if 0 < k ∧ k < p then f k else 0, by
    show AnalyticAt ℂ _ 0
    split_ifs with h
    exacts [hf k h.1 h.2, analyticAt_const]⟩

private theorem eval_analytic_multiple_x {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) (t : ℂ) :
    evalAt2 t (analyticMultipleX f p hf k) = f k t := by
  show (if 0 < k ∧ k < p then f k else 0) t = f k t
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem laurent_analytic_multiple_x {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) :
    toLaurentSeries2 (analyticMultipleX f p hf k) = HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 (f k)) := by
  show HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 (if 0 < k ∧ k < p then f k else 0)) = _
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem short_torsion_invariant_expr_congr {R : Type} [CommRing R] (a b e : R) {x x' : ℕ → R} {p : ℕ}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = x' k) :
    shortTorsionInvariantExpr a b x e p = shortTorsionInvariantExpr a b x' e p := by
  unfold shortTorsionInvariantExpr
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [h k hk], Finset.prod_congr rfl fun k hk ↦ by rw [h k hk]]

private theorem y_ne_zero_of_order_ge_three {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {x y : F} (h : W.toAffine.Nonsingular x y) {p : ℕ}
    (hP : addOrderOf (Affine.Point.some x y h) = p) (hp : 3 ≤ p) : y ≠ 0 := by
  intro hy0
  have hneg : y = W.toAffine.negY x y := by simp [Affine.negY, h₁, h₃, hy0]
  have h2 : 2 • Affine.Point.some x y h = 0 := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hneg]
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hP] at hd
  have := Nat.le_of_dvd two_pos hd
  omega

private theorem duplication_relation_of_order {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    duplicationXRelation W.a₄ W.a₆ (P.xRep 0) ((2 • P).xRep 0) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have := (double_ne_zero_and_x_relation h₁ h₂ h₃ h2 h (y_ne_zero_of_order_ge_three h₁ h₃ h hP hp)).2
    simpa only [Affine.Point.xRep_some, Matrix.cons_val_zero] using this

private theorem short_cubic_ne_zero_of_order {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    P.xRep 0 ^ 3 + W.a₄ * P.xRep 0 + W.a₆ ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have hy := y_ne_zero_of_order_ge_three h₁ h₃ h hP hp
    have e := (W.toAffine.equation_iff x y).1 h.1
    simp only [h₁, h₂, h₃] at e
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff two_ne_zero |>.1 this

private theorem addition_relation_of_multiples {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point} {p k : ℕ}
    (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    additionXRelation W.a₄ W.a₆ ((k • P).xRep 0) (P.xRep 0) (((k + 1) • P).xRep 0)
      (((k - 1) • P).xRep 0) = 0 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have hKSmulPNeZero : k • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h := (add_ne_zero_and_x_relation h₁ h₂ h₃ hKSmulPNeZero hP0 (multiple_x_ne_of_order_bounds hP hk hkp)).2
  have hs : k • P = (k - 1) • P + P := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  rw [← succ_nsmul] at h
  rwa [show k • P - P = (k - 1) • P by rw [hs, add_sub_cancel_right]] at h

private theorem order_sub_one_multiple_x_eq {F : Type} [Field F] {W : WeierstrassCurve F}
    {P : W.toAffine.Point} {p : ℕ} (hP : addOrderOf P = p) (hp : 1 ≤ p) :
    ((p - 1) • P).xRep 0 = P.xRep 0 := by
  have h : (p - 1) • P + P = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, ← hP, addOrderOf_nsmul_eq_zero]
  rw [eq_neg_of_add_eq_zero_left h, Affine.Point.xRep_neg]

theorem specialize_analytic_prime_torsion : AnalyticTorsionFamilyExists := by
  intro j₀ p T f hTorsion hp hFiveLeP8 hT hf
  have hAnalytic : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0 := fun k h1 h2 ↦ (hf k h1 h2).1
  set X := analyticMultipleX f p hAnalytic with hLiftEq
  set A := analyticSpecialJA4 j₀ with hADef
  set B := analyticSpecialJA6 j₀ with hBDef
  set D : analyticAtZeroRing := -16 * (4 * A ^ 3 + 27 * B ^ 2) with hDDef
  have hsL := special_j_family_short j₀ (HahnSeries.single 1 1 : LaurentSeries ℂ)
  have hs := fun t : ℂ ↦ special_j_family_short j₀ t
  have hEvalA : ∀ t, evalAt2 t A = (specialJFamily j₀ t).a₄ := eval_analytic_special_j_a4 j₀
  have hBt : ∀ t, evalAt2 t B = (specialJFamily j₀ t).a₆ := eval_analytic_special_j_a6 j₀
  have hEvalD : ∀ t, evalAt2 t D = (specialJFamily j₀ t).Δ := by
    intro t
    rw [discriminant_of_short_curve (hs t).1 (hs t).2.1 (hs t).2.2, ← hEvalA, ← hBt]
    simp [hDDef, map_ofNat]
  have hD0 : evalAt2 0 D ≠ 0 := by
    rw [hEvalD, discriminant_of_short_curve (hs 0).1 (hs 0).2.1 (hs 0).2.2]
    rcases hTorsion with h | h <;> simp [h, specialJFamily]
  set E := pointwiseInv D hD0 with hEDef26
  have hSeriesX : ∀ k, 0 < k → k < p → toLaurentSeries2 (X k) = (k • T).xRep 0 := fun k h1 h2 ↦ by
    rw [hLiftEq, laurent_analytic_multiple_x hAnalytic h1 h2, (hf k h1 h2).2]
  have hEvalXk : ∀ k, 0 < k → k < p → ∀ t, evalAt2 t (X k) = f k t := fun k h1 h2 t ↦
    eval_analytic_multiple_x hAnalytic h1 h2 t
  have hSeriesA : toLaurentSeries2 A = (specialJLaurentCurve ℂ j₀).a₄ := laurent_analytic_special_j_a4 j₀
  have hSeriesB : toLaurentSeries2 B = (specialJLaurentCurve ℂ j₀).a₆ := laurent_analytic_special_j_a6 j₀
  have hDL : toLaurentSeries2 D = (specialJLaurentCurve ℂ j₀).Δ := by
    rw [discriminant_of_short_curve hsL.1 hsL.2.1 hsL.2.2]
    simp [hDDef, hSeriesA, hSeriesB, map_ofNat]
  have hSeriesE : toLaurentSeries2 E = (specialJLaurentCurve ℂ j₀).Δ⁻¹ := by rw [hEDef26, toLaurent_pointwiseInv, hDL]
  have hp1 : 0 < 1 := one_pos
  have hOneLtP : 1 < p := by omega
  have hXRepSeries : T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 (f 1)) := by
    have := (hf 1 hp1 hOneLtP).2
    rwa [one_nsmul] at this
  obtain ⟨T₀, hT₀, hTZeroSpec⟩ := special_j_torsion_specialization ℂ j₀ p T (taylorSeries2 (f 1)) hp hFiveLeP8 hT hXRepSeries
  have hx0 : ∀ k, 0 < k → k < p → (k • T₀).xRep 0 = f k 0 := by
    intro k h1 h2
    obtain ⟨x, hx, hc⟩ := hTZeroSpec k h1 h2
    rw [(hf k h1 h2).2] at hx
    rw [← hc, ← HahnSeries.ofPowerSeries_injective hx, constant_coeff_taylor_series3]
  have hL2 : (2 : LaurentSeries ℂ) ≠ 0 := by
    have h := (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := ℂ)) HahnSeries.C_injective).2
      (two_ne_zero : (2 : ℂ) ≠ 0)
    rwa [map_ofNat] at h
  have hRelVanish : ∀ᶠ t in 𝓝 (0 : ℂ), evalAt2 t (duplicationXRelation A B (X 1) (X 2)) = 0 := by
    refine eventually_eval_zero_of_toLaurent_zero ?_
    rw [map_duplication_x_relation, hSeriesA, hSeriesB, hSeriesX 1 hp1 hOneLtP, hSeriesX 2 two_pos (by omega), one_nsmul]
    exact duplication_relation_of_order hsL.1 hsL.2.1 hsL.2.2 hL2 hT (by omega)
  have hsG : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2),
      evalAt2 t (additionXRelation A B (X k) (X 1) (X (k + 1)) (X (k - 1))) = 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ eventually_eval_zero_of_toLaurent_zero ?_
    obtain ⟨hKLower15, hKUpper7⟩ := Finset.mem_Icc.1 hk
    rw [map_addition_x_relation, hSeriesA, hSeriesB, hSeriesX k (by omega) (by omega), hSeriesX 1 hp1 hOneLtP,
      hSeriesX (k + 1) (by omega) (by omega), hSeriesX (k - 1) (by omega) (by omega), one_nsmul]
    exact addition_relation_of_multiples hsL.1 hsL.2.1 hsL.2.2 hT hKLower15 (by omega)
  have hEndpointEq : ∀ᶠ t in 𝓝 (0 : ℂ), evalAt2 t (X (p - 1) - X 1) = 0 := by
    refine eventually_eval_zero_of_toLaurent_zero ?_
    rw [map_sub, hSeriesX (p - 1) (by omega) (by omega), hSeriesX 1 hp1 hOneLtP, one_nsmul,
      order_sub_one_multiple_x_eq hT (by omega), sub_self]
  have hEventuallyNonzero : ∀ g : analyticAtZeroRing, evalAt2 0 g ≠ 0 → ∀ᶠ t in 𝓝 (0 : ℂ), evalAt2 t g ≠ 0 :=
    fun g hg ↦ (analyticAt_of_mem2 g).continuousAt.eventually_ne hg
  have hMiddleNeZero : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2), evalAt2 t (X k - X 1) ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ hEventuallyNonzero _ ?_
    obtain ⟨hKLower15, hKUpper7⟩ := Finset.mem_Icc.1 hk
    rw [map_sub, hEvalXk k (by omega) (by omega), hEvalXk 1 hp1 hOneLtP, ← hx0 k (by omega) (by omega),
      ← hx0 1 hp1 hOneLtP, one_nsmul, sub_ne_zero]
    exact multiple_x_ne_of_order_bounds hT₀ hKLower15 (by omega)
  have hCubicNeZero : ∀ᶠ t in 𝓝 (0 : ℂ), evalAt2 t (X 1 ^ 3 + A * X 1 + B) ≠ 0 := by
    refine hEventuallyNonzero _ ?_
    have hs0 := hs 0
    simp only [map_add, map_mul, map_pow, hEvalXk 1 hp1 hOneLtP, hEvalA, hBt, ← hx0 1 hp1 hOneLtP, one_nsmul]
    exact short_cubic_ne_zero_of_order hs0.1 hs0.2.1 hs0.2.2 hT₀ (by omega)
  have hDeltaNeZero : ∀ᶠ t in 𝓝 (0 : ℂ), evalAt2 t D ≠ 0 := hEventuallyNonzero D hD0
  let y : ℂ → ℂ := fun t ↦ Classical.choose
    (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (specialJFamily j₀ t).a₄ * f 1 t + (specialJFamily j₀ t).a₆))
  have hy : ∀ t, f 1 t ^ 3 + (specialJFamily j₀ t).a₄ * f 1 t + (specialJFamily j₀ t).a₆ = y t * y t :=
    fun t ↦ Classical.choose_spec
      (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (specialJFamily j₀ t).a₄ * f 1 t + (specialJFamily j₀ t).a₆))
  let S : (t : ℂ) → (specialJFamily j₀ t).toAffine.Point := fun t ↦
    if h : (specialJFamily j₀ t).toAffine.Nonsingular (f 1 t) (y t) then Affine.Point.some _ _ h else 0
  set J : analyticAtZeroRing := (-48 * A) ^ 3 * E with hJDef2
  have hJFamilyEq : (fun t : ℂ ↦ jInv2 (specialJFamily j₀ t)) = (J : ℂ → ℂ) := by
    funext t
    show _ = evalAt2 t J
    rw [jInv2, c4_of_short_curve (hs t).1 (hs t).2.1 (hs t).2.2, div_eq_mul_inv, hJDef2, map_mul, map_pow,
      map_mul, hEDef26, evalAt_pointwiseInv, hEvalD, hEvalA]
    simp [map_ofNat]
  refine ⟨(shortTorsionInvariantExpr A B X E p : analyticAtZeroRing), S, analyticAt_of_mem2 _, ?_, ?_, ?_, ?_,
    ?_⟩
  · show toLaurentSeries2 _ = _
    rw [map_short_torsion_invariant_expr, hSeriesA, hSeriesB, hSeriesE, torsion_invariant_eq_short_expr hsL.1 hsL.2.1 hsL.2.2 (by omega) T]
    refine short_torsion_invariant_expr_congr _ _ _ fun k hk ↦ ?_
    obtain ⟨hKLower15, hKUpper7⟩ := Finset.mem_Ico.1 hk
    exact hSeriesX k (by omega) hKUpper7
  · rw [hJFamilyEq]
    exact analyticAt_of_mem2 J
  · rw [hJFamilyEq]
    show toLaurentSeries2 J = _
    rw [hJDef2, map_mul, map_pow, map_mul, hSeriesE, hSeriesA, jInv2, c4_of_short_curve hsL.1 hsL.2.1 hsL.2.2,
      div_eq_mul_inv]
    simp [map_ofNat]
  · filter_upwards [nhdsWithin_le_nhds hDeltaNeZero, self_mem_nhdsWithin] with t hΔ ht
    rw [hEvalD] at hΔ
    have hTNeZero : t ≠ 0 := ht
    intro h
    rw [jInv2, div_eq_iff hΔ, c4_of_short_curve (hs t).1 (hs t).2.1 (hs t).2.2,
      discriminant_of_short_curve (hs t).1 (hs t).2.1 (hs t).2.2] at h
    rcases hTorsion with hj | hj <;> simp [hj, specialJFamily] at h
    · exact hTNeZero h
    · exact hTNeZero (pow_eq_zero_iff two_ne_zero |>.1
        (by linear_combination (1 / 2176782336 : ℂ) * h))
  · filter_upwards [hRelVanish, hsG, hEndpointEq, hMiddleNeZero, hCubicNeZero, hDeltaNeZero] with t h1 h2 h3 h4 h5 h6
    rw [map_duplication_x_relation, hEvalA, hBt, hEvalXk 1 hp1 hOneLtP, hEvalXk 2 two_pos (by omega)] at h1
    have h2' : ∀ k ∈ Finset.Icc 2 (p - 2), additionXRelation (specialJFamily j₀ t).a₄ (specialJFamily j₀ t).a₆
        (f k t) (f 1 t) (f (k + 1) t) (f (k - 1) t) = 0 := fun k hk ↦ by
      obtain ⟨hKLower15, hKUpper7⟩ := Finset.mem_Icc.1 hk
      have := h2 k hk
      rwa [map_addition_x_relation, hEvalA, hBt, hEvalXk k (by omega) (by omega), hEvalXk 1 hp1 hOneLtP,
        hEvalXk (k + 1) (by omega) (by omega), hEvalXk (k - 1) (by omega) (by omega)] at this
    rw [map_sub, hEvalXk (p - 1) (by omega) (by omega), hEvalXk 1 hp1 hOneLtP, sub_eq_zero] at h3
    have hDistinct : ∀ k ∈ Finset.Icc 2 (p - 2), f k t ≠ f 1 t := fun k hk ↦ by
      obtain ⟨hKLower15, hKUpper7⟩ := Finset.mem_Icc.1 hk
      have := h4 k hk
      rwa [map_sub, hEvalXk k (by omega) (by omega), hEvalXk 1 hp1 hOneLtP, sub_ne_zero] at this
    rw [map_add, map_add, map_mul, map_pow, hEvalXk 1 hp1 hOneLtP, hEvalA, hBt] at h5
    rw [hEvalD] at h6
    have hYNeZero : y t ≠ 0 := by
      intro h0
      apply h5
      rw [hy t, h0, mul_zero]
    have hns : (specialJFamily j₀ t).toAffine.Nonsingular (f 1 t) (y t) := by
      refine ((specialJFamily j₀ t).toAffine.equation_iff_nonsingular_of_Δ_ne_zero h6).1 ?_
      rw [Affine.equation_iff]
      simp only [(hs t).1, (hs t).2.1, (hs t).2.2]
      linear_combination (-1 : ℂ) * hy t
    have hSt : S t = Affine.Point.some _ _ hns := by simp [S, hns]
    obtain ⟨hSumRel, hmul⟩ := prime_order_of_x_relations (hs t).1 (hs t).2.1 (hs t).2.2 hp hFiveLeP8
      (fun k ↦ f k t) hns hYNeZero h1 h2' hDistinct h3
    rw [hSt]
    refine ⟨hSumRel, ?_, hmul⟩
    show evalAt2 t (shortTorsionInvariantExpr A B X E p) = _
    rw [map_short_torsion_invariant_expr, torsion_invariant_eq_short_expr (hs t).1 (hs t).2.1 (hs t).2.2 (by omega), hEDef26,
      evalAt_pointwiseInv, hEvalD, hEvalA, hBt]
    refine short_torsion_invariant_expr_congr _ _ _ fun k hk ↦ ?_
    obtain ⟨hKLower15, hKUpper7⟩ := Finset.mem_Ico.1 hk
    rw [hEvalXk k (by omega) hKUpper7, hmul k (by omega) hKUpper7]

end ArithmeticResults
