import MordellPlaneCurves.RiemannRochBaseA
import MordellPlaneCurves.RiemannRochBaseB

/-!
# Residue theorem, canonical differential divisor, and Riemann–Roch dimension

Standalone translation of project 11 Riemann–Roch assembly modules:
- `P.M06280` (lines 1–237): valuation bound for `cartierOp` and invariance of `residue` under
  the Cartier operator (`residue_cartierOp_pow`)
- `P.M39444` (lines 1–91): residues of powers `(x - c)⁻¹ ^ n` and `x ^ n`
- `P.M38772` (lines 1–170): local-to-global trace formula for residues over `k⟮x⟯`
- `P.M53637` (lines 1–112): global fiberwise residue trace formula for `k⟮x⟯ → F`
- `P.M73064` (lines 1–214): global residue theorem `∑ᶠ P, residue k x P h = 0`
- `P.M72921` (lines 1–90): existence of an adele differential with divisor `differentialDivisor k x`
- `P.M10038` (lines 1–44): `differentialDivisor k x` is canonical and Riemann–Roch dimension of
  pluricanonical spaces `pluricanonicalSpace k x n`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open _root_.MordellPlaneCurvesReading.FunctionField IntermediateField Polynomial
open scoped WithZero

-- Project 11 · P.M06280 · lines 11–237
section CartierValuationAndResidue

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private theorem eq_sum_cartierCoeffs (hx : isSeparatingParameter k x) (h : F) :
    h = ∑ i : Fin p, cartierCoeffs p x h i ^ p * x ^ (i : ℕ) := by
  have hu := existsUnique_p_expansion p hx h
  rw [cartierCoeffs, dite_eq_left hu]
  exact hu.exists.choose_spec

private theorem prime_mul_add_eq_neg_one_iff {m : ℤ} {i : ℕ} (hi : i < p) :
    (p : ℤ) * m + i = -1 ↔ m = -1 ∧ i = p - 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  constructor
  · intro h
    have hm : m = -1 := by
      rcases lt_trichotomy m (-1) with hm | hm | hm
      · have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      · exact hm
      · have : (p : ℤ) * 0 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    subst hm
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast [Nat.cast_sub hp]
    ring

omit [IsAlgClosed k] [HasParameter k F] [CharP F p] in
private theorem ord_le_of_pExpansion (P : Place k F) {u : F} (hu : P.ord u = 1) (c : Fin p → F)
    {g : F} (hg : g = ∑ i : Fin p, c i ^ p * u ^ (i : ℕ)) (j : Fin p) (hj : c j ≠ 0) :
    P.ord g ≤ p * P.ord (c j) + (j : ℕ) := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [Place.ord] at hu
  set a : Fin p → F := fun i => c i ^ p * u ^ (i : ℕ) with ha
  have hord : ∀ i, c i ≠ 0 → P.ord (a i) = p * P.ord (c i) + (i : ℕ) := fun i hi => by
    rw [ha, P.ord_mul (pow_ne_zero _ hi) (pow_ne_zero _ u0), ← zpow_natCast (c i),
      ← zpow_natCast u, P.ord_zpow, P.ord_zpow, hu, mul_one]
  have hne : ∀ i, c i ≠ 0 → a i ≠ 0 := fun i hi =>
    mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ u0)
  have : Nonempty (Fin p) := ⟨j⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => P.1 (a i))
    Finset.univ_nonempty
  have hj0 : P.1 (a j) ≠ 0 := (_root_.map_ne_zero _).2 (hne j hj)
  have hi₀ : a i₀ ≠ 0 := by
    intro e
    have := hmax j (Finset.mem_univ _)
    rw [e, map_zero] at this
    exact hj0 (le_antisymm this zero_le)
  have hc₀ : c i₀ ≠ 0 := by
    intro e
    exact hi₀ (by simp [ha, e, (Fact.out : p.Prime).ne_zero])
  have hlt : ∀ i ∈ Finset.univ.erase i₀, P.1 (a i) < P.1 (a i₀) := by
    intro i hi
    have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hci : c i = 0
    · rw [show a i = 0 by simp [ha, hci, (Fact.out : p.Prime).ne_zero], map_zero]
      exact zero_lt_iff.2 ((_root_.map_ne_zero _).2 hi₀)
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) fun e => hne_i ?_
    have e' : P.ord (a i) = P.ord (a i₀) := by rw [Place.ord, Place.ord, e]
    rw [hord i hci, hord i₀ hc₀] at e'
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hi₀' : ((i₀ : ℕ) : ℤ) < p := by exact_mod_cast i₀.2
    have key : ((i : ℕ) : ℤ) - (i₀ : ℕ) = p * (P.ord (c i₀) - P.ord (c i)) := by linarith
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy (P.ord (c i₀) - P.ord (c i)) 0 with hm | hm | hm
    · have : (p : ℤ) * (P.ord (c i₀) - P.ord (c i)) ≤ p * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i : ℕ) := by positivity
      linarith
    · rw [hm, mul_zero, sub_eq_zero] at key
      exact Fin.ext (by exact_mod_cast key)
    · have : (p : ℤ) * 1 ≤ p * (P.ord (c i₀) - P.ord (c i)) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i₀ : ℕ) := by positivity
      linarith
  have hg' : P.1 g = P.1 (a i₀) := by
    rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact P.1.map_add_eq_of_lt_left (P.1.map_sum_lt ((_root_.map_ne_zero _).2 hi₀) hlt)
  have hle : P.1 (a j) ≤ P.1 (a i₀) := hmax j (Finset.mem_univ _)
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, map_zero] at hg'
    exact (_root_.map_ne_zero _).2 hi₀ hg'.symm
  rw [P.val_eq_exp_neg_ord (hne j hj), P.val_eq_exp_neg_ord hi₀, WithZero.exp_le_exp,
    neg_le_neg_iff] at hle
  have : P.ord g = P.ord (a i₀) := by rw [Place.ord, Place.ord, hg']
  rw [this, ← hord j hj]
  exact hle

private theorem ord_le_cartierOp (P : Place k F) {g : F} (hc : cartierOp p P.u g ≠ 0) :
    P.ord g ≤ p * P.ord (cartierOp p P.u g) + (p - 1 : ℕ) :=
  ord_le_of_pExpansion p P P.uniformizer_spec.2.1 _ (eq_sum_cartierCoeffs p (uniformizer_is_separating P) g)
    ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ hc

-- Project 11 · P.M06280 · w941509
/-- Valuation shift bound for the Cartier operator relative to `differentialOrder`. -/
theorem ord_cartierOp_add_differentialOrder_ge (hx : isSeparatingParameter k x) (P : Place k F)
    {h : F} (hh : h ≠ 0) (hc : cartierOp p x h ≠ 0) :
    (P.ord h + differentialOrder k x P) / (p : ℤ) ≤
      P.ord (cartierOp p x h) + differentialOrder k x P := by
  have hu := uniformizer_is_separating (k := k) P
  have hd : dualDerivation k P.u x ≠ 0 := (separating_iff_deriv_ne_zero hu).1 hx
  have hmul := cartierOp_mul_deriv p hu hx h
  have hc' : cartierOp p P.u (h * dualDerivation k P.u x) ≠ 0 := by
    rw [hmul]
    exact mul_ne_zero hc hd
  have key := ord_le_cartierOp p P hc'
  rw [hmul, P.ord_mul hc hd, P.ord_mul hh hd] at key
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hp] at key
  rw [differentialOrder, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp0]
  nlinarith

private theorem residue_sum (P : Place k F) {ι : Type} (s : Finset ι) (f : ι → F) :
    residue k P.u P (∑ i ∈ s, f i) = ∑ i ∈ s, residue k P.u P (f i) := by
  classical
  have hu := uniformizer_is_separating (k := k) P
  refine Finset.induction_on s (by simpa using residue_algebraMap_mul hu P 0 0) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, residue_add hu P, ih, Finset.sum_insert ha]

private theorem residue_sum_zpow_add (P : Place k F) (s : Finset ℕ) (a : ℕ → k) (e : ℕ → ℤ)
    {r : F} (hr : P.1 r ≤ 1) :
    residue k P.u P (∑ j ∈ s, algebraMap k F (a j) * P.u ^ e j + r) =
      ∑ j ∈ s, a j * if e j = -1 then 1 else 0 := by
  have hu := uniformizer_is_separating (k := k) P
  rw [residue_add hu P, residue_sum P,
    residue_eq_zero_of_val_mul_deriv_le_one hu P (by rwa [deriv_self_of_separating hu, mul_one]),
    add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residue_algebraMap_mul hu P, residue_uniformizer_zpow]

private theorem exists_power_series_truncation (P : Place k F) {f : F} (hf : P.1 f ≤ 1) (n : ℕ) :
    ∃ (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      f = ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j + P.u ^ n * r := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, r, hr, hfr⟩ := ih
    obtain ⟨b, g, hg, hdecomp⟩ := exists_residue_add_uniformizer_mul P hr
    refine ⟨fun j => if j < n then a j else b, g, hg, ?_⟩
    have hs : ∑ j ∈ Finset.range n, algebraMap k F (if j < n then a j else b) * P.u ^ j =
        ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    show f = ∑ j ∈ Finset.range (n + 1), algebraMap k F (if j < n then a j else b) * P.u ^ j +
      P.u ^ (n + 1) * g
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), hs, hfr, hdecomp]
    ring

private theorem exists_laurent_truncation (P : Place k F) (c : F) :
    ∃ (N : ℕ) (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      c = ∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r := by
  have u0 := P.uniformizer_spec.2.2
  have hf : P.1 (c * P.u ^ (-P.ord c).toNat) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← P.ord_nonneg_iff_val_le_one, P.ord_mul hc (pow_ne_zero _ u0), ← zpow_natCast, P.ord_zpow,
      P.uniformizer_spec.2.1]
    omega
  obtain ⟨a, r, hr, he⟩ := exists_power_series_truncation P hf (-P.ord c).toNat
  refine ⟨(-P.ord c).toNat, a, r, hr, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (-P.ord c).toNat u0)
  rw [he, add_mul, Finset.sum_mul, mul_comm r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← zpow_natCast P.u (-P.ord c).toNat, ← zpow_add₀ u0, sub_add_cancel,
    zpow_natCast]

private theorem residue_pow_char_mul_uniformizer_pow (P : Place k F) (c : F) {i : ℕ} (hi : i < p) :
    residue k P.u P (c ^ p * P.u ^ i) = if i = p - 1 then residue k P.u P c ^ p else 0 := by
  have : CharP k p := ((algebraMap k F).charP_iff_charP p).2 inferInstance
  obtain ⟨N, a, r, hr, rfl⟩ := exists_laurent_truncation P c
  have u0 := P.uniformizer_spec.2.2
  have hu1 : P.1 P.u ≤ 1 := (P.ord_nonneg_iff_val_le_one _).1 (by rw [P.uniformizer_spec.2.1]; norm_num)
  have hr' : P.1 (r ^ p * P.u ^ i) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hr _) (pow_le_one' hu1 _)
  have hpow : (∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r) ^ p *
      P.u ^ i = ∑ j ∈ Finset.range N, algebraMap k F (a j ^ p) *
        P.u ^ ((p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) + r ^ p * P.u ^ i := by
    rw [add_pow_char, sum_pow_char, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, mul_comm (p : ℤ), zpow_add₀ u0, zpow_mul, mul_assoc]
    simp only [zpow_natCast]
  rw [hpow, residue_sum_zpow_add P _ _ (fun j => (p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) hr',
    residue_sum_zpow_add P _ _ (fun j => (j : ℤ) - N) hr]
  split_ifs with hip
  · subst hip
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := prime_mul_add_eq_neg_one_iff p (m := (j : ℤ) - N) hi
    simp only [and_true] at hiff
    rw [mul_pow]
    by_cases hj : (j : ℤ) - N = -1
    · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, one_pow]
    · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, zero_pow (Fact.out : p.Prime).ne_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hip ((prime_mul_add_eq_neg_one_iff p hi).1 h).2, mul_zero]

private theorem residue_uniformizer_cartierOp_pow (P : Place k F) (g : F) :
    residue k P.u P (cartierOp p P.u g) ^ p = residue k P.u P g := by
  have hu := uniformizer_is_separating (k := k) P
  have e := eq_sum_cartierCoeffs p hu g
  conv_rhs => rw [e]
  rw [residue_sum P,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [residue_pow_char_mul_uniformizer_pow p P _ (Fin.is_lt _), ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [residue_pow_char_mul_uniformizer_pow p P _ i.2, ite_eq_right fun h => hi (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

-- Project 11 · P.M06280 · w782417
/-- Cartier operator preserves residues up to Frobenius: `Res_P(C_x(h) dx) ^ p = Res_P(h dx)`. -/
theorem residue_cartierOp_pow (hx : isSeparatingParameter k x) (P : Place k F) (h : F) :
    residue k x P (cartierOp p x h) ^ p = residue k x P h := by
  have hu := uniformizer_is_separating (k := k) P
  have hres : ∀ y, residue k P.u P y = uniformizerResidue P y := fun y => by
    rw [residue, deriv_self_of_separating hu, mul_one]
  have := residue_uniformizer_cartierOp_pow p P (h * dualDerivation k P.u x)
  rw [cartierOp_mul_deriv p hu hx h, hres, hres] at this
  exact this

end CartierValuationAndResidue

-- Project 11 · P.M39444 · lines 11–91
section PowerResidues

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

variable {x : F} (hx : isSeparatingParameter k x)
include hx

private theorem residue_zpow_of_deriv_eq_one {y : F} (hy : y ≠ 0) (hd : dualDerivation k x y = 1)
    (b : Place k F) (n : ℤ) :
    residue k x b (y ^ n) = if n = -1 then ((b.ord y : ℤ) : k) else 0 := by
  have hy_sep : isSeparatingParameter k y := (separating_iff_deriv_ne_zero hx).2 (by rw [hd]; exact one_ne_zero)
  suffices key : ∀ N : ℕ, ∀ n : ℤ, (n + 1).natAbs = N →
      residue k x b (y ^ n) = if n = -1 then ((b.ord y : ℤ) : k) else 0 from key _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte]
    rw [zpow_neg_one, ← residue_log_deriv hx b hy, hd, one_div]
  simp only [hn, ↓reduceIte]
  by_cases hk : ((n + 1 : ℤ) : k) = 0
  · have hn1 : n + 1 ≠ 0 := fun h => hn (by omega)
    set p := ringChar k with hp_def
    have hdvd : (p : ℤ) ∣ n + 1 := (CharP.intCast_eq_zero_iff k p _).1 hk
    have hp0 : p ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact hn1 hdvd
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by rintro rfl; exact hn1 (by simpa using hq)
    have hsplit : y ^ n = (y ^ (q - 1)) ^ p * y ^ (p - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hy]
      congr 1
      push_cast [Nat.cast_sub hp.one_le]
      linear_combination hq
    have hcartier_eq : cartierOp p x (y ^ n) = cartierOp p y (y ^ n) := by
      have := cartierOp_mul_deriv p hx hy_sep (y ^ n)
      rwa [hd, mul_one, mul_one] at this
    have hcartier : cartierOp p x (y ^ n) = y ^ (q - 1) := by
      rw [hcartier_eq, hsplit, cartierOp_pow_mul p hy_sep, cartierOp_pow_pred p hy_sep, mul_one]
    have hlt : (q - 1 + 1).natAbs < N := by
      rw [sub_add_cancel, ← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < q.natAbs := Int.natAbs_pos.2 hq0
      nlinarith [hp.two_le]
    have hq1 : q - 1 ≠ -1 := fun h => hq0 (by omega)
    rw [← residue_cartierOp_pow p hx b, hcartier, ih _ hlt (q - 1) rfl]
    simp only [hq1, ↓reduceIte]
    exact zero_pow hp.ne_zero
  · have hD : dualDerivation k x (y ^ (n + 1)) = ((n + 1 : ℤ) : F) * y ^ n := by
      rw [Derivation.leibniz_zpow, hd, add_sub_cancel_right, smul_eq_mul, mul_one, zsmul_eq_mul]
    have hy_eq : y ^ n = algebraMap k F ((n + 1 : ℤ) : k)⁻¹ * dualDerivation k x (y ^ (n + 1)) := by
      rw [hD, ← mul_assoc, ← map_intCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hk, map_one,
        one_mul]
    rw [hy_eq, residue_algebraMap_mul hx, residue_deriv_eq_zero hx, mul_zero]

-- Project 11 · P.M39444 · w972126
/-- Residue of `((x - c) ^ n)⁻¹ dx` at a zero `b` of `x - c`. -/
theorem residue_inv_sub_algebraMap_pow (c : k) (n : ℕ) (b : Place k F)
    (hb : 0 < b.ord (x - algebraMap k F c)) :
    residue k x b (((x - algebraMap k F c) ^ n)⁻¹) =
      if n = 1 then ((b.ord (x - algebraMap k F c) : ℤ) : k) else 0 := by
  have hy : x - algebraMap k F c ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [Place.ord] at hb
  have hd : dualDerivation k x (x - algebraMap k F c) = 1 := by
    rw [map_sub, deriv_self_of_separating hx, Derivation.map_algebraMap, sub_zero]
  rw [← zpow_natCast, ← zpow_neg, residue_zpow_of_deriv_eq_one hx hy hd]
  simp only [neg_inj, Nat.cast_eq_one]

-- Project 11 · P.M39444 · w041948
/-- Residue of `x ^ n dx` at a pole `b` of `x`. -/
theorem residue_zpow_of_ord_neg (n : ℤ) (b : Place k F) (hb : b.ord x < 0) :
    residue k x b (x ^ n) = if n = -1 then ((b.ord x : ℤ) : k) else 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [Place.ord] at hb
  exact residue_zpow_of_deriv_eq_one hx hx0 (deriv_self_of_separating hx) b n

end PowerResidues

-- Project 11 · P.M38772 · lines 15–170
section ResidueTraceCompatibility

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

-- Project 11 · P.M38772 · w036914
/-- Cartier operator lowers pole order from `M` to `M - 1` when `2 ≤ M`. -/
theorem val_cartierOp_mul_deriv_le (p : ℕ) [Fact p.Prime] [CharP F p] {w : F}
    (hw : isSeparatingParameter k w) (Q : Place k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * dualDerivation k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (cartierOp p w h * dualDerivation k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : dualDerivation k Q.u w ≠ 0 := (separating_iff_deriv_ne_zero (uniformizer_is_separating Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : cartierOp p w h = 0 := by
      have e := cartierOp_add p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : cartierOp p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := ord_cartierOp_add_differentialOrder_ge p hw Q h0 hc
  rw [differentialOrder] at key
  rw [Q.val_eq_exp_neg_ord (mul_ne_zero h0 hd), Q.ord_mul h0 hd] at hh
  rw [Q.val_eq_exp_neg_ord (mul_ne_zero hc hd), Q.ord_mul hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.ord h + Q.ord (dualDerivation k Q.u w)) / p :=
    Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section TraceDefect

variable {x : F} [HasParameter k k⟮x⟯] {w : k⟮x⟯} (hwK : isSeparatingParameter k w)
  (hwF : isSeparatingParameter k (w : F)) (b : Place k k⟮x⟯)

-- Project 11 · P.M38772 · w531698
/-- Difference between the sum of local residues over the fiber of `b` and the residue of the
trace at `b`. -/
def residueTraceDefect : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset,
      residue k (w : F) Q h - residue k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [residue_add hwF, Finset.sum_add_distrib, map_add, residue_add hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, residue_algebraMap_mul hwK,
      algebraMap_smul, Algebra.smul_def]
    simp only [residue_algebraMap_mul hwF, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

-- Project 11 · P.M38772 · w649320
/-- Definitional unfolding of `residueTraceDefect`. -/
theorem residueTraceDefect_apply (h : F) : residueTraceDefect hwK hwF b h =
    ∑ Q ∈ ((FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset,
      residue k (w : F) Q h - residue k w b (Algebra.trace k⟮x⟯ F h) := rfl

-- Project 11 · P.M38772 · w056659
/-- Vanishing of `residueTraceDefect` when `h * dw` is integral on the fiber over `b`. -/
theorem residueTraceDefect_eq_zero_of_val_le_one (hb : b.ord w = 1) {h : F}
    (hh : ∀ Q : Place k F,
      (FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).placeMap Q = b →
      Q.1 (h * dualDerivation k Q.u (w : F)) ≤ 1) :
    residueTraceDefect hwK hwF b h = 0 := by
  rw [residueTraceDefect_apply]
  rw [Finset.sum_eq_zero fun Q hQ => residue_eq_zero_of_val_mul_deriv_le_one hwF Q
    (hh Q ((FunctionFieldMorphism.finite_preimage _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine residue_eq_zero_of_val_mul_deriv_le_one hwK b ?_
  rw [map_mul]
  exact mul_le_one' (trace_integral_of_val_mul_deriv_le_one w hwK hwF b hb h hh)
    (uniformizer_deriv_preserves_integral b ((b.ord_nonneg_iff_val_le_one w).1 (by omega)))

-- Project 11 · P.M38772 · w719830
/-- Vanishing of `residueTraceDefect` on exact differentials `dG`. -/
theorem residueTraceDefect_deriv (G : F) :
    residueTraceDefect hwK hwF b (dualDerivation k (w : F) G) = 0 := by
  rw [residueTraceDefect_apply]
  rw [Finset.sum_eq_zero fun Q _ => residue_deriv_eq_zero hwF Q G,
    trace_deriv_eq_deriv_trace w hwK hwF, residue_deriv_eq_zero hwK, sub_zero]

-- Project 11 · P.M38772 · w981872
/-- Vanishing of `residueTraceDefect` on logarithmic differentials `df / f`. -/
theorem residueTraceDefect_log_deriv {f : F} (hf : f ≠ 0) :
    residueTraceDefect hwK hwF b (dualDerivation k (w : F) f / f) = 0 := by
  rw [residueTraceDefect_apply]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 :=
    norm_ne_zero (FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)) hf
  have hord : b.ord (Algebra.norm k⟮x⟯ f) = _ :=
    order_norm_eq_sum_fiber (FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => residue_log_deriv hwF Q hf,
    trace_log_deriv_eq_log_deriv_norm w hwK hwF hf, residue_log_deriv hwK b hN, sub_eq_zero, hord]
  push_cast
  rfl

-- Project 11 · P.M38772 · w200658
/-- Frobenius-Cartier compatibility of `residueTraceDefect` in positive characteristic. -/
theorem residueTraceDefect_eq_cartierOp_pow (p : ℕ) [Fact p.Prime] [CharP F p] (hx : isSeparatingParameter k x)
    (h : F) :
    residueTraceDefect hwK hwF b h = residueTraceDefect hwK hwF b (cartierOp p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [residueTraceDefect_apply, residueTraceDefect_apply]
  rw [sub_pow_char, sum_pow_char, trace_cartierOp p hx w hwK hwF, residue_cartierOp_pow p hwK]
  simp only [residue_cartierOp_pow p hwF]

-- Project 11 · P.M38772 · w230498
/-- Vanishing of `residueTraceDefect` for all bounded pole orders `M` by induction on `M`. -/
theorem residueTraceDefect_eq_zero_of_bound (hx : isSeparatingParameter k x) (hb : b.ord w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : Place k F,
      (FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).placeMap Q = b →
      Q.1 (h * dualDerivation k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) →
      residueTraceDefect hwK hwF b h = 0
  | 0, h, hh => residueTraceDefect_eq_zero_of_val_le_one hwK hwF b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q =>
        ((FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).finite_preimage b).mem_toFinset
          (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := exists_log_deriv_sum_sub_val_le_one hwF
        ((FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset
        (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := residueTraceDefect_eq_zero_of_val_le_one hwK hwF b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, residueTraceDefect_log_deriv hwK hwF b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q =>
        ((FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).finite_preimage b).mem_toFinset
          (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := exists_deriv_sub_val_le_exp_pred hwF
          ((FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset
          (M := M + 2) (by omega) hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := residueTraceDefect_eq_zero_of_bound hx hb (M + 1) (h - dualDerivation k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, residueTraceDefect_deriv, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [residueTraceDefect_eq_cartierOp_pow hwK hwF b (ringChar k) hx h,
          residueTraceDefect_eq_zero_of_bound hx hb (M + 1) _ fun Q hQ =>
            e ▸ val_cartierOp_mul_deriv_le (ringChar k) hwF Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end TraceDefect

-- Project 11 · P.M38772 · w911249
/-- Sum of local residues over the fiber of `b` equals the residue of the field trace at `b`
when `w` is a local uniformizer at `b`. -/
theorem sum_fiber_residue_eq_residue_trace {x : F} (hx : isSeparatingParameter k x)
    [HasParameter k k⟮x⟯] (w : k⟮x⟯) (hwK : isSeparatingParameter k w)
    (hwF : isSeparatingParameter k (w : F)) (b : Place k k⟮x⟯) (hb : b.ord w = 1) (h : F) :
    ∑ᶠ (Q : Place k F) (_ :
        (FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).placeMap Q = b),
      residue k (w : F) Q h = residue k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [finsum_fiber_eq_finset_sum (FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)) b
    fun Q => residue k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈
      ((FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset,
      Q.1 (h * dualDerivation k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).finite_preimage b).toFinset.sup
      fun Q => (-Q.ord (h * dualDerivation k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * dualDerivation k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.val_eq_exp_neg_ord h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup
      (f := fun Q : Place k F => (-Q.ord (h * dualDerivation k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.ord (h * dualDerivation k Q.u (w : F)))
    omega
  have := residueTraceDefect_eq_zero_of_bound hwK hwF b hx hb M h fun Q hQ =>
    hM Q (((FunctionFieldMorphism.baseChange (IntermediateField.val k⟮x⟯)).finite_preimage b).mem_toFinset.2 hQ)
  rwa [residueTraceDefect_apply, sub_eq_zero] at this

end ResidueTraceCompatibility

-- Project 11 · P.M53637 · lines 14–112
section GlobalFiberwiseResidueTrace

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem adjoinSimple_gen_eq_top (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private theorem ord_adjoinSimple_gen_sub_bounds {x : F} (hx : isSeparatingParameter k x) (c : k)
    (b : Place k k⟮x⟯) :
    letI := hasParameter_adjoinSimple (k := k) hx;
    -1 ≤ b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ≤ 1 := by
  classical
  let := hasParameter_adjoinSimple (k := k) hx
  obtain ⟨e, -, he⟩ := exists_equiv_places_of_generator (adjoinSimple_gen_eq_top (k := k) x)
  rw [← principal_divisor_apply, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

-- Project 11 · P.M53637 · w660123
/-- Sum of local residues of `h dx` over the fiber of `adjoinSimpleMorphism x` at `b` equals the
residue of `Tr(h) dx` at `b`. -/
theorem sum_fiber_residue_eq_residue_trace_adjoinSimple {x : F} (hx : isSeparatingParameter k x)
    (h : F) :
    letI := hasParameter_adjoinSimple (k := k) hx
    haveI : Nonempty (Place k k⟮x⟯) := inferInstance
    ∀ b : Place k k⟮x⟯,
      ∑ᶠ (Q : Place k F) (_ : (adjoinSimpleMorphism x).placeMap Q = b), residue k x Q h =
        residue k (IntermediateField.AdjoinSimple.gen k x) b (Algebra.trace k⟮x⟯ F h) := by
  let := hasParameter_adjoinSimple (k := k) hx
  intro b
  have hg := isSeparatingParameter_adjoinSimple_gen hx
  set ξ := AdjoinSimple.gen k x with hξ
  have hξ_coe : (ξ : F) = x := AdjoinSimple.coe_gen k x
  have hξ0 : ξ ≠ 0 := fun e => hx.1 (by
    rw [← hξ_coe, e, ZeroMemClass.coe_zero]
    exact isAlgebraic_zero)
  rcases le_or_gt (b.1 ξ) 1 with hle | hlt
  · set w := ξ - algebraMap k k⟮x⟯ (b.ev ξ) with hw
    have hw0 : w ≠ 0 := fun e => hg.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    have hb1 : b.ord w = 1 :=
      le_antisymm (ord_adjoinSimple_gen_sub_bounds hx _ b).2
        ((b.ord_pos_iff_val_lt_one hw0).2 (b.valuation_sub_ev_lt_one hle))
    have hwK : isSeparatingParameter k w := (separating_iff_deriv_ne_zero hg).2 (by
      rw [hw, map_sub, deriv_self_of_separating hg, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have hw_coe : (w : F) = x - algebraMap k F (b.ev ξ) := by
      rw [hw, AddSubgroupClass.coe_sub, hξ_coe]
      rfl
    have hwF : isSeparatingParameter k (w : F) := (separating_iff_deriv_ne_zero hx).2 (by
      rw [hw_coe, map_sub, deriv_self_of_separating hx, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have hd_K : dualDerivation k w ξ = 1 := by
      rw [← deriv_self_of_separating hwK, hw, map_sub (dualDerivation k (ξ - _)) ξ,
        Derivation.map_algebraMap, sub_zero]
    have hd_F : dualDerivation k (w : F) x = 1 := by
      rw [← deriv_self_of_separating hwF, hw_coe, map_sub (dualDerivation k (x - _)) x,
        Derivation.map_algebraMap, sub_zero]
    rw [residue_change_variable hwK hg, hd_K, mul_one,
      ← sum_fiber_residue_eq_residue_trace hx w hwK hwF b hb1 h]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [residue_change_variable hwF hx, hd_F, mul_one]
  · have hi : isSeparatingParameter k ξ⁻¹ := (separating_iff_deriv_ne_zero hg).2 (by
      rw [Derivation.leibniz_inv, deriv_self_of_separating hg, smul_eq_mul, mul_one, neg_ne_zero]
      exact pow_ne_zero _ (inv_ne_zero hξ0))
    have hx0 : x ≠ 0 := fun e => hξ0 (Subtype.ext (hξ_coe.trans e))
    have hiF : isSeparatingParameter k (ξ⁻¹ : k⟮x⟯).1 := by
      rw [IntermediateField.coe_inv, hξ_coe]
      exact (separating_iff_deriv_ne_zero hx).2 (by
        rw [Derivation.leibniz_inv, deriv_self_of_separating hx, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0))
    have hd_K : dualDerivation k ξ⁻¹ ξ = -ξ ^ 2 := by
      have e := (dualDerivation k ξ⁻¹).leibniz_inv ξ
      rw [deriv_self_of_separating hi, smul_eq_mul] at e
      have e' : ξ⁻¹ ^ 2 * dualDerivation k ξ⁻¹ ξ = -1 := by linear_combination e
      rw [← one_mul (dualDerivation k ξ⁻¹ ξ), ← one_pow 2, ← mul_inv_cancel₀ hξ0, mul_pow,
        mul_assoc, e', mul_neg_one]
    have hd_F : dualDerivation k (ξ⁻¹ : k⟮x⟯).1 x = -x ^ 2 := by
      have e := (dualDerivation k (ξ⁻¹ : k⟮x⟯).1).leibniz_inv x
      rw [show x⁻¹ = (ξ⁻¹ : k⟮x⟯).1 by rw [IntermediateField.coe_inv, hξ_coe],
        deriv_self_of_separating hiF, smul_eq_mul] at e
      have e' : (ξ⁻¹ : k⟮x⟯).1 ^ 2 * dualDerivation k (ξ⁻¹ : k⟮x⟯).1 x = -1 := by
        linear_combination e
      rw [IntermediateField.coe_inv, hξ_coe] at e'
      rw [← one_mul (dualDerivation k (ξ⁻¹ : k⟮x⟯).1 x), ← one_pow 2, ← mul_inv_cancel₀ hx0,
        mul_pow, mul_assoc, IntermediateField.coe_inv, hξ_coe, e', mul_neg_one]
    have hord_neg : b.ord ξ < 0 := lt_of_not_ge fun h0 => (not_le.2 hlt) ((b.ord_nonneg_iff_val_le_one ξ).1 h0)
    have hord_eq : b.ord ξ = -1 := by
      have := (ord_adjoinSimple_gen_sub_bounds hx 0 b).1
      rw [map_zero, sub_zero, ← hξ] at this
      omega
    have hb1 : b.ord ξ⁻¹ = 1 := by
      rw [← zpow_neg_one, Place.ord_zpow, hord_eq]
      norm_num
    have key := sum_fiber_residue_eq_residue_trace hx ξ⁻¹ hi hiF b hb1 (h * -x ^ 2)
    rw [residue_change_variable hi hg, hd_K]
    have htrace : Algebra.trace k⟮x⟯ F (h * -x ^ 2) = Algebra.trace k⟮x⟯ F h * -ξ ^ 2 := by
      rw [show h * -x ^ 2 = (-ξ ^ 2) • h by
          rw [Algebra.smul_def, map_neg, map_pow, AdjoinSimple.algebraMap_gen, mul_comm],
        map_smul, smul_eq_mul, mul_comm]
    rw [← htrace, ← key]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [residue_change_variable hiF hx, hd_F]

end GlobalFiberwiseResidueTrace

-- Project 11 · P.M73064 · lines 15–214
section ResidueTheorem

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

private theorem support_residue_subset {x : F} (hx : isSeparatingParameter k x) (h : F) :
    {P : Place k F | residue k x P h ≠ 0} ⊆
      Function.support (principalDivisor k h) ∪ Function.support (differentialDivisor k x) := by
  intro P hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hP
  apply residue_eq_zero_of_val_mul_deriv_le_one hx
  rw [map_mul]
  refine mul_le_one' ?_ ?_
  · rw [← Place.ord_nonneg_iff_val_le_one, ← principal_divisor_apply, hnot.1]
  · rw [← Place.ord_nonneg_iff_val_le_one]
    have e := differential_divisor_apply hx P
    rw [hnot.2] at e
    exact le_of_eq e

-- Project 11 · P.M73064 · w410585
/-- Only finitely many places have nonzero residue `residue k x P h`. -/
theorem finite_support_residue {x : F} (hx : isSeparatingParameter k x) (h : F) :
    {P : Place k F | residue k x P h ≠ 0}.Finite :=
  (Set.Finite.union (principalDivisor k h).hasFiniteSupport
    (differentialDivisor k x).hasFiniteSupport).subset (support_residue_subset hx h)

private theorem finsum_residue_add {x : F} (hx : isSeparatingParameter k x) (g h : F) :
    ∑ᶠ P : Place k F, residue k x P (g + h) =
      ∑ᶠ P : Place k F, residue k x P g + ∑ᶠ P : Place k F, residue k x P h := by
  simp_rw [residue_add hx]
  exact finsum_add_distrib (finite_support_residue hx g) (finite_support_residue hx h)

private theorem finsum_residue_algebraMap_mul {x : F} (hx : isSeparatingParameter k x) (a : k) (h : F) :
    ∑ᶠ P : Place k F, residue k x P (algebraMap k F a * h) =
      a * ∑ᶠ P : Place k F, residue k x P h := by
  simp_rw [residue_algebraMap_mul hx]
  exact (mul_finsum _ _).symm

private theorem finsum_residue_zpow {t : F} (ht : isSeparatingParameter k t) (n : ℤ) :
    ∑ᶠ P : Place k F, residue k t P (t ^ n) = 0 := by
  have ht0 : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
  by_cases hn : n = -1
  · subst hn
    have e : ∀ P : Place k F, residue k t P (t ^ (-1 : ℤ)) = ((principalDivisor k t P : ℤ) : k) := by
      intro P
      rw [principal_divisor_apply, ← residue_log_deriv ht P ht0, deriv_self_of_separating ht,
        zpow_neg_one, one_div]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := (principalDivisor k t).support), ← Int.cast_sum]
    · have := degree_principal_divisor (k := k) t
      rw [Finsupp.degree_apply] at this
      rw [this, Int.cast_zero]
    · intro P hP
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hP (by simp [h0])
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  rcases lt_or_ge (P.ord t) 0 with hlt | hge
  · rw [residue_zpow_of_ord_neg ht n P hlt]
    simp [hn]
  by_cases hreg : 0 ≤ n * P.ord t
  · apply residue_eq_zero_of_val_mul_deriv_le_one ht
    rw [map_mul]
    refine mul_le_one' ?_ (uniformizer_deriv_preserves_integral P ((Place.ord_nonneg_iff_val_le_one P t).1 hge))
    rw [← Place.ord_nonneg_iff_val_le_one, Place.ord_zpow]
    exact hreg
  have hpos : 0 < P.ord t := by
    rcases hge.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hreg
      exact absurd le_rfl hreg
  have hneg : n < 0 := by
    by_contra hn'
    exact hreg (mul_nonneg (not_lt.1 hn') hge)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have hm : m ≠ 1 := by omega
  have e : t ^ (-(m : ℤ)) = ((t - algebraMap k F 0) ^ m)⁻¹ := by
    rw [map_zero, sub_zero, zpow_neg, zpow_natCast]
  rw [e, residue_inv_sub_algebraMap_pow ht 0 m P (by rwa [map_zero, sub_zero])]
  simp [hm]

private theorem finsum_residue_sub_algebraMap_zpow {x : F} (hx : isSeparatingParameter k x) (c : k)
    (n : ℤ) :
    ∑ᶠ P : Place k F, residue k x P ((x - algebraMap k F c) ^ n) = 0 := by
  set t := x - algebraMap k F c with ht_def
  have hdt : dualDerivation k x t = 1 := by
    rw [ht_def, map_sub, deriv_self_of_separating hx, Derivation.map_algebraMap, sub_zero]
  have ht : isSeparatingParameter k t := (separating_iff_deriv_ne_zero hx).2 (by rw [hdt]; exact one_ne_zero)
  have hdx : dualDerivation k t x = 1 := by
    have : x = t + algebraMap k F c := by rw [ht_def, sub_add_cancel]
    rw [this, map_add, deriv_self_of_separating ht, Derivation.map_algebraMap, add_zero]
  have e : ∀ P : Place k F, residue k x P (t ^ n) = residue k t P (t ^ n) := fun P => by
    rw [residue_change_variable ht hx P, hdx, mul_one]
  simp_rw [e]
  exact finsum_residue_zpow ht n

omit [IsAlgClosed k] [HasParameter k F] in
private theorem sub_algebraMap_ne_zero_of_separating {x : F} (hx : isSeparatingParameter k x)
    (c : k) : x - algebraMap k F c ≠ 0 :=
  sub_ne_zero.2 fun e => hx.1 (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem finsum_residue_aeval {x : F} (hx : isSeparatingParameter k x) (B : k[X]) :
    ∑ᶠ P : Place k F, residue k x P (aeval x B) = 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, finsum_residue_add hx, hp, hq, add_zero]
  | monomial j a =>
    have e : aeval x (monomial j a) = algebraMap k F a * (x - algebraMap k F 0) ^ (j : ℤ) := by
      rw [aeval_monomial, map_zero, sub_zero, zpow_natCast]
    rw [e, finsum_residue_algebraMap_mul hx, finsum_residue_sub_algebraMap_zpow hx, mul_zero]

private theorem finsum_residue_aeval_div_pow {x : F} (hx : isSeparatingParameter k x) (c : k)
    (m : ℕ) :
    ∀ B : k[X],
      ∑ᶠ P : Place k F, residue k x P (aeval x B / (x - algebraMap k F c) ^ m) = 0 := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, div_one]
    exact finsum_residue_aeval hx B
  | succ m ih =>
    intro B
    have hB := modByMonic_add_div B (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at hB
    have hne := sub_algebraMap_ne_zero_of_separating hx c
    have e : aeval x B / (x - algebraMap k F c) ^ (m + 1) =
        aeval x (B /ₘ (X - C c)) / (x - algebraMap k F c) ^ m +
          algebraMap k F (B.eval c) * (x - algebraMap k F c) ^ (-((m + 1 : ℕ) : ℤ)) := by
      conv_lhs => rw [← hB]
      rw [map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, finsum_residue_add hx, ih, finsum_residue_algebraMap_mul hx,
      finsum_residue_sub_algebraMap_zpow hx, mul_zero, add_zero]

private theorem finsum_residue_aeval_div {x : F} (hx : isSeparatingParameter k x) (n : ℕ) :
    ∀ q : k[X], q.natDegree ≤ n → ∀ p : k[X],
      ∑ᶠ P : Place k F, residue k x P (aeval x p / aeval x q) = 0 := by
  induction n with
  | zero =>
    intro q hq p
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, div_eq_mul_inv, ← map_inv₀, mul_comm,
      finsum_residue_algebraMap_mul hx, finsum_residue_aeval hx, mul_zero]
  | succ n ih =>
    intro q hq p
    by_cases hq_deg : q.natDegree = 0
    · exact ih q (by omega) p
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hq_deg natDegree_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q fun h => hq_deg (natDegree_eq_of_degree_eq_some h)
    obtain ⟨R, hqR, hnotdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 c
    have hm : 0 < rootMultiplicity c q := (rootMultiplicity_pos hq0).2 hc
    have hR0 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hqR
      exact hq0 hqR
    have hRdeg : R.natDegree ≤ n := by
      have hdeg := congrArg natDegree hqR
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hR0, natDegree_pow,
        natDegree_X_sub_C] at hdeg
      omega
    obtain ⟨A, B, hAB⟩ :=
      ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 hnotdvd).pow_left (m := rootMultiplicity c q)
    have hAB' := congrArg (aeval x) hAB
    rw [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at hAB'
    have hne := pow_ne_zero (rootMultiplicity c q) (sub_algebraMap_ne_zero_of_separating hx c)
    have hRne : aeval x R ≠ 0 := fun e => hx.1 ⟨R, hR0, e⟩
    have e : aeval x p / aeval x q = aeval x (p * A) / aeval x R +
        aeval x (p * B) / (x - algebraMap k F c) ^ rootMultiplicity c q := by
      conv_lhs => rw [hqR]
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_mul,
        div_add_div _ _ hRne hne, div_eq_div_iff (mul_ne_zero hne hRne) (mul_ne_zero hRne hne)]
      linear_combination
        (-(aeval x p * aeval x R * (x - algebraMap k F c) ^ rootMultiplicity c q)) * hAB'
    rw [e, finsum_residue_add hx, ih R hRdeg, finsum_residue_aeval_div_pow hx, add_zero]

private theorem finsum_residue_adjoinSimple {x : F} (hx : isSeparatingParameter k x) (g : k⟮x⟯) :
    let _ : HasParameter k k⟮x⟯ := hasParameter_adjoinSimple (k := k) hx
    ∑ᶠ b : Place k k⟮x⟯, residue k (AdjoinSimple.gen k x) b g = 0 := by
  let _ : HasParameter k k⟮x⟯ := hasParameter_adjoinSimple (k := k) hx
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) g.1).1 g.2
  have e : g = aeval (AdjoinSimple.gen k x) r / aeval (AdjoinSimple.gen k x) s := by
    apply Subtype.ext
    rw [hrs]
    simp
  rw [e]
  exact finsum_residue_aeval_div (isSeparatingParameter_adjoinSimple_gen hx) _ s le_rfl r

private theorem finsum_fiberwise {α β M : Type} [AddCommMonoid M] (f : α → M)
    (g : α → β) (hf : (Function.support f).Finite) :
    ∑ᶠ a, f a = ∑ᶠ (b : β), ∑ᶠ (a : α) (_ : g a = b), f a := by
  classical
  have hs : Function.support f ⊆ hf.toFinset := by simp
  have fib : ∀ b, ∑ᶠ (a : α) (_ : g a = b), f a = ∑ a ∈ hf.toFinset with g a = b, f a :=
    fun b => finsum_cond_eq_sum_of_cond_iff f fun {a} ha => by simp [ha]
  simp_rw [fib]
  rw [finsum_eq_sum_of_support_subset _ hs,
    finsum_eq_sum_of_support_subset _ (hf.toFinset.support_of_fiberwise_sum_subset_image f g),
    Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem g ha]

-- Project 11 · P.M73064 · w315687
/-- Residue theorem on `F / k`: the sum of local residues of `h dx` over all places vanishes. -/
theorem finsum_residue_eq_zero {x : F} (hx : isSeparatingParameter k x) (h : F) :
    ∑ᶠ P : Place k F, residue k x P h = 0 := by
  let _ : HasParameter k k⟮x⟯ := hasParameter_adjoinSimple (k := k) hx
  rw [finsum_fiberwise _ (adjoinSimpleMorphism x).placeMap (finite_support_residue hx h)]
  refine (finsum_congr fun b => sum_fiber_residue_eq_residue_trace_adjoinSimple hx h b).trans ?_
  exact finsum_residue_adjoinSimple hx _

end ResidueTheorem

-- Project 11 · P.M72921 · lines 14–90
section ResidueAdeleDifferential

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

private theorem residue_zero {x : F} (hx : isSeparatingParameter k x) (P : Place k F) :
    residue k x P 0 = 0 :=
  residue_eq_zero_of_val_mul_deriv_le_one hx P (by simp)

private theorem residue_adele_eq_zero {x : F} (hx : isSeparatingParameter k x) {D : Divisor k F}
    {α : Place k F → F} (hα : α ∈ boundedAdeleSpace D) {P : Place k F}
    (hP : D P ≤ differentialDivisor k x P) :
    residue k x P (α P) = 0 := by
  refine residue_eq_zero_of_val_mul_deriv_le_one hx P ?_
  rw [map_mul]
  rcases eq_or_ne (dualDerivation k P.u x) 0 with hd | hd
  · simp [hd]
  have hord : differentialOrder k x P = P.ord (dualDerivation k P.u x) := rfl
  rw [differential_divisor_apply hx P, hord] at hP
  calc P.1 (α P) * P.1 (dualDerivation k P.u x)
      ≤ WithZero.exp (D P) * WithZero.exp (-P.ord (dualDerivation k P.u x)) := by
        rw [← P.val_eq_exp_neg_ord hd]
        exact mul_le_mul' (hα P) le_rfl
    _ ≤ 1 := by
        rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega

private theorem finite_support_residue_adele {x : F} (hx : isSeparatingParameter k x)
    {α : Place k F → F} (hα : α ∈ adeleSpace k F) :
    (Function.support fun P => residue k x P (α P)).Finite := by
  obtain ⟨D, hD⟩ := hα
  refine (D - differentialDivisor k x).support.finite_toSet.subset fun P hP => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff,
    Finsupp.coe_sub, Pi.sub_apply] at hP ⊢
  exact fun h => hP (residue_adele_eq_zero hx hD (by omega))

private def residueAdeleLinearMap {x : F} (hx : isSeparatingParameter k x) :
    (adeleSpace k F).restrictScalars k →ₗ[k] k where
  toFun α := ∑ᶠ P : Place k F, residue k x P (α.1 P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, residue_add hx]
    exact finsum_add_distrib (finite_support_residue_adele hx α.2)
      (finite_support_residue_adele hx β.2)
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, residue_algebraMap_mul hx,
      RingHom.id_apply]
    exact (mul_finsum _ _).symm

-- Project 11 · P.M72921 · w823919
/-- Existence of a `k`-linear adele functional extending the global residue sum with divisor
`differentialDivisor k x`. -/
theorem exists_residue_differential_with_divisor {x : F} (hx : isSeparatingParameter k x) :
    ∃ ω : (Place k F → F) →ₗ[k] k, IsDifferentialWithDivisor ω (differentialDivisor k x) ∧
      ∀ α ∈ adeleSpace k F, ω α = ∑ᶠ P : Place k F, residue k x P (α P) := by
  classical
  obtain ⟨ω, e⟩ := LinearMap.exists_extend (p := (adeleSpace k F).restrictScalars k)
    (residueAdeleLinearMap hx)
  have e' : ∀ α ∈ adeleSpace k F, ω α = ∑ᶠ P : Place k F, residue k x P (α P) :=
    fun α h => LinearMap.congr_fun e ⟨α, h⟩
  refine ⟨ω, ⟨fun f => (e' _ (constant_mem_adeles f)).trans (finsum_residue_eq_zero hx f),
    fun D => ⟨?_, ?_⟩⟩, e'⟩
  · intro h
    by_contra hle
    rw [Finsupp.le_def] at hle
    push Not at hle
    obtain ⟨P, hP⟩ := hle
    have hd : dualDerivation k P.u x ≠ 0 :=
      (separating_iff_deriv_ne_zero (uniformizer_is_separating P)).1 hx
    have hord : differentialOrder k x P = P.ord (dualDerivation k P.u x) := rfl
    rw [differential_divisor_apply hx P, hord] at hP
    have hα : Pi.single P (P.u⁻¹ * (dualDerivation k P.u x)⁻¹) ∈ boundedAdeleSpace D := fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Pi.single_eq_same, map_mul, map_inv₀, map_inv₀, Q.uniformizer_spec.1,
          Q.val_eq_exp_neg_ord hd, ← WithZero.exp_neg, ← WithZero.exp_neg, ← WithZero.exp_add,
          WithZero.exp_le_exp]
        omega
      · simp [Pi.single_eq_of_ne hQ]
    have h1 : residue k x P (P.u⁻¹ * (dualDerivation k P.u x)⁻¹) = 1 := by
      have hu : residue k P.u P (P.u ^ (-1 : ℤ)) = 1 := by
        simpa using residue_uniformizer_zpow (k := k) P (-1)
      simp only [residue, zpow_neg_one, deriv_self_of_separating (uniformizer_is_separating P),
        mul_one] at hu ⊢
      rwa [inv_mul_cancel_right₀ hd]
    have h0 := h _ hα
    rw [e' _ ⟨D, hα⟩, finsum_eq_single _ P fun Q hQ => by
      simp [Pi.single_eq_of_ne hQ, residue_zero hx], Pi.single_eq_same, h1] at h0
    exact one_ne_zero h0
  · intro hle α hα
    rw [e' α ⟨D, hα⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun P =>
      residue_adele_eq_zero hx hα (Finsupp.le_def.1 hle P)

end ResidueAdeleDifferential

-- Project 11 · P.M10038 · lines 14–40
section CanonicalDivisorAndPluricanonical

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

-- Project 11 · P.M10038 · w301084
/-- For any separating parameter `x`, `differentialDivisor k x` is a canonical divisor. -/
theorem differentialDivisor_isCanonicalDivisor {x : F} (hx : isSeparatingParameter k x) :
    IsCanonicalDivisor (differentialDivisor k x) := by
  obtain ⟨ω, hω, -⟩ := exists_residue_differential_with_divisor hx
  exact hω.is_canonical_divisor

-- Project 11 · P.M10038 · w408814
/-- Degree `2g - 2` and Riemann–Roch dimension `g` of `differentialDivisor k x`. -/
theorem differentialDivisor_degree_and_dim {x : F} (hx : isSeparatingParameter k x) :
    (differentialDivisor k x).degree = 2 * (genus k F : ℤ) - 2 ∧
      riemannRochDim (differentialDivisor k x) = genus k F :=
  (differentialDivisor_isCanonicalDivisor hx).degree_and_dim

-- Project 11 · P.M10038 · w931112
/-- Dimension of the `n`-th pluricanonical space `L(n · div(dx))` is `(2n - 1)(g - 1)` for `n ≥ 2`
and `g ≥ 2`. -/
theorem finrank_pluricanonicalSpace {x : F} (hx : isSeparatingParameter k x) {n : ℕ} (hn : 2 ≤ n)
    (hg : 2 ≤ genus k F) :
    (Module.finrank k (pluricanonicalSpace k x n) : ℤ) = (2 * n - 1) * ((genus k F : ℤ) - 1) := by
  obtain ⟨hdeg, -⟩ := differentialDivisor_degree_and_dim hx
  have hrr := differentialDivisor_isCanonicalDivisor hx ((n : ℤ) • differentialDivisor k x)
  have hsub : differentialDivisor k x - (n : ℤ) • differentialDivisor k x =
      (1 - (n : ℤ)) • differentialDivisor k x := by
    rw [sub_smul, one_smul]
  have hneg : (differentialDivisor k x - (n : ℤ) • differentialDivisor k x).degree < 0 := by
    rw [hsub, map_zsmul, hdeg, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (genus k F : ℤ) - 2 := by omega
    nlinarith
  have hbot : riemannRochDim (differentialDivisor k x - (n : ℤ) • differentialDivisor k x) = 0 := by
    rw [riemannRochDim, riemann_roch_eq_bot_of_degree_neg hneg, finrank_bot]
  rw [hbot, map_zsmul, hdeg, smul_eq_mul] at hrr
  change (riemannRochDim ((n : ℤ) • differentialDivisor k x) : ℤ) = _
  push_cast at hrr
  linear_combination hrr

end CanonicalDivisorAndPluricanonical

end MordellPlaneCurvesReading
