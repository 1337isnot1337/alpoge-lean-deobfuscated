/- Reading edition
Studies rational functions of x with denominators nonvanishing at c, shows they form the
local ring at a place over c closed under derivation, and deduces the canonical divisor
vanishes there.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.LocalRingCanonical

open ValuedFunctionFields Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Ord

variable [IsCurveFunctionField k K]

theorem ne_zero_and_val_zero_of_near_unit (hL : FunctionFieldInputs) (Q : Place5 k K) {f : K} {a : k} (ha : a ≠ 0)
    (h : Q.OrderAtLeast3 1 (f - algebraMap k K a)) : f ≠ 0 ∧ Q.order3 f = 0 := by
  have hTailZero : Q.OrderAtLeast3 0 f := by
    have h2 : f = (f - algebraMap k K a) + algebraMap k K a := by ring
    rw [h2]
    exact hL.dualSpan k K Q 0 _ _ (Q.bounded_mono232 (by norm_num) h) (Q.ordGe_zero_algebraMap hL.valZero a)
  have hNonzero : f ≠ 0 := by
    intro hf
    rw [hf, zero_sub] at h
    have h3 := Q.bounded_neg7 hL.existence3 h
    rw [neg_neg] at h3
    exact ha (Q.eq_zero_of_const_upperTail_one hL.valZero h3)
  refine ⟨hNonzero, ?_⟩
  have h0 : 0 ≤ Q.order3 f := (Q.upperTail_iff_of_ne_zero hNonzero).mp hTailZero
  by_contra h1
  have hTailOne : Q.OrderAtLeast3 1 f := (Q.upperTail_iff_of_ne_zero hNonzero).mpr (by omega)
  have h3 := Q.bounded_sub8 hL.existence3 hL.dualSpan hTailOne h
  rw [sub_sub_cancel] at h3
  exact ha (Q.eq_zero_of_const_upperTail_one hL.valZero h3)

theorem bounded_aeval4 (hL : FunctionFieldInputs) (Q : Place5 k K) {x : K} (hx : Q.OrderAtLeast3 0 x) (p : k[X]) :
    Q.OrderAtLeast3 0 (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa [aeval_C] using Q.ordGe_zero_algebraMap hL.valZero a
  | add p q hp hq => rw [map_add]; exact hL.dualSpan k K Q 0 _ _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    simpa using Q.bounded_mul67 hL.existence3 ih hx

theorem aeval_sub_eval_mem_maximal (hL : FunctionFieldInputs) (Q : Place5 k K) {x : K} {c : k} (hx : Q.OrderAtLeast3 0 x)
    (ht : Q.OrderAtLeast3 1 (x - algebraMap k K c)) (q : k[X]) :
    Q.OrderAtLeast3 1 (aeval x q - algebraMap k K (q.eval c)) := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := c)
  have h2 : aeval x q - algebraMap k K (q.eval c) = (x - algebraMap k K c) * aeval x s := by
    have h3 := congrArg (aeval x) hs
    simpa [map_sub, aeval_C, aeval_X, map_mul] using h3
  rw [h2]
  simpa using Q.bounded_mul67 hL.existence3 ht (bounded_aeval4 hL Q hx s)

end Ord

def IsRegularRationalAt (x : K) (c : k) (r : K) : Prop :=
  ∃ p q : k[X], q.eval c ≠ 0 ∧ r = aeval x p / aeval x q

section IsRegular3

variable {x : K} {c : k}

theorem local_fraction_aeval (p : k[X]) : IsRegularRationalAt x c (aeval x p) :=
  ⟨p, 1, by simp, by simp⟩

theorem local_fraction_add (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {r s : K} (hr : IsRegularRationalAt x c r) (hs : IsRegularRationalAt x c s) : IsRegularRationalAt x c (r + s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * q' + p' * q, q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_add_div _ _ (hU q hq) (hU q' hq')]
  simp only [map_add, map_mul]
  ring

theorem local_fraction_mul {r s : K} (hr : IsRegularRationalAt x c r) (hs : IsRegularRationalAt x c s) : IsRegularRationalAt x c (r * s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * p', q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_mul_div_comm]
  simp [map_mul]

theorem local_fraction_sum (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsRegularRationalAt x c (f i)) :
    IsRegularRationalAt x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using local_fraction_aeval (x := x) (c := c) 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact local_fraction_add hU (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem local_fraction_derivation (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) (D : Derivation k K K) (hD : D x = 1) {r : K} (hr : IsRegularRationalAt x c r) :
    IsRegularRationalAt x c (D r) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  refine ⟨q * derivative p - p * derivative q, q ^ 2, by simp [eval_pow, hq], ?_⟩
  have h0 := hU q hq
  rw [Derivation.leibniz_div, D.map_aeval, D.map_aeval, hD]
  simp only [smul_eq_mul, mul_one, map_sub, map_mul, map_pow]
  field_simp

theorem exists_aeval_factor_pow_sub (x : K) (c : k) {q : k[X]} (hq : q ≠ 0) :
    ∃ (m : ℕ) (q₁ : k[X]), q₁.eval c ≠ 0 ∧ aeval x q = (x - algebraMap k K c) ^ m * aeval x q₁ := by
  obtain ⟨q₁, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq c
  refine ⟨q.rootMultiplicity c, q₁, fun h0 => hn (dvd_iff_isRoot.mpr h0), ?_⟩
  conv_lhs => rw [h]
  simp [map_mul, map_pow, map_sub, aeval_X, aeval_C]

theorem exists_pow_mul_regular_of_mem_adjoin (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0)
    (htNe15 : x - algebraMap k K c ≠ 0) {r : K} (hr : r ∈ k⟮x⟯) :
    ∃ m : ℕ, IsRegularRationalAt x c ((x - algebraMap k K c) ^ m * r) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · exact ⟨0, by simpa [hq] using local_fraction_aeval (x := x) (c := c) 0⟩
  have hqNe23 : q ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨m, q₁, hq₁, he⟩ := exists_aeval_factor_pow_sub x c hqNe23
  refine ⟨m, p, q₁, hq₁, ?_⟩
  rw [he]
  have h1 := hU q₁ hq₁
  field_simp

end IsRegular3

section Aux6

variable [IsCurveFunctionField k K] {x : K} {c : k}

theorem aeval_unit_of_eval_ne_zero (hL : FunctionFieldInputs) (Q : Place5 k K) (hx : Q.OrderAtLeast3 0 x)
    (ht : Q.OrderAtLeast3 1 (x - algebraMap k K c)) {q : k[X]} (hq : q.eval c ≠ 0) :
    aeval x q ≠ 0 ∧ Q.order3 (aeval x q) = 0 :=
  ne_zero_and_val_zero_of_near_unit hL Q hq (aeval_sub_eval_mem_maximal hL Q hx ht q)

theorem integral_of_local_fraction (hL : FunctionFieldInputs) (Q : Place5 k K) (hx : Q.OrderAtLeast3 0 x)
    (ht : Q.OrderAtLeast3 1 (x - algebraMap k K c)) {r : K} (hr : IsRegularRationalAt x c r) : Q.OrderAtLeast3 0 r := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨h0, hUnit⟩ := aeval_unit_of_eval_ne_zero hL Q hx ht hq
  rw [div_eq_mul_inv]
  have hi : Q.OrderAtLeast3 0 (aeval x q)⁻¹ := Or.inr (by rw [Q.valuation_order_inv hL.existence3 h0, hUnit]; simp)
  simpa using Q.bounded_mul67 hL.existence3 (bounded_aeval4 hL Q hx p) hi

theorem local_fraction_of_integral (hL : FunctionFieldInputs) (Q : Place5 k K) (hx : Q.OrderAtLeast3 0 x)
    (ht : Q.OrderAtLeast3 1 (x - algebraMap k K c)) (htNe15 : x - algebraMap k K c ≠ 0) {r : K}
    (hr : r ∈ k⟮x⟯) (hr0 : Q.OrderAtLeast3 0 r) : IsRegularRationalAt x c r := by
  have he : 1 ≤ Q.order3 (x - algebraMap k K c) := (Q.upperTail_iff_of_ne_zero htNe15).mp ht
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · simpa [hq] using local_fraction_aeval (x := x) (c := c) 0
  by_cases hp : aeval x p = 0
  · simpa [hp] using local_fraction_aeval (x := x) (c := c) 0
  have hqNe23 : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨m, q₁, hq₁, hQEq⟩ := exists_aeval_factor_pow_sub x c hqNe23
  obtain ⟨m', p₁, hp₁, hpe⟩ := exists_aeval_factor_pow_sub x c hp0
  obtain ⟨hQOneZero, hQOneUnit⟩ := aeval_unit_of_eval_ne_zero hL Q hx ht hq₁
  obtain ⟨hPOneZero, hp₁o⟩ := aeval_unit_of_eval_ne_zero hL Q hx ht hp₁
  by_cases hmm : m ≤ m'
  · refine ⟨(X - C c) ^ (m' - m) * p₁, q₁, hq₁, ?_⟩
    rw [hQEq, hpe, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    have hPowSplit : (x - algebraMap k K c) ^ m' =
        (x - algebraMap k K c) ^ m * (x - algebraMap k K c) ^ (m' - m) := by
      rw [← pow_add]; congr 1; omega
    rw [hPowSplit]
    field_simp
  · exfalso
    have hNonzero : aeval x p / aeval x q ≠ 0 := div_ne_zero hp hq
    have h1 := (Q.upperTail_iff_of_ne_zero hNonzero).mp hr0
    rw [Q.order_div9 hL.existence3 hp hq, hpe, hQEq, hL.existence3 k K Q _ _ (pow_ne_zero _ htNe15) hPOneZero,
      hL.existence3 k K Q _ _ (pow_ne_zero _ htNe15) hQOneZero, Q.order_pow18 hL.existence3 htNe15,
      Q.order_pow18 hL.existence3 htNe15, hp₁o, hQOneUnit] at h1
    have h2 : (m' : ℤ) + 1 ≤ m := by omega
    nlinarith

end Aux6

theorem deriv_ne_zero_and_ord_of_ord_eq_succ [IsCurveFunctionField k K] (hL : FunctionFieldInputs) (X : Frame k K) (Q : Place5 k K) {h : K}
    (hh : h ≠ 0) {m : ℕ} (hm : Q.order3 h = m + 1) : X.D h ≠ 0 ∧ Q.order3 (X.D h) = m - X.K Q := by
  have : CharZero k := IsCurveFunctionField.charZero3 (F := K)
  set z := Q.uniformizer5 with hzDef
  have hz : Q.order3 z = 1 := Q.order_uniformizer hL.valNeZero
  have hzNe20 : z ≠ 0 := Q.uniformizer_ne_zero4 hL.valNeZero
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, Q.valuation_order_zero] at hz; exact absurd hz (by norm_num)
    · rw [hc, hL.valZero k K Q c h0] at hz; exact absurd hz (by norm_num)
  obtain ⟨infDeriv, hDz⟩ := hL.valMul2 k K z hnc
  have hDerivEq := hL.valInv k K infDeriv X.D z hDz
  obtain ⟨hLocal30, hSecond⟩ := X.canonical_order_eq_neg_order_deriv hL.valZero hL.valMul2 hL.valInv hL.valSub2 Q hz
  have hDerivPres : ∀ f ∈ Q.R, infDeriv f ∈ Q.R := by
    have hE := hL.latticeFrame k K Q z (infDeriv.restrictScalars ℤ) 0 hz (by intro c; simp)
    have h1 : (infDeriv.restrictScalars ℤ) z ∈ Q.R := by
      rw [Derivation.restrictScalars_apply, hDz]; exact Q.R.one_mem
    intro f hf
    exact hE.1.mpr h1 f hf
  set w := h / z ^ (m + 1) with hwDef
  have hZPowNe : z ^ (m + 1) ≠ 0 := pow_ne_zero _ hzNe20
  have hw0 : w ≠ 0 := div_ne_zero hh hZPowNe
  have hwo : Q.order3 w = 0 := by
    rw [hwDef, Q.order_div9 hL.existence3 hh hZPowNe, Q.order_pow18 hL.existence3 hzNe20, hm, hz]; push_cast; ring
  have hWMem : w ∈ Q.R := (hL.hMemIff k K Q w).mpr (Or.inr hwo.ge)
  have hTailDW : Q.OrderAtLeast3 0 (infDeriv w) := (hL.hMemIff k K Q _).mp (hDerivPres w hWMem)
  have hHEq : h = z ^ (m + 1) * w := by rw [hwDef]; field_simp
  set v := Q.val w with hvDef
  have hv1 : Q.OrderAtLeast3 1 (w - algebraMap k K v) := Q.sub_val_upperTail hL.valMul (Or.inr hwo.ge)
  have hVNe : v ≠ 0 := by
    intro hVZero
    rw [hVZero, map_zero, sub_zero] at hv1
    have h2 := (Q.upperTail_iff_of_ne_zero hw0).mp hv1
    omega
  set u := ((m + 1 : ℕ) : K) * w + z * infDeriv w with huEq
  have hDeriv14 : infDeriv h = z ^ m * u := by
    rw [hHEq, Derivation.leibniz, Derivation.leibniz_pow, hDz, huEq]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
    push_cast
    ring
  have hu : Q.OrderAtLeast3 1 (u - algebraMap k K (((m + 1 : ℕ) : k) * v)) := by
    have h2 : u - algebraMap k K (((m + 1 : ℕ) : k) * v) =
        algebraMap k K ((m + 1 : ℕ) : k) * (w - algebraMap k K v) + z * infDeriv w := by
      rw [huEq, map_mul, map_natCast]; ring
    rw [h2]
    refine hL.dualSpan k K Q 1 _ _ ?_ ?_
    · simpa using Q.bounded_mul67 hL.existence3 (Q.ordGe_zero_algebraMap hL.valZero ((m + 1 : ℕ) : k)) hv1
    · simpa using Q.bounded_mul67 hL.existence3 (Or.inr hz.ge : Q.OrderAtLeast3 1 z) hTailDW
  obtain ⟨hu0, huo⟩ := ne_zero_and_val_zero_of_near_unit hL Q
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hVNe) hu
  have hDhEq : X.D h = X.D z * (z ^ m * u) := by
    have h3 := congrArg (fun D' : Derivation k K K => D' h) hDerivEq
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    rw [h3, hDeriv14]
  have hZmNe : z ^ m ≠ 0 := pow_ne_zero _ hzNe20
  refine ⟨?_, ?_⟩
  · rw [hDhEq]; exact mul_ne_zero hLocal30 (mul_ne_zero hZmNe hu0)
  · rw [hDhEq, hL.existence3 k K Q _ _ hLocal30 (mul_ne_zero hZmNe hu0), hL.existence3 k K Q _ _ hZmNe hu0,
      Q.order_pow18 hL.existence3 hzNe20, hz, huo, hSecond]
    ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.LocalRingCanonical

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open ValuedFunctionFields Polynomial IntermediateField LocalRingCanonical

theorem canonical_vanishing_step : CanonicalVanishingStep := by
  intro hL hAxioms k K _ _ _ _ X Q n e a hx hXTwo hreg
  obtain ⟨hnc, -, hK⟩ := hAxioms k K X Q
  set c := Q.val X.x with hc
  set t := X.x - algebraMap k K c with htDef2
  have hTailT : Q.OrderAtLeast3 1 t := Q.sub_val_upperTail hL.valMul hx
  have htNe15 : t ≠ 0 := sub_ne_zero.mpr (hnc c)
  have he1 : 1 ≤ Q.order3 t := (Q.upperTail_iff_of_ne_zero htNe15).mp hTailT
  have hKEq : X.K Q = Q.order3 t - 1 := by
    have h1 : (1 : k) • X.x + algebraMap k K (-c) = t := by
      rw [one_smul, map_neg, ← sub_eq_add_neg]
    have h2 := hK 1 (-c) one_ne_zero (by rw [h1]; omega)
    rwa [h1] at h2
  obtain ⟨E, hE⟩ : ∃ E : ℕ, Q.order3 t = E := ⟨(Q.order3 t).toNat, by omega⟩
  suffices hEOne : E = 1 by rw [hKEq, hE, hEOne]; norm_num
  by_contra hEOne
  have hU : ∀ q : k[X], q.eval c ≠ 0 → aeval X.x q ≠ 0 := fun q hq =>
    (aeval_unit_of_eval_ne_zero hL Q hx hTailT hq).1
  let M : K → Prop := fun h => ∃ r : Fin n → K, (∀ j, IsRegularRationalAt X.x c (r j)) ∧ h = ∑ j, r j * e j
  have hMTail : ∀ h, M h → Q.OrderAtLeast3 0 h := by
    rintro h ⟨r, hr, rfl⟩
    refine Q.bounded_sum27 hL.dualSpan _ 0 _ fun j _ => ?_
    simpa using Q.bounded_mul67 hL.existence3 (integral_of_local_fraction hL Q hx hTailT (hr j)) (hreg j).1
  have ha : ∀ j l, IsRegularRationalAt X.x c (a j l : K) := fun j l =>
    local_fraction_of_integral hL Q hx hTailT htNe15 (a j l).2 ((hreg j).2.2 l)
  have hMDeriv : ∀ h, M h → M (X.D h) := by
    rintro h ⟨r, hr, rfl⟩
    refine ⟨fun l => X.D (r l) + ∑ j, r j * (a j l : K), fun l => local_fraction_add hU
      (local_fraction_derivation hU X.D X.hD (hr l)) (local_fraction_sum hU _ _ fun j _ => local_fraction_mul (hr j) (ha j l)), ?_⟩
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, (hreg _).2.1, IntermediateField.smul_def,
      Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm, Finset.sum_comm (f := fun x i => r i * (a i x : K) * e x)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hz := Q.order_uniformizer hL.valNeZero
  have hzNe20 := Q.uniformizer_ne_zero4 hL.valNeZero
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (hXTwo ▸ Submodule.mem_top (x := Q.uniformizer5))
  choose m hm using fun j => exists_pow_mul_regular_of_mem_adjoin hU htNe15 (b j).2
  let N := ∑ j, m j
  have hmN : ∀ j, m j ≤ N := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hMElem : M (t ^ N * Q.uniformizer5) := by
    refine ⟨fun j => t ^ N * (b j : K), fun j => ?_, ?_⟩
    · have h1 : t ^ N * (b j : K) = t ^ (N - m j) * (t ^ m j * b j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hmN j)]
      show IsRegularRationalAt X.x c (t ^ N * (b j : K))
      rw [h1]
      refine local_fraction_mul ?_ (hm j)
      have h2 := local_fraction_aeval (x := X.x) (c := c) ((Polynomial.X - C c) ^ (N - m j))
      rwa [map_pow, map_sub, aeval_X, aeval_C] at h2
    · rw [← hb, Finset.mul_sum]
      simp only [IntermediateField.smul_def, smul_eq_mul, mul_assoc]
  have hdesc : ∀ j : ℕ, ∀ h, M h → h ≠ 0 → Q.order3 h = 1 + j * E → False := by
    intro j
    induction j with
    | zero =>
      intro h hM hh ho
      obtain ⟨hD0, hOrder20⟩ := deriv_ne_zero_and_ord_of_ord_eq_succ hL X Q hh (m := 0) (by rw [ho]; simp)
      have h1 := (Q.upperTail_iff_of_ne_zero hD0).mp (hMTail _ (hMDeriv h hM))
      rw [hOrder20, hKEq, hE] at h1
      push_cast at h1
      omega
    | succ j ih =>
      intro h hM hh ho
      obtain ⟨hD0, hOrder20⟩ := deriv_ne_zero_and_ord_of_ord_eq_succ hL X Q hh (m := (j + 1) * E) (by rw [ho]; push_cast; ring)
      exact ih _ (hMDeriv h hM) hD0 (by rw [hOrder20, hKEq, hE]; push_cast; ring)
  have hElemNe : t ^ N * Q.uniformizer5 ≠ 0 := mul_ne_zero (pow_ne_zero _ htNe15) hzNe20
  exact hdesc N _ hMElem hElemNe (by
    rw [hL.existence3 k K Q _ _ (pow_ne_zero _ htNe15) hzNe20, Q.order_pow18 hL.existence3 htNe15, hE, hz]; ring)

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
