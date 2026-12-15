/- Reading edition
Combines local polynomial evaluation estimates with a height bound for an algebraic
parameter to control the logarithmic heights of normalized chart coordinates.
-/

module
public import P.Consequences.E.EffectiveChartLiftData
public import P.Consequences.L.LocalToGlobalLogHeightBounds
public import P.Consequences.H.HeightBoundsFromIntegerRootRelations
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma abs_int_cast_le_nat_abs2 {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (n : ℤ) :
    v (n : F) ≤ (n.natAbs : ℝ) := by
  rw [← AbsoluteValue.apply_natAbs_eq]
  exact v.apply_nat_le_self _

private lemma finite_place_is_nonarchimedean {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) : IsNonarchimedean w.1 :=
  fun x y => FinitePlace.add_le w x y

private lemma sum_infinite_place_mult_eq_finrank {F : Type} [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

private lemma log_two_pow_le (g : ℕ) : Real.log (2 ^ g) ≤ g := by
  rw [Real.log_pow]
  have := Real.log_two_lt_d9
  nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

open Classical in
theorem logHeight_parameter_le_of_bounded {g : ℕ} {k : Type} [Field k] {θ : k}
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (hb : Bounded2 g μ) (hθ : aeval (fun _ => θ) μ = 0)
    (F : Type) [Field F] [NumberField F] [Algebra k F] :
    logHeight₁ (algebraMap k F θ) ≤ finrank ℚ F * g := by
  set t := algebraMap k F θ
  have ht : aeval (fun _ : Unit => t) μ = 0 := by
    rw [show (fun _ : Unit => t) = algebraMap k F ∘ fun _ => θ from rfl, aeval_algebraMap_apply,
      hθ, map_zero]
  obtain ⟨q, hQProp, hqt, hqs⟩ := exists_int_annihilator_coeff_sum_le hμ hb ht
  set c : F := (q.leadingCoeff : F)
  have hc : c ≠ 0 := Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQProp)
  have hBoundApplied := leading_coeff_and_root_abs_bounds hQProp hqt (B := 2 ^ g) (by exact_mod_cast hqs)
  set Y : AbsoluteValue F ℝ → ℝ := fun v => if IsNonarchimedean v then 0 else Real.log (2 ^ g)
  have hloc : ∀ v : AbsoluteValue F ℝ, 1 * Real.log (⨆ i, v (![t, 1] i)) +
      0 * Real.log (⨆ i, v (![(1 : F)] i)) + 1 * Real.log (v c) ≤ Y v + 0 := by
    intro v
    have hcpos : 0 < v c := v.pos hc
    have hsup : 0 < ⨆ i, v (![t, 1] i) :=
      lt_of_lt_of_le (by simp) (Finite.le_ciSup_of_le (1 : Fin 2) le_rfl)
    have hle : (⨆ i, v (![t, 1] i)) * v c ≤ if IsNonarchimedean v then 1 else 2 ^ g := by
      rw [Real.iSup_mul_of_nonneg hcpos.le]
      refine ciSup_le fun i => ?_
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [mul_comm, ← map_mul]
        split_ifs with hWitness
        · exact ((hBoundApplied v).2 hWitness).1
        · exact (hBoundApplied v).1.1
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one,
          one_mul]
        split_ifs with hWitness
        · exact ((hBoundApplied v).2 hWitness).2
        · exact (hBoundApplied v).1.2
    have hLogBound28 := Real.log_le_log (mul_pos hsup hcpos) hle
    rw [Real.log_mul hsup.ne' hcpos.ne'] at hLogBound28
    simp only [Y]
    split_ifs at hLogBound28 ⊢ <;> linarith [Real.log_one]
  have hY : (Function.support fun w : FinitePlace F => Y w.1).Finite := by
    refine Set.finite_empty.subset fun w hw => hw ?_
    simp [Y, finite_place_is_nonarchimedean w]
  have key := logHeight_bound_of_local_bounds ![t, 1] ![(1 : F)] c (by simp) (by simp) hc 1 0 1 Y
    (fun _ => 0) hloc hY (by simp)
  have hfin : ∑ᶠ w : FinitePlace F, (Y w.1 + 0) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    simp [Y, finite_place_is_nonarchimedean w]
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Y w.1 + 0) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (g * 1) := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [Y, add_zero, mul_one]
    split_ifs
    · positivity
    · exact log_two_pow_le g
  rw [← Finset.sum_mul, sum_infinite_place_mult_eq_finrank, mul_one] at hinf
  rw [logHeight₁_eq_logHeight]
  linarith

private lemma abs_sum_le_of_nonarchimedean3 {F α : Type} [Field F] {v : AbsoluteValue F ℝ}
    (hWitness : IsNonarchimedean v) (s : Finset α) (f : α → F) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, v (f i) ≤ C) : v (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWitness _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

open Classical in
private lemma abs_aeval_le_of_bounded {σ F : Type} [Finite σ] [Field F] (v : AbsoluteValue F ℝ) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) {y : σ → F} {R : ℝ} (hR : 1 ≤ R)
    (hy : ∀ i, v (y i) ≤ R) :
    v (aeval y P) ≤ (if IsNonarchimedean v then 1 else 2 ^ g) * R ^ g := by
  have := Fintype.ofFinite σ
  have hProdValLe : ∀ d ∈ P.support, v (∏ i, y i ^ d i) ≤ R ^ g := by
    intro d hd
    rw [map_prod]
    calc ∏ i, v (y i ^ d i) ≤ ∏ i, R ^ d i :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => by
            rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg _) (hy i) _
      _ = R ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ R ^ g := by
          refine pow_le_pow_right₀ hR ((le_of_eq ?_).trans ((le_totalDegree hd).trans hP.1))
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [aeval_def, eval₂_eq']
  split_ifs with hWitness
  · rw [one_mul]
    refine abs_sum_le_of_nonarchimedean3 hWitness _ _ (pow_nonneg (zero_le_one.trans hR) _)
      fun d hd => ?_
    rw [map_mul]
    have hc : v (algebraMap ℤ F (P.coeff d)) ≤ 1 := by
      rw [eq_intCast]
      exact hWitness.apply_intCast_le_one (by simp) v.map_one (fun b ↦ v.map_neg b)
    calc _ ≤ 1 * R ^ g := mul_le_mul hc (hProdValLe d hd) (v.nonneg _) zero_le_one
      _ = R ^ g := one_mul _
  · refine (v.sum_le _ _).trans ?_
    calc ∑ d ∈ P.support, v (algebraMap ℤ F (P.coeff d) * ∏ i, y i ^ d i)
          ≤ ∑ d ∈ P.support, ((P.coeff d).natAbs : ℝ) * R ^ g :=
            Finset.sum_le_sum fun d hd => by
              rw [map_mul, eq_intCast]
              exact mul_le_mul (abs_int_cast_le_nat_abs2 v _) (hProdValLe d hd) (v.nonneg _) (Nat.cast_nonneg _)
      _ = (∑ d ∈ P.support, ((P.coeff d).natAbs : ℝ)) * R ^ g := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ g * R ^ g := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hR) _)
          exact_mod_cast hP.2

private lemma iSup_abs_pos_of_coord_ne_zero {F : Type} [Field F] {n : ℕ} (v : AbsoluteValue F ℝ)
    {z : Fin n → F} {b : Fin n} (hb : z b ≠ 0) : 0 < ⨆ i, v (z i) :=
  (v.pos hb).trans_le (Finite.le_ciSup_of_le b le_rfl)

private lemma finite_support_pos_log_finite_place2 {F : Type} [Field F] [NumberField F] (t : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w.1 t)).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  refine (FinitePlace.hasFiniteMulSupport ht).subset fun w hw h1 => hw ?_
  have hValOne : w.1 t = 1 := h1
  simp [hValOne]

open Classical in
private lemma logHeight_homogeneous_pair_le {k : Type} [Field k] {θ : k} {g : ℕ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded2 g qs) {e : ℕ}
    (hs : (specialise2 θ qs).IsHomogeneous e) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {z : Fin (r + 1) → F} {b : Fin (r + 1)} (hb : z b ≠ 0) :
    logHeight ![aeval z (specialise2 θ qs), z b ^ e] ≤
      e * logHeight z + finrank ℚ F * g + g * logHeight₁ (algebraMap k F θ) := by
  set t := algebraMap k F θ
  set C : AbsoluteValue F ℝ → ℝ := fun v => if IsNonarchimedean v then 1 else 2 ^ g
  set Y : AbsoluteValue F ℝ → ℝ := fun v => Real.log (C v) + g * Real.posLog (v t)
  have hz : z ≠ 0 := fun h => hb (by simp [h])
  have hOneLeC : ∀ v, 1 ≤ C v := fun v => by
    simp only [C]; split_ifs
    · exact le_rfl
    · exact one_le_pow₀ (by norm_num)
  have hloc : ∀ v : AbsoluteValue F ℝ,
      1 * Real.log (⨆ i, v (![aeval z (specialise2 θ qs), z b ^ e] i)) +
        (-(e : ℝ)) * Real.log (⨆ i, v (z i)) + 0 * Real.log (v 1) ≤ Y v + 0 := by
    intro v
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => v (z i))
    have hM := iSup_abs_pos_of_coord_ne_zero v hb
    set M := ⨆ i, v (z i)
    have hzi : z i ≠ 0 := fun h => by rw [h, map_zero] at hi; exact hM.ne' hi.symm
    set R := max 1 (v t)
    have hR : 1 ≤ R := le_max_left _ _
    set y : Fin (r + 1) → F := fun l => z l / z i
    have hy : ∀ l, v (y l) ≤ 1 := fun l => by
      simp only [y, map_div₀]
      rw [div_le_one (v.pos hzi), hi]
      exact Finite.le_ciSup_of_le l le_rfl
    have hZFactor : z = fun l => z i * y l := funext fun l => by
      simp only [y]
      field_simp
    have hzy : aeval z (specialise2 θ qs) =
        z i ^ e * aeval (fun o : Option (Fin (r + 1)) => o.elim t y) qs := by
      conv_lhs => rw [hZFactor]
      rw [hs.aeval_const_mul, aeval_specialise_option]
    have hValAux := abs_aeval_le_of_bounded v hq hR (y := fun o : Option (Fin (r + 1)) => o.elim t y)
      fun o => by
        cases o
        · exact le_max_right _ _
        · exact (hy _).trans hR
    have hOneLeProd : 1 ≤ C v * R ^ g := one_le_mul_of_one_le_of_one_le (hOneLeC v) (one_le_pow₀ hR)
    have hsup : ⨆ j, v (![aeval z (specialise2 θ qs), z b ^ e] j) ≤ M ^ e * (C v * R ^ g) := by
      refine ciSup_le fun j => ?_
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [hzy, map_mul, map_pow, hi]
        exact mul_le_mul_of_nonneg_left hValAux (pow_nonneg hM.le _)
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_pow]
        calc v (z b) ^ e ≤ M ^ e :=
              pow_le_pow_left₀ (v.nonneg _) (Finite.le_ciSup_of_le b le_rfl) _
          _ ≤ M ^ e * (C v * R ^ g) := le_mul_of_one_le_right (pow_nonneg hM.le _) hOneLeProd
    have hpos : 0 < ⨆ j, v (![aeval z (specialise2 θ qs), z b ^ e] j) :=
      (v.pos (pow_ne_zero e hb)).trans_le (Finite.le_ciSup_of_le (1 : Fin 2) le_rfl)
    have hLogBound28 := Real.log_le_log hpos hsup
    rw [Real.log_mul (pow_pos hM _).ne' (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hLogBound28
    have hLogR : Real.log R = Real.posLog (v t) := (Real.posLog_eq_log_max_one (v.nonneg t)).symm
    simp only [Y]
    rw [← hLogR]
    linarith
  have hY : (Function.support fun w : FinitePlace F => Y w.1).Finite := by
    refine (finite_support_pos_log_finite_place2 t).subset fun w hw h0 => hw ?_
    have hPosLogZero : Real.posLog (w.1 t) = 0 := h0
    simp [Y, C, finite_place_is_nonarchimedean w, hPosLogZero]
  have key := logHeight_bound_of_local_bounds ![aeval z (specialise2 θ qs), z b ^ e] z 1
    (fun h => pow_ne_zero e hb (by simpa using congr_fun h 1)) hz one_ne_zero 1 (-(e : ℝ)) 0 Y
    (fun _ => 0) hloc hY (by simp)
  have hfin : ∑ᶠ w : FinitePlace F, (Y w.1 + 0) =
      g * ∑ᶠ w : FinitePlace F, Real.posLog (w.1 t) := by
    rw [mul_finsum]
    refine finsum_congr fun w => ?_
    simp [Y, C, finite_place_is_nonarchimedean w]
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Y w.1 + 0) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * g +
        g * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w.1 t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hLogCLe : Real.log (C w.1) ≤ g := by
      simp only [C]; split_ifs
      · simp
      · exact log_two_pow_le g
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    simp only [Y, add_zero]
    nlinarith
  rw [← Finset.sum_mul, sum_infinite_place_mult_eq_finrank] at hinf
  have hh := NumberField.logHeight₁_eq t
  simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at hh
  have : logHeight₁ t = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w.1 t) +
      ∑ᶠ w : FinitePlace F, Real.posLog (w.1 t) := hh
  nlinarith

theorem chartPoint_section_eq {k : Type} [Field k] (θ : k)
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} (hs : (specialise2 θ qs).IsHomogeneous e)
    {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F} {o : Fin (r + 1)} (ho : z o ≠ 0)
    (b : B) (hb : z b.1 ≠ 0) :
    chartPoint θ qs e z o (ChartVariable.sectionRatio b) = aeval z (specialise2 θ qs) / z b.1 ^ e := by
  change aeval (fun l => z l / z o) (specialise2 θ qs) / (z b / z o) ^ e = _
  have hDivEq : (fun l => z l / z o) = fun l => (z o)⁻¹ * z l := funext fun l => div_eq_inv_mul _ _
  rw [hDivEq, hs.aeval_const_mul, div_pow, inv_pow]
  field_simp

theorem logHeight_chartPoint_le {k : Type} [Field k] {θ : k} {g : ℕ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded2 g qs) {e : ℕ}
    (hs : (specialise2 θ qs).IsHomogeneous e) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {z : Fin (r + 1) → F} {o : Fin (r + 1)} (ho : z o ≠ 0) (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    (i : ChartVariable r B) :
    logHeight₁ (chartPoint θ qs e z o i) ≤
      (e + 1) * logHeight z + finrank ℚ F * (g + 1) + (g + 1) * logHeight₁ (algebraMap k F θ) := by
  have hquot : ∀ l l', logHeight₁ (z l / z l') ≤ logHeight z := fun l l' => by
    rw [logHeight₁_div_eq_logHeight]
    have : ![z l, z l'] = z ∘ ![l, l'] := by
      funext j; fin_cases j <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hz := logHeight_nonneg z
  have hθ := zero_le_logHeight₁ (algebraMap k F θ)
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
  · change logHeight₁ (algebraMap k F θ) ≤ _
    nlinarith
  · change logHeight₁ (z l / z o) ≤ _
    nlinarith [hquot l o]
  · change logHeight₁ (z l / z o / (z b / z o)) ≤ _
    rw [div_div_div_cancel_right₀ ho]
    nlinarith [hquot l b.1]
  · change logHeight₁ (1 + z l / z o / (z b / z o)) ≤ _
    rw [div_div_div_cancel_right₀ ho]
    have h1 := logHeight₁_add_le (1 : F) (z l / z b.1)
    rw [logHeight₁_one, totalWeight_eq_finrank] at h1
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith [hquot l b.1]
  · have hb : z b.1 ≠ 0 := (hB b.1).mp b.2
    change logHeight₁ (chartPoint θ qs e z o (ChartVariable.sectionRatio b)) ≤ _
    rw [chartPoint_section_eq θ hs ho b hb, logHeight₁_div_eq_logHeight]
    nlinarith [logHeight_homogeneous_pair_le hq hs hb]

end Vojta

end ArithmeticResults.GeneratedCotangent2
