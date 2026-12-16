/- Reading edition
Builds the ring of analytic germs at zero with evaluation maps, then derives division with
polynomial remainder, monic preparation and an analytic root parametrization from an
assumed Weierstrass division principle.
-/

import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds.C
open Filter Topology Polynomial

def hKDLeW : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (E) in
def EntrywiseAnalyticAt : Subring (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  neg_mem' := AnalyticAt.neg
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const

def evaluate4 (x : E) : EntrywiseAnalyticAt E →+* ℂ := (Pi.evalRingHom _ x).comp (EntrywiseAnalyticAt E).subtype

theorem analyticAt_evalGerm_comp (f : EntrywiseAnalyticAt E) {x : F → E} {a : F} (hx : AnalyticAt ℂ x a) (h0 : x a = 0) :
    AnalyticAt ℂ (fun t => evaluate4 (x t) f) a := AnalyticAt.comp_of_eq f.2 hx h0

def compGerm {x : F → E} (hx : AnalyticAt ℂ x 0) (h0 : x 0 = 0) : EntrywiseAnalyticAt E →+* EntrywiseAnalyticAt F :=
  (Pi.ringHom fun t => evaluate4 (x t)).codRestrict _ fun f => analyticAt_evalGerm_comp f hx h0

theorem analyticAt_eval4 (W : (EntrywiseAnalyticAt E)[X]) {x : F → E} {y : F → ℂ} {a : F} (hx : AnalyticAt ℂ x a) (h0 : x a = 0)
    (hy : AnalyticAt ℂ y a) : AnalyticAt ℂ (fun t => W.eval₂ (evaluate4 (x t)) (y t)) a := by
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_evalGerm_comp _ hx h0).mul (hy.pow i)

theorem first_supplement_of_conjugation {x : F → E} (hx : AnalyticAt ℂ x 0) (h0 : x 0 = 0) : Tendsto x (𝓝 0) (𝓝 0) :=
  hx.continuousAt.tendsto.trans_eq (congrArg 𝓝 h0)

theorem analyticAt_poly_eval_shift (p : ℂ[X]) (c : ℂ) : AnalyticAt ℂ (fun u => p.eval (c + u)) 0 :=
  (p.differentiable.analyticAt _).comp (analyticAt_const.add analyticAt_id)

theorem analyticOrderAt_poly_shift_eq_rootMultiplicity {p : ℂ[X]} (h : p ≠ 0) (c : ℂ) :
    analyticOrderAt (fun u => p.eval (c + u)) 0 = p.rootMultiplicity c := by
  obtain ⟨q, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p h c
  refine (analyticAt_poly_eval_shift p c).analyticOrderAt_eq_natCast.2 ⟨_, analyticAt_poly_eval_shift q c, by simpa [dvd_iff_isRoot] using h2,
    .of_forall fun u => ?_⟩
  generalize p.rootMultiplicity c = n at h1
  simp [h1]

theorem analyticAt_optionElim_pair {Y : Type} [Fintype Y] {y : F → ℂ} {x : F → Y → ℂ} (hy : AnalyticAt ℂ y 0) (hx : AnalyticAt ℂ x 0) :
    AnalyticAt ℂ (fun t (o : Option Y) => o.elim (y t) (x t)) 0 :=
  analyticAt_pi_iff.2 fun o => by cases o; exacts [hy, analyticAt_pi_iff.1 hx _]

section
variable (wd : hKDLeW) {Y : Type} [Fintype Y] {P : (Option Y → ℂ) → ℂ} {μ : ℕ} (hP : AnalyticAt ℂ P 0)
  (hμ : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞))
include wd hP hμ

theorem exists_weierstrass_div {f : (Option Y → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) : ∃ (q : (Option Y → ℂ) → ℂ) (W : (EntrywiseAnalyticAt (Y → ℂ))[X]),
    AnalyticAt ℂ q 0 ∧ W.degree < μ ∧ ∀ᶠ w in 𝓝 0, f w = q w * P w + W.eval₂ (evaluate4 fun y => w (some y)) (w none) := by
  obtain ⟨q, r, h1, h2, h3⟩ := wd Y P μ hP hμ f hf
  refine ⟨q, _, h1, degree_sum_fin_lt fun i => ⟨r i, h2 i⟩, h3.mono fun w e => e.trans ?_⟩
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  rfl

theorem exists_weierstrass_polynomial : ∃ (q : (Option Y → ℂ) → ℂ) (W : (EntrywiseAnalyticAt (Y → ℂ))[X]), W.Monic ∧ W.map (evaluate4 0) = X ^ μ ∧
    ∀ᶠ w in 𝓝 0, q w ≠ 0 ∧ W.eval₂ (evaluate4 fun y => w (some y)) (w none) = q w * P w := by
  obtain ⟨q, W, h1, h2, h3⟩ := exists_weierstrass_div wd hP hμ (f := fun w => w none ^ μ) ((analyticAt_pi_iff.1 analyticAt_id _).pow μ)
  have a1 := analyticAt_optionElim_pair (Y := Y) (x := fun _ _ => 0) analyticAt_id analyticAt_const
  have a0 : (fun o : Option Y => o.elim (0 : ℂ) fun _ => (0 : ℂ)) = 0 := funext fun o => by cases o <;> rfl
  obtain ⟨g, g1, -, g2⟩ := (hP.comp_of_eq a1 a0).analyticOrderAt_eq_natCast.1 hμ
  have hComp10 := (analyticAt_const (v := (1 : ℂ))).sub ((h1.comp_of_eq a1 a0).mul g1)
  have hEvalShift : ∀ᶠ u in 𝓝 (0 : ℂ), (W.map (evaluate4 0)).eval (0 + u) =
      (u - 0) ^ μ • (1 - q (fun o => o.elim u fun _ => 0) * g u) := by
    filter_upwards [(first_supplement_of_conjugation a1 a0).eventually h3, g2] with u e1 e2
    have hDivEq : u ^ μ = q (fun o => o.elim u fun _ => 0) * P (fun o => o.elim u fun _ => 0) + W.eval₂ (evaluate4 0) u := e1
    have hPFactor : P (fun o => o.elim u fun _ => 0) = (u - 0) ^ μ * g u := e2
    rw [eval_map, zero_add, smul_eq_mul]
    linear_combination -hDivEq - q (fun o => o.elim u fun _ => 0) * hPFactor
  have hWMapZero : W.map (evaluate4 0) = 0 := by_contra fun h => by
    have := (natCast_le_analyticOrderAt (analyticAt_poly_eval_shift _ 0)).2 ⟨_, hComp10, hEvalShift⟩
    rw [analyticOrderAt_poly_shift_eq_rootMultiplicity h, Nat.cast_le, le_rootMultiplicity_iff h] at this
    exact (degree_map_le.trans_lt h2).not_ge (by simpa using degree_le_of_dvd this h)
  have hEventuallyZero := (hComp10.frequently_zero_iff_eventually_zero.1 (((hEvalShift.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    eventually_mem_nhdsWithin).mono fun u e => (mul_eq_zero.1 (e.1.symm.trans (by simp [hWMapZero]))).resolve_left
      (pow_ne_zero _ (sub_ne_zero.2 e.2))).frequently).self_of_nhds
  refine ⟨q, X ^ μ - W, monic_X_pow_sub h2, by simp [hWMapZero], ((h1.continuousAt.eventually_ne fun e : q 0 = 0 => ?_).and
    h3).mono fun w e => ⟨e.1, by rw [eval₂_sub, eval₂_X_pow, e.2, add_sub_cancel_right]⟩⟩
  have hConstZero : 1 - q (fun o => o.elim (0 : ℂ) fun _ => 0) * g 0 = 0 := hEventuallyZero
  simp [a0, e] at hConstZero

end

theorem analyticAt_pow_id (e : ℕ) : AnalyticAt ℂ (fun t : ℂ => t ^ e) 0 := analyticAt_id.pow e

theorem exists_weighted_pow_factorization (a : ℕ → EntrywiseAnalyticAt ℂ) (w : ℕ → ℕ) (s : Finset ℕ) (hw : ∀ j ∈ s, 0 < w j)
    (h : ∃ j ∈ s, ¬ ∀ᶠ t in 𝓝 0, evaluate4 t (a j) = 0) : ∃ (e r : ℕ) (b : ℕ → EntrywiseAnalyticAt ℂ), e ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, ∀ j ∈ s, evaluate4 (t ^ e) (a j) = t ^ (r * w j) * evaluate4 t (b j)) ∧ (∃ j ∈ s, evaluate4 0 (b j) ≠ 0) ∧
      ∀ j, a j = 0 → b j = 0 := by
  classical
  choose! n g g1 g2 hComp10 using fun j => (analyticAt_evalGerm_comp (a j) analyticAt_id rfl).exists_eventuallyEq_pow_smul_nonzero_iff.2
  obtain ⟨k, hk, hm⟩ := (s.filter fun j => ¬ ∀ᶠ t in 𝓝 0, evaluate4 t (a j) = 0).exists_min_image (fun j => (n j : ℚ) / w j)
    (h.imp fun j => Finset.mem_filter.2)
  obtain ⟨k1_2, k2⟩ := Finset.mem_filter.1 hk
  have e0 := (hw k k1_2).ne'
  refine ⟨w k, n k, fun j => if h : ∀ᶠ t in 𝓝 0, evaluate4 t (a j) = 0 then 0 else ⟨fun t => t ^ (w k * n j - n k * w j) *
    g j (t ^ w k), (analyticAt_pow_id _).mul ((g1 j h).comp_of_eq (analyticAt_pow_id _) (zero_pow e0))⟩, e0,
    (eventually_all_finset s).2 fun j hj => ?_, ⟨k, k1_2, ?_⟩, fun j e => dif_pos (by simp [e])⟩
  · beta_reduce
    split_ifs with h
    · simpa using (first_supplement_of_conjugation (analyticAt_pow_id _) (zero_pow e0)).eventually h
    have h1 := hm j (Finset.mem_filter.2 ⟨hj, h⟩)
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (hw k k1_2)) (Nat.cast_pos.2 (hw j hj)), mul_comm (n j : ℚ)] at h1
    refine ((first_supplement_of_conjugation (analyticAt_pow_id _) (zero_pow e0)).eventually (hComp10 j h)).mono fun t e => e.trans ?_
    show (t ^ w k - 0) ^ n j * _ = _ * (_ * _)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by exact_mod_cast h1), sub_zero, pow_mul]
  · beta_reduce
    rw [dif_neg k2]
    show (0 : ℂ) ^ _ * _ ≠ 0
    rw [mul_comm (w k), Nat.sub_self, pow_zero, one_mul, zero_pow e0]
    exact g2 k k2

theorem exists_fractional_power_root (wd : hKDLeW) (m : ℕ) : ∀ (W : (EntrywiseAnalyticAt ℂ)[X]) (c : ℂ), (W.map (evaluate4 0)).rootMultiplicity c = m + 1 →
    ∃ (e : ℕ) (y : ℂ → ℂ), e ≠ 0 ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 0, W.eval₂ (evaluate4 (s ^ e)) (y s) = 0 := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro W c hc
  obtain ⟨q, hQSpec, h1, h2, h3⟩ := exists_weierstrass_polynomial wd (analyticAt_eval4 W (x := fun w : Option Unit → ℂ => w (some ())) (y := fun w => c + w none)
    (analyticAt_pi_iff.1 analyticAt_id _) rfl (analyticAt_const.add (analyticAt_pi_iff.1 analyticAt_id _)))
    (μ := m + 1) (by
      rw [← hc, ← analyticOrderAt_poly_shift_eq_rootMultiplicity fun e => by simp [e] at hc]
      simp only [eval_map]; rfl)
  have d1 : hQSpec.natDegree = m + 1 := by rw [← h1.natDegree_map (evaluate4 0), h2, natDegree_X_pow]
  have u1 : AnalyticAt ℂ (fun (s : ℂ) (_ : Unit) => s) 0 := analyticAt_pi_iff.2 fun _ => analyticAt_id
  obtain ⟨a, ha⟩ : ∃ a : EntrywiseAnalyticAt (Unit → ℂ), hQSpec.coeff m + (m + 1 : ℕ) * a = 0 :=
    ⟨-hQSpec.coeff m * ⟨fun _ => ((m + 1 : ℕ) : ℂ)⁻¹, analyticAt_const⟩, Subtype.ext (funext fun x => by
      show (hQSpec.coeff m).1 x + ((m + 1 : ℕ) : ℂ) * (-(hQSpec.coeff m).1 x * _) = 0
      field_simp; ring)⟩
  obtain ⟨taylorLift, hLiftEq⟩ : ∃ U, U = (taylor a hQSpec).map (compGerm u1 rfl) := ⟨_, rfl⟩
  have hTaylorMonic : (taylor a hQSpec).Monic := (leadingCoeff_taylor _ _).trans h1
  have d3 : taylorLift.natDegree = m + 1 := by rw [hLiftEq, hTaylorMonic.natDegree_map, natDegree_taylor, d1]
  have hCoeffVanish : taylorLift.coeff m = 0 := by
    rw [hLiftEq, coeff_map, taylor_coeff, eval_eq_sum_range' (n := 2) ((natDegree_hasseDeriv_le _ _).trans_lt (by omega))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff, zero_add, add_comm 1 m, Nat.choose_self,
      Nat.choose_succ_self_right, (d1 ▸ h1.coeff_natDegree : hQSpec.coeff (m + 1) = 1), Nat.cast_one, one_mul, mul_one,
      pow_zero, pow_one, ha, map_zero]
  suffices H : ∃ (e : ℕ) (y : ℂ → ℂ), e ≠ 0 ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 0, taylorLift.eval₂ (evaluate4 (s ^ e)) (y s) = 0 by
    obtain ⟨e, y, e0, hYSpec, y2⟩ := H
    have hCompEq := u1.comp_of_eq (analyticAt_pow_id e) (zero_pow e0)
    have hPowFunZero : (fun _ : Unit => (0 : ℂ) ^ e) = 0 := funext fun _ => zero_pow e0
    have hSumBound := hYSpec.add (analyticAt_evalGerm_comp a hCompEq hPowFunZero)
    have hEvalVanish : ∀ᶠ s in 𝓝 0, hQSpec.eval₂ (evaluate4 fun _ => s ^ e) (y s + evaluate4 (fun _ => s ^ e) a) = 0 := y2.mono fun s e => by
      rwa [hLiftEq, eval₂_map, taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C] at e
    have hEvalAtZero := hEvalVanish.self_of_nhds
    rw [← eval_map, show hQSpec.map (evaluate4 fun _ => (0 : ℂ) ^ e) = _ from hPowFunZero ▸ h2, eval_pow, eval_X] at hEvalAtZero
    refine ⟨e, _, e0, (analyticAt_const (v := c)).add hSumBound, (((first_supplement_of_conjugation (analyticAt_optionElim_pair hSumBound hCompEq) (funext fun o => by
      cases o; exacts [eq_zero_of_pow_eq_zero hEvalAtZero, zero_pow e0])).eventually h3).and hEvalVanish).mono fun s e => ?_⟩
    exact (mul_eq_zero.1 (e.1.2.symm.trans e.2)).resolve_left e.1.1
  by_cases h0 : ∀ᶠ t in 𝓝 0, evaluate4 t (taylorLift.coeff 0) = 0
  · exact ⟨1, fun _ => 0, one_ne_zero, analyticAt_const, by simpa [eval₂_at_zero] using h0⟩
  obtain ⟨e, r, b, e0, hWeightSpec, ⟨k, k1_2, k2⟩, hRootBound⟩ := exists_weighted_pow_factorization taylorLift.coeff (fun j => m + 1 - j) (Finset.range (m + 1))
    (fun j hj => Nat.sub_pos_of_lt (Finset.mem_range.1 hj)) ⟨0, by simp, h0⟩
  obtain ⟨topPoly, hTopPolyEq⟩ : ∃ U : (EntrywiseAnalyticAt ℂ)[X], U = X ^ (m + 1) + ∑ j : Fin (m + 1), C (b j) * X ^ (j : ℕ) := ⟨_, rfl⟩
  have hMonicDegree : (topPoly.map (evaluate4 0)).IsMonicOfDegree (m + 1) := by
    have := monic_X_pow_add (degree_sum_fin_lt fun j : Fin (m + 1) => b j)
    refine ⟨?_, hTopPolyEq ▸ this.map _⟩
    rw [hTopPolyEq, this.natDegree_map, natDegree_add_eq_left_of_degree_lt ((degree_sum_fin_lt _).trans_eq
      (degree_X_pow _).symm), natDegree_X_pow]
  have hCoeffLowEq : ∀ j < m + 1, (topPoly.map (evaluate4 0)).coeff j = evaluate4 0 (b j) := fun j hj => by
    rw [coeff_map, hTopPolyEq, Fin.sum_univ_eq_sum_range fun j => C (b j) * X ^ j]
    simp [coeff_X_pow, hj.ne, hj, Nat.lt_succ_iff.1 hj]
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_root (topPoly.map (evaluate4 0)) (natDegree_pos_iff_degree_pos.1 (hMonicDegree.1 ▸ m.succ_pos)).ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hMonicDegree.2.ne_zero).2 hc').ne'
  obtain ⟨e', z, e1, hTraceBound, hGramBound⟩ := ih n (not_le.1 fun l => k2 (by
    have a1 := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C c').pow (m + 1)) hMonicDegree.2
      ((le_rootMultiplicity_iff hMonicDegree.2.ne_zero).1 (hn ▸ Nat.succ_le_succ l)) (by simp [hMonicDegree.1])
    have a2 := hCoeffLowEq m m.lt_succ_self
    rw [hRootBound m hCoeffVanish, a1, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow] at a2
    rw [← hCoeffLowEq k (Finset.mem_range.1 k1_2), a1, show c' = 0 by simpa [Nat.cast_add_one_ne_zero] using a2]
    simp [coeff_X_pow, (Finset.mem_range.1 k1_2).ne])) topPoly c' hn
  refine ⟨e' * e, fun s => (s ^ e') ^ r * z s, mul_ne_zero e1 e0, ((analyticAt_pow_id e').pow r).mul hTraceBound,
    (((first_supplement_of_conjugation (analyticAt_pow_id _) (zero_pow e1)).eventually hWeightSpec).and hGramBound).mono fun s h => ?_⟩
  beta_reduce
  rw [pow_mul]
  generalize s ^ e' = t at h
  refine Eq.trans ?_ (mul_eq_zero_of_right ((t ^ r) ^ (m + 1)) h.2)
  conv_lhs => rw [eval₂_eq_sum_range, d3, Finset.sum_range_succ, add_comm, mul_pow,
    (d3 ▸ (hLiftEq ▸ hTaylorMonic.map _ : taylorLift.Monic).coeff_natDegree : taylorLift.coeff (m + 1) = 1), map_one, one_mul]
  rw [hTopPolyEq, Fin.sum_univ_eq_sum_range fun j => C (b j) * X ^ j, eval₂_add, eval₂_finsetSum, mul_add, Finset.mul_sum,
    eval₂_X_pow]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj => ?_)
  rw [h.1 j hj, eval₂_mul, eval₂_C, eval₂_X_pow, pow_mul, ← pow_sub_mul_pow (t ^ r) (Finset.mem_range.1 hj).le]
  ring

end GrowthBounds.C
