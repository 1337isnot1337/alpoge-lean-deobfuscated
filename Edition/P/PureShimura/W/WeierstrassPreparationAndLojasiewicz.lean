/- Reading edition
Proves a Weierstrass preparation statement for analytic germs and an ultrafilter detection
principle for nonvanishing germs. Induction on the number of variables then yields the
local Łojasiewicz inequality.
-/

import P.PureShimura.A.AnalyticAlgebraicAuxiliaryStatements
import P.AdditionalResults.W.WeierstrassDivisionInstantiation

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.Z.LojasiewiczViaUltrafilters
open Filter Topology Polynomial GrowthBounds.C Asymptotics
variable {E F K Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Field K] [Fintype Y]

theorem exists_weierstrass_preparation (wd : hKDLeW) {P : (Option Y → ℂ) → ℂ} {μ : ℕ} (hP : AnalyticAt ℂ P 0)
    (hμ : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    ∃ (q : (Option Y → ℂ) → ℂ) (W : (EntrywiseAnalyticAt (Y → ℂ))[X]), AnalyticAt ℂ q 0 ∧ W.Monic ∧ W.map (evaluate4 0) = X ^ μ ∧
    ∀ᶠ w in 𝓝 0, q w ≠ 0 ∧ W.eval₂ (evaluate4 fun y => w (some y)) (w none) = q w * P w := by
  obtain ⟨q, W, h1, h2, h3⟩ := exists_weierstrass_div wd hP hμ (f := fun w => w none ^ μ) ((analyticAt_pi_iff.1 analyticAt_id _).pow μ)
  have a1 := analyticAt_optionElim_pair (Y := Y) (x := fun _ _ => 0) analyticAt_id analyticAt_const
  have a0 : (fun o : Option Y => o.elim (0 : ℂ) fun _ => (0 : ℂ)) = 0 := funext fun o => by cases o <;> rfl
  obtain ⟨g, g1, -, g2⟩ := (hP.comp_of_eq a1 a0).analyticOrderAt_eq_natCast.1 hμ
  have hComp10 := (analyticAt_const (v := (1 : ℂ))).sub ((h1.comp_of_eq a1 a0).mul g1)
  have hComp11 : ∀ᶠ u in 𝓝 (0 : ℂ), (W.map (evaluate4 0)).eval (0 + u) =
      (u - 0) ^ μ • (1 - q (fun o => o.elim u fun _ => 0) * g u) := by
    filter_upwards [(first_supplement_of_conjugation a1 a0).eventually h3, g2] with u e1 e2
    have hDivEq : u ^ μ = q (fun o => o.elim u fun _ => 0) * P (fun o => o.elim u fun _ => 0) + W.eval₂ (evaluate4 0) u := e1
    have hPFactor : P (fun o => o.elim u fun _ => 0) = (u - 0) ^ μ * g u := e2
    rw [eval_map, zero_add, smul_eq_mul]
    linear_combination -hDivEq - q (fun o => o.elim u fun _ => 0) * hPFactor
  have hWMapZero : W.map (evaluate4 0) = 0 := by_contra fun h => by
    have := (natCast_le_analyticOrderAt (analyticAt_poly_eval_shift _ 0)).2 ⟨_, hComp10, hComp11⟩
    rw [analyticOrderAt_poly_shift_eq_rootMultiplicity h, Nat.cast_le, le_rootMultiplicity_iff h] at this
    exact (degree_map_le.trans_lt h2).not_ge (by simpa using degree_le_of_dvd this h)
  have hEventuallyZero := (hComp10.frequently_zero_iff_eventually_zero.1 (((hComp11.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    eventually_mem_nhdsWithin).mono fun u e => (mul_eq_zero.1 (e.1.symm.trans (by simp [hWMapZero]))).resolve_left
      (pow_ne_zero _ (sub_ne_zero.2 e.2))).frequently).self_of_nhds
  refine ⟨q, X ^ μ - W, h1, monic_X_pow_sub h2, by simp [hWMapZero], ((h1.continuousAt.eventually_ne fun e : q 0 = 0 => ?_).and
    h3).mono fun w e => ⟨e.1, by rw [eval₂_sub, eval₂_X_pow, e.2, add_sub_cancel_right]⟩⟩
  have hConstZero : 1 - q (fun o => o.elim (0 : ℂ) fun _ => 0) * g 0 = 0 := hEventuallyZero
  simp [a0, e] at hConstZero
def hNPos4 (φ : EntrywiseAnalyticAt E →+* K) (h : EntrywiseAnalyticAt E) : Prop := ∃ (α : Type) (U : Ultrafilter α) (x : α → E), Tendsto x U (𝓝 0) ∧
  (∀ f, φ f = 0 → hgZero2 U x f = 0) ∧ hgZero2 U x h ≠ 0
def Loc (φ : EntrywiseAnalyticAt E →+* K) : Prop := ∀ f, (∀ᶠ x in 𝓝 0, evaluate4 x f = 0) → φ f = 0
variable (E K) in
def HasBoundedEqualityExpansion : Prop := ∀ (φ : EntrywiseAnalyticAt E →+* K) h, Loc φ → φ h ≠ 0 → hNPos4 φ h
theorem Loc.comp {φ : EntrywiseAnalyticAt F →+* K} (l : Loc φ) {B : F → E} (b1 : AnalyticAt ℂ B 0) (exists_injective_family_of_distinct_fibers : B 0 = 0) : Loc (φ.comp (compGerm b1 exists_injective_family_of_distinct_fibers)) :=
  fun _ h => l _ ((first_supplement_of_conjugation b1 exists_injective_family_of_distinct_fibers).eventually h)
theorem pull {A : E → F} {B : F → E} (a1 : AnalyticAt ℂ A 0) (a0 : A 0 = 0) (b1 : AnalyticAt ℂ B 0) (exists_injective_family_of_distinct_fibers : B 0 = 0)
    (e : ∀ y, A (B y) = y) {φ : EntrywiseAnalyticAt F →+* K} (l : Loc φ) {h : EntrywiseAnalyticAt F}
    (H : ∀ ψ : EntrywiseAnalyticAt E →+* K, Loc ψ → (∀ f, ψ (compGerm a1 a0 f) = φ f) → hNPos4 ψ (compGerm a1 a0 h)) : hNPos4 φ h := by
  have k : ∀ f, φ.comp (compGerm b1 exists_injective_family_of_distinct_fibers) (compGerm a1 a0 f) = φ f := fun f => congrArg φ (Subtype.ext (funext fun y => congrArg f.1 (e y)))
  obtain ⟨α, U, x, a, b, c⟩ := H _ (l.comp b1 exists_injective_family_of_distinct_fibers) k
  exact ⟨α, U, A ∘ x, (first_supplement_of_conjugation a1 a0).comp a, fun f z => b (compGerm a1 a0 f) ((k f).trans z), c⟩
theorem triv {φ : EntrywiseAnalyticAt E →+* K} (l : Loc φ) {h : EntrywiseAnalyticAt E} (hh : φ h ≠ 0) (H : ∀ f, φ f = 0 → ∀ᶠ x in 𝓝 0, evaluate4 x f = 0) : hNPos4 φ h := by
  have := frequently_iff_neBot.1 (not_eventually.1 (mt (l h) hh))
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝 0 ⊓ 𝓟 {x | ¬ evaluate4 x h = 0})
  exact ⟨E, U, id, hU.trans inf_le_left, fun f z => germ_eq_zero_iff_eventually.2 ((H f z).filter_mono (hU.trans inf_le_left)),
    germ_eq_zero_iff_eventually.not.2 (Ultrafilter.eventually_not.1 (le_principal_iff.1 (hU.trans inf_le_right)))⟩
theorem reg2 (wd : hKDLeW) (ih : HasBoundedEqualityExpansion (Y → ℂ) K) {φ : EntrywiseAnalyticAt (Option Y → ℂ) →+* K} (l : Loc φ) {h P} (hh : φ h ≠ 0) (p1 : φ P = 0)
    (p2 : ¬ ∀ᶠ u in 𝓝 0, P.1 (fun o => o.elim u fun _ => 0) = 0) : hNPos4 φ h := by
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.1 (analyticOrderAt_eq_top.not.2 p2)
  choose q W cartanForm_map_one _ complement_mul_add using fun f : EntrywiseAnalyticAt (Option Y → ℂ) => exists_weierstrass_div wd P.2 hμ.symm f.2
  obtain ⟨q0, standardInterpretation, hBase, hWidthBound, hTwoMulDistLe, hTernary⟩ := exists_weierstrass_preparation wd P.2 hμ.symm
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Option Y → ℂ))) o
  have hAnalyticSome : AnalyticAt ℂ (fun (w : Option Y → ℂ) y => w (some y)) 0 := analyticAt_pi_iff.2 fun y => c (some y)
  have a0 : ∀ (f q : EntrywiseAnalyticAt (Option Y → ℂ)) (W : (EntrywiseAnalyticAt (Y → ℂ))[X]), (∀ᶠ w in 𝓝 0, evaluate4 w f = evaluate4 w q * evaluate4 w P +
      W.eval₂ (evaluate4 fun y => w (some y)) (w none)) → W.eval₂ (φ.comp (compGerm hAnalyticSome rfl)) (φ ⟨_, c none⟩) = φ f := fun f q W e => by
    have := l (q * P + W.eval₂ (compGerm hAnalyticSome rfl) ⟨_, c none⟩ - f) (e.mono fun w e => by
      rw [map_sub, map_add, map_mul, e, hom_eval₂]; exact sub_self _)
    rwa [map_sub, map_add, map_mul, p1, mul_zero, zero_add, hom_eval₂, sub_eq_zero] at this
  have a1 := fun f => a0 f ⟨_, cartanForm_map_one f⟩ _ (complement_mul_add f)
  have a2 := (a0 0 (-⟨_, hBase⟩) standardInterpretation (hTernary.mono fun w e => by rw [e.2, map_neg, neg_mul]; exact (neg_add_cancel _).symm)).trans φ.map_zero
  obtain ⟨Q, t, a3, hQSpec, hQBound⟩ := curve_valuation_ratio_cases _ ⟨standardInterpretation, hWidthBound, a2⟩ ((a1 h).trans_ne hh)
  obtain ⟨α, U, x, hx, hComp10, hComp11⟩ := ih _ _ (l.comp hAnalyticSome rfl) hQSpec
  obtain ⟨θ, hθ⟩ := ((Ultrafilter.eventually_not.2 (germ_eq_zero_iff_eventually.not.1 hComp11)).mono fun s c => IsAlgClosed.exists_root (Q.map (evaluate4 (x s))) (by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul c)]
    exact (natDegree_pos_iff_degree_pos.1 a3).ne')).choice
  simp only [IsRoot, eval_map] at hθ
  obtain ⟨c1, c2⟩ := hQBound _ (hgZero2 U x) hComp10 hComp11 (Germ.coeRingHom _ θ) (eval2_germ_eq_zero_iff_eventually.2 hθ)
  have hCont := eval2_germ_eq_zero_iff_eventually.1 (c1 standardInterpretation a2)
  have hCoeffLeOne : ∀ᶠ y in 𝓝 0, ∀ j ∈ Finset.range μ, ‖evaluate4 y (standardInterpretation.coeff j)‖ ≤ 1 :=
    (eventually_all_finset _).2 fun j hj => (analyticAt_evalGerm_comp _ analyticAt_id rfl).continuousAt.norm.eventually_le_const (by
      show ‖evaluate4 0 (standardInterpretation.coeff j)‖ < 1
      rw [← coeff_map, hTwoMulDistLe]; simp [coeff_X_pow, (Finset.mem_range.1 hj).ne])
  obtain ⟨z, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (U.map θ) (le_principal_iff.2
    ((hCont.and (hx.eventually hCoeffLeOne)).mono fun s c => by
      have m := hWidthBound.map (evaluate4 (x s))
      have := IsRoot.norm_lt_cauchyBound m.ne_zero ((eval_map _ _).trans c.1)
      rw [cauchyBound, m.leadingCoeff, nnnorm_one, div_one, hWidthBound.natDegree_map, ← hWidthBound.natDegree_map (evaluate4 0), hTwoMulDistLe,
        natDegree_X_pow] at this
      exact mem_closedBall_zero_iff.2 (NNReal.coe_le_coe.2 (this.le.trans ((add_le_add (Finset.sup_le fun j hj =>
        by rw [coeff_map]; exact c.2 j hj) le_rfl).trans_eq one_add_one_eq_two)))))
  have hEvalZero : standardInterpretation.eval₂ (evaluate4 0) z = 0 := tendsto_nhds_unique_of_eventuallyEq ((analyticAt_eval4 standardInterpretation (a := ((0 : Y → ℂ), z)) analyticAt_fst rfl
    analyticAt_snd).continuousAt.tendsto.comp (Tendsto.prodMk_nhds hx hc)) tendsto_const_nhds hCont
  rw [← eval_map, hTwoMulDistLe, eval_pow, eval_X] at hEvalZero
  obtain rfl := eq_zero_of_pow_eq_zero hEvalZero
  have hTendsto : Tendsto (fun a (o : Option Y) => o.elim (θ a) (x a)) U (𝓝 0) := tendsto_pi_nhds.2 fun o => by
    cases o
    exacts [hc, tendsto_pi_nhds.1 hx _]
  have hEvalEq : ∀ f, ∀ᶠ a in U, evaluate4 (fun o : Option Y => o.elim (θ a) (x a)) f = (W f).eval₂ (evaluate4 (x a)) (θ a) := fun f => by
    filter_upwards [hTendsto.eventually (hTernary.and (complement_mul_add f)), hCont] with s d1 d2
    refine d1.2.trans ?_
    rw [(mul_eq_zero.1 (d1.1.2.symm.trans d2)).resolve_left d1.1.1, mul_zero, zero_add]; rfl
  exact ⟨α, U, _, hTendsto, fun f z => germ_eq_zero_iff_eventually.2 (((hEvalEq f).and (eval2_germ_eq_zero_iff_eventually.1 (c1 _ ((a1 f).trans z)))).mono fun s d => d.1.trans d.2),
    fun d => c2 (eval2_germ_eq_zero_iff_eventually.2 (((hEvalEq h).and (germ_eq_zero_iff_eventually.1 d)).mono fun s d => d.1.symm.trans d.2))⟩
theorem exists_bezout_on_zero_locus (wd : hKDLeW) (κ : Type) [Fintype κ] : HasBoundedEqualityExpansion (κ → ℂ) K := by
  refine Fintype.induction_empty_option (P := fun κ _ => HasBoundedEqualityExpansion (κ → ℂ) K) (fun A B _ e ih φ h l hh => ?_)
    (fun φ h l hh => triv l hh fun f z => .of_forall fun x => by_contra fun n => ?_) (fun Y _ ih φ h l hh => ?_) κ
  · let _ := Fintype.ofEquiv B e.symm
    exact pull (A := fun (w : A → ℂ) b => w (e.symm b)) (B := fun w a => w (e a))
      (analyticAt_pi_iff.2 fun b => analyticAt_pi_iff.1 analyticAt_id (e.symm b)) rfl
      (analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id (e a)) rfl (fun y => by simp) l
      fun ψ a b => ih ψ _ a ((b h).trans_ne hh)
  · have : f * ⟨fun _ => (evaluate4 x f)⁻¹, analyticAt_const⟩ = 1 := Subtype.ext (funext fun y => by
      rw [Subsingleton.elim y x]; exact mul_inv_cancel₀ n)
    simpa [z] using congrArg φ this
  by_cases H : ∀ f, φ f = 0 → ∀ v : Option Y → ℂ, v none ≠ 0 → ∀ᶠ u in 𝓝 (0 : ℂ), f.1 (u • v) = 0
  · exact triv l hh fun f z => joinedRays f.2 (H f z)
  simp only [not_forall] at H
  obtain ⟨P, p1, v, v0, p2⟩ := H
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Option Y → ℂ))) o
  have k := fun a : ℂ => (c none).mul (analyticAt_const (v := a))
  refine pull (analyticAt_optionElim_pair (k (v none)) (analyticAt_pi_iff.2 fun y => (c (some y)).add (k (v (some y))))) ?_
    (analyticAt_optionElim_pair (k (v none)⁻¹) (analyticAt_pi_iff.2 fun y => (c (some y)).sub (k ((v none)⁻¹ * v (some y))))) ?_ (fun y => ?_) l
    fun ψ a b => reg2 wd ih a ((b h).trans_ne hh) ((b P).trans p1) fun d => p2 (d.mono fun u e => Eq.trans (congrArg P.1 ?_) e)
  all_goals ext o; cases o <;> simp [v0, mul_assoc]

theorem local_lojasiewicz_inequality : LocalLojasiewiczInequality := fun κ ι _ _ f h p hf hh z => by
  have t : AnalyticAt ℂ (fun x => p + x) 0 := analyticAt_const.add analyticAt_id
  let J : Ideal (EntrywiseAnalyticAt (κ → ℂ)) := ⟨⟨⟨{g | g.1 =O[𝓝 0] fun x => ∑ i, ‖f i (p + x)‖}, IsBigO.add⟩, isBigO_zero _ _⟩, fun c g m =>
    ((c.2.continuousAt.tendsto.isBigO_one ℝ).mul m).congr_right fun _ => one_mul _⟩
  obtain ⟨N, hN⟩ : (⟨_, hh.comp_of_eq t (add_zero p)⟩ : EntrywiseAnalyticAt (κ → ℂ)) ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨a, b⟩
    by_contra n
    have k : ∀ g, (algebraMap _ (FractionRing (_ ⧸ P))).comp (Ideal.Quotient.mk P) g = 0 ↔ g ∈ P := fun g =>
      (IsFractionRing.to_map_eq_zero_iff (R := EntrywiseAnalyticAt (κ → ℂ) ⧸ P)).trans Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨α, U, x, c, d, e⟩ := exists_bezout_on_zero_locus weierstrass_division_holds κ _ _ (fun g y => (k g).2 (a (EventuallyEq.trans_isBigO y (isBigO_zero _ _))))
      ((k _).not.2 n)
    refine e (germ_eq_zero_iff_eventually.2 (((Tendsto.comp (t.continuousAt.tendsto.trans_eq (congrArg 𝓝 (add_zero p))) c).eventually z).mp
      ((eventually_all.2 fun i => germ_eq_zero_iff_eventually.1 (d ⟨_, (hf i).comp_of_eq t (add_zero p)⟩ ((k _).2 (a (isBigO_of_le _ fun y => ?_))))).mono
        fun _ u v => v u)))
    exact (Finset.single_le_sum (f := fun i => ‖f i (p + y)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_abs_self _)
  obtain ⟨C, hC⟩ := IsBigO.bound hN
  refine ⟨N, C, ?_⟩
  rw [← map_add_left_nhds_zero, eventually_map]
  exact hC.mono fun x e => (norm_pow _ _).ge.trans (e.trans_eq (by rw [Real.norm_of_nonneg (by positivity)]))

end PureShimura2.Z.LojasiewiczViaUltrafilters
