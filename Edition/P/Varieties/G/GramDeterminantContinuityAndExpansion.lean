/- Reading edition
Expands multilinear maps in coordinate bases, computes Gram determinants of transferred
families, and proves continuity, local linear vanishing and analyticity of Gram and
coefficient determinants.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework
set_option autoImplicit false

noncomputable section
open Filter Topology SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
open Matrix hiding vec
open scoped InnerProductSpace
namespace ProjectiveVarieties2.IteratedDerivativeFrames
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p m ρ j : ℕ}

theorem exists_spanning_independent_subfamily {X ι : Type} [Fintype ι] (x : X → ι → H) (h : ∃ φ I, x φ I ≠ 0) : ∃ (ρ : ℕ) (I₀ : Fin ρ → ι), 0 < ρ ∧
    (∃ φ, LinearIndependent ℂ fun a => x φ (I₀ a)) ∧ ∀ φ, LinearIndependent ℂ (fun a => x φ (I₀ a)) →
      ∀ I, ∃ c : Fin ρ → ℂ, ∑ a, c a • x φ (I₀ a) = x φ I := by
  classical
  have ex : ∃ r, ¬ ∃ (φ : X) (I₀ : Fin (r + 1) → ι), LinearIndependent ℂ fun a => x φ (I₀ a) := ⟨Fintype.card ι, by
    rintro ⟨φ, I₀, l⟩
    simpa using Fintype.card_le_of_injective I₀ (Function.Injective.of_comp (f := x φ) l.injective)⟩
  have h1 := Nat.find_spec ex
  have h2 := fun r => Nat.find_min ex (m := r)
  generalize Nat.find ex = r at h1 h2
  rcases r with _ | r
  · obtain ⟨φ, I, n⟩ := h
    exact (h1 ⟨φ, fun _ => I, (linearIndependent_unique_iff (ι := Fin 1)).2 n⟩).elim
  obtain ⟨φ, I₀, l⟩ := not_not.1 (h2 r r.lt_succ_self)
  refine ⟨r + 1, I₀, r.succ_pos, ⟨φ, l⟩, fun φ l I => (Submodule.mem_span_range_iff_exists_fun ℂ).1 ?_⟩
  by_contra n
  refine h1 ⟨φ, Fin.cons I I₀, ?_⟩
  convert linearIndependent_finCons.2 ⟨l, n⟩ using 1
  exact funext fun a => Fin.cases rfl (fun _ => rfl) a

theorem multilinear_apply_basis_expand (μ : MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) H) (v : Fin j → Fin p → ℂ) :
    μ v = ∑ I : Fin j → Fin p, (∏ i, v i (I i)) • μ fun i => Pi.single (I i) 1 := by
  conv_lhs => rw [show v = fun i => ∑ a, v i a • Pi.single a (1 : ℂ) from funext fun i => pi_eq_sum_univ' (v i)]
  rw [μ.map_sum]
  exact Finset.sum_congr rfl fun I _ => μ.map_smul_univ _ _

theorem gramDet_multilinear_eq (gp : GramDeterminantProperties) (μ : MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) H) (y : Fin ρ → H)
    (c : (Fin j → Fin p) → Fin ρ → ℂ) (h : ∀ I, ∑ a, c I a • y a = μ fun i => Pi.single (I i) 1)
    (v : Fin ρ × Fin j → Fin p → ℂ) : gramDet (fun a => μ fun i => v (a, i)) =
      ‖∑ K : Fin ρ × Fin j → Fin p, (Matrix.of fun a => c fun i => K (a, i)).det * ∏ i, v i (K i)‖ ^ 2 * gramDet y := by
  have e : (Matrix.of fun a => ∑ I : Fin j → Fin p, (∏ i, v (a, i) (I i)) • c I).det =
      ∑ K : Fin ρ × Fin j → Fin p, (Matrix.of fun a => c fun i => K (a, i)).det * ∏ i, v i (K i) := by
    refine ((detRowAlternating (n := Fin ρ) (R := ℂ)).toMultilinearMap.map_sum _).trans ?_
    rw [← (Equiv.curry (Fin ρ) (Fin j) (Fin p)).sum_comp]
    refine Finset.sum_congr rfl fun K _ => (MultilinearMap.map_smul_univ _ _ _).trans ?_
    rw [smul_eq_mul, mul_comm, Fintype.prod_prod_type]
    rfl
  rw [← e, ← (gp H ρ y).2.2.2.1]
  refine congrArg gramDet (funext fun a => ?_)
  rw [multilinear_apply_basis_expand]
  simp only [← h, of_apply, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, smul_eq_mul]
  exact Finset.sum_comm

theorem analyticAt_det5 {w : Fin p → ℂ} {M : (Fin p → ℂ) → Matrix (Fin ρ) (Fin ρ) ℂ} (h : ∀ a b, AnalyticAt ℂ (fun w' => M w' a b) w) :
    AnalyticAt ℂ (fun w' => (M w').det) w := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun π _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem ex (T : (Fin m → ℂ) →ₗ[ℂ] H) (u : Fin m → ℂ) : T u = ∑ i, u i • T (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' u]
  simp only [map_sum, map_smul]

variable {w : Fin p → ℂ} {T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] H}
  (hPoint14 : ∀ a b, ContinuousAt (fun w' => ⟪T w' a, T w' b⟫_ℂ) w)
include hPoint14

theorem continuousAt_inner {α β : (Fin p → ℂ) → Fin m → ℂ} (a : ContinuousAt α w) (b : ContinuousAt β w) :
    ContinuousAt (fun w' => ⟪T w' (α w'), T w' (β w')⟫_ℂ) w := by
  have e : (fun w' => ⟪T w' (α w'), T w' (β w')⟫_ℂ) = fun w' =>
      ∑ i, star (α w' i) * ∑ l, β w' l * ⟪T w' (Pi.single i 1), T w' (Pi.single l 1)⟫_ℂ := funext fun w' => by
    rw [ex _ (α w'), ex _ (β w'), sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_sum]
    simp only [inner_smul_right]
    rfl
  rw [e]
  exact tendsto_finsetSum _ fun i _ => (continuousAt_pi.1 a i).star.tendsto.mul
    (tendsto_finsetSum _ fun l _ => (continuousAt_pi.1 b l).tendsto.mul (hPoint14 _ _).tendsto)

theorem continuousAt_norm {α : (Fin p → ℂ) → Fin m → ℂ} (a : ContinuousAt α w) : ContinuousAt (fun w' => ‖T w' (α w')‖) w := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ) (E := H)]
  exact (RCLike.continuous_re.continuousAt.comp (continuousAt_inner hPoint14 a a)).sqrt

theorem continuousAt_gramDet {η : Fin ρ → (Fin p → ℂ) → Fin m → ℂ} (a : ∀ b, ContinuousAt (η b) w) :
    ContinuousAt (fun w' => gramDet fun b => T w' (η b w')) w :=
  ContinuousAt.comp (g := fun M : Matrix (Fin ρ) (Fin ρ) ℂ => M.det.re) (f := fun w' => gram ℂ fun b => T w' (η b w'))
    (Complex.continuous_re.comp continuous_id.matrix_det).continuousAt
    (continuousAt_pi.2 fun b => continuousAt_pi.2 fun b' => continuousAt_inner hPoint14 (a b) (a b'))

variable (gp : GramDeterminantProperties) (inj : Function.Injective (T w)) {η : Fin ρ → (Fin p → ℂ) → Fin m → ℂ}
  (hEtaAnalytic : ∀ b, AnalyticAt ℂ (η b) w)
include gp inj hEtaAnalytic

theorem gramDet_le_of_eq_zero (z : gramDet (fun b => T w (η b w)) = 0) :
    ∃ C : ℝ, ∀ᶠ w' in 𝓝 w, gramDet (fun b => T w' (η b w')) ≤ C * ‖w' - w‖ := by
  obtain ⟨l, s, a, hCoeffNe⟩ := Fintype.not_linearIndependent_iff.1 fun h => ((gp H ρ _).1.2 h).ne' z
  let g : Matrix (Fin ρ) (Fin ρ) ℂ := (1 : Matrix (Fin ρ) (Fin ρ) ℂ).updateRow a l
  have dg : g.det = l a := by
    have := det_updateRow_sum (1 : Matrix (Fin ρ) (Fin ρ) ℂ) a l
    rw [det_one, smul_eq_mul, mul_one] at this
    refine (congrArg (fun u => ((1 : Matrix (Fin ρ) (Fin ρ) ℂ).updateRow a u).det) (funext fun b => ?_)).trans this
    simp [Finset.sum_apply, one_apply]
  let ξ : Fin ρ → (Fin p → ℂ) → Fin m → ℂ := fun b w' => ∑ b', g b b' • η b' w'
  have hAnalytic : ∀ b, AnalyticAt ℂ (ξ b) w := fun b => Finset.analyticAt_fun_sum _ fun b' _ => analyticAt_const.fun_smul (hEtaAnalytic b')
  have e : ∀ b w', T w' (ξ b w') = ∑ b', g b b' • T w' (η b' w') := fun b w' => by simp only [ξ, map_sum, map_smul]
  have hXiZero : ξ a w = 0 := inj (by
    rw [e, map_zero, ← s]
    simp only [g, updateRow_self])
  obtain ⟨K, K0, hK⟩ := (hAnalytic a).differentiableAt.isBigO_sub.exists_nonneg
  let F : (Fin p → ℂ) → ℝ := fun w' => (∏ b ∈ Finset.univ.erase a, ‖T w' (ξ b w')‖ ^ 2) * ‖T w' (ξ a w')‖ *
    ∑ i, ‖T w' (Pi.single i 1)‖
  have cF : ContinuousAt F w := ((tendsto_finsetProd _ fun b _ => (continuousAt_norm hPoint14 (hAnalytic b).continuousAt).tendsto.pow 2).mul
    (continuousAt_norm hPoint14 (hAnalytic a).continuousAt).tendsto).mul (tendsto_finsetSum _ fun i _ => (continuousAt_norm hPoint14 continuousAt_const).tendsto)
  have p0 : 0 < ‖l a‖ ^ 2 := by positivity
  refine ⟨(F w + 1) * K / ‖l a‖ ^ 2, ?_⟩
  filter_upwards [hK.bound, cF.eventually_lt_const (lt_add_one _)] with w' h1 h2
  rw [hXiZero, sub_zero] at h1
  have h3 := (gp H ρ fun b => T w' (ξ b w')).2.2.1
  have h4 : ‖T w' (ξ a w')‖ ≤ (∑ i, ‖T w' (Pi.single i 1)‖) * ‖ξ a w'‖ := by
    rw [ex _ (ξ a w'), Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg _)
  have hFNonneg : 0 ≤ F w' := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀' p0, ← dg, ← (gp H ρ fun b => T w' (η b w')).2.2.2.1]
  simp only [← e]
  refine h3.trans (le_trans (b := F w' * ‖ξ a w'‖) ?_ ?_)
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), sq ‖T w' (ξ a w')‖, ← mul_assoc, mul_assoc _ _ ‖ξ a w'‖]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · rw [mul_assoc (F w + 1)]
    exact mul_le_mul h2.le h1 (norm_nonneg _) (hFNonneg.trans h2.le)

theorem analyticAt_det_coeffs (pos : 0 < gramDet fun b => T w (η b w)) {ζ : Fin ρ → (Fin p → ℂ) → Fin m → ℂ} (hZetaAnalytic : ∀ b, AnalyticAt ℂ (ζ b) w)
    {c : (Fin p → ℂ) → Matrix (Fin ρ) (Fin ρ) ℂ} (e : ∀ᶠ w' in 𝓝 w, ∀ a, ∑ b, c w' a b • T w' (η b w') = T w' (ζ a w')) :
    AnalyticAt ℂ (fun w' => (c w').det) w := by
  have i0 : 0 < gramDet fun i => T w (Pi.single i 1) := (gp H m _).1.2 (Fintype.linearIndependent_iff.2 fun u z =>
    congrFun (inj ((ex _ u).trans (z.trans (map_zero _).symm))))
  let l : Fin ρ → (Fin m → ℂ) →L[ℂ] ℂ := fun b => LinearMap.toContinuousLinearMap (innerₛₗ ℂ (T w (η b w)) ∘ₗ T w)
  have a1 := analyticAt_det5 (M := fun w' => Matrix.of fun a b => l b (η a w')) fun a b => ((l b).analyticAt _).comp (hEtaAnalytic a)
  have a2 := analyticAt_det5 (M := fun w' => Matrix.of fun a b => l b (ζ a w')) fun a b => ((l b).analyticAt _).comp (hZetaAnalytic a)
  have d0 : (Matrix.of fun a b => l b (η a w)).det ≠ 0 := fun z => pos.ne' (by
    rw [← det_transpose] at z
    exact congrArg Complex.re z)
  refine (a2.fun_div a1 d0).congr ?_
  filter_upwards [e, a1.continuousAt.eventually_ne d0,
    (continuousAt_gramDet hPoint14 (η := fun i _ => Pi.single i 1) fun _ => continuousAt_const).eventually_const_lt i0] with w' h1 h2 h3
  have hTInj : Function.Injective (T w') := (injective_iff_map_eq_zero _).2 fun u z =>
    funext (Fintype.linearIndependent_iff.1 ((gp H m _).1.1 h3) u ((ex _ u).symm.trans z))
  rw [div_eq_iff h2, ← det_mul]
  refine congrArg det (Matrix.ext fun a b => ?_)
  have h4 : ζ a w' = ∑ b, c w' a b • η b w' := hTInj (by simp only [← h1, map_sum, map_smul])
  simp only [mul_apply, of_apply, h4, map_sum, map_smul, smul_eq_mul]

end ProjectiveVarieties2.IteratedDerivativeFrames
