/- Reading edition
Gives ContractiveSupHom step bounds on supportFiberLimit and sufficient Gram bounds
for restriction commutation. For SupportedIn data, bounds radius and quotient dist.
-/

module

public import P.Auxiliary.S.SubquotientFiltrationsAndGradedMaps
public import P.PrimeCoordinates.S.SupportFiberLimitAdditivity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.SupportFiberLimits
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → UnitFiltration M) (s : OnePoint K)

omit [Infinite K] in
theorem map_normalizeTrunc_step_le {M' : FiniteRankModel.{0} K} (π : ContractiveSupHom M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((normalizeTrunc R x).step a) ≤ (normalizeTrunc R y).step a := by
  simp only [normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs
  exacts [le_top, h _, (π.app_bot Unit).le]

theorem map_rescaledSupportFiber_step_le {M' : FiniteRankModel.{0} K} (π : ContractiveSupHom M M') (Λ : FrobeniusData K) (z' : OnePoint K → UnitFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((rescaledSupportFiber Λ N z s f).step a) ≤ (rescaledSupportFiber Λ N z' s f).step a := by
  classical
  have hQ : Λ.Q f ≠ 0 := (Λ.qpow_pos f).ne'
  rw [rescaledSupportFiber, rescaledSupportFiber, Filtration2.smul_step_of_ne_zero (inv_ne_zero hQ), Filtration2.smul_step_of_ne_zero (inv_ne_zero hQ)]
  refine π.app_eval_step_le (scaledSupportData Λ N z f) (scaledSupportData Λ N z' f) rfl (fun v b => ?_) (pointToModel_ne_zero _) _
  refine map_normalizeTrunc_step_le π (fun c => ?_) _ b
  rw [Filtration2.smul_step_of_ne_zero hQ, Filtration2.smul_step_of_ne_zero hQ]
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e, FrobeniusData.up_down2]

theorem lax {M' : FiniteRankModel.{0} K} (π : ContractiveSupHom M M') (z' : OnePoint K → UnitFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((supportFiberLimit p N z s).step a) ≤ (supportFiberLimit p N z' s).step a :=
  Filtration2.map_step_le_of_tendsto (π.app Unit).mono (fun _ _ h => π.distBound2 h) (tendsto_supportFiberLimit p N z s) (tendsto_supportFiberLimit p N z' s)
    (map_rescaledSupportFiber_step_le N z s π _ z' hz) a

theorem sum_gram_le_gram_support_fiber (V : UnitFiltration M) : ∑ v ∈ N, pairing2 V (z v) ≤ pairing2 V (supportFiberLimit p N z s) := by
  simpa only [inner_comm V] using sum_gram_le_supportFiberLimit p N z s V

theorem support_fiber_restrict_of_gram_le (A : UnitSubobject M) (hA : pairing2 (Filtration2.indicator2 A) (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 (Filtration2.indicator2 A) (z v)) :
    supportFiberLimit p N (fun v => subquotientFiltration A ⊥ bot_le (z v)) s = subquotientFiltration A ⊥ bot_le (supportFiberLimit p N z s) := by
  obtain ⟨π, hπ⟩ := exists_inclusion_contractingHom A
  refine Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) ?_
  · have := lax p N (fun v => subquotientFiltration A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [subquotientFiltration_step, hπ]; exact inf_le_left) a
    obtain ⟨T, hT⟩ := surjective_subquotientMap A ⊥ bot_le Unit ((supportFiberLimit p N (fun v => subquotientFiltration A ⊥ bot_le (z v)) s).step a)
    rw [← hT, hπ, constPow_unit_eq] at this
    rw [← hT, ← subquotientMap_inf_left]
    exact (subquotientMap A ⊥ bot_le Unit).mono this
  · simpa only [firstMoment_supportFiberLimit, degree_subquotientFiltration, Filtration2.indicator_bot, inner_zero_left2, sub_zero] using hA

theorem support_fiber_step_le_of_joint_maps {M' : FiniteRankModel.{0} K} {J : Type} (A : J → UnitSubobject M) (ρ : ∀ j, ContractiveSupHom (subquotientModel (A j) ⊥ bot_le) M')
    (inducedMap : UnitSubobject M → UnitSubobject M') (hgr : ∀ S H, inducedMap S ≤ H ↔ ∀ j, (ρ j).app Unit (subquotientMap (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, pairing2 (Filtration2.indicator2 (A j)) (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 (Filtration2.indicator2 (A j)) (z v))
    (z' : OnePoint K → UnitFiltration M') (hz : ∀ v a, (z' v).step a = inducedMap ((z v).step a)) (a : ℝ) :
    inducedMap ((supportFiberLimit p N z s).step a) ≤ (supportFiberLimit p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← subquotientFiltration_step, ← support_fiber_restrict_of_gram_le p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a

theorem bounded_supportFiberLimit {R : ℝ} (hz : ∀ v ∈ N, (z v).SupportedIn R) : (supportFiberLimit p N z s).SupportedIn (N.card * R) := by
  have const : ∀ c : ℝ, supportFiberLimit p N (fun _ => (Filtration2.const c : UnitFiltration M)) s = Filtration2.const (N.card * c) := fun c => by
    have := supportFiberLimit_translate p N (fun _ => (0 : UnitFiltration M)) s fun _ => c
    simpa only [supportFiberLimit_zero, Filtration2.zero_translate, Finset.sum_const, nsmul_eq_mul] using this
  refine Filtration2.bounded_iff_const_le.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact supportFiberLimit_step_mono p N _ _ s (fun v hWitness => (Filtration2.bounded_iff_const_le.1 (hz v hWitness)).1) a
  · rw [← const]
    exact supportFiberLimit_step_mono p N _ _ s (fun v hWitness => (Filtration2.bounded_iff_const_le.1 (hz v hWitness)).2) a

theorem quotient_support_fiber_dist_sq_le {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).SupportedIn R) (O : UnitSubobject M) :
    dist (subquotientFiltration ⊤ O le_top (supportFiberLimit p N z s)) (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, norm2 (z v)) * √(FiniteRankModel.relativeDimension O) := by
  obtain ⟨π, hπ⟩ := exists_quotient_contractingHom O
  have le := lax p N z s π (fun v => subquotientFiltration ⊤ O le_top (z v)) fun v _ a => by rw [hπ, subquotientFiltration_step]
  rw [hπ] at le
  refine (Filtration2.dist_sq_le_of_step_le (subquotientFiltration_bounded _ _ _ (bounded_supportFiberLimit p N z s hz))
    (bounded_supportFiberLimit p N _ s fun v hWitness => subquotientFiltration_bounded _ _ _ (hz v hWitness)) le).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hNormEq : norm2 (Filtration2.indicator2 O) = √(FiniteRankModel.relativeDimension O) := by
    rw [← FiniteRankModel.val_eq_dim, ← Filtration2.norm_indicator_sq, Real.sqrt_sq (normOf_nonneg _)]
  have h₁ : pairing2 (Filtration2.indicator2 O) (supportFiberLimit p N z s) ≤ √(FiniteRankModel.relativeDimension O) * ∑ v ∈ N, norm2 (z v) :=
    (le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans
      (hNormEq ▸ mul_le_mul_of_nonneg_left (norm_supportFiberLimit_le p N z s) (normOf_nonneg _)))
  have h₂ : -∑ v ∈ N, pairing2 (Filtration2.indicator2 O) (z v) ≤ √(FiniteRankModel.relativeDimension O) * ∑ v ∈ N, norm2 (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (hNormEq ▸ abs_inner_le_norm_mul_norm _ _)
  simp only [firstMoment_supportFiberLimit, degree_subquotientFiltration, Filtration2.indicator_top, Filtration2.inner_const_left, one_mul, Finset.sum_sub_distrib]
  linarith

omit [Infinite K] in
theorem exists_truncation_approx {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).truncate2 A) < ε := by
  have := tendsto_finsetSum N fun v _ => Filtration2.tendsto_dist_truncate (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

end AuxiliaryTheory.PrimeCoordinates.SupportFiberLimits
