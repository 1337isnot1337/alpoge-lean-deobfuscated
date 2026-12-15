/- Reading edition
Transports saturated family approximations through coordinate changes and Frobenius
operations, then derives degree comparisons and uniqueness results using cofinite distance
convergence.
-/

module

public import P.Auxiliary.L.LipschitzExtensionOnCompletion

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace ApproximationTransport
open ValuedLattice
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M N : FiniteRankModel.{0} K}

section Hom
variable (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
include hφ

theorem hom_at (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.generic_fiber_hom φ hφ _

theorem approx_hom {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ControlledApprox Λ x f 𝔟 ε) :
    ControlledApprox Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.hom_growth_and_degree φ hφ).2.1.2 h.1, fun s => by
    rw [hom_at φ hφ]
    exact (valDist_map_le (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩

theorem hom_frobeniusLocalPairing (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).normalizedEvalAt Λ f s (FiniteRankModel.mapFiltration φ hφ z) = 𝔟.normalizedEvalAt Λ f s z := by
  rw [SaturatedFamily.normalizedEvalAt, ← FiniteRankModel.isoTransfer_smul, SaturatedFamily.local_pairing_hom (by simp [det_chartMatrix]), SaturatedFamily.normalizedEvalAt]
end Hom

section ParameterBounds
variable [DecidableEq K]

theorem onePoint_map_smul (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e : ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0 * ψ a + Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0 * a + γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h : γ 1 0 * a + γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl

def frobeniusRootMatrix (Λ : FrobeniusData K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem frobeniusRoot_smul (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.exists_root_of_pow_eq f (γ • s) = frobeniusRootMatrix Λ f γ • Λ.exists_root_of_pow_eq f s := by
  simpa only [FrobeniusData.exists_root_of_pow_eq, frobeniusRootMatrix, RingHom.coe_pow, RingHom.coe_coe] using onePoint_map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s

theorem changeCoordinates_at (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) :
    (𝔟.changeCoordinates (frobeniusRootMatrix Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := exists_smul_pointToModel_action (frobeniusRootMatrix Λ f γ) (Λ.exists_root_of_pow_eq f s)
  rw [SaturatedFamily.at, SaturatedFamily.at, SaturatedFamily.generic_fiber_change_coordinates, e, SaturatedFamily.eval_smul_of_ne_zero _ _ hc, frobeniusRoot_smul]

theorem approx_changeCoordinates (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ}
    (h : ControlledApprox Λ x f 𝔟 ε) : ControlledApprox Λ (fun s => x (γ • s)) f (𝔟.changeCoordinates (frobeniusRootMatrix Λ f γ)) ε :=
  ⟨(𝔟.change_coordinates_growth_and_degree _).2.1.2 h.1, fun s => (changeCoordinates_at γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩

omit [DecidableEq K] in
theorem exists_smul_chartRow_of_dot_eq_zero {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (point2 s).1 + r 1 * (point2 s).2 = 0) :
    ∃ a : K, r = a • chartMatrix s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [point2, chartMatrix] using h, by simp [chartMatrix]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [chartMatrix], ?_⟩)⟩
    simpa [point2, chartMatrix] using eq_neg_of_add_eq_zero_right h

theorem localPairing_changeCoordinates (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (s : OnePoint K) (z : M.F) :
    (𝔟.changeCoordinates γ).localPairing (chartMatrix s) z = 𝔟.localPairing (chartMatrix (γ • s)) z := by
  have det : ∀ v : OnePoint K, (chartMatrix v).det ≠ 0 := fun v => by simp [det_chartMatrix]
  obtain ⟨c, -, e⟩ := exists_smul_pointToModel_action γ s
  obtain ⟨a, ha⟩ := exists_smul_chartRow_of_dot_eq_zero (r := (chartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination chartMatrix (γ • s) 0 0 * h₀ + chartMatrix (γ • s) 0 1 * h₁ +
      c * (chart_first_coord_eq_zero_iff (γ • s) (γ • s)).2 rfl
  rw [← SaturatedFamily.local_pairing_change_coordinates (det (γ • s)) 𝔟 γ,
    SaturatedFamily.localPairing_eq_of_first_row_smul (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]

theorem frobeniusPairing_changeCoordinates (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.changeCoordinates (frobeniusRootMatrix Λ f γ)).normalizedEvalAt Λ f s z = 𝔟.normalizedEvalAt Λ f (γ • s) z := by
  rw [SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt, localPairing_changeCoordinates, frobeniusRoot_smul]
end ParameterBounds

theorem pull_at (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [SaturatedFamily.at, SaturatedFamily.at, SaturatedFamily.generic_fiber_pull _ _ _ (pointToModel_ne_zero _), ← FrobeniusData.pointToModel_up_one, FrobeniusData.down_up_comm]

theorem at_succ (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.exists_root_of_pow_eq 1 s) := by
  cases s <;> rfl

theorem approx_pull {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ControlledApprox Λ x f 𝔟 ε) :
    ControlledApprox Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_growth_and_degree Λ).2.1.2 h.1, fun s => (pull_at 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩

theorem approx_succ {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ControlledApprox Λ x f 𝔟 ε) :
    ControlledApprox Λ (fun s => x (Λ.exists_root_of_pow_eq 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => (at_succ 𝔟 f s).symm ▸ h.2 (Λ.exists_root_of_pow_eq 1 s)⟩

theorem pull_frobeniusPairing_smul (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).normalizedEvalAt Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.normalizedEvalAt Λ f (Λ.up 1 s) z := by
  rw [SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt, ← mul_smul, mul_comm (Λ.Q f), mul_smul, SaturatedFamily.localPairing_pull_smul, FrobeniusData.down_up_comm, mul_div_assoc]

theorem q_mul_div_Q_succ (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [FrobeniusData.Q, pow_succ]
  push_cast
  field_simp

theorem mul_degree_le_of_approx {x : ApproximableFamily Λ M} {y : ApproximableFamily Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, ControlledApprox Λ x.1 f 𝔟 ε → ∃ g 𝔠, ControlledApprox Λ y.1 g 𝔠 ε ∧ a * (𝔠.degree4 / Λ.Q g) ≤ b * (𝔟.degree4 / Λ.Q f)) :
    a * y.degree4 ≤ b * x.degree4 := by
  simp only [ApproximableFamily.degree4, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun controlled_approx_of_same_point => ?_
  obtain ⟨g, 𝔠, hApproxBound2, le⟩ := h ε f 𝔟 controlled_approx_of_same_point
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le hApproxBound2 ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

theorem degree_le_of_approx {x : ApproximableFamily Λ M} {y : ApproximableFamily Λ N}
    (h : ∀ ε f 𝔟, ControlledApprox Λ x.1 f 𝔟 ε → ∃ 𝔠, ControlledApprox Λ y.1 f 𝔠 ε ∧ 𝔠.degree4 ≤ 𝔟.degree4) : y.degree4 ≤ x.degree4 := by
  simpa using mul_degree_le_of_approx one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩

variable [Infinite K]

theorem le_of_le_on_generators {c c' : ApproximableFamily Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(dist2 x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(dist2 x y))
    (h : ∀ f 𝔟 h, c (ApproximableFamily.gen Λ f 𝔟 h) ≤ c' (ApproximableFamily.gen Λ f 𝔟 h)) (x : ApproximableFamily Λ M) : c x ≤ c' x := by
  have lim : Tendsto (fun ε : ℝ => c' x + (A + A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have controlled_approx_of_same_point : √(dist2 x (ApproximableFamily.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((ApproximableFamily.dist_le_iff_forall ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left controlled_approx_of_same_point hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (valDist_comm x _ ▸ controlled_approx_of_same_point) hA')
  linarith [h f 𝔟 hb.1]

theorem localPairing_map_of_generators {F : ApproximableFamily Λ M → ApproximableFamily Λ N} (hF : Monotone F) (hWitness : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, ApproximableFamily.localPairing s' z' (F (ApproximableFamily.gen Λ f 𝔟 h)) = k * 𝔟.normalizedEvalAt Λ f s z) (x : ApproximableFamily Λ M) :
    ApproximableFamily.localPairing s' z' (F x) = k * ApproximableFamily.localPairing s z x := by
  have left : ∀ x y, ApproximableFamily.localPairing s' z' (F x) - ApproximableFamily.localPairing s' z' (F y) ≤ norm2 z' * √(dist2 x y) := fun x y =>
    (ApproximableFamily.extension_sub_le ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (valDist_map_le hF hWitness x y)) (normOf_nonneg _))
  have right : ∀ x y : ApproximableFamily Λ M, k * ApproximableFamily.localPairing s z x - k * ApproximableFamily.localPairing s z y ≤ k * norm2 z * √(dist2 x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ApproximableFamily.extension_sub_le ..) hk
  have hz := mul_nonneg hk (normOf_nonneg z)
  exact le_antisymm (le_of_le_on_generators (normOf_nonneg _) hz left right (fun f 𝔟 hb => by rw [h, ApproximableFamily.extension_gen]) x)
    (le_of_le_on_generators hz (normOf_nonneg _) right left (fun f 𝔟 hb => by rw [h, ApproximableFamily.extension_gen]) x)

section DimensionPreservingMap
variable (d : FiniteRankModel.DimensionPreservingMap M N)

omit [Infinite K] in
theorem dist_graphSubgroup_le (A B : M.Sub Unit) : dist2 (d.inducedMap Unit A) (d.inducedMap Unit B) ≤ dist2 A B :=
  valDist_map_le (L' := N.Sub Unit) (d.inducedMap Unit).monotone (d.rank_split_eq Unit) A B

theorem tendsto_dist_pushforward_at {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (f : ℕ) :
    Tendsto (fun s => dist2 ((𝔟.pushforward2 d).at Λ f s) (d.inducedMap Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.pushforward_degree_and_eval_limit d h).2.2.2.comp (Function.LeftInverse.injective (Λ.up_down2 f)).tendsto_cofinite

theorem exists_cofinite_graph_approx (x : ApproximableFamily Λ M) :
    ∃ c : ApproximableFamily Λ N, Tendsto (fun s => dist2 (c.1 s) (d.inducedMap Unit (x.1 s))) cofinite (𝓝 0) :=
  ApproximableFamily.exists_limit_of_approx fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨ApproximableFamily.gen Λ f _ (𝔟.pushforward_degree_and_eval_limit d hb.1).1, ?_⟩
    filter_upwards [(tendsto_dist_pushforward_at (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := valDist_triangle ((𝔟.pushforward2 d).at Λ f s) (d.inducedMap Unit (𝔟.at Λ f s)) (d.inducedMap Unit (x.1 s))
    have h₂ := dist_graphSubgroup_le d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, valDist_comm (x.1 s) (𝔟.at Λ f s)])
end DimensionPreservingMap

section ForGenericSequence
variable {x y : ApproximableFamily Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le_of_cofinite_dist (hx : Tendsto (fun s => dist2 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => dist2 (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  refine ApproximableFamily.le_of_tendsto_rel_zero (squeeze_zero (fun _ => rel_nonneg _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [rel_triangle (x.1 s) (g s) (y.1 s), rel_mono_left (h s) (y.1 s), valDist_eq_rel_add_rel (x.1 s) (g s),
    valDist_eq_rel_add_rel (y.1 s) (g' s), rel_nonneg (g s) (x.1 s), rel_nonneg (y.1 s) (g' s)]

theorem eq_of_cofinite_dist (hx : Tendsto (fun s => dist2 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => dist2 (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  (le_of_cofinite_dist hx hy fun _ => le_rfl).antisymm (le_of_cofinite_dist hy hx fun _ => le_rfl)

theorem val_eq_of_cofinite_dist (hx : Tendsto (fun s => dist2 (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← ApproximableFamily.val_apply2 s x, ← h s]
    exact abs_val_sub_le_valDist _ _))
end ForGenericSequence

end ApproximationTransport
end LocalModels
end AuxiliaryTheory
