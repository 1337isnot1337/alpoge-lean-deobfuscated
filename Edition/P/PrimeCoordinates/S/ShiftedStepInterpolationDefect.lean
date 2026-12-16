/- Reading edition
Interpolate at the integers 0, −1, …, −(k − 1). Their images are distinct in characteristic
p when k ≤ p. Use the interpolant to control the norm defect of a shifted level step.
-/

module

public import P.PrimeCoordinates.L.LevelStepRenamingAndVarianceBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
open MetricCone

theorem perturbed_norm_defect_le {a b Z S β m : ℝ} (hS : 0 ≤ S) (hSLeZ : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 hSLeZ)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left hSLeZ hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

def negatedNodeIndex (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem nodeIndex_cast_injective (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (negatedNodeIndex k v : K) := fun v w h => by
  simp only [negatedNodeIndex, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

theorem cast_matrix_eq_node_chart (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1] = LocalModels.chartMatrix (((negatedNodeIndex k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LocalModels.chartMatrix, intMatrixCast, negatedNodeIndex]

def chartData {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (hk : Function.Injective fun v => (negatedNodeIndex k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, LocalModels.IsIntegerStep (z v) R) : LocalModels.Data2 M k where
  g v := intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [intMatrixCast, Matrix.det_fin_two]
  pairwise_first_rows_independent v w h e := h (hk (by simpa [intMatrixCast, negatedNodeIndex, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem isAdapted_of_unipotent {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k)
    (hg : ∀ v, D.g v = intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ} (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.IsAdapted ((Q : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [LocalModels.Data2.formValue, hg, intMatrixCast] using hQ v⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n j k : ℕ} {lam η α : ℝ} (S : TowerTransport target3 n lam η)

theorem dist_genericFiber_le (hk : k ≤ p) (D : LocalModels.Data2 target3.M k) (hg : ∀ v, D.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.IsAdapted (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.eval2 (Q, (1 : ℤ))) (S.pushforward (fiberInterpInt p (negatedNodeIndex k) x Q)) ≤ ∑ v, dist (D.z v) (S.pushforward (x v)) := by
  have hc := nodeIndex_cast_injective (AlgebraicClosure (ZMod p)) p hk
  have e : D.eval2 (Q, (1 : ℤ)) = fiberInterpInt p (negatedNodeIndex k) D.z Q := by
    rw [eval_int_eq_generic_fiber p hc target3.mass D (fun v => (hg v).trans (cast_matrix_eq_node_chart _ v)), ← D.supportFiltration_eval_of_adapted hQ, Int.cast_one]
  rw [e, TowerTransport.pushforward, ← eval_int_map p hc]
  exact dist_eval_int_le_sum p hc _ _ Q

def shiftedStep {W : ResidueClosureModel p} (T : TowerConstants2 W n lam η) (j : ℕ) (α : ℝ) (E E' : SampleDomain → ZMod (p ^ n)) : W.M.F :=
  lowerScaleNN η lam • (T.interpolated j α E ⊞₂ T.G j E')

theorem shiftedStep_approx_rename {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : SampleDomain → ℤ} (hX : Loc X) (hY : Loc Y)
    {z : target3.M.F} {δ : ℝ} (h : ∀ E E', PrimePowerApproximation s E X → PrimePowerApproximation s E' Y → dist z (S.pushforward (shiftedStep S.T j α E E')) ≤ δ) (g : RenamingGroup)
    {E E' : SampleDomain → ZMod (p ^ n)} (hE : PrimePowerApproximation s E (rename2 g X)) (hE2 : PrimePowerApproximation s E' (rename2 g Y)) :
    dist (g • z) (S.pushforward (shiftedStep S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (approximation_rename_inv hE hX) (approximation_rename_inv hE2 hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.pushforward_group_smul, shiftedStep, shiftedStep, smul_comm, smul_box2, (levelStep_symmetric S.T hj hα).eqv _ _ hE.1,
    (S.T.G_equivariant j hj.le).eqv _ _ hE2.1]

theorem norm_shiftedStep_le {W : ResidueClosureModel p} (T : TowerConstants2 W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ windowLogWidth η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : Uniform2 E) (hRenamed : Uniform2 E') :
    norm2 (shiftedStep T j α E E') ≤ 2 * lo η lam * √(n * windowLogWidth η) := by
  rw [shiftedStep, normOf_smul, lowerScaleNN, Real.coe_toNNReal _ hl]
  have := (norm_box_le_add _ _).trans (add_le_add (norm_levelStep_le T hj hα hw hE) (norm_level_le T hj.le hw hRenamed))
  nlinarith

theorem absorb_norm_defect_errors {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (hZNonneg : 0 ≤ Z) (hZLe : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have hTauPos : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : WindowScaleBounds η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem shiftedStep_sq_norm_gap {W : ResidueClosureModel p} (T : TowerConstants2 W n lam η) :
    let x := fun v : Fin k => shiftedStep T j α (linearCombo E₁ E₂ (negatedNodeIndex k v)) E₂
    (∀ v, (k * norm2 (x v)) ^ 2 - norm2 (fiberInterpInt p (negatedNodeIndex k) x Q) ^ 2 ≤ 2 * k * lo η lam * (upperWindow η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * lowerScaleNN η lam)⁻¹ • fiberInterpInt p (negatedNodeIndex k) x Q)
      (T.interpolated j (α - 1 / k) (linearCombo E₁ E₂ Q) ⊞₂ T.interpolated j (1 / k) E₂) ≤ η * √(2 * windowLogWidth η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.row_interpolation_of_alpha_lower j hj k (negatedNodeIndex k) Q α E₁ E₂ (by omega) (nodeIndex_cast_injective _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.scaled_bound_le, hw.small]

include hl
theorem dist_rescaled_split_step_le {h : target3.M.F} {e : ℝ}
    (hh : dist h (S.pushforward (fiberInterpInt p (negatedNodeIndex k) (fun v => shiftedStep S.T j α (linearCombo E₁ E₂ (negatedNodeIndex k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * lowerScaleNN η lam)⁻¹ • h) (S.pushforward (S.T.interpolated j (α - 1 / k) (linearCombo E₁ E₂ Q) ⊞₂ S.T.interpolated j (1 / k) E₂)) ≤
      e + 2 * η * √(windowLogWidth η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.lamLower]
  have h₁ := (shiftedStep_sq_norm_gap hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.dist_pushforward, S.pushforward_smul] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, lowerScaleNN, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * windowLogWidth η) ≤ 2 * √(windowLogWidth η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * windowLogWidth η) / k ≤ η * (2 * √(windowLogWidth η)) / k := by gcongr
      _ = _ := by ring

theorem shiftedStep_norm_defect_le {W : ResidueClosureModel p} (T : TowerConstants2 W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(windowLogWidth η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - norm2 (shiftedStep T j α (linearCombo E₁ E₂ (negatedNodeIndex k v)) E₂)| ≤ β)
    (hb : |b - norm2 (fiberInterpInt p (negatedNodeIndex k) (fun v => shiftedStep T j α (linearCombo E₁ E₂ (negatedNodeIndex k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * windowLogWidth η) := by
  set x := fun v : Fin k => shiftedStep T j α (linearCombo E₁ E₂ (negatedNodeIndex k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.lamLower]
  have hw0 : 0 ≤ windowLogWidth η := by linarith [hw.hLowerLe, hw.pos]
  have hSumNonneg21 : 0 ≤ ∑ v, norm2 (x v) := Finset.sum_nonneg fun v _ => normOf_nonneg _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => norm2 (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSumLeMax : ∑ v, norm2 (x v) ≤ k * norm2 (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (shiftedStep_sq_norm_gap hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, norm2 (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (perturbed_norm_defect_le (m := k * lo η lam * ((1 + η) * lo η lam * √(windowLogWidth η) ^ 2)) (normOf_nonneg _)
    (norm_eval_int_le_sum p (nodeIndex_cast_injective _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ hSumNonneg21 hSumLeMax 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := absorb_norm_defect_errors (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (windowLogWidth η)) hη ((abs_nonneg _).trans hb) hβ hSumNonneg21 (hSumLeMax.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact norm_shiftedStep_le T hj ⟨by linarith, hα'⟩ hw0 hlo (uniform_linearCombo hE _) (uniform_pair_iff.1 hE).2.1

end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
