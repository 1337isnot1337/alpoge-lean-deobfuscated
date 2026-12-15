/- Reading edition
Shows theta series with characteristics converge as one diagonal entry tends to i∞, the
limit being the lower genus theta constant when that characteristic coordinate vanishes,
else zero, and derivative constants tend to zero.
-/

module
public import P.AbelianHeights.T.ThetaModularFormVanishingRoadmap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.SiegelBoundaryLimits

open Matrix Complex MvPolynomial Filter Topology

def addImagDiagonal {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) (y : ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ + Matrix.single j j ((y : ℂ) * I)

def dropCharacteristic {g M : ℕ} (j : Fin (g + 1)) (c : ThetaCharacteristic (g + 1) M) :
    ThetaCharacteristic g M :=
  (c.1 ∘ j.succAbove, c.2 ∘ j.succAbove)

def deleteIndexSubmatrix {g : ℕ} (j : Fin (g + 1)) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ.submatrix j.succAbove j.succAbove

theorem sourceSiegel_addImagDiagonal {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (j : Fin g) {y : ℝ} (hy : 0 ≤ y) : sourceSiegel (addImagDiagonal τ j y) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm addImagDiagonal
    rw [Matrix.transpose_add, Matrix.transpose_single, hτ.1.eq]
  · have hMapEq12 : (addImagDiagonal τ j y).map Complex.im = τ.map Complex.im + Matrix.single j j y := by
      ext a b
      simp only [addImagDiagonal, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply,
        Complex.add_im]
      split_ifs <;> simp
    rw [hMapEq12, ← Matrix.diagonal_single]
    refine hτ.2.add_posSemidef (Matrix.PosSemidef.diagonal fun i => ?_)
    by_cases h : i = j
    · subst h; simp [hy]
    · simp [h]

theorem mem_positiveImaginarySymmetricPart5 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    τ ∈ positiveImaginarySymmetricPart g := by
  have hMapEq12 : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext a b
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hMapEq12]
  exact hτ.2.add hτ.2

theorem weightedThetaTerm_addImagDiagonal {g : ℕ} (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) (y : ℝ) :
    weightedThetaTerm M P (addImagDiagonal τ j y) c n =
      (Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℂ) *
        weightedThetaTerm M P τ c n := by
  have key : dual_joint_imported c n ⬝ᵥ (addImagDiagonal τ j y) *ᵥ dual_joint_imported c n =
      dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n + (y : ℂ) * I * dual_joint_imported c n j ^ 2 := by
    simp only [addImagDiagonal, Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp [Matrix.single_mulVec, dotProduct, Function.update_apply]
    ring
  have hu : dual_joint_imported c n j = (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    simp [dual_joint_imported]
  unfold weightedThetaTerm
  rw [key, hu, Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem shifted_index_eq_zero_iff {g M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M)
    (n : Fin g → ℤ) (j : Fin g) :
    (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 ↔ n j = 0 ∧ (c.1 j : ℕ) = 0 := by
  constructor
  · intro h
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt : ((c.1 j : ℕ) : ℝ) < M := by exact_mod_cast (c.1 j).isLt
    have h0 : (0 : ℝ) ≤ ((c.1 j : ℕ) : ℝ) := by positivity
    have h' : (n j : ℝ) * M + ((c.1 j : ℕ) : ℝ) = 0 := by
      field_simp at h
      linarith
    have hn1 : (n j : ℝ) ≤ 0 := by nlinarith
    have hn2 : (-1 : ℝ) < n j := by nlinarith
    have hn : n j = 0 := by
      have a1 : n j ≤ 0 := by exact_mod_cast hn1
      have a2 : -1 < n j := by exact_mod_cast hn2
      omega
    refine ⟨hn, ?_⟩
    rw [hn] at h'
    simp at h'
    exact_mod_cast h'
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem tendsto_weightedThetaSeries (hS : weightedThetaLocalMajorant) {g M : ℕ} (hM : 0 < M)
    (P : MvPolynomial (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (c : ThetaCharacteristic g M) (j : Fin g) :
    Tendsto (fun y : ℝ => weightedThetaSeries M P (addImagDiagonal τ j y) c) atTop
      (𝓝 (∑' n : Fin g → ℤ,
        if n j = 0 ∧ (c.1 j : ℕ) = 0 then weightedThetaTerm M P τ c n else 0)) := by
  obtain ⟨U, hU, b, hb, hUniformConv⟩ := hS g M P τ (mem_positiveImaginarySymmetricPart5 hτ)
  have hTauMemU : τ ∈ U := mem_of_mem_nhds hU
  show Tendsto (fun y : ℝ => ∑' n, weightedThetaTerm M P (addImagDiagonal τ j y) c n) atTop _
  refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_) ?_
  · simp only [weightedThetaTerm_addImagDiagonal]
    split_ifs with h
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 := (shifted_index_eq_zero_iff hM c n j).2 h
      simp only [h0]
      simp
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M ≠ 0 := fun h' =>
        h ((shifted_index_eq_zero_iff hM c n j).1 h')
      have hpos : 0 < Real.pi * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      have hlim : Tendsto (fun y : ℝ => Real.exp (-(Real.pi * y *
          ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2))) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
        refine this.congr (fun y => ?_)
        simp only [Function.comp_apply, id]
        ring_nf
      have := ((Complex.continuous_ofReal.tendsto 0).comp hlim).mul_const
        (weightedThetaTerm M P τ c n)
      simpa using this
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy n
    rw [weightedThetaTerm_addImagDiagonal, norm_mul]
    refine le_trans ?_ (hUniformConv τ hTauMemU c n)
    have h1 : ‖((Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℝ) : ℂ)‖
        ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      linarith
    calc _ ≤ 1 * ‖weightedThetaTerm M P τ c n‖ := by gcongr
      _ = _ := one_mul _

theorem dual_insertNth_zero {g M : ℕ} (c : ThetaCharacteristic (g + 1) M) (j : Fin (g + 1))
    (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    dual_joint_imported c (Fin.insertNth j 0 n) = Fin.insertNth j 0 (dual_joint_imported (dropCharacteristic j c) n) := by
  funext i
  induction i using Fin.succAboveCases j with
  | x => simp [dual_joint_imported, hc]
  | p k => simp [dual_joint_imported, dropCharacteristic]

theorem thetaTerm_insertNth_zero {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : ThetaCharacteristic (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    weightedThetaTerm M 1 τ c (Fin.insertNth j 0 n) =
      weightedThetaTerm M 1 (deleteIndexSubmatrix j τ) (dropCharacteristic j c) n := by
  set u := dual_joint_imported (dropCharacteristic j c) n with hu
  have h1 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ τ *ᵥ Fin.insertNth j 0 u =
      u ⬝ᵥ deleteIndexSubmatrix j τ *ᵥ u := by
    simp only [dotProduct, mulVec, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, mul_zero, zero_add, deleteIndexSubmatrix, submatrix_apply]
  have h2 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ (fun i => ((c.2 i : ℕ) : ℂ) / M) =
      u ⬝ᵥ fun i => (((dropCharacteristic j c).2 i : ℕ) : ℂ) / M := by
    simp only [dotProduct, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, zero_add, dropCharacteristic, Function.comp_apply]
  unfold weightedThetaTerm
  rw [dual_insertNth_zero c j hc n, ← hu, h1, h2]
  simp

theorem tsum_restricted_eq_thetaSeries_drop {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : ThetaCharacteristic (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) :
    (∑' n : Fin (g + 1) → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then weightedThetaTerm M 1 τ c n else 0) =
      weightedThetaSeries M 1 (deleteIndexSubmatrix j τ) (dropCharacteristic j c) := by
  have hinj : Function.Injective (fun n : Fin g → ℤ => (Fin.insertNth j 0 n : Fin (g + 1) → ℤ)) :=
    fun n m h => by simpa using congrArg (Fin.removeNth j) h
  rw [← hinj.tsum_eq]
  · unfold weightedThetaSeries
    congr 1
    funext n
    simp only [Fin.insertNth_apply_same, true_and, hc, ite_true]
    exact thetaTerm_insertNth_zero τ c j hc n
  · intro n hn
    have h0 : n j = 0 := by
      by_contra h
      exact hn (by simp [h])
    exact ⟨Fin.removeNth j n, by simp [← h0]⟩

theorem tendsto_thetaConstant (hS : weightedThetaLocalMajorant)
    (hD : thetaWeightedSeriesIdentities) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (hτ : sourceSiegel τ) (j : Fin (g + 1)) (c : ThetaCharacteristic (g + 1) M) :
    Tendsto (fun y : ℝ => thetaConstant M (addImagDiagonal τ j y) c) atTop
      (𝓝 (if (c.1 j : ℕ) = 0 then thetaConstant M (deleteIndexSubmatrix j τ) (dropCharacteristic j c) else 0)) := by
  have h := tendsto_weightedThetaSeries hS hM 1 hτ c j
  simp only [← (hD _ _ _ _).1] at h
  by_cases hc : (c.1 j : ℕ) = 0
  · simp only [hc, ↓reduceIte]
    rw [(hD _ _ _ _).1, ← tsum_restricted_eq_thetaSeries_drop τ c j hc]
    exact h
  · simp only [hc, ↓reduceIte]
    simpa [hc] using h

theorem tendsto_derivative_theta_zero (hS : weightedThetaLocalMajorant)
    (hD : thetaWeightedSeriesIdentities) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (j : Fin g) (f : Frame g M) :
    Tendsto (fun y : ℝ => thetaFrameDeterminant M (addImagDiagonal τ j y) f) atTop (𝓝 0) := by
  classical
  set S : MvPolynomial (Fin g) ℂ → ThetaCharacteristic g M → ℂ := fun P c =>
    ∑' n : Fin g → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then weightedThetaTerm M P τ c n else 0
      with hS4
  set A : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ :=
    Matrix.of fun s t => t.elim (S 1 (f s)) fun p => S (X p.1.1 * X p.1.2) (f s) with hADef
  have hDetZero : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (some ⟨(j, j), le_rfl⟩)
    intro s
    simp only [hADef, Matrix.of_apply, Option.elim_some, hS4]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    split_ifs with h
    · simp [weightedThetaTerm, dual_joint_imported, h.1, h.2]
    · rfl
  have hEntryTendsto : ∀ s t, Tendsto (fun y : ℝ => (Matrix.of fun s t : Option (SymmetricIndex g) =>
      t.elim (thetaConstant M (addImagDiagonal τ j y) (f s)) fun p =>
        normalizedThetaDerivative M (addImagDiagonal τ j y) (f s) p) s t) atTop (𝓝 (A s t)) := by
    intro s t
    cases t with
    | none =>
      simp only [hADef, Matrix.of_apply, Option.elim_none]
      refine (tendsto_weightedThetaSeries hS hM 1 hτ (f s) j).congr' ?_
      filter_upwards with y
      exact ((hD g M _ (f s)).1).symm
    | some p =>
      simp only [hADef, Matrix.of_apply, Option.elim_some]
      refine (tendsto_weightedThetaSeries hS hM _ hτ (f s) j).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with y hy
      exact ((hD g M _ (f s)).2 (mem_positiveImaginarySymmetricPart5 (sourceSiegel_addImagDiagonal hτ j hy)) p).symm
  rw [← hDetZero]
  simp only [thetaFrameDeterminant, Matrix.det_apply]
  refine tendsto_finsetSum _ fun e _ => ?_
  exact (tendsto_finsetProd _ fun i _ => hEntryTendsto (e i) i).const_smul _

def minorThetaSpecialization {g M : ℕ} (j : Fin (g + 1))
    (σ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M) (ζ : ThetaCharacteristic (g + 1) M → ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) : ThetaCharacteristic (g + 1) M ⊕ Frame (g + 1) M → ℂ :=
  Sum.elim (fun c => ζ c * if ((σ c).1 j : ℕ) = 0 then
    thetaConstant M τ' (dropCharacteristic j (σ c)) else 0) fun _ => 0

theorem tendsto_aeval_thetaPolynomial (hS : weightedThetaLocalMajorant) (hD : thetaWeightedSeriesIdentities)
    {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : sourceSiegel τ)
    (j : Fin (g + 1)) (σ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M)
    (ζ : ThetaCharacteristic (g + 1) M → ℂ)
    (G : MvPolynomial (ThetaCharacteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    Tendsto (fun y : ℝ => aeval (twistedFrameCoordinates σ ζ (addImagDiagonal τ j y)) G) atTop
      (𝓝 (aeval (minorThetaSpecialization j σ ζ (deleteIndexSubmatrix j τ)) G)) := by
  have hTendsto : Tendsto (fun y : ℝ => twistedFrameCoordinates σ ζ (addImagDiagonal τ j y)) atTop
      (𝓝 (minorThetaSpecialization j σ ζ (deleteIndexSubmatrix j τ))) := by
    rw [tendsto_pi_nhds]
    rintro (c | f)
    · simp only [twistedFrameCoordinates, minorThetaSpecialization, Sum.elim_inl]
      exact (tendsto_thetaConstant hS hD hM hτ j (σ c)).const_mul (ζ c)
    · simp only [twistedFrameCoordinates, minorThetaSpecialization, Sum.elim_inr]
      simpa using (tendsto_derivative_theta_zero hS hD hM hτ j (fun s => σ (f s))).const_mul
        (∏ s, ζ (f s))
  exact ((MvPolynomial.continuous_eval (p := G)).tendsto _).comp hTendsto

theorem sourceSiegel_deleteRowCol {g : ℕ} (j : Fin (g + 1))
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : sourceSiegel τ) : sourceSiegel (deleteIndexSubmatrix j τ) := by
  refine ⟨hτ.1.submatrix _, ?_⟩
  have : (deleteIndexSubmatrix j τ).map Complex.im = (τ.map Complex.im).submatrix j.succAbove j.succAbove := by
    ext a b
    simp [deleteIndexSubmatrix]
  rw [this]
  exact hτ.2.submatrix (Fin.succAbove_right_injective)

end ArithmeticCore.AbelianHeights2.SiegelBoundaryLimits
