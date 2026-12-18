/- Reading edition
Studies ray cuts of rank realizations along shifted paths, relating them to top columns
and column families, and represents a normalized rank as an exponentially weighted
integral over thresholds.
-/

module

public import P.Auxiliary.A.AdmissiblePathFiltrationsPart2
public import P.Auxiliary.S.SubmoduleLatticeRankLemmasPart2
public import P.Auxiliary.E.ExponentialLayerIntegralIdentity

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PathDensity
open SubmoduleModel SubmoduleModel.Sub

variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} {A : CoordinateExtension r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem scaled_path_zero (x : PartitionPath BinaryIndex) : shift3 x 0 = PartitionPath.zeroPath := by
  simp [shift3]

private theorem pc_shift_zero y (_ : Bool) : A.pc (shift3 y 0) = A.pc PartitionPath.zeroPath := by
  rw [scaled_path_zero]

private theorem pr_shift_zero y (_ : Bool) : A.pr (shift3 y 0) = A.pr PartitionPath.zeroPath := by
  rw [scaled_path_zero]

theorem shifted_path_model_condition (h : PartitionFiltrationModel r) (A : CoordinateExtension r I) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) :
    IsGaussianRealizable A.r (fun (_ : Bool) y => A.pc (shift3 x y)) (fun _ y => A.pr (shift3 x y))
      fun _ _ => PartitionPath.quantileInner I x x :=
  let ⟨q, ξ, r', hF, hg, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.comparable_self
  ⟨q, ξ, r', hF, hg, fun b a m => by
    rw [← hN]
    exact A.agree (fun k => ⟨shift3 x (b k).2.1, (b k).2.2⟩) (fun i => ⟨shift3 x (a i).2.1, (a i).2.2⟩)
      m (fun _ => hx.shift3 _) fun _ => hx.shift3 _⟩

abbrev baseKernel (ρ : RankRealization A.r) : ρ.Sub Unit := ρ.K ⟨A.pr PartitionPath.zeroPath, 0⟩
abbrev UniformConstantsImplication (ρ : RankRealization A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc PartitionPath.zeroPath, c⟩
abbrev pathRayCut (ρ : RankRealization A.r) (x : PartitionPath BinaryIndex) (c b : ℝ) : ρ.Sub Unit :=
  ρ.cut2 ⟨A.pr PartitionPath.zeroPath, 0⟩ (fun y => A.pc (shift3 x y)) c b
def IsAdmissibleColumn (A : CoordinateExtension r I) (u : A.C) : Prop :=
  u = A.pc PartitionPath.zeroPath ∨ ∃ x b, IsAdmissible I x ∧ 0 < quantileNorm I x ∧ u = A.cellChoice x b

section cut
variable {C R : Type} {r : TaggedMatrixRank C R} (ρ : RankRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem le_ray_cut : ρ.K k₀ ≤ ρ.cut2 k₀ γ c b :=
  (ρ.isGLB_ray_cut k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem cutOutInWeight_le {y : ℝ} (hy : 0 ≤ y) : ρ.cut2 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLB_ray_cut k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem rayCut_le_sup_at_zero : ρ.cut2 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa using cutOutInWeight_le ρ k₀ γ c b le_rfl
end cut

theorem gaussian_tail_zero_scale (b : ℝ) : gaussianTail 0 b = if b ≤ 0 then 1 else 0 := by
  unfold gaussianTail; split_ifs <;> simp [*]

variable (ρ : RankRealization A.r)

theorem pathRayCut_le_topColumn_sup (x : PartitionPath BinaryIndex) (c b : ℝ) : pathRayCut ρ x c b ≤ UniformConstantsImplication ρ c ⊔ baseKernel ρ := by
  simpa only [scaled_path_zero] using rayCut_le_sup_at_zero ρ ⟨A.pr PartitionPath.zeroPath, 0⟩ (fun y => A.pc (shift3 x y)) c b

theorem pathRayCut_eq_column_or_kernel (h : PartitionFiltrationModel r) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (b : ℝ) :
    (∃ u, IsAdmissibleColumn A u ∧ ∀ c, pathRayCut ρ x c b = ρ.U ⟨u, c⟩ ⊔ baseKernel ρ) ∨ ∀ c, pathRayCut ρ x c b = baseKernel ρ := by
  have hF := shifted_path_model_condition h A hx
  rcases lt_or_ge 0 (quantileNorm I x) with hs | hs
  · exact Or.inl ⟨A.cellChoice x b, Or.inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      (hF.U_sup_eq_cut (pc_shift_zero x) (pr_shift_zero x) ρ A.symmetry2 true (Real.sqrt_pos.1 hs) (A.source x b hx hs)
        c).symm⟩
  have h0 : √(PartitionPath.quantileInner I x x) = 0 := le_antisymm hs (Real.sqrt_nonneg _)
  have hrel := fun c => hF.rel_cut_eq (pc_shift_zero x) (pr_shift_zero x) ρ true c b
  by_cases hb : b ≤ 0 <;> simp only [h0, gaussian_tail_zero_scale, hb, ↓reduceIte] at hrel
  · refine Or.inl ⟨A.pc PartitionPath.zeroPath, Or.inl rfl, fun c =>
      le_antisymm (pathRayCut_le_topColumn_sup ρ x c b) (ρ.M.strict ?_)⟩
    have hU : ρ.M.rel (UniformConstantsImplication ρ c ⊔ baseKernel ρ) (baseKernel ρ) = ENNReal.ofReal (Real.exp c) := by
      rw [MeasuredSystem.rel_sup_left, RankRealization.rel_U_K_eq_one]
      congr 1
      simpa [scaled_path_zero] using hF.one_eq_exp (pc_shift_zero x) (pr_shift_zero x) true le_rfl c 0
    have := ρ.M.rel_add (le_ray_cut ρ _ _ c b) (pathRayCut_le_topColumn_sup ρ x c b)
    rw [hU, hrel c, mul_one] at this
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [zero_add]; exact this.symm)
  · exact Or.inr fun c => le_antisymm
      (ρ.M.strict (by simp [hrel])) (le_ray_cut ρ _ _ c b)

omit [DecidableEq σ] in
theorem map_pathRayCut_eq_map_column_sup (h : PartitionFiltrationModel r) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (b : ℝ) (v : σ → ℚ) :
    ∃ u w, IsAdmissibleColumn A u ∧ ∀ c, mapVector v (pathRayCut ρ x c b) ⊔ pow σ (baseKernel ρ) =
      mapVector w (ρ.U ⟨u, c⟩) ⊔ pow σ (baseKernel ρ) := by
  rcases pathRayCut_eq_column_or_kernel ρ h hx b with ⟨u, hu, he⟩ | he
  · exact ⟨u, v, hu, fun c => by rw [he, mapVector_sup, sup_assoc, sup_eq_right.2 (mapVector_le_pow v _)]⟩
  · exact ⟨A.pc PartitionPath.zeroPath, fun _ => 0, Or.inl rfl, fun c => by
      rw [he, sup_eq_right.2 (mapVector_le_pow v _), mapVector_zero_eq_bot, bot_sup_eq]⟩

theorem rel_sigma_sup_pow_kernel {C R : Type} [Preorder C] [Preorder R] {r : OrderedMatrixRank C R} (ρ : RankRealization r) (k : R)
    (a : ι → C) (w : Matrix σ ι ℚ) :
    ρ.M.rel (span2 w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [MeasuredSystem.rel_sup_left, ← one_eq_pow]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def basis2 (ρ : RankRealization A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (UniformConstantsImplication ρ c ⊔ baseKernel ρ)

def columnFamily (ρ : RankRealization A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  span2 w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (baseKernel ρ)

section columnFamily
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem rel_columnFamily_eq_exp_mul (c : ℝ) : ρ.M.rel (columnFamily ρ u w c) (pow σ (baseKernel ρ)) =
    ENNReal.ofReal
      (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zeroPath, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  have := A.symmetry2.col (fun _ : σ => (⟨A.pr PartitionPath.zeroPath, 0⟩ : Tag A.R)) (fun i => ⟨u i, 0⟩) w c
  simp only [Function.comp_def, Tag.up, zero_add] at this
  rw [columnFamily, rel_sigma_sup_pow_kernel, ← this, ENNReal.ofReal_coe_nnreal]

theorem rel_columnFamily_sup_top (hu : ∀ i, IsAdmissibleColumn A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (columnFamily ρ u w c ⊔ basis2 ρ σ c') (pow σ (baseKernel ρ)) =
      ENNReal.ofReal ((Real.exp c - Real.exp c') *
        A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zeroPath, 0⟩) (fun i => ⟨u i, 0⟩) w +
          Real.exp c' * Fintype.card σ) := by
  have e : columnFamily ρ u w c ⊔ basis2 ρ σ c' = span2 (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc PartitionPath.zeroPath, c'⟩) ⊔ pow σ (baseKernel ρ) := by
    rw [Sum.comp_elim, span_fromCols, columnFamily, basis2, pow_sup, sup_sup_sup_comm, sup_idem]
    congr 2
    exact (span_one _).symm
  have hs := A.symmetry2.col (fun _ : σ => (⟨A.pr PartitionPath.zeroPath, 0⟩ : Tag A.R))
    (Sum.elim (fun i => (⟨u i, c - c'⟩ : Tag A.C)) fun _ : σ => ⟨A.pc PartitionPath.zeroPath, 0⟩)
    (Matrix.fromCols w 1) c'
  rw [A.identity_columns_formula u w (c - c') (sub_nonneg.2 hc) hu, Sum.comp_elim] at hs
  simp only [Function.comp_def, Tag.up, sub_add_cancel, add_sub_cancel, zero_add, add_zero] at hs
  rw [e, rel_sigma_sup_pow_kernel, ← ENNReal.ofReal_coe_nnreal, hs,
    show Real.exp c = Real.exp (c - c') * Real.exp c' by rw [← Real.exp_add, sub_add_cancel]]
  congr 1
  ring
end columnFamily

variable (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ)

def tensorPowBinomTerm (β c : ℝ) : ρ.Sub σ := (span2 v fun i => pathRayCut ρ (x i) c (β - β₀ i)) ⊔ pow σ (baseKernel ρ)

def rayCutRank (β : ℝ) : ℝ := (ρ.M.rel (tensorPowBinomTerm ρ v x β₀ β 0) (pow σ (baseKernel ρ))).toReal

omit [DecidableEq σ] in
theorem rayCutFamily_mono {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') :
    tensorPowBinomTerm ρ v x β₀ β c ≤ tensorPowBinomTerm ρ v x β₀ β' c' :=
  sup_le_sup_right (sigmaMatrices_mono v fun _ => ρ.ray_cut_mono_height_antitone_slope _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem rayCutFamily_le_top (β c : ℝ) : tensorPowBinomTerm ρ v x β₀ β c ≤ basis2 ρ σ c :=
  sup_le (sigma_le_pow v fun _ => pathRayCut_le_topColumn_sup ρ _ c _) (pow_mono le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem rayCutFamily_eq_columnFamily (h : PartitionFiltrationModel r) (hx : ∀ i, IsAdmissible I (x i)) (β : ℝ) :
    ∃ (u : ι → A.C) (w : Matrix σ ι ℚ), (∀ i, IsAdmissibleColumn A (u i)) ∧
      ∀ c, tensorPowBinomTerm ρ v x β₀ β c = columnFamily ρ u w c := by
  choose u w hu he using fun i => map_pathRayCut_eq_map_column_sup ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, fun m i => w i m, hu, fun c => sigmaMatrices_sup_congr fun i => he i c⟩

theorem rayCutFamily_integral_data (h : PartitionFiltrationModel r) (hx : ∀ i, IsAdmissible I (x i)) :
    ExponentialLayerData (pow σ (baseKernel ρ)) (tensorPowBinomTerm ρ v x β₀) (basis2 ρ σ) (rayCutRank ρ v x β₀) := by
  have hrel : ∀ β c, ρ.M.rel (tensorPowBinomTerm ρ v x β₀ β c) (pow σ (baseKernel ρ)) =
      ENNReal.ofReal (Real.exp c * rayCutRank ρ v x β₀ β) := fun β c => by
    obtain ⟨u, w, -, he⟩ := rayCutFamily_eq_columnFamily ρ v β₀ h hx β
    simp only [rayCutRank, he, rel_columnFamily_eq_exp_mul, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_toReal]
  refine ⟨fun _ _ => le_sup_right, rayCutFamily_mono ρ v x β₀, fun c c' hc =>
      pow_mono (sup_le_sup_right (ρ.monoLeft (a := ⟨_, c⟩) (b := ⟨_, c'⟩) ⟨rfl, hc⟩) _),
    rayCutFamily_le_top ρ v x β₀, fun a b hab => ENNReal.toReal_mono (by simp [hrel])
      (ρ.M.rel_mono_left (rayCutFamily_mono ρ v x β₀ hab le_rfl) _), fun _ => ENNReal.toReal_nonneg,
    hrel, fun β {c c'} hc => ?_⟩
  obtain ⟨u, w, hu, he⟩ := rayCutFamily_eq_columnFamily ρ v β₀ h hx β
  have h2 := rel_columnFamily_sup_top ρ u w hu (le_refl c')
  rw [sub_self, zero_mul, zero_add,
    sup_eq_right.2 ((he c').symm.trans_le (rayCutFamily_le_top ρ v x β₀ β c'))] at h2
  have h3 := ρ.M.rel_add (A := columnFamily ρ u w c ⊔ basis2 ρ σ c') (B := basis2 ρ σ c')
    (pow_mono le_sup_right) le_sup_right
  rw [rel_columnFamily_sup_top ρ u w hu hc, MeasuredSystem.rel_sup_left, ← he, h2,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (NNReal.coe_nonneg _))
      (by positivity)] at h3
  rw [rayCutRank, he 0, rel_columnFamily_eq_exp_mul, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toReal]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h3.symm

def imported_height_final_tail (ρ : RankRealization A.r) (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  span2 v (ρ.U ∘ fun i => ⟨A.pc (shift3 (x i) a), a * β₀ i⟩) ⊔ pow σ (baseKernel ρ)

omit [DecidableEq σ] in
theorem rayCutFamily_le_shiftedColumns {a : ℝ} (ha : 0 < a) (β : ℝ) :
    tensorPowBinomTerm ρ v x β₀ β (a * β) ≤ imported_height_final_tail ρ v x β₀ a := by
  rw [tensorPowBinomTerm, imported_height_final_tail]
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have h1 := cutOutInWeight_le ρ ⟨A.pr PartitionPath.zeroPath, 0⟩ (fun y => A.pc (shift3 (x i) y)) (a * β) (β - β₀ i) ha.le
  rw [mul_sub, sub_sub_cancel] at h1
  have h2 := mapVector_le_sigma v (ρ.U ∘ fun i => (⟨A.pc (shift3 (x i) a), a * β₀ i⟩ : Tag A.C)) i
  exact (vectorImage_mono _ h1).trans ((mapVector_sup_le_sup_pow _ _ _).trans (sup_le_sup_right h2 _))

omit [DecidableEq σ] in
theorem exists_finite_rayCut_approximation (h : PartitionFiltrationModel r) (hx : ∀ i, IsAdmissible I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (imported_height_final_tail ρ v x β₀ a)
      ((B.sup fun β => tensorPowBinomTerm ρ v x β₀ β (a * β)) ⊔ pow σ (baseKernel ρ)) ≤ ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i =>
    (shifted_path_model_condition h A (hx i)).exists_finite_cut_cover (pc_shift_zero (x i)) (pr_shift_zero (x i)) ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), (rel_sup_le_add2 _ _ _ _).trans
    (add_le_of_le_of_nonpos ((rel_sigmaMatrices_le_sum _ v _ _ fun i => (mapVector_sup_le_sup_pow _ _ _).trans
      (sup_le ?_ le_sup_right)).trans ((sum_le_sum fun i _ => hB i).trans
        ((ENNReal.sum_le_tsum _).trans hsum.le))) (ρ.M.rel_eq_zero_of_le le_sup_right).le)⟩
  refine Finset.sup_induction (p := fun Y => mapVector (fun m => v m i) Y ≤ _)
    ((mapVector_le_pow _ _).trans ((pow_mono bot_le).trans le_sup_right))
    (fun _ h₁ _ h₂ => (mapVector_sup _ _ _).trans_le (sup_le h₁ h₂)) fun b hb => ?_
  have := mapVector_le_sigma v (fun j => pathRayCut ρ (x j) (a * (β₀ i + b)) (β₀ i + b - β₀ j)) i
  simp only [add_sub_cancel_left] at this
  simp only [← mul_add]
  exact this.trans (le_sup_left.trans ((Finset.le_sup (f := fun β => tensorPowBinomTerm ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hb⟩)).trans le_sup_left))

theorem integrable_and_rank_eq_ray_cut_integral (h : PartitionFiltrationModel r) (hx : ∀ i, IsAdmissible I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * rayCutRank ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zeroPath, 0⟩) (fun i => ⟨A.pc (shift3 (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * rayCutRank ρ v x β₀ β :=
  (rayCutFamily_integral_data ρ v β₀ h hx).rel_eq_integral_of_finite_approx ha (rayCutFamily_le_shiftedColumns ρ v β₀ ha) (NNReal.coe_nonneg _)
    (by rw [imported_height_final_tail, rel_sigma_sup_pow_kernel, ENNReal.ofReal_coe_nnreal]) fun _ => exists_finite_rayCut_approximation ρ v β₀ h hx ha

end AuxiliaryTheory.PlanarValuation.PathDensity
