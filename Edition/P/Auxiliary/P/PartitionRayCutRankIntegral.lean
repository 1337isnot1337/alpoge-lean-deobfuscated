/- Reading edition
Constructs submodules from shifted partition paths and ray cuts, then uses finite
approximation to express matrix rank as an exponentially weighted integral.
-/

module

public import P.Auxiliary.P.PartitionPathGaussianFiltrations
public import P.Auxiliary.C.ColumnImagesAndRelativeDimension
public import P.Auxiliary.E.ExponentialLayerIntegralFormula

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionRankIntegral
open SubmoduleModel SubmoduleModel.Sub

variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} {A : CoordinateExtension r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem scaled_path_zero (x : PartitionPath BinaryIndex) : shift3 x 0 = PartitionPath.topPath := ite_eq_left le_rfl

theorem shifted_path_model_condition (h : PartitionFiltrationModel r) (A : CoordinateExtension r I) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) :
    IsGaussianRealizable A.r (fun (_ : Bool) y => A.pc (shift3 x y)) (fun _ y => A.pr (shift3 x y))
      fun _ _ => PartitionPath.quantileInner I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.comparable_self
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨shift3 x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨shift3 x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.shift3 _) fun _ => hx.shift3 _).trans (hN b a m)⟩

abbrev baseKernel (ρ : RankRealization A.r) : ρ.Sub Unit := ρ.K ⟨A.pr PartitionPath.topPath, 0⟩
abbrev topColumn (ρ : RankRealization A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc PartitionPath.topPath, c⟩
abbrev pathRayCut (ρ : RankRealization A.r) (x : PartitionPath BinaryIndex) (c b : ℝ) : ρ.Sub Unit :=
  ρ.cut2 ⟨A.pr PartitionPath.topPath, 0⟩ (fun y => A.pc (shift3 x y)) c b
def IsAdmissibleColumn (A : CoordinateExtension r I) (u : A.C) : Prop :=
  u = A.pc PartitionPath.topPath ∨ ∃ x b, IsAdmissible I x ∧ 0 < quantileNorm I x ∧ u = A.pathValue x b

section cut
variable {C R : Type} {r : TaggedMatrixRank C R} (ρ : RankRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem trace_zero_on_orthogonal_center : ρ.K k₀ ≤ ρ.cut2 k₀ γ c b :=
  (ρ.isGLB_ray_cut k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem cutOutInWeight_le {y : ℝ} (hy : 0 ≤ y) : ρ.cut2 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLB_ray_cut k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem rayCut_le_sup_at_zero : ρ.cut2 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using cutOutInWeight_le ρ k₀ γ c b le_rfl
end cut

theorem gaussian_tail_zero_scale (b : ℝ) : gaussianTail 0 b = if b ≤ 0 then 1 else 0 := by
  rw [gaussianTail]
  split_ifs with hb <;> simp [hb]

variable (ρ : RankRealization A.r)

theorem pathRayCut_le_topColumn_sup (x : PartitionPath BinaryIndex) (c b : ℝ) : pathRayCut ρ x c b ≤ topColumn ρ c ⊔ baseKernel ρ := by
  simpa only [scaled_path_zero] using rayCut_le_sup_at_zero ρ ⟨A.pr PartitionPath.topPath, 0⟩ (fun y => A.pc (shift3 x y)) c b

theorem pathRayCut_eq_column_or_kernel (h : PartitionFiltrationModel r) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (b : ℝ) :
    (∃ u, IsAdmissibleColumn A u ∧ ∀ c, pathRayCut ρ x c b = ρ.U ⟨u, c⟩ ⊔ baseKernel ρ) ∨ ∀ c, pathRayCut ρ x c b = baseKernel ρ := by
  have hc : ∀ _ : Bool, A.pc (shift3 x 0) = A.pc PartitionPath.topPath := fun _ => by rw [scaled_path_zero]
  have hr : ∀ _ : Bool, A.pr (shift3 x 0) = A.pr PartitionPath.topPath := fun _ => by rw [scaled_path_zero]
  rcases (quantile_inner_self_nonneg I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (pathRayCut ρ x c b) (baseKernel ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(shifted_path_model_condition h A hx).rel_cut_eq hc hr ρ true c b, ← h₀, Real.sqrt_zero, gaussian_tail_zero_scale]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (pathRayCut_le_topColumn_sup ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (trace_zero_on_orthogonal_center ρ _ _ c b) (pathRayCut_le_topColumn_sup ρ x c b)
      have one := (shifted_path_model_condition h A hx).one_eq_exp hc hr true le_rfl c 0
      rw [scaled_path_zero] at one
      rw [ρ.M.rel_sup_left, ρ.rel_U_K_eq_one, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (trace_zero_on_orthogonal_center ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < quantileNorm I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((shifted_path_model_condition h A hx).U_sup_eq_cut hc hr ρ A.stackedShiftMatrix true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem map_pathRayCut_eq_map_column_sup (h : PartitionFiltrationModel r) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, IsAdmissibleColumn A u ∧
    ∀ c, mapVector v (pathRayCut ρ x c b) ⊔ pow σ (baseKernel ρ) = mapVector w (ρ.U ⟨u, c⟩) ⊔ pow σ (baseKernel ρ) := by
  rcases pathRayCut_eq_column_or_kernel ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, mapVector_sup, sup_assoc, sup_eq_right.2 (mapVector_le_pow _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, mapVector_zero_eq_bot, bot_sup_eq, sup_eq_right.2 (mapVector_le_pow _ _)]

theorem rel_sigma_sup_pow_kernel {C R : Type} [Preorder C] [Preorder R] {r : OrderedMatrixRank C R} (ρ : RankRealization r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (sigmaMatrices w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.rel_sup_left, ← cutOut_one]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def basis2 (ρ : RankRealization A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (topColumn ρ c ⊔ baseKernel ρ)

def columnFamily (ρ : RankRealization A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  sigmaMatrices w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (baseKernel ρ)

section columnFamily
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem rel_columnFamily_eq_exp_mul (c : ℝ) : ρ.M.rel (columnFamily ρ u w c) (pow σ (baseKernel ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr PartitionPath.topPath, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [columnFamily, rel_sigma_sup_pow_kernel, ← A.stackedShiftMatrix.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem rel_columnFamily_sup_top (hu : ∀ i, IsAdmissibleColumn A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (columnFamily ρ u w c ⊔ basis2 ρ σ c') (pow σ (baseKernel ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr PartitionPath.topPath, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : columnFamily ρ u w c ⊔ basis2 ρ σ c' = sigmaMatrices (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc PartitionPath.topPath, c'⟩) ⊔ pow σ (baseKernel ρ) := by
    rw [columnFamily, basis2, pow_sup, Sum.comp_elim, span_fromCols, ← sup_sup_distrib_right, ← span_one (topColumn ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc PartitionPath.topPath, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc PartitionPath.topPath, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, rel_sigma_sup_pow_kernel, ← ENNReal.ofReal_coe_nnreal, tags, A.stackedShiftMatrix.col, A.identity_columns_formula u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end columnFamily

variable (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ)

def tensorPowBinomTerm (β c : ℝ) : ρ.Sub σ := (sigmaMatrices v fun i => pathRayCut ρ (x i) c (β - β₀ i)) ⊔ pow σ (baseKernel ρ)

def rayCutRank (β : ℝ) : ℝ := (ρ.M.rel (tensorPowBinomTerm ρ v x β₀ β 0) (pow σ (baseKernel ρ))).toReal

omit [DecidableEq σ] in
theorem rayCutFamily_mono {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : tensorPowBinomTerm ρ v x β₀ β c ≤ tensorPowBinomTerm ρ v x β₀ β' c' :=
  sup_le_sup_right (sigmaMatrices_mono _ fun _ => ρ.ray_cut_mono_height_antitone_slope _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem rayCutFamily_le_top (β c : ℝ) : tensorPowBinomTerm ρ v x β₀ β c ≤ basis2 ρ σ c :=
  sup_le (sigmaMatrices_le_pow _ fun _ => pathRayCut_le_topColumn_sup ρ _ _ _) (pow_mono le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem rayCutFamily_eq_columnFamily (h : PartitionFiltrationModel r) (hx : ∀ i, IsAdmissible I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, IsAdmissibleColumn A (u i)) ∧ ∀ c, tensorPowBinomTerm ρ v x β₀ β c = columnFamily ρ u w c := by
  choose u w hu e using fun i => map_pathRayCut_eq_map_column_sup ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => sigmaMatrices_sup_congr fun i => e i c⟩

theorem rayCutFamily_integral_data (h : PartitionFiltrationModel r) (hx : ∀ i, IsAdmissible I (x i)) :
    ExponentialLayerData (pow σ (baseKernel ρ)) (tensorPowBinomTerm ρ v x β₀) (basis2 ρ σ) (rayCutRank ρ v x β₀) := by
  choose u w hu e using rayCutFamily_eq_columnFamily ρ v β₀ h hx
  have len : ∀ β, rayCutRank ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr PartitionPath.topPath, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [rayCutRank, e, rel_columnFamily_eq_exp_mul, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (tensorPowBinomTerm ρ v x β₀ β c) (pow σ (baseKernel ρ)) =
      ENNReal.ofReal (Real.exp c * rayCutRank ρ v x β₀ β) := fun β c => by rw [len, e, rel_columnFamily_eq_exp_mul]
  refine ⟨fun _ _ => le_sup_right, rayCutFamily_mono ρ v x β₀, fun c c' hc => ?_, rayCutFamily_le_top ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact pow_mono (sup_le_sup_right (ρ.monoLeft (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.rel_mono_left (rayCutFamily_mono ρ v x β₀ hβ le_rfl) _)
  · have low := rel_columnFamily_sup_top ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (rayCutFamily_le_top ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := rel_columnFamily_sup_top ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := basis2 ρ σ c') (pow_mono le_sup_right) le_sup_right, ρ.M.rel_sup_left, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def imported_height_final_tail (ρ : RankRealization A.r) (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  sigmaMatrices v (ρ.U ∘ fun i => ⟨A.pc (shift3 (x i) a), a * β₀ i⟩) ⊔ pow σ (baseKernel ρ)

omit [DecidableEq σ] in
theorem rayCutFamily_le_shiftedColumns {a : ℝ} (ha : 0 < a) (β : ℝ) : tensorPowBinomTerm ρ v x β₀ β (a * β) ≤ imported_height_final_tail ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (vectorImage_mono _ (cutOutInWeight_le ρ _ _ _ _ ha.le)).trans ((mapVector_sup_le_sup_pow _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact column_le_span v (ρ.U ∘ fun i => ⟨A.pc (shift3 (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem exists_finite_rayCut_approximation (h : PartitionFiltrationModel r) (hx : ∀ i, IsAdmissible I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (imported_height_final_tail ρ v x β₀ a)
      ((B.sup fun β => tensorPowBinomTerm ρ v x β₀ β (a * β)) ⊔ pow σ (baseKernel ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (shifted_path_model_condition h A (hx i)).exists_finite_cut_cover (fun _ => by rw [scaled_path_zero]) (fun _ => by rw [scaled_path_zero])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [imported_height_final_tail]
  refine (rel_sup_le_add2 _ _ _ _).trans ?_
  rw [ρ.M.rel_eq_zero_of_le le_sup_right, add_zero]
  refine (rel_sigmaMatrices_le_sum _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (mapVector_sup_le_sup_pow _ _ _).trans (sup_le_sup_right (map_le_iff_le_comap3.2 (Finset.sup_le fun b hb => ?_)) _)
  refine map_le_iff_le_comap3.1 (le_trans ?_ (le_sup (f := fun β => tensorPowBinomTerm ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (column_le_span v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem wordTerm_eq_sum_extensions (h : PartitionFiltrationModel r) (hx : ∀ i, IsAdmissible I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * rayCutRank ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr PartitionPath.topPath, 0⟩) (fun i => ⟨A.pc (shift3 (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * rayCutRank ρ v x β₀ β :=
  (rayCutFamily_integral_data ρ v β₀ h hx).rel_eq_integral_of_finite_approx ha (rayCutFamily_le_shiftedColumns ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((rel_sigma_sup_pow_kernel ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => exists_finite_rayCut_approximation ρ v β₀ h hx ha

end AuxiliaryTheory.PlanarValuation.PartitionRankIntegral
