/- Reading edition
Constructs subquotient maps on filtrations, proves distance contraction and approximation
estimates for small quotients, and defines uniform approximation and limit conditions
along ultrafilters.
-/

module

public import P.Auxiliary.S.SupportFiltrationTransformations
import P.Auxiliary.I.IntervalSubmodulesAndFiltrations
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps
import P.Auxiliary.F.FiltrationProjectionDistanceBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

structure ContractiveSupHom (M N : FiniteRankModel.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  app_sup : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  mapCompat : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  profile_le_add_abs : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → FiniteRankModel.size2 (app ι A) - FiniteRankModel.size2 (app ι B) ≤ FiniteRankModel.size2 A - FiniteRankModel.size2 B
  app_bot : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem ContractiveSupHom.app_comap_le (π : ContractiveSupHom M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.comap2 t) ≤ (π.app κ B).comap2 t :=
  SubmoduleModel.Sub.map_le_iff_le_comap2.1 ((π.mapCompat t _).ge.trans ((π.app κ).mono (SubmoduleModel.Sub.map_comap_le2 t B)))
private theorem ContractiveSupHom.app_iSup (π : ContractiveSupHom M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.app_sup (π.app_bot ι)
private theorem ContractiveSupHom.app_product_le (π : ContractiveSupHom M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (sigmaTensor A) ≤ sigmaTensor A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.app_comap_le _ _).trans (SubmoduleModel.Sub.comap_mono2 _ (h j)))
private theorem ContractiveSupHom.app_data_component_le (π : ContractiveSupHom M N) {k : ℕ} {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.product_le_saturatedFamily e e') ≤ D'.product_le_saturatedFamily e e' := by
  have indicatorWeight : ∀ e, π.app _ (D.product_le_sections e) ≤ D'.product_le_sections e := fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.mapCompat _ _).trans_le ?_)
    rw [hg, hR]
    exact SubmoduleModel.Sub.map_mono2 _ (π.app_product_le fun j => hz v _)
  have hShiftSpan : ∀ e e', π.app _ (D.product_le_shiftSpan e e') ≤ D'.product_le_shiftSpan e e' := fun e e' =>
    (π.app_iSup _).trans_le (iSup_mono fun i => (π.mapCompat _ _).trans_le (SubmoduleModel.Sub.map_mono2 _ (indicatorWeight e)))
  have hRadius : D'.degree2 = D.degree2 := by rw [Data2.degree2, Data2.degree2, hR]
  have hl : D'.productPolynomial_mul = D.productPolynomial_mul := by rw [Data2.productPolynomial_mul, Data2.productPolynomial_mul, hg, hR]
  rw [Data2.product_le_saturatedFamily, Data2.product_le_saturatedFamily, hRadius, hl]
  exact (π.app_comap_le _ _).trans (SubmoduleModel.Sub.comap_mono2 _ (hShiftSpan _ _))
private theorem exists_radius [Infinite K] {k : ℕ} (D : Data2 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data2 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.supportFiltration.eval2 p = D.supportFiltration.eval2 p := by
  refine ⟨{ D with R := R, int := fun v => (D.int v).mono (hR v) }, rfl, rfl, rfl, fun p => ?_⟩
  simpa using support_genericFiber_reindex_translate D { D with R := R, int := fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
theorem ContractiveSupHom.app_eval_step_le [Infinite K] (π : ContractiveSupHom M N) {k : ℕ} (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.supportFiltration.eval2 p).step a) ≤ (D'.supportFiltration.eval2 p).step a := by
  obtain ⟨E, hRankEq, hR6, hUnit4, hBoundE⟩ := exists_radius D (R := D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E', hRadiusEPrime, hMonoEPrime, hLeEPrime, hBoundEPrime⟩ := exists_radius D' (R := D.R ⊔ D'.R) fun v => le_sup_right
  have hR : E'.R = E.R := hLeEPrime.trans hUnit4.symm
  have idx : E'.stepIndex a = E.stepIndex a := by rw [Data2.stepIndex, Data2.stepIndex, Data2.degree2, Data2.degree2, hR]
  rw [← hBoundE, ← hBoundEPrime, Data2.supportFiltration_eval_step, Data2.supportFiltration_eval_step, idx, Data2.eval_generatedFamily_eq_diagonal _ _ hp, Data2.eval_generatedFamily_eq_diagonal _ _ hp, π.mapCompat]
  exact SubmoduleModel.Sub.map_mono2 _ (π.app_data_component_le (by rw [hRankEq, hRadiusEPrime, hg]) hR (by rwa [hR6, hMonoEPrime]) _ _)

abbrev exists_lattice_matrix_factorization (A B : M.Sub Unit) (h : B ≤ A) : FiniteRankModel.{0} K := M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B h (FiniteRankModel.rel_ne_top _ _)
private theorem const_product_eq_pow (ι : Type) [Fintype ι] (A : M.Sub Unit) : (sigmaTensor fun _ : ι => A) = A.pow ι :=
  SubmoduleModel.Sub.ext fun x => (mem_sigmaTensor_iff _ x).trans SubmoduleModel.Sub.mem_step_iff_fixed.symm
private theorem mem_lift_subquotient {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ SubmoduleModel.quotientLift A B (FiniteRankModel.intervalMap h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ sigmaTensor fun _ => A) ⊔ sigmaTensor fun _ => B).1 := by
  rw [const_product_eq_pow, const_product_eq_pow, ← DimensionConstructions.interval_lift_interval_map (h := h), DimensionConstructions.mem_gradedLift]
  rfl
theorem exists_subquotient_orderHom (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (exists_lattice_matrix_factorization A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ SubmoduleModel.quotientLift A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ sigmaTensor fun _ => A) ⊔ sigmaTensor fun _ => B).1 :=
  ⟨FiniteRankModel.intervalMap h, fun _ _ => mem_lift_subquotient h⟩
def upper_companion (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (exists_lattice_matrix_factorization A B h).Sub ι :=
  (exists_subquotient_orderHom A B h).choose ι
theorem subquotientMap_eq_canonical (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : upper_companion A B h ι = FiniteRankModel.intervalMap h ι :=
  OrderHom.ext _ _ (funext fun S => StrictMeasuredSystem.lift_injective2 (SubmoduleModel.Sub.ext fun x =>
    ((exists_subquotient_orderHom A B h).choose_spec ι S x).trans (mem_lift_subquotient h S x).symm))
theorem val_subquotientMap (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : FiniteRankModel.size2 (upper_companion A B h ι S) =
    FiniteRankModel.size2 (M := M) (S ⊓ sigmaTensor fun _ => A) - FiniteRankModel.size2 (M := M) (S ⊓ sigmaTensor fun _ => B) := by
  rw [subquotientMap_eq_canonical, const_product_eq_pow, const_product_eq_pow]
  exact FiniteRankModel.dimension_interval_map h S
theorem surjective_subquotientMap (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (upper_companion A B h ι) := by
  rw [subquotientMap_eq_canonical]
  exact FiniteRankModel.quotient_surjective h
theorem isFiltration_subquotient_steps (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : IsFiltration fun a => upper_companion A B h Unit (x.step a) := by
  rw [subquotientMap_eq_canonical]
  exact (FiniteRankModel.intervalFiltration h x).isFiltration_step
def subquotientFiltration (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (exists_lattice_matrix_factorization A B h).F := (isFiltration_subquotient_steps A B h x).toFiltration3
theorem subquotientFiltration_eq_canonical (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : subquotientFiltration A B h x = FiniteRankModel.intervalFiltration h x :=
  Filtration2.ext (funext fun a => congrArg (fun r => r (x.step a)) (subquotientMap_eq_canonical A B h Unit))
theorem degree_subquotientFiltration (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (subquotientFiltration A B h x).mean2 = pairing2 (Filtration2.indicator2 A) x - pairing2 (Filtration2.indicator2 B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [subquotientFiltration_eq_canonical, ← Filtration2.degree_restrict]
  exact (congrArg Filtration2.mean2 (DimensionConstructions.intervalFiltration_eq_map x)).trans (Filtration2.degree_map2 _ _ _ _)
theorem dist_subquotient_le (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (subquotientFiltration A B h x) (subquotientFiltration A B h y) ≤ dist x y := by
  rw [subquotientFiltration_eq_canonical, subquotientFiltration_eq_canonical]
  exact ((FiniteRankModel.lipschitz_one_quotient h).dist_le_mul x y).trans_eq (by simp)
theorem exists_quotient_contractingHom (B : M.Sub Unit) :
    ∃ π : ContractiveSupHom M (exists_lattice_matrix_factorization ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = upper_companion ⊤ B le_top ι := by
  refine ⟨{
    app := FiniteRankModel.intervalMap le_top
    app_sup S T := FiniteRankModel.quotient_sup_of_le le_top (le_top.trans SubmoduleModel.Sub.pow_top.ge)
    mapCompat t S := FiniteRankModel.quotient_map_of_le le_top t (le_top.trans SubmoduleModel.Sub.pow_top.ge)
    profile_le_add_abs {ι} _ S T l := ?_
    app_bot := FiniteRankModel.interval_map_bot le_top }, fun ι _ => (subquotientMap_eq_canonical ⊤ B le_top ι).symm⟩
  have mono : FiniteRankModel.size2 (M := M) (T ⊓ B.pow ι) ≤ FiniteRankModel.size2 (M := M) (S ⊓ B.pow ι) :=
    FiniteRankModel.dim_strictMono.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (FiniteRankModel.dimension_interval_map le_top S) (FiniteRankModel.dimension_interval_map le_top T)).trans_le ?_
  rw [SubmoduleModel.Sub.pow_top, inf_top_eq, inf_top_eq]
  linarith
theorem exists_inclusion_contractingHom (A : M.Sub Unit) : ∃ π : ContractiveSupHom (exists_lattice_matrix_factorization A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (upper_companion A ⊥ bot_le ι S) = S ⊓ sigmaTensor fun _ => A := by
  have above : ∀ ι [Fintype ι] (S : M.Sub ι), DimensionConstructions.four_point_height_bound (FiniteRankModel.intervalMap (bot_le : ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [DimensionConstructions.interval_lift_interval_map, SubmoduleModel.Sub.pow_bot, sup_bot_eq]
  have len : ∀ ι [Fintype ι] (T : (M.interval ⊥ A bot_le).Sub ι), FiniteRankModel.size2 (DimensionConstructions.four_point_height_bound T) = FiniteRankModel.size2 T := fun ι _ T => by
    obtain ⟨S, rfl⟩ := FiniteRankModel.quotient_surjective bot_le T
    rw [above, FiniteRankModel.dimension_interval_map, SubmoduleModel.Sub.pow_bot, inf_bot_eq, FiniteRankModel.dim_bot, sub_zero]
  refine ⟨{
    app ι _ := ⟨DimensionConstructions.four_point_height_bound (h := bot_le), fun _ _ => DimensionConstructions.graded_lift_le_iff.2⟩
    app_sup := DimensionConstructions.above_sup
    mapCompat t S := (DimensionConstructions.interval_lift_map t S).trans (by rw [SubmoduleModel.Sub.pow_bot, sup_bot_eq]; rfl)
    profile_le_add_abs {ι} _ S T _ := (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    app_bot ι _ := ?_ }, fun ι _ S => ?_⟩
  · exact (congrArg DimensionConstructions.four_point_height_bound (FiniteRankModel.interval_map_bot bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [subquotientMap_eq_canonical, const_product_eq_pow]
    exact above ι S
private theorem dist_subquotient_eq_dist_interval (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (subquotientFiltration A B h.out x) (subquotientFiltration A B h.out y) = dist (Filtration2.upper_companion B A x) (Filtration2.upper_companion B A y) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [subquotientFiltration_eq_canonical, subquotientFiltration_eq_canonical, Filtration2.dist_sq_eq_integral_shiftOverlap (Filtration2.upper_companion B A x), ← FiniteRankModel.quotient_inner_eq h.out]
  exact Filtration2.dist_sq_eq_integral_shiftOverlap _ _
theorem dist_le_dist_small_quotient_add (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteRankModel.size2 O ≤ δ →
    dist x y ≤ dist (subquotientFiltration ⊤ O le_top x) (subquotientFiltration ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := FiltrationDistanceComparison.dist_le_projected_dist_add x y hε
  exact ⟨δ, hδ, fun O hO => (h O hO).trans_eq (by rw [← dist_subquotient_eq_dist_interval])⟩
theorem subquotientFiltration_smul (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : subquotientFiltration A B h (c • x) = c • subquotientFiltration A B h x := by
  rw [subquotientFiltration_eq_canonical, subquotientFiltration_eq_canonical]
  refine Filtration2.ext (funext fun a => ?_)
  change FiniteRankModel.intervalMap h Unit ((c • x).step a) = (c • FiniteRankModel.intervalFiltration h x).step a
  simp only [Filtration2.smul_eq_actOn, Filtration2.step_scale, Filtration2.step_const, apply_ite (FiniteRankModel.intervalMap h Unit), FiniteRankModel.interval_map_top,
    FiniteRankModel.interval_map_bot, FiniteRankModel.quotientTransfer_step]
theorem small_quotient_sum_dist_le (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteRankModel.size2 O ≤ δ →
    dist (subquotientFiltration ⊤ O le_top (x ⊞₂ y)) (subquotientFiltration ⊤ O le_top x ⊞₂ subquotientFiltration ⊤ O le_top y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := dist_le_dist_small_quotient_add x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (FiltrationDistanceComparison.dist_sq_map_box_le_dist_sq_loss (dist_subquotient_le ⊤ O le_top) (subquotientFiltration_smul ⊤ O le_top) x y).trans ?_
  have controlled_approx_of_same_point := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at controlled_approx_of_same_point
  have short := sub_nonneg.2 (dist_subquotient_le ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]

def uniformlyApproximableAlong {I : Type} (𝒰 : Ultrafilter I) {M : I → FiniteRankModel.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate2 A) ≤ ε
def isUltraproductFiltration {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K} (U : FiniteRankModel.UltraLimit 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end LocalModels
end AuxiliaryTheory
