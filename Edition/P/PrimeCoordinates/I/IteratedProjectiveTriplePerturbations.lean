/- Reading edition
Constructs successive perturbations of projective triple extensions using inverse powers
of p, preserving step cancellation and controlling distance, truncation tails, and
convolution laws.
-/

module

public import P.PrimeCoordinates.C.CenteredProjectiveLineExtension
public import P.PrimeCoordinates.I.IntervalBoundsForSymmetricConvolutions
public import P.Auxiliary.D.DimensionPreservingMapsAndGenerators

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
open MetricCone LocalModels SubmoduleModel FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def perturbTriple (L : OnePoint K → UnitFiltration M) (c : ℝ≥0) (s : OnePoint K) : UnitFiltration (doubledModel M) :=
  mapFiltration (doublingHom M) dim_doublingHom (L s) ⊞₂ c • centeredLine M s

section One
variable (hM : M.mass2 = 1) {L : OnePoint K → UnitFiltration M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem orthogonal_scaled_lines_map (h : s ≠ s') (c : ℝ≥0) (x : UnitFiltration M) :
    PairingSumZero (c • centeredLine M s) (c • centeredLine M s') (mapFiltration (doublingHom M) dim_doublingHom x) :=
  PairingSumZero.smul_left2 (((opposite_centered_lines hM h).compatible_iff_inner_add_eq_zero _).1 (centered_lines_cancel_map hM s s' x)) c

theorem opposite_perturbTriple (h : s ≠ s') (o : Filtration2.IsOpposite (L s) (L s')) : Filtration2.IsOpposite (perturbTriple L c s) (perturbTriple L c s') :=
  (box_opposite_pairs_compatible (smul_box_eq_zero (opposite_centered_lines hM h) c) ((isOpposite_mapFiltration_iff _ _).2 o) (orthogonal_scaled_lines_map hM h c _) (orthogonal_scaled_lines_map hM h c _)).1

theorem cancelsOnSteps_perturbTriple (h : s ≠ s') (o : Filtration2.IsOpposite (L s) (L s')) {y : UnitFiltration M} (k : Filtration2.CancelsOnSteps (L s) (L s') y) :
    Filtration2.CancelsOnSteps (perturbTriple L c s) (perturbTriple L c s') (mapFiltration (doublingHom M) dim_doublingHom y) :=
  ((opposite_perturbTriple hM h o).compatible_iff_inner_add_eq_zero _).2 <|
    (box_opposite_pairs_compatible (smul_box_eq_zero (opposite_centered_lines hM h) c) ((isOpposite_mapFiltration_iff _ _).2 o) (orthogonal_scaled_lines_map hM h c _) (orthogonal_scaled_lines_map hM h c _)).2 _
      (orthogonal_scaled_lines_map hM h c y) ((((isOpposite_mapFiltration_iff _ _).2 o).compatible_iff_inner_add_eq_zero _).1 (mapFiltration_cancelsOnSteps _ _ o k))

theorem law_perturbTriple (hc : c ≠ 0) (s : OnePoint K) : (perturbTriple L c s).marginalMeasure = (L s).marginalMeasure ∗ symmetricTwoPointMeasure (c * (1 / 2)) := by
  have prod := Filtration2.joint_measure_eq_prod_of_independent (x := mapFiltration (doublingHom M) dim_doublingHom (L s)) (y := c • centeredLine M s) fun a b =>
    dim_inf_eq_mul_of_indep (indep_map_centered_line_steps hM) ⟨_, rfl⟩ ⟨s, _, Filtration2.smul_step_of_ne_zero hc _ b⟩
  rw [perturbTriple, Filtration2.distribution_box, prod, mapFiltration, Filtration2.distribution_map,
    law_smul_of_symmetricLaw (x := centeredLine M s) (law_centeredIndicator (L := UnitSubobject (doubledModel M)) (mass_doubled hM) (dim_lineFamily hM s)) hc]
  rfl

theorem dist_map_perturbTriple (s : OnePoint K) : dist (mapFiltration (doublingHom M) dim_doublingHom (L s)) (perturbTriple L c s) = c * (1 / 2) := by
  rw [perturbTriple, dist_self_box, normOf_smul, centeredLine, norm_centeredIndicator (L := UnitSubobject (doubledModel M)) (mass_doubled hM) (dim_lineFamily hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem cancelsOnTriple_iff_embedded {L : OnePoint K → UnitFiltration M} {y : UnitFiltration M} : cancelsOnTriple L y ↔
    Filtration2.CancelsOnSteps (L (embed2 p (0 : ZMod p))) (L (embed2 p (1 : ZMod p))) y ∧
      Filtration2.CancelsOnSteps (L (embed2 p (0 : ZMod p))) (L (embed2 p .infty)) y ∧
        Filtration2.CancelsOnSteps (L (embed2 p (1 : ZMod p))) (L (embed2 p .infty)) y := by
  rw [projective_embedding_zero, primeFieldProjectiveEmbedding_one, projective_embedding_infty, cancelsOnTriple]

omit [CharP K p] [IsAlgClosed K] in
theorem cancelsOnTriple_of_transfer {M' : FiniteRankModel.{0} K} {L : OnePoint K → UnitFiltration M} {L' : OnePoint K → UnitFiltration M'} {y : UnitFiltration M} {y' : UnitFiltration M'}
    (h : ∀ s s', s ≠ s' → Filtration2.CancelsOnSteps (L (embed2 p s)) (L (embed2 p s')) y → Filtration2.CancelsOnSteps (L' (embed2 p s)) (L' (embed2 p s')) y')
    (k : cancelsOnTriple L y) : cancelsOnTriple L' y' :=
  (cancelsOnTriple_iff_embedded p).2 (((cancelsOnTriple_iff_embedded p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))

theorem projectiveTripleExtension_perturb (hM : M.mass2 = 1) {L : OnePoint K → UnitFiltration M} (hL : IsProjectiveTripleExtension p L) (i : ℕ) :
    IsProjectiveTripleExtension p (perturbTriple L ((p : ℝ≥0) ^ i)⁻¹) where
  pairwise_opposite s s' h := opposite_perturbTriple hM ((embed2 p).injective.ne h) (hL.pairwise_opposite s s' h)
  supportFiberLimit_eq s := by
    have ne : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    refine (support_fiber_add_of_independent p (standardTriple K) (fun v => mapFiltration (doublingHom M) dim_doublingHom (L v)) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • centeredLine M v)
      (embed2 p s) (indep_map_centered_line_steps hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, Filtration2.smul_step_of_ne_zero ne _ a⟩).trans ?_
    rw [supportFiberLimit_map, hL.supportFiberLimit_eq s, (projectiveTripleExtension_inv_pow p (centered_lines_triple_extension p hM) i).supportFiberLimit_eq s, perturbTriple]

omit [IsAlgClosed K] in
theorem dim_preserving_comp {N P : FiniteRankModel.{0} K} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : ∀ A, relativeDimension (M := N) (φ.app Unit A) = relativeDimension A)
    {ψ : N.toSubmoduleModel.Hom P.toSubmoduleModel} (hψ : ∀ A, relativeDimension (M := P) (ψ.app Unit A) = relativeDimension A) (A : M.Sub Unit) :
    relativeDimension (M := P) ((ψ.comp φ).app Unit A) = relativeDimension A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem mapFiltration_comp {N P : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (hφ) (ψ : N.toSubmoduleModel.Hom P.toSubmoduleModel) (hψ) (x : UnitFiltration M) :
    mapFiltration (ψ.comp φ) (dim_preserving_comp hφ hψ) x = mapFiltration ψ hψ (mapFiltration φ hφ x) := Filtration2.ext rfl

structure PerturbedTripleExtension (L : OnePoint K → UnitFiltration M) (r : ℝ) (ν : Measure ℝ) where
  N : FiniteRankModel.{0} K
  mass : N.mass2 = 1
  φ : M.toSubmoduleModel.Hom N.toSubmoduleModel
  hDim7 : ∀ A : M.Sub Unit, relativeDimension (M := N) (φ.app Unit A) = relativeDimension A
  T : OnePoint K → UnitFiltration N
  tripleExt : IsProjectiveTripleExtension p T
  preserves_cancelsOnSteps : ∀ s s' y, s ≠ s' → Filtration2.CancelsOnSteps (L (embed2 p s)) (L (embed2 p s')) y →
    Filtration2.CancelsOnSteps (T (embed2 p s)) (T (embed2 p s')) (mapFiltration φ hDim7 y)
  dist_le : ∀ s, dist (T s) (mapFiltration φ hDim7 (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, Filtration2.SupportedIn y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).truncate2 A)
  law : ∀ s, (T s).marginalMeasure = (L s).marginalMeasure ∗ ν

variable {p} {L : OnePoint K → UnitFiltration M} {r r' : ℝ} {ν : Measure ℝ}

def PerturbedTripleExtension.base (hM : M.mass2 = 1) (hL : IsProjectiveTripleExtension p L) : PerturbedTripleExtension p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.id2 _
  hDim7 _ := rfl
  T := L
  tripleExt := hL
  preserves_cancelsOnSteps _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ Filtration2.truncate_supportedIn (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def PerturbedTripleExtension.perturbStep [SFinite ν] (S : PerturbedTripleExtension p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    PerturbedTripleExtension p L r' (ν ∗ symmetricTwoPointMeasure ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := doubledModel S.N
  mass := mass_doubled S.mass
  φ := (doublingHom S.N).comp S.φ
  hDim7 := dim_preserving_comp S.hDim7 dim_doublingHom
  T := perturbTriple S.T ((p : ℝ≥0) ^ i)⁻¹
  tripleExt := projectiveTripleExtension_perturb p S.mass S.tripleExt i
  preserves_cancelsOnSteps s s' y ne k := by
    rw [mapFiltration_comp S.φ S.hDim7 _ dim_doublingHom]
    exact cancelsOnSteps_perturbTriple S.mass ((embed2 p).injective.ne ne) (S.tripleExt.pairwise_opposite s s' ne) (S.preserves_cancelsOnSteps s s' y ne k)
  dist_le s := by
    rw [mapFiltration_comp S.φ S.hDim7 _ dim_doublingHom]
    refine (dist_triangle_left _ _ (mapFiltration (doublingHom S.N) dim_doublingHom (S.T s))).trans ?_
    have := (mapFiltration_isometry (doublingHom S.N) dim_doublingHom).dist_eq (S.T s) (mapFiltration S.φ S.hDim7 (L s))
    exact (add_le_add (dist_map_perturbTriple S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, hyTail⟩ := S.tail s A
    refine ⟨mapFiltration (doublingHom S.N) dim_doublingHom y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • centeredLine S.N s,
      (SupportedIn.box (SupportedIn.map2 _ _ _ hy) ((bounded_centeredIndicator _).smul _)).mono (by linarith), (dist_box_le_add_dist ..).trans ?_⟩
    rwa [dist_self, add_zero, (mapFiltration_isometry _ _).dist_eq]
  law s := by
    rw [law_perturbTriple S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]

variable (p) in
def inversePowerScale (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem inversePowerScale_pos (i₀ n : ℕ) : 0 < inversePowerScale p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold inversePowerScale
  positivity

theorem twice_inversePowerScale_succ_le (i₀ n : ℕ) : 2 * inversePowerScale p i₀ (n + 1) ≤ inversePowerScale p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : inversePowerScale p i₀ n = p * inversePowerScale p i₀ (n + 1) := by
    simp only [inversePowerScale, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (inversePowerScale_pos _ _).le

theorem exists_iterated_perturbation (hM : M.mass2 = 1) (hL : IsProjectiveTripleExtension p L) (i₀ n : ℕ) :
    Nonempty (PerturbedTripleExtension p L (inversePowerScale p i₀ 0 - inversePowerScale p i₀ n) (iteratedSymmetricLaw (inversePowerScale p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨PerturbedTripleExtension.base hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.perturbStep (i₀ + n) ?_⟩
    change _ + inversePowerScale p i₀ n * _ ≤ _
    linarith [twice_inversePowerScale_succ_le (p := p) i₀ n]
end AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
