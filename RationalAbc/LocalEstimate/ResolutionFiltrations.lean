import RationalAbc.LocalEstimate.RankOperators
import RationalAbc.LocalEstimate.SpectralTransport
import RationalAbc.PairLimit
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Normed.Group.Tannery
/-!
# Integer resolutions from complementary cuts

In project 11, archive module P.M41338 uses mutually annihilating
idempotents πᵢ whose images join to the whole space. Their lengths
have a finite second moment. The finite sums converge to the identity
in operator rank. See `IntegerResolution` for the construction of
diagonal operators, with no finite-support restriction.

For a cut i, project onto the columns with labels at least i. The
remaining columns have labels below i. These two images are complementary
and split a subspace exactly when the individual projections preserve it,
with the splitting required for every i.

Treat column i as sitting at the half-integer i + 1/2. The upper
filtration at a uses labels at least ⌈a − 1/2⌉. The lower filtration
uses labels below −⌈a − 1/2⌉. Away from half-integers the steps at a
and −a are complementary, which proves opposition by density.

Conversely, the decreasing cuts must join to ⊤ and meet at ⊥, with
square-weighted length drops summable. Given increasing complements,
subtract neighboring projectors to get a resolution. For an opposite
pair sampled at spacing δ > 0 the last theorem identifies lower steps
only at levels where the first filtration has no atom.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open MetricCone
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

/-- The operator image on a valued space. No choice of resolution is involved. -/
def resolutionImage (f : M.toSubmoduleModel.endomorphismAlgebra) : M.Sub Unit := operatorImage f
def ResolutionStable (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub Unit) : Prop := Stabilizes f S
theorem exists_hom_for_unit (u : M.toSubmoduleModel.endomorphismAlgebraˣ) : ∃ φ : M.toSubmoduleModel.Hom M.toSubmoduleModel,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.mapEnd u.1 := SubmoduleModel.exists_hom_of_unit u
def homForUnit (u : M.toSubmoduleModel.endomorphismAlgebraˣ) : M.toSubmoduleModel.Hom M.toSubmoduleModel := (exists_hom_for_unit u).choose
theorem homForUnit_apply (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (homForUnit u).app ι S = S.mapEnd u.1 :=
  (exists_hom_for_unit u).choose_spec ι S
theorem homForUnit_length (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (S : M.Sub Unit) : ValuedSpace.subspaceLength (M := M) ((homForUnit u).app Unit S) = ValuedSpace.subspaceLength S := by
  rw [homForUnit_apply, length_mapEnd_unit]
def actOnFiltration (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.UnitFiltration) : M.UnitFiltration := ValuedSpace.mapUnitFiltration (homForUnit u) (homForUnit_length u) x
theorem step_actOnFiltration (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.UnitFiltration) (a : ℝ) : (actOnFiltration u x).step a = (x.step a).mapEnd u.1 :=
  homForUnit_apply u Unit _
theorem mul_actOnFiltration (u u' : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.UnitFiltration) : actOnFiltration (u * u') x = actOnFiltration u (actOnFiltration u' x) :=
  LatticeFiltration.ext (funext fun a => by simp only [step_actOnFiltration, Units.val_mul, SubmoduleModel.Sub.mapEnd_mul])
theorem actOnFiltration_box (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x y : M.UnitFiltration) : actOnFiltration u (x ⊞₂ y) = actOnFiltration u x ⊞₂ actOnFiltration u y := ValuedSpace.mapUnitFiltration_box _ _ x y
theorem actOnFiltration_smul (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (c : ℝ≥0) (x : M.UnitFiltration) : actOnFiltration u (c • x) = c • actOnFiltration u x := ValuedSpace.mapUnitFiltration_smul _ _ c x
theorem coneInner_actOnFiltration (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x y : M.UnitFiltration) : coneInner (actOnFiltration u x) (actOnFiltration u y) = coneInner x y := ValuedSpace.coneInner_mapUnitFiltration _ _ x y
theorem actOnFiltration_eq_of_stable {u : M.toSubmoduleModel.endomorphismAlgebraˣ} {x : M.UnitFiltration} (h : ∀ a, ResolutionStable u.1 (x.step a)) : actOnFiltration u x = x :=
  LatticeFiltration.ext (funext fun a => (step_actOnFiltration u x a).trans (ValuedSpace.eq_of_le_of_length_ge (h a) (length_mapEnd_unit u _).ge))

section Calculus
variable {e f g : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit}
theorem operatorImage_add_le (f g : M.toSubmoduleModel.endomorphismAlgebra) : operatorImage (f + g) ≤ operatorImage f ⊔ operatorImage g := SubmoduleModel.Sub.mapEnd_add_le f g ⊤

/-- These wrappers retain the valued-space domain and the source argument order. -/
theorem ResolutionStable.zero (S : M.Sub Unit) : ResolutionStable 0 S := (SubmoduleModel.Sub.mapEnd_zero S).trans_le bot_le
theorem ResolutionStable.one (S : M.Sub Unit) : ResolutionStable 1 S := (SubmoduleModel.Sub.mapEnd_one S).le
theorem ResolutionStable.mul (hf : ResolutionStable f S) (hg : ResolutionStable g S) : ResolutionStable (f * g) S :=
  (SubmoduleModel.Sub.mapEnd_mul f g S).trans_le ((SubmoduleModel.Sub.mapEnd_mono f hg).trans hf)
theorem ResolutionStable.add (hf : ResolutionStable f S) (hg : ResolutionStable g S) : ResolutionStable (f + g) S := (SubmoduleModel.Sub.mapEnd_add_le f g S).trans (sup_le hf hg)
theorem ResolutionStable.sub (hf : ResolutionStable f S) (hg : ResolutionStable g S) : ResolutionStable (f - g) S := (SubmoduleModel.Sub.mapEnd_sub_le f g S).trans (sup_le hf hg)
theorem ResolutionStable.smul (c : K) (hf : ResolutionStable f S) : ResolutionStable (c • f) S := (SubmoduleModel.Sub.mapEnd_smul_le c f S).trans hf
theorem ResolutionStable.sum {J : Type*} {s : Finset J} {a : J → M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ j ∈ s, ResolutionStable (a j) S) :
    ResolutionStable (∑ j ∈ s, a j) S := SubmoduleModel.Sub.mapEnd_sum_le h

end Calculus

namespace IntegerResolution
variable (G : IntegerResolution M)
/-- Allowed labels lie in [−n,n), including the lower endpoint only. -/
def SupportedIn (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0


theorem sum_columns_mul_proj (a : ℤ → M.toSubmoduleModel.endomorphismAlgebra) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.orthogonal j i h, mul_zero],
    mul_assoc, G.idem]

theorem sum_mul_proj {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_columns_mul_proj 1 hi

theorem sum_mul_sum {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sum_mul_proj (h hi)

/-- The rank of the identity minus the finite sum tends to zero as finite sets grow. -/
theorem tendsto_rank_remainder : Tendsto (fun s : Finset ℤ => ValuedSpace.operatorRank (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.sum_mul_sum subset_rfl
  have mono : Monotone fun s : Finset ℤ => operatorImage (∑ i ∈ s, G.π i) := fun s t h =>
    (operatorImage_le_iff_mul (idem t)).2 (G.sum_mul_sum h)
  have top : ⨆ s : Finset ℤ, operatorImage (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (CompleteValuedLattice.tendsto_val_iSup mono).const_sub M.unitLength
  rw [top, ValuedSpace.val_eq_dim, ← ValuedSpace.unitLength, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (ValuedSpace.length_add_of_isCompl (SubmoduleModel.Sub.isCompl_mapEnd_idempotent (idem s))).symm

theorem summable_lengths : Summable fun i : ℤ => ValuedSpace.subspaceLength (M := M) (operatorImage (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (ValuedSpace.length_nonneg _)]
  exact le_mul_of_one_le_left (ValuedSpace.length_nonneg _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem summable_shifted_squares (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * ValuedSpace.subspaceLength (M := M) (operatorImage (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.summable_lengths.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (ValuedSpace.length_nonneg _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (ValuedSpace.length_nonneg _)

theorem diagonal_map_mul (f g : ℤ → K) : G.diagonal (f * g) = G.diagonal f * G.diagonal g := G.ext_columns fun i => by
  rw [mul_assoc, diagonal_mul, diagonal_mul, mul_smul_comm, diagonal_mul, smul_smul, Pi.mul_apply, mul_comm]
theorem diagonal_map_add (f g : ℤ → K) : G.diagonal (f + g) = G.diagonal f + G.diagonal g := G.ext_columns fun i => by
  rw [add_mul, diagonal_mul, diagonal_mul, diagonal_mul, Pi.add_apply, add_smul]
theorem diagonal_map_smul (c : K) (f : ℤ → K) : G.diagonal (c • f) = c • G.diagonal f := G.ext_columns fun i => by
  rw [smul_mul_assoc, diagonal_mul, diagonal_mul, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem diagonal_one : G.diagonal 1 = 1 := G.ext_columns fun i => by rw [diagonal_mul, Pi.one_apply, one_smul, one_mul]
-- Keep the archive hypothesis on projections, although stable_of_blocks already suffices.
theorem stable_of_blocks_and_projections {f : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit} (h : ∀ i j, Stabilizes (G.π i * f * G.π j) S)
    (_stable : ∀ i, Stabilizes (G.π i) S) : Stabilizes f S := G.stable_of_blocks h

theorem stable_diagonal {S : M.Sub Unit} (hS : ∀ i, Stabilizes (G.π i) S) (f : ℤ → K) : Stabilizes (G.diagonal f) S :=
  G.stable_of_blocks fun i j => by rw [mul_diagonal]; exact ((hS i).smul _).mul (hS j)

/-- The diagonal operator with coefficients given by the indicator of s. -/
def projectOnto (s : Set ℤ) : M.toSubmoduleModel.endomorphismAlgebra := G.diagonal (s.indicator 1)

open Classical in
theorem projectOnto_mul_proj (s : Set ℤ) (i : ℤ) : G.projectOnto s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [projectOnto, diagonal_mul, Set.indicator_apply]
  split_ifs <;> simp

theorem projectOnto_mul (s t : Set ℤ) : G.projectOnto s * G.projectOnto t = G.projectOnto (s ∩ t) := by rw [projectOnto, projectOnto, projectOnto, ← diagonal_map_mul, Set.inter_indicator_one]
theorem projectOnto_idempotent (s : Set ℤ) : G.projectOnto s * G.projectOnto s = G.projectOnto s := by rw [projectOnto_mul, Set.inter_self]
theorem one_sub_projectOnto (s : Set ℤ) : 1 - G.projectOnto s = G.projectOnto sᶜ := by
  rw [sub_eq_iff_eq_add, projectOnto, projectOnto, ← diagonal_map_add, Set.indicator_compl_add_self, diagonal_one]
theorem projectOnto_singleton (i : ℤ) : G.projectOnto {i} = G.π i := G.ext_columns fun j => by
  rw [projectOnto_mul_proj, proj_mul]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem projectOnto_difference (i : ℤ) : G.projectOnto (Set.Ici i) - G.projectOnto (Set.Ici (i + 1)) = G.π i := by
  rw [← G.projectOnto_singleton, sub_eq_iff_eq_add, projectOnto, projectOnto, projectOnto, ← diagonal_map_add, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem mapEnd_image_projectOnto (f : M.toSubmoduleModel.endomorphismAlgebra) (s : Set ℤ) : (operatorImage (G.projectOnto s)).mapEnd f = ⨆ l ∈ s, operatorImage (f * G.π l) := by
  rw [← operatorImage_mul, G.image_columns]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, projectOnto_mul_proj]
  split_ifs with h <;> simp [h, operatorImage_eq_bot]

theorem image_projectOnto (s : Set ℤ) : operatorImage (G.projectOnto s) = ⨆ l ∈ s, operatorImage (G.π l) := by
  simpa only [SubmoduleModel.Sub.mapEnd_one, one_mul] using G.mapEnd_image_projectOnto 1 s
theorem atLeast_eq_image (i : ℤ) : G.atLeast i = operatorImage (G.projectOnto (Set.Ici i)) := (G.image_projectOnto _).symm
theorem below_eq_image (i : ℤ) : G.below i = operatorImage (G.projectOnto (Set.Iio i)) := (G.image_projectOnto _).symm
theorem antitone_atLeast : Antitone G.atLeast := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem monotone_below : Monotone G.below := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem image_le_atLeast {i l : ℤ} (h : i ≤ l) : operatorImage (G.π l) ≤ G.atLeast i := le_iSup₂_of_le l h le_rfl
theorem image_le_below {i l : ℤ} (h : l < i) : operatorImage (G.π l) ≤ G.below i := le_iSup₂_of_le l h le_rfl

theorem isCompl_atLeast_below (i : ℤ) : IsCompl (G.atLeast i) (G.below i) := by
  rw [atLeast_eq_image, below_eq_image, ← Set.compl_Ici, ← one_sub_projectOnto]
  exact SubmoduleModel.Sub.isCompl_mapEnd_idempotent (G.projectOnto_idempotent _)

theorem mapEnd_atLeast (f : M.toSubmoduleModel.endomorphismAlgebra) (i : ℤ) : (G.atLeast i).mapEnd f = ⨆ l ≥ i, operatorImage (f * G.π l) := by
  rw [atLeast_eq_image, mapEnd_image_projectOnto]
  rfl
theorem mapEnd_below (f : M.toSubmoduleModel.endomorphismAlgebra) (i : ℤ) : (G.below i).mapEnd f = ⨆ l < i, operatorImage (f * G.π l) := by
  rw [below_eq_image, mapEnd_image_projectOnto]
  rfl

theorem stabilizes_iff_split (S : M.Sub Unit) : (∀ i, Stabilizes (G.π i) S) ↔ ∀ i, S = S ⊓ G.atLeast i ⊔ S ⊓ G.below i := by
  have cut : ∀ i, Stabilizes (G.projectOnto (Set.Ici i)) S ↔ S = S ⊓ G.atLeast i ⊔ S ⊓ G.below i := fun i => by
    rw [atLeast_eq_image, below_eq_image, ← Set.compl_Ici, ← one_sub_projectOnto]
    exact SubmoduleModel.mapEnd_le_iff_split (G.projectOnto_idempotent _) S
  simp only [← cut]
  exact ⟨fun h i => G.stable_diagonal h _, fun h i => by
    rw [← G.projectOnto_difference i]
    exact ResolutionStable.sub (h i) (h (i + 1))⟩

/-- Reflection sends the midpoint i + 1/2 to its negative. -/
def reflected : IntegerResolution M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  orthogonal i j h := G.orthogonal _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summable_shifted_squares 1).comp_injective inj

theorem atLeast_reflected (i : ℤ) : G.reflected.atLeast i = G.below (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.image_le_below (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [reflected]))

theorem length_projectOnto_le (s : Set ℤ) : ValuedSpace.subspaceLength (M := M) (operatorImage (G.projectOnto s)) ≤ ∑' l, s.indicator (fun l => ValuedSpace.subspaceLength (M := M) (operatorImage (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, operatorImage (G.π l)) = s.indicator (fun l => ValuedSpace.subspaceLength (M := M) (operatorImage (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, ValuedSpace.val_eq_dim, ValuedSpace.dim_bot]
  rw [image_projectOnto, ← ValuedSpace.val_eq_dim, ← tsum_congr val]
  exact CompleteValuedLattice.val_iSup_le_tsum ((G.summable_lengths.indicator s).congr fun l => (val l).symm)

theorem tendsto_mul_length_atLeast : Tendsto (fun n : ℕ => (n : ℝ) * ValuedSpace.subspaceLength (G.atLeast n)) atTop (𝓝 0) := by
  let c := fun l => ValuedSpace.subspaceLength (M := M) (operatorImage (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (ValuedSpace.length_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (ValuedSpace.length_nonneg _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (ValuedSpace.length_nonneg _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (ValuedSpace.length_nonneg _)) (fun n => ?_) lim
  rw [tsum_mul_left, atLeast_eq_image]
  exact mul_le_mul_of_nonneg_left (G.length_projectOnto_le _) n.cast_nonneg

theorem iSup_atLeast : ⨆ i, G.atLeast i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.image_le_atLeast le_rfl))

theorem iInf_atLeast : ⨅ i, G.atLeast i = ⊥ := by
  refine CompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto G.tendsto_mul_length_atLeast ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (ValuedSpace.length_mono (iInf_le _ _)).trans (le_mul_of_one_le_left (ValuedSpace.length_nonneg _) (by exact_mod_cast hn))

private theorem integrable_upper_tail : IntegrableOn (fun a : ℝ => a * ValuedSpace.subspaceLength (G.atLeast ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine integrableOn_mul_tail (fun l => ValuedSpace.length_nonneg (operatorImage (G.π l))) (G.summable_shifted_squares (1 / 2))
    (fun a b h => ValuedSpace.length_mono (G.antitone_atLeast (Int.ceil_mono (by linarith)))) (fun _ => ValuedSpace.length_nonneg _) fun a _ => ?_
  rw [atLeast_eq_image]
  refine (ENNReal.ofReal_le_ofReal (G.length_projectOnto_le _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => ValuedSpace.length_nonneg _) _)
    (G.summable_lengths.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem upperLaws : IsFiltration fun a : ℝ => G.atLeast ⌈a - 1 / 2⌉ where
  anti a b h := G.antitone_atLeast (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.antitone_atLeast (Int.ceil_mono (by linarith [(Set.mem_Iio.mp hb).le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.antitone_atLeast (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.iSup_atLeast.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.iInf_atLeast.le)
  integrablePositive := G.integrable_upper_tail
  integrableNegative := by
    have rev : IntegrableOn (fun a : ℝ => -a * ValuedSpace.subspaceLength (G.reflected.atLeast ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * ValuedSpace.subspaceLength (G.reflected.atLeast ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.reflected.integrable_upper_tail)
    have anti : Antitone fun a : ℝ => val (G.atLeast ⌈a - 1 / 2⌉) := fun a b h =>
      ValuedSpace.length_mono (G.antitone_atLeast (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [ValuedSpace.totalValue_unit, show M.totalValue = M.unitLength from rfl, ValuedSpace.val_eq_dim, sub_eq_of_eq_add' (ValuedSpace.length_add_of_isCompl (G.isCompl_atLeast_below _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (ValuedSpace.length_nonneg _), atLeast_reflected]
    refine mul_le_mul_of_nonneg_left (ValuedSpace.length_mono (G.monotone_below ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem lowerLaws : IsFiltration fun a : ℝ => G.below (-⌈a - 1 / 2⌉) := by simpa only [atLeast_reflected] using G.reflected.upperLaws
def upperFiltration : M.UnitFiltration := LatticeFiltration.ofLaws _ G.upperLaws
def lowerFiltration : M.UnitFiltration := LatticeFiltration.ofLaws _ G.lowerLaws
theorem step_upperFiltration (a : ℝ) : G.upperFiltration.step a = G.atLeast ⌈a - 1 / 2⌉ := rfl
theorem step_lowerFiltration (a : ℝ) : G.lowerFiltration.step a = G.below (-⌈a - 1 / 2⌉) := rfl

theorem opposite_filtrations : LatticeFiltration.IsOpposite G.upperFiltration G.lowerFiltration := by
  refine LatticeFiltration.opposite_of_dense_isCompl ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [step_upperFiltration, step_lowerFiltration, this, neg_neg]
  exact G.isCompl_atLeast_below _

theorem cancelsOnIndicator_iff_stabilizes (S : M.Sub Unit) : LatticeFiltration.CancelsOnIndicator G.upperFiltration G.lowerFiltration S ↔ ∀ i, Stabilizes (G.π i) S := by
  rw [stabilizes_iff_split]
  constructor
  · intro h i
    refine le_antisymm ((G.opposite_filtrations.split_step_strict_complement h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [step_upperFiltration, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.monotone_below ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.opposite_filtrations.cancelsOnIndicator_iff_split S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.monotone_below ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem SupportedIn.atLeast_eq_bot {G : IntegerResolution M} {n : ℕ} (h : G.SupportedIn n) {i : ℤ} (hi : n ≤ i) : G.atLeast i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (operatorImage_eq_bot.2 (h l (.inr (hi.trans hl)))).le)
theorem SupportedIn.below_eq_bot {G : IntegerResolution M} {n : ℕ} (h : G.SupportedIn n) {i : ℤ} (hi : i ≤ -n) : G.below i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (operatorImage_eq_bot.2 (h l (.inl (hl.trans_le hi)))).le)
theorem SupportedIn.atLeast_eq_top {G : IntegerResolution M} {n : ℕ} (h : G.SupportedIn n) {i : ℤ} (hi : i ≤ -n) : G.atLeast i = ⊤ := by
  rw [← (G.isCompl_atLeast_below i).sup_eq_top, h.below_eq_bot hi, sup_bot_eq]

theorem SupportedIn.integralLevels_even {G : IntegerResolution M} {n : ℕ} (h : G.SupportedIn n) (m : ℕ) : IntegralLevels (((2 * m : ℕ) : ℝ≥0) • G.upperFiltration) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [IntegralLevels, LatticeFiltration.step_zero, Int.ceil_nonpos]
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.upperFiltration).step a = G.atLeast ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [LatticeFiltration.step_smul_of_ne_zero (by positivity), step_upperFiltration]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [IntegralLevels, step]
  refine ⟨fun a => congrArg G.atLeast (eq_of_forall_ge_iff fun k => ?_), h.atLeast_eq_top ?_, h.atLeast_eq_bot ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith

section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem nested_mul_difference (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem difference_mul_difference (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, nested_mul_difference mul, nested_mul_difference mul]
  split_ifs <;> first | omega | simp

private theorem difference_mul_next (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem exists_nested_projectors {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toSubmoduleModel.endomorphismAlgebra, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, operatorImage (e i) = A i) ∧ ∀ i, operatorImage (1 - e i) = C i := by
  choose e idem imA imC using fun i => SubmoduleModel.exists_projector_of_isCompl (h i)
  refine ⟨e, fun i j => ?_, imA, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (operatorImage_le_iff_mul (idem i)).1 ((imA j).trans_le ((hA hij).trans (imA i).ge))
  · have := (operatorImage_le_iff_mul (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem image_le_sup_differences {e : ℤ → M.toSubmoduleModel.endomorphismAlgebra} (small : Tendsto (fun k => ValuedSpace.subspaceLength (M := M) (operatorImage (e k))) atTop (𝓝 0))
    (i : ℤ) : operatorImage (e i) ≤ ⨆ l ≥ i, operatorImage (e l - e (l + 1)) := by
  refine ValuedSpace.le_of_eventually_le_sup_of_tendsto_zero small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := operatorImage_add_le (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => operatorImage (e l - e (l + 1))) k hk) _)

/-- Recover the columns as successive differences of the nested projections. -/
theorem exists_of_cut_pairs {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (ValuedSpace.subspaceLength (A i) - ValuedSpace.subspaceLength (A (i + 1)))) :
    ∃ G : IntegerResolution M, (∀ i, G.atLeast i = A i) ∧ ∀ i, G.below i = C i := by
  obtain ⟨e, mul, imA, imC⟩ := exists_nested_projectors hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have idemDiff := fun i => (difference_mul_difference mul i i).trans (ite_eq_left rfl)
  have lengthDiff : ∀ i, ValuedSpace.subspaceLength (M := M) (operatorImage (e i - e (i + 1))) = ValuedSpace.subspaceLength (A i) - ValuedSpace.subspaceLength (A (i + 1)) := fun i => by
    have := ValuedSpace.operatorRank_add_orthogonal (idemDiff i) (idem (i + 1)) (difference_mul_next mul i)
      ((nested_mul_difference mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← imA i, ← imA (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, operatorImage (e l - e (l + 1)) := fun i => (imA i).ge.trans <| image_le_sup_differences
    (by simpa only [bot, ValuedSpace.val_eq_dim, ValuedSpace.dim_bot, imA] using CompleteValuedLattice.tendsto_val_iInf hA) i
  let G : IntegerResolution M := ⟨fun i => e i - e (i + 1), idemDiff, fun i j hij => (difference_mul_difference mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [lengthDiff] using sq⟩
  have upperEq : ∀ i, G.atLeast i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((operatorImage_le_iff_mul (idem i)).2 ((nested_mul_difference mul i l).trans (ite_eq_left hl))).trans (imA i).le) (le i)
  refine ⟨G, upperEq, fun i => ValuedSpace.eq_of_le_of_length_ge (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((operatorImage_le_iff_mul (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (nested_mul_difference mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [ValuedSpace.length_add_of_isCompl (h i), ValuedSpace.length_add_of_isCompl (upperEq i ▸ G.isCompl_atLeast_below i)]
end IntegerResolution

theorem exists_resolution_of_opposite {n n' : M.UnitFiltration} (h : LatticeFiltration.IsOpposite n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : IntegerResolution M,
    (∀ i : ℤ, G.atLeast i = n.step (i * δ)) ∧ (∀ i : ℤ, n.distribution {i * δ} = 0 → G.below i = n'.step (-(i * δ))) ∧
      ∀ S, LatticeFiltration.CancelsOnIndicator n n' S → ∀ i, Stabilizes (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, upperEq, lowerEq⟩ := IntegerResolution.exists_of_cut_pairs (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.isCompl_iSup _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.summable_sq_floor_masses hδ)
  refine ⟨G, upperEq, fun i hi => ValuedSpace.eq_of_le_of_length_ge ?_ ?_, fun S hS => (G.stabilizes_iff_split S).2 fun i => ?_⟩
  · exact (lowerEq i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [ValuedSpace.length_add_of_isCompl (h.isCompl_of_no_atom hi), ValuedSpace.length_add_of_isCompl (upperEq i ▸ G.isCompl_atLeast_below i)]
  · rw [upperEq, lowerEq]
    exact h.split_step_strict_complement hS _
end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
