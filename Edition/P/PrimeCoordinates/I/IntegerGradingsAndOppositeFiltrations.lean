/- Reading edition
Constructs opposite filtrations from integer-indexed orthogonal idempotents with summable
second moments and recovers such gradings by sampling opposite filtrations at equally
spaced levels.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
public import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds
import P.Auxiliary.F.FiltrationIntegrabilityCriteria

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def endoRange (f : M.toSubmoduleModel.endomorphismAlgebra) : M.Sub Unit := SubmoduleModel.Sub.mapEnd f ⊤
def Stab (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub Unit) : Prop := S.mapEnd f ≤ S
theorem dim_endoMap_unit (u : M.toSubmoduleModel.endomorphismAlgebraˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    FiniteRankModel.relativeDimension (M := M) (S.mapEnd u.1) = FiniteRankModel.relativeDimension S := by
  obtain ⟨φ, hφ, h⟩ := FiniteRankModel.exists_hom_of_unit u
  rw [← h, hφ ι S]
theorem exists_unit_hom (u : M.toSubmoduleModel.endomorphismAlgebraˣ) : ∃ φ : M.toSubmoduleModel.Hom M.toSubmoduleModel,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.mapEnd u.1 := SubmoduleModel.exists_hom_of_unit u
def unitHom (u : M.toSubmoduleModel.endomorphismAlgebraˣ) : M.toSubmoduleModel.Hom M.toSubmoduleModel := (exists_unit_hom u).choose
theorem unitHom_app (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (unitHom u).app ι S = S.mapEnd u.1 :=
  (exists_unit_hom u).choose_spec ι S
theorem dim_unitHom_app (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (S : M.Sub Unit) : FiniteRankModel.relativeDimension (M := M) ((unitHom u).app Unit S) = FiniteRankModel.relativeDimension S := by
  rw [unitHom_app, dim_endoMap_unit]
def unitAction (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.F) : M.F := FiniteRankModel.mapFiltration (unitHom u) (dim_unitHom_app u) x
theorem unitAction_step (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.F) (a : ℝ) : (unitAction u x).step a = (x.step a).mapEnd u.1 :=
  unitHom_app u Unit _
theorem unitAction_mul (u u' : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.F) : unitAction (u * u') x = unitAction u (unitAction u' x) :=
  Filtration2.ext (funext fun a => by simp only [unitAction_step, Units.val_mul, SubmoduleModel.Sub.mapEnd_mul])
theorem unitAction_box (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x y : M.F) : unitAction u (x ⊞₂ y) = unitAction u x ⊞₂ unitAction u y := FiniteRankModel.mapFiltration_add _ _ x y
theorem unitAction_smul (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (c : ℝ≥0) (x : M.F) : unitAction u (c • x) = c • unitAction u x := FiniteRankModel.mapFiltration_smul _ _ c x
theorem unitAction_gram (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x y : M.F) : pairing2 (unitAction u x) (unitAction u y) = pairing2 x y := FiniteRankModel.inner_mapFiltration _ _ x y
theorem unitAction_eq_of_stab {u : M.toSubmoduleModel.endomorphismAlgebraˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : unitAction u x = x :=
  Filtration2.ext (funext fun a => (unitAction_step u x a).trans (FiniteRankModel.eq_of_le_of_dim_le (h a) (dim_endoMap_unit u _).ge))

section Calculus
variable {e f g : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit}
theorem endoRange_mul (f g : M.toSubmoduleModel.endomorphismAlgebra) : endoRange (f * g) = (endoRange g).mapEnd f := SubmoduleModel.Sub.mapEnd_mul f g ⊤
theorem endoRange_mul_le_left (f g : M.toSubmoduleModel.endomorphismAlgebra) : endoRange (f * g) ≤ endoRange f := SubmoduleModel.Sub.endoMap_mul_top_le f g
theorem endoRange_add_le_sup (f g : M.toSubmoduleModel.endomorphismAlgebra) : endoRange (f + g) ≤ endoRange f ⊔ endoRange g := SubmoduleModel.Sub.mapEnd_add_le f g ⊤
theorem endoRange_eq_bot_iff : endoRange f = ⊥ ↔ f = 0 := SubmoduleModel.Sub.endoMap_top_eq_bot_iff
theorem endoRange_le_iff_mul_eq (he : e * e = e) : endoRange f ≤ endoRange e ↔ e * f = f := SubmoduleModel.Sub.endoMap_top_le_iff_mul_eq he
theorem endoMap_le_endoRange (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub Unit) : S.mapEnd f ≤ endoRange f := SubmoduleModel.Sub.map_end_mono f le_top
theorem dim_endoRange (f : M.toSubmoduleModel.endomorphismAlgebra) : FiniteRankModel.relativeDimension (endoRange f) = FiniteRankModel.endoRank f := rfl

theorem Stab.zero_endo (S : M.Sub Unit) : Stab 0 S := (SubmoduleModel.Sub.mapEnd_zero S).trans_le bot_le
theorem Stab.one2 (S : M.Sub Unit) : Stab 1 S := (SubmoduleModel.Sub.mapEnd_one S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (SubmoduleModel.Sub.mapEnd_mul f g S).trans_le ((SubmoduleModel.Sub.map_end_mono f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S := (SubmoduleModel.Sub.mapEnd_add_le f g S).trans (sup_le hf hg)
theorem Stab.sub2 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S := (SubmoduleModel.Sub.endoMap_sub_le_sup f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (SubmoduleModel.Sub.endoMap_smul_le c f S).trans hf
theorem Stab.sum2 {J : Type*} {s : Finset J} {a : J → M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := SubmoduleModel.Sub.endoMap_sum_le h

theorem eq_zero_of_rank_bound_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, FiniteRankModel.endoRank f ≤ r n) : f = 0 :=
  FiniteRankModel.rank_eq_zero_iff2.1 (le_antisymm (ge_of_tendsto hr h) (FiniteRankModel.rank_nonneg f))
end Calculus

structure IntegerGrading (M : FiniteRankModel.{0} K) where
  π : ℤ → M.toSubmoduleModel.endomorphismAlgebra
  idem : ∀ i, π i * π i = π i
  orthogonal_proj : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, endoRange (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteRankModel.relativeDimension (endoRange (π i))
namespace IntegerGrading
variable (G : IntegerGrading M)
def upperTail (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, endoRange (G.π l)
def lowerTail (i : ℤ) : M.Sub Unit := ⨆ l < i, endoRange (G.π l)
def boundedStepSet (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0

theorem proj_mul_proj (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.orthogonal_proj i j h]

theorem sum_mul_proj_mul_proj (a : ℤ → M.toSubmoduleModel.endomorphismAlgebra) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.orthogonal_proj j i h, mul_zero],
    mul_assoc, G.idem]

theorem sum_proj_mul_proj {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_mul_proj_mul_proj 1 hi

theorem sum_proj_mul_sum_of_subset {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sum_proj_mul_proj (h hi)

theorem rank_one_sub_sum_proj_tendsto_zero : Tendsto (fun s : Finset ℤ => FiniteRankModel.endoRank (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.sum_proj_mul_sum_of_subset subset_rfl
  have mono : Monotone fun s : Finset ℤ => endoRange (∑ i ∈ s, G.π i) := fun s t h =>
    (endoRange_le_iff_mul_eq (idem t)).2 (G.sum_proj_mul_sum_of_subset h)
  have top : ⨆ s : Finset ℤ, endoRange (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (CompleteValuedLattice.tendsto_val_iSup mono).const_sub M.mass2
  rw [top, FiniteRankModel.val_eq_dim, ← FiniteRankModel.mass2, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (FiniteRankModel.dim_add_eq_mass_of_isCompl (SubmoduleModel.Sub.isCompl_endoMap_one_sub (idem s))).symm

theorem summable_dim_proj : Summable fun i : ℤ => FiniteRankModel.relativeDimension (endoRange (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (FiniteRankModel.dim_nonneg _)]
  exact le_mul_of_one_le_left (FiniteRankModel.dim_nonneg _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem summable_shifted_sq_mul_dim (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * FiniteRankModel.relativeDimension (endoRange (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.summable_dim_proj.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (FiniteRankModel.dim_nonneg _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (FiniteRankModel.dim_nonneg _)

theorem endoRange_eq_iSup_mul_proj (f : M.toSubmoduleModel.endomorphismAlgebra) : endoRange f = ⨆ i, endoRange (f * G.π i) := by
  simp only [endoRange_mul, ← FiniteRankModel.endoMap_iSup, G.total]
  rfl

theorem ext_mul_proj {f g : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← endoRange_eq_bot_iff, G.endoRange_eq_iSup_mul_proj]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, endoRange_eq_bot_iff]

theorem ext_proj_mul {f g : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (eq_zero_of_rank_bound_tendsto_zero G.rank_one_sub_sum_proj_tendsto_zero (.of_forall fun s => ?_))
  have : (1 - ∑ i ∈ s, G.π i) * (f - g) = f - g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (FiniteRankModel.rank_mul_le_both _ _).1

theorem exists_compatible_realization (a : ℤ → M.toSubmoduleModel.endomorphismAlgebra) : ∃ u : M.toSubmoduleModel.endomorphismAlgebra, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := FiniteRankModel.exists_rank_sum_of_summable (fun i => a i * G.π i)
    (G.summable_dim_proj.of_nonneg_of_le (fun _ => FiniteRankModel.rank_nonneg _) fun i => (FiniteRankModel.rank_mul_le_both _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (eq_zero_of_rank_bound_tendsto_zero hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.sum_mul_proj_mul_proj a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (FiniteRankModel.rank_mul_le_both _ _).1

def diagonal (f : ℤ → K) : M.toSubmoduleModel.endomorphismAlgebra := (G.exists_compatible_realization fun i => f i • 1).choose
theorem diagonal_mul_proj (f : ℤ → K) (i : ℤ) : G.diagonal f * G.π i = f i • G.π i := by
  rw [diagonal, (G.exists_compatible_realization fun i => f i • 1).choose_spec i, smul_one_mul]
theorem proj_mul_diagonal (f : ℤ → K) (i : ℤ) : G.π i * G.diagonal f = f i • G.π i := G.ext_mul_proj fun j => by
  rw [mul_assoc, diagonal_mul_proj, mul_smul_comm, smul_mul_assoc, proj_mul_proj]
  split_ifs with h
  exacts [by rw [h], by simp]
theorem diagonal_mul2 (f g : ℤ → K) : G.diagonal (f * g) = G.diagonal f * G.diagonal g := G.ext_mul_proj fun i => by
  rw [mul_assoc, diagonal_mul_proj, diagonal_mul_proj, mul_smul_comm, diagonal_mul_proj, smul_smul, Pi.mul_apply, mul_comm]
theorem diagonal_add2 (f g : ℤ → K) : G.diagonal (f + g) = G.diagonal f + G.diagonal g := G.ext_mul_proj fun i => by
  rw [add_mul, diagonal_mul_proj, diagonal_mul_proj, diagonal_mul_proj, Pi.add_apply, add_smul]
theorem diagonal_smul2 (c : K) (f : ℤ → K) : G.diagonal (c • f) = c • G.diagonal f := G.ext_mul_proj fun i => by
  rw [smul_mul_assoc, diagonal_mul_proj, diagonal_mul_proj, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem diagonal_one2 : G.diagonal 1 = 1 := G.ext_mul_proj fun i => by rw [diagonal_mul_proj, Pi.one_apply, one_smul, one_mul]

theorem stab_of_stab_blocks {f : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S) :
    Stab f S := by
  let e := fun s : Finset ℤ => ∑ i ∈ s, G.π i
  refine FiniteRankModel.le_of_eventually_le_sup_dim_tendsto (l := atTop) (T := fun s => endoRange ((1 - e s) * f + e s * f * (1 - e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => FiniteRankModel.dim_nonneg _) (fun s => ?_)
      (by simpa using G.rank_one_sub_sum_proj_tendsto_zero.add G.rank_one_sub_sum_proj_tendsto_zero)
    exact (FiniteRankModel.rank_add_le _ _).trans (add_le_add (FiniteRankModel.rank_mul_le_both _ _).1 (FiniteRankModel.rank_mul_le_both _ _).2)
  · have block : Stab (e s * f * e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.sum2 fun j _ => Stab.sum2 fun i _ => h i j
    have split : f = e s * f * e s + ((1 - e s) * f + e s * f * (1 - e s)) := by noncomm_ring
    conv_lhs => rw [split]
    exact (SubmoduleModel.Sub.mapEnd_add_le _ _ S).trans (sup_le_sup block (endoMap_le_endoRange _ S))

theorem stab_of_stab_blocks_and_proj {f : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (hStab : ∀ i, Stab (G.π i) S) : Stab f S := G.stab_of_stab_blocks h

theorem stab_diagonal {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.diagonal f) S :=
  G.stab_of_stab_blocks fun i j => by rw [proj_mul_diagonal]; exact ((hS i).smul _).mul (hS j)

def setProj (s : Set ℤ) : M.toSubmoduleModel.endomorphismAlgebra := G.diagonal (s.indicator 1)

open Classical in
theorem setProj_mul_proj (s : Set ℤ) (i : ℤ) : G.setProj s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [setProj, diagonal_mul_proj, Set.indicator_apply]
  split_ifs <;> simp

theorem setProj_mul_setProj (s t : Set ℤ) : G.setProj s * G.setProj t = G.setProj (s ∩ t) := by rw [setProj, setProj, setProj, ← diagonal_mul2, Set.inter_indicator_one]
theorem setProj_idempotent (s : Set ℤ) : G.setProj s * G.setProj s = G.setProj s := by rw [setProj_mul_setProj, Set.inter_self]
theorem one_sub_setProj (s : Set ℤ) : 1 - G.setProj s = G.setProj sᶜ := by
  rw [sub_eq_iff_eq_add, setProj, setProj, ← diagonal_add2, Set.indicator_compl_add_self, diagonal_one2]
theorem setProj_singleton (i : ℤ) : G.setProj {i} = G.π i := G.ext_mul_proj fun j => by
  rw [setProj_mul_proj, proj_mul_proj]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem setProj_Ici_sub_succ (i : ℤ) : G.setProj (Set.Ici i) - G.setProj (Set.Ici (i + 1)) = G.π i := by
  rw [← G.setProj_singleton, sub_eq_iff_eq_add, setProj, setProj, setProj, ← diagonal_add2, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem endoMap_range_setProj (f : M.toSubmoduleModel.endomorphismAlgebra) (s : Set ℤ) : (endoRange (G.setProj s)).mapEnd f = ⨆ l ∈ s, endoRange (f * G.π l) := by
  rw [← endoRange_mul, G.endoRange_eq_iSup_mul_proj]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, setProj_mul_proj]
  split_ifs with h <;> simp [h, endoRange_eq_bot_iff]

theorem endoRange_setProj (s : Set ℤ) : endoRange (G.setProj s) = ⨆ l ∈ s, endoRange (G.π l) := by
  simpa only [SubmoduleModel.Sub.mapEnd_one, one_mul] using G.endoMap_range_setProj 1 s
theorem upperTail_eq_range_setProj (i : ℤ) : G.upperTail i = endoRange (G.setProj (Set.Ici i)) := (G.endoRange_setProj _).symm
theorem lowerTail_eq_range_setProj (i : ℤ) : G.lowerTail i = endoRange (G.setProj (Set.Iio i)) := (G.endoRange_setProj _).symm
theorem upperTail_antitone : Antitone G.upperTail := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem lowerTail_monotone : Monotone G.lowerTail := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem range_proj_le_upperTail {i l : ℤ} (h : i ≤ l) : endoRange (G.π l) ≤ G.upperTail i := le_iSup₂_of_le l h le_rfl
theorem range_proj_le_lowerTail {i l : ℤ} (h : l < i) : endoRange (G.π l) ≤ G.lowerTail i := le_iSup₂_of_le l h le_rfl

theorem isCompl_upperTail_lowerTail (i : ℤ) : IsCompl (G.upperTail i) (G.lowerTail i) := by
  rw [upperTail_eq_range_setProj, lowerTail_eq_range_setProj, ← Set.compl_Ici, ← one_sub_setProj]
  exact SubmoduleModel.Sub.isCompl_endoMap_one_sub (G.setProj_idempotent _)

theorem endoMap_upperTail (f : M.toSubmoduleModel.endomorphismAlgebra) (i : ℤ) : (G.upperTail i).mapEnd f = ⨆ l ≥ i, endoRange (f * G.π l) := by
  rw [upperTail_eq_range_setProj, endoMap_range_setProj]
  rfl
theorem endoMap_lowerTail (f : M.toSubmoduleModel.endomorphismAlgebra) (i : ℤ) : (G.lowerTail i).mapEnd f = ⨆ l < i, endoRange (f * G.π l) := by
  rw [lowerTail_eq_range_setProj, endoMap_range_setProj]
  rfl

theorem stab_proj_iff_split_tails (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.upperTail i ⊔ S ⊓ G.lowerTail i := by
  have cut : ∀ i, Stab (G.setProj (Set.Ici i)) S ↔ S = S ⊓ G.upperTail i ⊔ S ⊓ G.lowerTail i := fun i => by
    rw [upperTail_eq_range_setProj, lowerTail_eq_range_setProj, ← Set.compl_Ici, ← one_sub_setProj]
    exact SubmoduleModel.mapEnd_le_iff_split (G.setProj_idempotent _) S
  simp only [← cut]
  exact ⟨fun h i => G.stab_diagonal h _, fun h i => G.setProj_Ici_sub_succ i ▸ (h i).sub2 (h (i + 1))⟩

def reverse2 : IntegerGrading M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  orthogonal_proj i j h := G.orthogonal_proj _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summable_shifted_sq_mul_dim 1).comp_injective inj

theorem reverse_upperTail (i : ℤ) : G.reverse2.upperTail i = G.lowerTail (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.range_proj_le_lowerTail (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [reverse2]))

theorem dim_range_setProj_le_tsum (s : Set ℤ) : FiniteRankModel.relativeDimension (endoRange (G.setProj s)) ≤ ∑' l, s.indicator (fun l => FiniteRankModel.relativeDimension (endoRange (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, endoRange (G.π l)) = s.indicator (fun l => FiniteRankModel.relativeDimension (endoRange (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, FiniteRankModel.val_eq_dim, FiniteRankModel.dim_bot]
  rw [endoRange_setProj, ← FiniteRankModel.val_eq_dim, ← tsum_congr val]
  exact CompleteValuedLattice.val_iSup_le_tsum ((G.summable_dim_proj.indicator s).congr fun l => (val l).symm)

theorem mul_dim_upperTail_tendsto_zero : Tendsto (fun n : ℕ => (n : ℝ) * FiniteRankModel.relativeDimension (G.upperTail n)) atTop (𝓝 0) := by
  let c := fun l => FiniteRankModel.relativeDimension (endoRange (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (FiniteRankModel.dim_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (FiniteRankModel.dim_nonneg _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (FiniteRankModel.dim_nonneg _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (FiniteRankModel.dim_nonneg _)) (fun n => ?_) lim
  rw [tsum_mul_left, upperTail_eq_range_setProj]
  exact mul_le_mul_of_nonneg_left (G.dim_range_setProj_le_tsum _) n.cast_nonneg

theorem iSup_upperTail_eq_top : ⨆ i, G.upperTail i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.range_proj_le_upperTail le_rfl))

theorem iInf_upperTail_eq_bot : ⨅ i, G.upperTail i = ⊥ := by
  refine CompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto G.mul_dim_upperTail_tendsto_zero ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (FiniteRankModel.dim_mono (iInf_le _ _)).trans (le_mul_of_one_le_left (FiniteRankModel.dim_nonneg _) (by exact_mod_cast hn))

private theorem integrableOn_mul_dim_upperTail : IntegrableOn (fun a : ℝ => a * FiniteRankModel.relativeDimension (G.upperTail ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine integrableOn_mul_of_tail_bound (fun l => FiniteRankModel.dim_nonneg (endoRange (G.π l))) (G.summable_shifted_sq_mul_dim (1 / 2))
    (fun a b h => FiniteRankModel.dim_mono (G.upperTail_antitone (Int.ceil_mono (by linarith)))) (fun _ => FiniteRankModel.dim_nonneg _) fun a _ => ?_
  rw [upperTail_eq_range_setProj]
  refine (ENNReal.ofReal_le_ofReal (G.dim_range_setProj_le_tsum _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => FiniteRankModel.dim_nonneg _) _)
    (G.summable_dim_proj.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem isFiltration_upperTail : IsFiltration fun a : ℝ => G.upperTail ⌈a - 1 / 2⌉ where
  anti a b h := G.upperTail_antitone (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.upperTail_antitone (Int.ceil_mono (by linarith [hb.le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.upperTail_antitone (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.iSup_upperTail_eq_top.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.iInf_upperTail_eq_bot.le)
  posTailIntegrable := G.integrableOn_mul_dim_upperTail
  negTailIntegrable := by
    have rev : IntegrableOn (fun a : ℝ => -a * FiniteRankModel.relativeDimension (G.reverse2.upperTail ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * FiniteRankModel.relativeDimension (G.reverse2.upperTail ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.reverse2.integrableOn_mul_dim_upperTail)
    have anti : Antitone fun a : ℝ => val (G.upperTail ⌈a - 1 / 2⌉) := fun a b h =>
      FiniteRankModel.dim_mono (G.upperTail_antitone (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [FiniteRankModel.lattice_unitDim_eq, FiniteRankModel.val_eq_dim, sub_eq_of_eq_add' (FiniteRankModel.dim_add_eq_mass_of_isCompl (G.isCompl_upperTail_lowerTail _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (FiniteRankModel.dim_nonneg _), reverse_upperTail]
    refine mul_le_mul_of_nonneg_left (FiniteRankModel.dim_mono (G.lowerTail_monotone ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem isFiltration_lowerTail : IsFiltration fun a : ℝ => G.lowerTail (-⌈a - 1 / 2⌉) := by simpa only [reverse_upperTail] using G.reverse2.isFiltration_upperTail
def filtration : M.F := G.isFiltration_upperTail.toFiltration3
def w' : M.F := G.isFiltration_lowerTail.toFiltration3
theorem filtration_step2 (a : ℝ) : G.filtration.step a = G.upperTail ⌈a - 1 / 2⌉ := rfl
theorem oppositeFiltration_step (a : ℝ) : G.w'.step a = G.lowerTail (-⌈a - 1 / 2⌉) := rfl

theorem isOpposite_filtrations : Filtration2.IsOpposite G.filtration G.w' := by
  refine Filtration2.opposite_of_dense_isCompl ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [filtration_step2, oppositeFiltration_step, this, neg_neg]
  exact G.isCompl_upperTail_lowerTail _

theorem isCellSplit_iff (S : M.Sub Unit) : Filtration2.IsCellSplit G.filtration G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stab_proj_iff_split_tails]
  constructor
  · intro h i
    refine le_antisymm ((G.isOpposite_filtrations.cellSplit_decomp h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [filtration_step2, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.lowerTail_monotone ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.isOpposite_filtrations.isCellSplit_iff S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.lowerTail_monotone ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem boundedStepSet.upperTail_eq_bot_of_ge {G : IntegerGrading M} {n : ℕ} (h : G.boundedStepSet n) {i : ℤ} (hi : n ≤ i) : G.upperTail i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (endoRange_eq_bot_iff.2 (h l (.inr (hi.trans hl)))).le)
theorem boundedStepSet.lowerTail_eq_bot_of_le_neg {G : IntegerGrading M} {n : ℕ} (h : G.boundedStepSet n) {i : ℤ} (hi : i ≤ -n) : G.lowerTail i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (endoRange_eq_bot_iff.2 (h l (.inl (hl.trans_le hi)))).le)
theorem boundedStepSet.upperTail_eq_top_of_le_neg {G : IntegerGrading M} {n : ℕ} (h : G.boundedStepSet n) {i : ℤ} (hi : i ≤ -n) : G.upperTail i = ⊤ := by
  rw [← (G.isCompl_upperTail_lowerTail i).sup_eq_top, h.lowerTail_eq_bot_of_le_neg hi, sup_bot_eq]

theorem boundedStepSet.isIntegerStep_even_smul {G : IntegerGrading M} {n : ℕ} (h : G.boundedStepSet n) (m : ℕ) : IsIntegerStep (((2 * m : ℕ) : ℝ≥0) • G.filtration) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using IsIntegerStep.zero_filtration
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.filtration).step a = G.upperTail ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [Filtration2.smul_step_of_ne_zero (by positivity), filtration_step2]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [IsIntegerStep, step]
  refine ⟨fun a => congrArg G.upperTail (eq_of_forall_ge_iff fun k => ?_), h.upperTail_eq_top_of_le_neg ?_, h.upperTail_eq_bot_of_ge ?_⟩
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
private theorem proj_mul_successive_diff (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem successive_diff_mul_diff (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, proj_mul_successive_diff mul, proj_mul_successive_diff mul]
  split_ifs <;> first | omega | simp

private theorem successive_diff_mul_succ (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem exists_projections_of_compl {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toSubmoduleModel.endomorphismAlgebra, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, endoRange (e i) = A i) ∧ ∀ i, endoRange (1 - e i) = C i := by
  choose e idem hImage9 imC using fun i => SubmoduleModel.exists_projector_of_isCompl (h i)
  refine ⟨e, fun i j => ?_, hImage9, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (endoRange_le_iff_mul_eq (idem i)).1 ((hImage9 j).trans_le ((hA hij).trans (hImage9 i).ge))
  · have := (endoRange_le_iff_mul_eq (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem range_le_iSup_successive_diff {e : ℤ → M.toSubmoduleModel.endomorphismAlgebra} (small : Tendsto (fun k => FiniteRankModel.relativeDimension (endoRange (e k))) atTop (𝓝 0))
    (i : ℤ) : endoRange (e i) ≤ ⨆ l ≥ i, endoRange (e l - e (l + 1)) := by
  refine FiniteRankModel.le_of_eventually_le_sup_dim_tendsto small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := endoRange_add_le_sup (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => endoRange (e l - e (l + 1))) k hk) _)

theorem exists_grading_of_compl_tails {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (FiniteRankModel.relativeDimension (A i) - FiniteRankModel.relativeDimension (A (i + 1)))) :
    ∃ G : IntegerGrading M, (∀ i, G.upperTail i = A i) ∧ ∀ i, G.lowerTail i = C i := by
  obtain ⟨e, mul, hImage9, imC⟩ := exists_projections_of_compl hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have hIdem2 := fun i => (successive_diff_mul_diff mul i i).trans (ite_eq_left rfl)
  have hDimSub : ∀ i, FiniteRankModel.relativeDimension (endoRange (e i - e (i + 1))) = FiniteRankModel.relativeDimension (A i) - FiniteRankModel.relativeDimension (A (i + 1)) := fun i => by
    have := FiniteRankModel.rank_add_orthogonal_idempotents (hIdem2 i) (idem (i + 1)) (successive_diff_mul_succ mul i)
      ((proj_mul_successive_diff mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← hImage9 i, ← hImage9 (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, endoRange (e l - e (l + 1)) := fun i => (hImage9 i).ge.trans <| range_le_iSup_successive_diff
    (by simpa only [bot, FiniteRankModel.val_eq_dim, FiniteRankModel.dim_bot, hImage9] using CompleteValuedLattice.tendsto_val_iInf hA) i
  let G : IntegerGrading M := ⟨fun i => e i - e (i + 1), hIdem2, fun i j hij => (successive_diff_mul_diff mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [hDimSub] using sq⟩
  have ge : ∀ i, G.upperTail i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((endoRange_le_iff_mul_eq (idem i)).2 ((proj_mul_successive_diff mul i l).trans (ite_eq_left hl))).trans (hImage9 i).le) (le i)
  refine ⟨G, ge, fun i => FiniteRankModel.eq_of_le_of_dim_le (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((endoRange_le_iff_mul_eq (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (proj_mul_successive_diff mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [FiniteRankModel.dim_add_eq_mass_of_isCompl (h i), FiniteRankModel.dim_add_eq_mass_of_isCompl (ge i ▸ G.isCompl_upperTail_lowerTail i)]
end IntegerGrading

theorem exists_grading_of_opposite {n n' : M.F} (h : Filtration2.IsOpposite n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : IntegerGrading M,
    (∀ i : ℤ, G.upperTail i = n.step (i * δ)) ∧ (∀ i : ℤ, n.marginalMeasure {i * δ} = 0 → G.lowerTail i = n'.step (-(i * δ))) ∧
      ∀ S, Filtration2.IsCellSplit n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := IntegerGrading.exists_grading_of_compl_tails (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.isCompl_step_iSup_gt _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.summable_sq_val_diff hδ)
  refine ⟨G, ge, fun i hi => FiniteRankModel.eq_of_le_of_dim_le ?_ ?_, fun S hS => (G.stab_proj_iff_split_tails S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [FiniteRankModel.dim_add_eq_mass_of_isCompl (h.isCompl_step_of_no_atom hi), FiniteRankModel.dim_add_eq_mass_of_isCompl (ge i ▸ G.isCompl_upperTail_lowerTail i)]
  · rw [ge, lt]
    exact h.cellSplit_decomp hS _
end AuxiliaryTheory.PrimeCoordinates
