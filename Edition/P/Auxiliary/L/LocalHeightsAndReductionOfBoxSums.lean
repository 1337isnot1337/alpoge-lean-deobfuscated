/- Reading edition
Establishes local height identities and uses relative values of Frobenius lifts to bound
the discrepancy between reducing a filtration box sum and summing the reductions.
-/

module

public import P.Auxiliary.A.AsymptoticHeightOfClosedSubsystems
public import P.Auxiliary.D.DiscretizedFiltrationIntegralBounds
public import P.Auxiliary.C.ConeSubmoduleReindexing
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem intMatrixCast_mul_eq_one {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : intMatrixCast R s * intMatrixCast R t = 1 := by
  have := Matrix.map_mul (L := s) (M := t) (f := Int.castRingHom R)
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

theorem intMatrixCast_permMatrix {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : intMatrixCast R (equivMatrix ℤ e) = equivMatrix R e := by
  ext k i
  simp [equivMatrix]

theorem permMatrix_symm_mul {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : equivMatrix ℤ e.symm * equivMatrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [equivMatrix, hk.symm]) (by simp)]
  simp [equivMatrix, Matrix.one_apply, eq_comm]

theorem SubmoduleModel.Sub.map_stack_ones_eq_sup {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (SubmoduleModel.Sub.stack U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  refine (SubmoduleModel.Sub.combine_eq_stack_map (fun (_ : Unit) (_ : J) => (1 : R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one : (fun _ _ => 1 : Matrix Unit Unit R) = 1 := by ext; simp
  exact (congrArg (fun t : Matrix Unit Unit R => (U j).map t) one).trans (SubmoduleModel.Sub.map_one2 _)

namespace ArithmeticModel
variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem kernel_eq_bot_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    nsmul_eq_zero_of_mem_kernel t S = ⊥ := by
  rw [nsmul_eq_zero_of_mem_kernel, SubmoduleModel.Sub.comap_bot_of_leftInverse (intMatrixCast_mul_eq_one ℚ h), inf_bot_eq]

theorem localHeight_bot (n : A.X ℓ) : A.localHeight ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [localHeight, lift_bot, Closed2.heightAt_bot n.pt.2]

theorem localHeight_top_of_volume_zero {n : A.X ℓ} (hn : (A.pl ℓ).volume3 n = 0) : A.localHeight ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [localHeight, lift_top2, Closed2.heightAt_origin_pow n.pt.2, ← IndexSet.volume3, hn, mul_zero]

theorem localHeight_directSum (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.localHeight ℓ (blockSum2 S S') n = A.localHeight ℓ S n + A.localHeight ℓ S' n := by
  rw [localHeight, blockSum2, A.blockSum3, Closed2.heightAt_blockSum (A.pure2 ℓ S).1 (A.pure2 ℓ S').1 n.pt.2, localHeight, localHeight]

theorem localHeight_map_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.localHeight ℓ (commutant_bound_of_pow_sub t S) n = A.localHeight ℓ S n := by
  rw [localHeight, lift_map_of_left_inverse ℓ h, Closed2.heightAt_map_invertible h (A.pure2 ℓ S).1 n.pt.2, localHeight]

theorem localHeight_reindex (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.localHeight ℓ (perm_matrix e S) n = A.localHeight ℓ S n := by
  classical
  rw [← localHeight_map_of_left_inverse ℓ (permMatrix_symm_mul e) S n, commutant_bound_of_pow_sub, intMatrixCast_permMatrix]

theorem localHeight_sigmaTensor (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.localHeight ℓ (LocalModels.productSub U) n = ∑ j, A.localHeight ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ U : ι → A.M.Sub Unit,
    A.localHeight ℓ (LocalModels.productSub U) n = ∑ j, A.localHeight ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let : Fintype α := .ofEquiv β e.symm
    have h := localHeight_reindex ℓ e (LocalModels.productSub (U ∘ e)) n
    rw [SubmoduleReindexing.perm_matrix_sigmaTensor, Function.comp_assoc, e.self_comp_symm, Function.comp_id, ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [SubmoduleReindexing.eq_of_isEmpty (LocalModels.productSub U) ⊥, localHeight_bot, Fintype.sum_empty]
  · have h := localHeight_reindex ℓ (Equiv.optionEquivSumPUnit α) (LocalModels.productSub U) n
    have e : U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _ : Unit => U none := by
      funext j
      cases j <;> rfl
    rw [SubmoduleReindexing.perm_matrix_sigmaTensor, e, SubmoduleReindexing.sigmaTensor_sum_elim, SubmoduleReindexing.constPow_unit_eq, localHeight_directSum, ih] at h
    rw [← h, Fintype.sum_option, add_comm]
    rfl

theorem b_eq_integral_localHeight {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).volume3 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.localHeight ℓ (y.step a) n := by
  simp only [(A.pl ℓ).busemann_eq_integral y hy n hn, localHeight, A.embeddingEq]

theorem localTau_add_eq_rel_lift_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localMapDefect ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 S S') =
      (A.pl ℓ).T.rel (A.transferMap ℓ (S ⊔ S')) (A.transferMap ℓ S ⊔ A.transferMap ℓ S') := by
  have cast : intMatrixCast ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [localMapDefect, blockSum2, cast, A.blockSum3, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2]

theorem localHeight_sup_inf_lower (d : DegreeTheory A) {S S' : A.M.Sub ι} (hS : A.Generated S) (hS' : A.Generated S') (n : A.X ℓ) :
    A.localHeight ℓ S n + A.localHeight ℓ S' n - A.localJoinDefect ℓ S S' ≤ A.localHeight ℓ (S ⊔ S') n + A.localHeight ℓ (S ⊓ S') n := by
  classical
  have fin := extendedLocalDefect_ne_top ℓ (d.summable (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) _ (generated_direct_sum hS hS'))
  rw [localTau_add_eq_rel_lift_sup] at fin
  simp only [localHeight, lift_inf2]
  exact Closed2.heightAt_submodular (A.pure2 ℓ S).1 (A.pure2 ℓ S').1 (A.pure2 ℓ _).1 ((A.transferMap ℓ).mono.le_map_sup S S') fin n.pt.2

theorem rel_red_sup_le_rel_lift_sup (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.transferMap P (s.sup S)) (s.sup fun j => A.transferMap P (S j)) := by
  have h := (A.red_shift_bounds P (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (SubmoduleModel.Sub.stack fun j : s => S j)).2
  have cast : ∀ (R : Type) [CommRing R],
      intMatrixCast R (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 := fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [red_stack, lift_stack, cast, cast, SubmoduleModel.Sub.map_stack_ones_eq_sup, SubmoduleModel.Sub.map_stack_ones_eq_sup, SubmoduleModel.Sub.map_stack_ones_eq_sup] at h
  simpa only [Finset.univ_eq_attach, Finset.sup_attach s S, Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.transferMap P (S j)] using h

theorem gridBounded_reduceFiltration (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : GridBounded y δ R) : GridBounded (A.restrictValue P y) δ R :=
  hy.map2 _ _ _

end ArithmeticModel

namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F} {δ R : ℝ}
include d

theorem rel_reduce_box_step_le (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (P : Nat.Primes) (i : ℤ) :
    ValuedLattice.rel ((A.restrictValue P (y ⊞₂ z)).step (i * δ)) ((A.restrictValue P y ⊞₂ A.restrictValue P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.transferMap P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.transferMap P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have fin := d.grid_convolution_rel_ne_top hδ compatibility_of_successive_data hFixedPair hy hz P i
  rw [step_reduce, (gridBounded_reduceFiltration P hy).box_step_eq_iSup_int hδ (gridBounded_reduceFiltration P hz)]
  rw [hy.box_step_eq_iSup_int hδ hz] at fin ⊢
  set s := Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊
  set S : ℤ → A.M.Sub Unit := fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)
  have low : (s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (ValuedLattice.rel_anti_right _ (b := s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [ValuedLattice.rel, inf_eq_right.2 low, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, ← FiniteRankModel.rel_toReal_eq_dim_sub low]
  exact ENNReal.toReal_mono fin (rel_red_sup_le_rel_lift_sup P s S)

theorem integral_abs_reduce_box_le (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂Filtration2.jointMeasure (A.restrictValue P (y ⊞₂ z)) (A.restrictValue P y ⊞₂ A.restrictValue P z) ≤ 2 * A.mapVector P y z := by
  have hw := gridBounded_reduceFiltration P ((hy.floor_radius hδ).box hδ (hz.floor_radius hδ))
  have hw' := (gridBounded_reduceFiltration P (hy.floor_radius hδ)).box hδ (gridBounded_reduceFiltration P (hz.floor_radius hδ))
  have two : ((2 * ⌊R / δ⌋₊ : ℕ) : ℝ) * δ = ⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ := by push_cast; ring
  rw [Filtration2.integral_abs_sub_of_degree_eq (by simp only [degree_reduce, Filtration2.degree_box]), map_vector_eq_grid_sum P hδ hy hz,
    integral_eq_sum_ceil_grid hδ (r := 2 * ⌊R / δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hw'.bounded2.low a (two ▸ ha)]; exact le_top))
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.rel_reduce_box_step_le hδ compatibility_of_successive_data hFixedPair hy hz P i

end DegreeTheory
end AuxiliaryTheory
