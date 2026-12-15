/- Reading edition
Defines representatives for finitely generated submodules through diagonal generator sums,
proving well-definedness, norm and Gram formulas via relative indices, equivariance and
monotonicity.
-/

module
public import P.CoordinateModels.D.DigitCombinationGradingsPart2
public import P.CoordinateModels.R.RestrictedCoordinateFormsPart2
import P.CoordinateModels.W.WeightedBoxSumPairingComputations
import P.CoordinateModels.L.LowSupportSubmodulesAndDiagonalFormsPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}
namespace Scheme2
variable (S : Scheme2 D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def diagonalGeneratorSum (g : LinearGroup p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  coneSum Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (coordForm ι (PrimeCoordinates.survives g l))

open Classical in
def finiteBlockFiltration (N : Condition p m) : W.M.F :=
  if h : ∃ q : LinearGroup p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = diagonal2 q.1 q.2.2 then
    S.diagonalGeneratorSum γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : isWindowWeight p γ) {g : LinearGroup p m} {d : ℕ} {j : Fin d → ℕ} {N N' : Condition p m}
include hγ

private theorem diagonalGeneratorSum_pad_zero (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.diagonalGeneratorSum γ ι g j = S.diagonalGeneratorSum γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  unfold diagonalGeneratorSum
  rw [DiagonalGenerators.weighted_box_sum_reindex_embedding S (Z := fun l : Fin d' => coordForm ι (PrimeCoordinates.survives g l)) (coord_forms_nondegenerate g d') hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) (Fin.castLEEmb h)
    fun l hl => dite_eq_right fun hlt => hl ⟨⟨l, hlt⟩, Fin.ext rfl⟩]
  congr 1 with k
  simp [Fin.castLEEmb]

theorem level_mul_le_gram_of_line_le (hj : ∀ l, j l ≤ m + 1) {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ} (hi : i ≤ m + 1)
    (h : linearCombo a i ≤ diagonal2 g j) : i * logInner p γ γ ≤ pairing2 (S.G γ (m + 1) i (coordForm ι a)) (S.diagonalGeneratorSum γ ι g j) := by
  obtain ⟨hIn, hout⟩ := (linePoint_le_diagonal_iff hj hi).1 h
  obtain ⟨e, he⟩ := (fg_iff_le_low (p := p)).1 (linePoint_fg (g.1.symm a) (m + 1))
  have hb : g.1.symm a ∈ low p m (max d e) := Finsupp.supported_mono
    (Set.Iio_subset_Iio (le_max_right _ _))
    (he ((linePoint_full (g.1.symm a)).ge (Submodule.mem_span_singleton_self _)))
  have hA := nondegenerate_of_primitive (ι := ι) ha
  rw [DiagonalGenerators.eval_eq_sum_transformed_basis hb] at hA ⊢
  rw [S.diagonalGeneratorSum_pad_zero hγ hj (le_max_left d _)]
  refine DiagonalGenerators.linear_combination_gram_lower_bound S (coord_forms_nondegenerate g _) hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) hi (fun l => ?_) hA
  by_cases hl : (l : ℕ) < d
  · simpa [hl] using hIn ⟨l, hl⟩
  · simpa [hl] using hout l (not_lt.1 hl)

theorem norm_sq_diagonalGeneratorSum (hj : ∀ l, j l ≤ m + 1) :
    norm2 (S.diagonalGeneratorSum γ ι g j) ^ 2 = logInner p γ γ * logRelIndex (diagonal2 g j) ⊥ := by
  rw [← inner_self, diagonalGeneratorSum, DiagonalGenerators.gram_weighted_box_sums S (coord_forms_nondegenerate g d) hγ hγ hj hj, logIndex_diagonal hj]
  simp

private theorem le_gram_of_diagonal_le {g' : LinearGroup p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : diagonal2 g j ≤ diagonal2 g' j') :
    logInner p γ γ * logRelIndex (diagonal2 g j) ⊥ ≤ pairing2 (S.diagonalGeneratorSum γ ι g j) (S.diagonalGeneratorSum γ ι g' j') := by
  rw [logIndex_diagonal hj, Finset.mul_sum, inner_comm, diagonalGeneratorSum]
  refine (Finset.sum_le_sum fun l _ => ?_).trans (sum_inner_le_inner_finset_box_sum _ _ _)
  rw [inner_comm, mul_comm]
  exact S.level_mul_le_gram_of_line_le hγ hj' (basis_isPrimitive g l) (hj l) ((le_iSup _ l).trans le)

private theorem diagonalGeneratorSum_eq_of_eq {g' : LinearGroup p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : diagonal2 g j = diagonal2 g' j') : S.diagonalGeneratorSum γ ι g j = S.diagonalGeneratorSum γ ι g' j' := by
  have h := S.le_gram_of_diagonal_le (ι := ι) hγ hj hj' e.le
  have n := S.norm_sq_diagonalGeneratorSum (ι := ι) (g := g) hγ hj
  have n' := S.norm_sq_diagonalGeneratorSum (ι := ι) (g := g') hγ hj'
  rw [← e] at n'
  unfold pairing2 at h
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem finiteBlockFiltration_diagonal (hj : ∀ l, j l ≤ m + 1) : S.finiteBlockFiltration γ ι (diagonal2 g j) = S.diagonalGeneratorSum γ ι g j := by
  have ex : ∃ q : LinearGroup p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ diagonal2 g j = diagonal2 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  unfold finiteBlockFiltration
  rw [dite_eq_left ex]
  exact S.diagonalGeneratorSum_eq_of_eq hγ ex.choose_spec.1 hj ex.choose_spec.2.symm

theorem finiteBlockFiltration_bot : S.finiteBlockFiltration γ ι (⊥ : Condition p m) = 0 := by
  have e : (⊥ : Condition p m) = diagonal2 (1 : LinearGroup p m) (Fin.elim0 : Fin 0 → ℕ) := by simp [diagonal2]
  rw [e, S.finiteBlockFiltration_diagonal hγ fun l => l.elim0, diagonalGeneratorSum]
  simp [coneSum]

theorem finiteBlockFiltration_linePoint {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ} (hi : i ≤ m + 1) :
    S.finiteBlockFiltration γ ι (linearCombo a i) = S.G γ (m + 1) i (coordForm ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have e : linearCombo (PrimeCoordinates.survives g 0) i = diagonal2 g fun _ : Fin 1 => i := by simp [diagonal2]
  rw [e, S.finiteBlockFiltration_diagonal hγ fun _ => hi, diagonalGeneratorSum]
  simp [coneSum, box_zero]

theorem finiteBlockFiltration_properties (h : N.FG) : InFixedPolar (S.finiteBlockFiltration γ ι N) ∧ Invariant2 (restrictedCoords ι N) (S.finiteBlockFiltration γ ι N) ∧
    norm2 (S.finiteBlockFiltration γ ι N) ^ 2 = logInner p γ γ * logRelIndex N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := DiagonalGenerators.exists_diagonal_of_fg h
  rw [S.finiteBlockFiltration_diagonal hγ hj]
  refine ⟨(DiagonalGenerators.weighted_box_sum_polar_and_fixed S (coord_forms_nondegenerate g d) hγ hj).1, ?_, S.norm_sq_diagonalGeneratorSum hγ hj⟩
  refine Invariant2.mono (fun r hr => ?_) (diagonal_determinedBy_iff hj).2
  rw [diagonalGeneratorSum, smul_finset_box_sum]
  congr 1
  funext l
  exact S.generator_fixed_by_reduced_stabilizer hγ (hj l) (nondegenerate_of_primitive (basis_isPrimitive g l)) r (funext fun ω => congrFun (congrFun hr ω) l)

theorem smul_finiteBlockFiltration (h : N.FG) (g : LinearGroup p m) : rho2 _ ι g • S.finiteBlockFiltration γ ι N = S.finiteBlockFiltration γ ι (modularAction g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := DiagonalGenerators.exists_diagonal_of_fg h
  rw [act_diagonal, S.finiteBlockFiltration_diagonal hγ hj, S.finiteBlockFiltration_diagonal hγ hj, diagonalGeneratorSum, diagonalGeneratorSum, smul_finset_box_sum]
  congr 1 with l
  rw [(S.up_symmetric hγ (hj l)).eqv _ _ (nondegenerate_of_primitive (basis_isPrimitive g' l)), rename_coordForm]
  rfl

theorem le_gram_of_block_le (h : N'.FG) (le : N ≤ N') :
    logInner p γ γ * logRelIndex N ⊥ ≤ pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ ι N') := by
  obtain ⟨g', d', j', hj', rfl⟩ := DiagonalGenerators.exists_diagonal_of_fg h
  obtain ⟨g, d, j, hj, rfl⟩ := DiagonalGenerators.exists_diagonal_of_fg (fg_of_le h le)
  rw [S.finiteBlockFiltration_diagonal hγ hj, S.finiteBlockFiltration_diagonal hγ hj']
  exact S.le_gram_of_diagonal_le hγ hj hj' le

theorem gram_finiteBlockFiltration_low {γ' : ℝ → ℝ≥0} (hγ' : isWindowWeight p γ') (le : N ≤ low p m d) :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.finiteBlockFiltration γ' ι (low p m d)) = logInner p γ γ' * logRelIndex N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_nat_cutoff_of_le_atTop le
  rw [DiagonalGenerators.low_eq_diagonal hg hg', S.finiteBlockFiltration_diagonal hγ hj, S.finiteBlockFiltration_diagonal hγ' fun _ => le_rfl, diagonalGeneratorSum, diagonalGeneratorSum,
    DiagonalGenerators.gram_weighted_box_sums S (coord_forms_nondegenerate g d) hγ hγ' hj fun _ => le_rfl, logIndex_diagonal hj]
  simp [hj]

theorem gram_nonneg_of_finite_coord_fixed (h : N.FG) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) : 0 ≤ pairing2 (S.finiteBlockFiltration γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := DiagonalGenerators.exists_diagonal_of_fg h
  rw [S.finiteBlockFiltration_diagonal hγ hj, diagonalGeneratorSum, inner_comm]
  refine (Finset.sum_nonneg fun l _ => ?_).trans (sum_inner_le_inner_finset_box_sum _ _ _)
  rw [inner_comm]
  exact gram_nonneg_of_le_self (S.up_symmetric hγ (hj l)) (S.generator_mono hγ hγ le_rfl le_rfl (hj l))
    (nondegenerate_of_primitive (basis_isPrimitive g l)) hu

theorem gram_initial_partition_finiteBlock (h : N ≤ low p m d) :
    pairing2 (partitionValue W (restrictTo (initialCoordSet (p ^ (m + 1)) ι d))) (S.finiteBlockFiltration γ ι N) = logIntegral p γ * logRelIndex N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_nat_cutoff_of_le_atTop h
  obtain ⟨f, f'⟩ := DiagonalGenerators.initial_coords_mutually_determined (ι := ι) hg hg'
  rw [partitionElement_eq_of_refines f f', S.finiteBlockFiltration_diagonal hγ hj, diagonalGeneratorSum,
    DiagonalGenerators.gram_partition_weighted_box_sum S (coord_forms_nondegenerate g d) hγ hj, logIndex_diagonal hj]

end Scheme2
end AuxiliaryTheory.CoordinateModels
