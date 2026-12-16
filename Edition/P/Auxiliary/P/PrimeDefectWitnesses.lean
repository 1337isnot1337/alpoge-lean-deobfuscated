/- Reading edition
Defines DefectWitness bounding ∑ ε(P) log P - deg S by β and mod-P distances by 2
ε(P), and transfers witnesses under replication, top sums, and integer-matrix
images, kernel intersections, and preimages for entry bound N ≥ 1 via transferCost.
-/

module

public import P.Auxiliary.G.GraphPreimageDegreeEstimates
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities
import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace PrimeDefects2
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem width_replicate (S T : M.Sub ι) :
    ValuedLattice.dist2 (SubmoduleModel.Sub.stack fun _ : J => S : M.Sub (ι × J)) (SubmoduleModel.Sub.stack fun _ : J => T) =
      Fintype.card J * ValuedLattice.dist2 S T := by
  simp only [ValuedLattice.dist2, FiniteRankModel.val_eq_dim, ← pi_sup, ← pi_inf, FiniteRankModel.dim_prod,
      Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]

theorem width_top_sum (S T : M.Sub κ) :
    ValuedLattice.dist2 ((⊤ : M.Sub ι).blockSum S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).blockSum T) = ValuedLattice.dist2 S T := by
  simp only [ValuedLattice.dist2, FiniteRankModel.val_eq_dim, ← prod_sup, prod_inf_prod, FiniteRankModel.dim_sum, sup_idem, inf_idem,
    add_sub_add_left_eq_sub]
end Sums

def transferCost (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * sizeLogCost (m + n)

variable {A : ArithmeticModel} (d : DegreeTheory A) {I : Nat.Primes → Type}

structure DefectWitness (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) : Prop where
  word : A.Generated S
  nonneg : ∀ P, 0 ≤ ε P
  weighted_sum_sub_degree_le : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  reduction_dist_le : ∀ P i, ValuedLattice.dist2 (A.red P S) (X P i) ≤ 2 * ε P

theorem deg_split_lower_bound {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : entriesBoundedBy (intMatrixCast ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.localDefect P t S * Real.log P - transferCost (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (integerMatrixImage t S) + d.deg (kernelOnSubspace t S) := by
  have hDegDefectsLeVol := d.adjustedDegree_add_defects_le_volume (LocalPointData.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.rationalVolume_le_of_entriesBoundedBy hS (zero_lt_one.trans_le hN) ht
  have rank : FiniteRankModel.relativeDimension (integerMatrixImage t S) ≤ Fintype.card κ :=
    (FiniteRankModel.dim_mono le_top).trans_eq (by rw [FiniteRankModel.dim_top, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.adjustedDegree_triv, mul_comm (Real.log _) (A.localDefect _ _ _)] at hDegDefectsLeVol
  rw [d.rationalVolume_intMatrixCast hS] at law
  rw [transferCost]
  linarith

namespace DefectWitness
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : DefectWitness d S X ε β) (le : β ≤ β') : DefectWitness d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.weighted_sum_sub_degree_le s).trans le, h.reduction_dist_le⟩

theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : DefectWitness d S X ε β) (eq : ∀ P i, X' P i = X P i) :
    DefectWitness d S X' ε β :=
  ⟨h.word, h.nonneg, h.weighted_sum_sub_degree_le, fun P i => eq P i ▸ h.reduction_dist_le P i⟩

theorem neg_deg_le (h : DefectWitness d S X ε β) : -d.deg S ≤ β := by simpa using h.weighted_sum_sub_degree_le ∅

theorem weighted_sum_le (h : DefectWitness d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.weighted_sum_sub_degree_le s, d.nonpos S h.word]

theorem replicate2 (h : DefectWitness d S X ε β) (J : Type) [Fintype J] :
    DefectWitness d (SubmoduleModel.Sub.stack fun _ : J => S : A.M.Sub (ι × J)) (fun P i => SubmoduleModel.Sub.stack fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) where
  word := generated_finite_product fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  weighted_sum_sub_degree_le s := by
    simp only [d.deg_stack fun _ : J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.weighted_sum_sub_degree_le s) (Nat.cast_nonneg _)
  reduction_dist_le P i := by
    rw [red_stack, width_replicate, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.reduction_dist_le P i) (Nat.cast_nonneg _)

theorem top_sum (h : DefectWitness d S X ε β) (κ : Type) [Fintype κ] :
    DefectWitness d (blockSum2 (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).blockSum (X P i)) ε β where
  word := generated_direct_sum generated_top h.word
  nonneg := h.nonneg
  weighted_sum_sub_degree_le s := by
    rw [d.blockSum _ _ generated_top h.word, d.deg_top, zero_add]
    exact h.weighted_sum_sub_degree_le s
  reduction_dist_le P i := by
    rw [blockSum2, A.red_blockSum, red_top, width_top_sum]
    exact h.reduction_dist_le P i

variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem imageByMatrix (h : DefectWitness d S X ε β) (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    DefectWitness d (integerMatrixImage t S) (fun P i => (X P i).map (intMatrixCast _ t)) (fun P => ε P + A.localDefect P t S)
      (β + transferCost (Fintype.card ι) (Fintype.card κ) N) where
  word := generated_map _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  weighted_sum_sub_degree_le s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.weighted_sum_sub_degree_le s, deg_split_lower_bound d h.word t hN ht s, d.nonpos _ (generated_inf_ker t h.word)]
  reduction_dist_le P i := by
    linarith [red_image_kernel_dist_le P t S (X P i) (extendedLocalDefect_ne_top P (d.summable t S h.word)),
        h.reduction_dist_le P i,
      ValuedLattice.valDist_nonneg (A.red P (kernelOnSubspace t S)) (X P i ⊓ comap2 (intMatrixCast _ t) ⊥)]

theorem restrictToKernel (h : DefectWitness d S X ε β) (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    DefectWitness d (kernelOnSubspace t S) (fun P i => X P i ⊓ comap2 (intMatrixCast _ t) ⊥) (fun P =>
        ε P + A.localDefect P t S)
      (β + transferCost (Fintype.card ι) (Fintype.card κ) N) where
  word := generated_inf_ker t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  weighted_sum_sub_degree_le s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.weighted_sum_sub_degree_le s, deg_split_lower_bound d h.word t hN ht s, d.nonpos _ (generated_map (intMatrixCast ℚ t) h.word)]
  reduction_dist_le P i := by
    linarith [red_image_kernel_dist_le P t S (X P i) (extendedLocalDefect_ne_top P (d.summable t S h.word)),
        h.reduction_dist_le P i,
      ValuedLattice.valDist_nonneg (A.red P (ArithmeticModel.integerMatrixImage t S)) ((X P i).map
          (intMatrixCast _ t) : (A.res P).M.Sub κ)]

theorem comap2 (t : Matrix ι κ ℤ) (h : DefectWitness d S X ε β) (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) :
    ∃ ε', DefectWitness d (S.comap2 (intMatrixCast ℚ t) : A.M.Sub κ) (fun P i => (X P i).comap2 (intMatrixCast _ t)) ε'
      (β + transferCost (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        transferCost (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate : entriesBoundedBy (intMatrixCast ℚ (SupportReduction.graphEquationMatrix t)) N := by
    rintro k (i | j)
    · simpa [SupportReduction.graphEquationMatrix] using ht k i
    · by_cases h : k = j
      · simpa [SupportReduction.graphEquationMatrix, h] using hN
      · simpa [SupportReduction.graphEquationMatrix, h] using zero_le_one.trans hN
  have cast : ∀ (R : Type) [CommRing R],
      intMatrixCast R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j) <;> simp [one_apply]
  have proj : entriesBoundedBy (intMatrixCast ℚ (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h : k = i <;> simp [h]
    · simp
  have hComapWitness := ((h.top_sum κ).restrictToKernel (SupportReduction.graphEquationMatrix t)
      hN gate).imageByMatrix _ le_rfl proj
  simp only [ArithmeticModel.integerMatrixImage, SupportReduction.ker_graph_matrix_eq_graph, cast,
      SupportReduction.cast_graph_matrix, SupportReduction.map_fst_graph, Fintype.card_sum] at hComapWitness
  exact ⟨_, hComapWitness⟩

end DefectWitness
end PrimeDefects2
end AuxiliaryTheory
