/- Reading edition
Shows limit relations on admissible shifted configurations are Gaussian realizable with
Gram matrices of quantile inner products, including a block form for sums over disjoint
index sets.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimitsPart2
public import P.Auxiliary.P.ProductConfigLimitRankPart2
import P.Auxiliary.P.PartitionChainProductRealizationPart2
import P.Auxiliary.P.ProductTensorLimitRealizationPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open PartitionModels

variable {F : Flat} {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : IsLimitRelation F r)
include h

theorem IsLimitRelation.chain_of_normal (I : Finset BinaryIndex) (x : Bool → PartitionPath BinaryIndex) (hx : ∀ j, (x j).IsPosAdapted)
    (hc : PartitionPath.ComparableOn I (x false) (x true)) :
    IsGaussianRealizable r (fun j => shift3 (x j)) (fun j => shift3 (x j))
      fun j j' => PartitionPath.quantileInner I (x j) (x j') := by
  have hP : ∀ j, IsAdmissible I (x j) := fun j => ⟨hx j, by cases j; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, hChain, ξ₁, h₀, h₁⟩ := exists_common_chain_thresholds (hP false) (hP true) hc
  let ξ : Bool → Fin c.q → ℝ := fun j => bif j then ξ₁ else hChain
  have hL : ∀ j, c.HasLevelThresholds (x j) (ξ j) := fun j => by cases j; exacts [h₀, h₁]
  obtain ⟨n, hR, hn⟩ := exists_chain_realizations c
  refine criterion_of_coordinate_model_limits F n c.e c.entropy_drop_pos hn ξ (fun j => (hL j).nonneg)
    (fun j j' => ((hL j).quantileInner (hL j') (hP j) (hP j')).symm) fun b a m => ?_
  refine (h I _ _ m (fun _ => (hP _).shift3 _) fun _ => (hP _).shift3 _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have hS : ∀ (p : Bool × ℝ≥0 × ℝ) s, MutuallyComparable ((canonicalConfig I j (shift3 (x p.1) p.2.1)).up s)
      (((productConfig (n j) j ((p.2.1 : ℝ) • ξ p.1)).up s).comap2 R.e) :=
    fun p => (R.eq_of_pairing_components_eq ((hL p.1).shift3 p.2.1.2) ((hP p.1).shift3 _).1.1).up
  exact (matrix_ex_eq_of_mutual_comparison F one_pos (fun k => hS (b k) _) (fun i => hS (a i) _) m).trans
    (ex_matrix_pair_comap_equiv F R.e 1 1 _ _ m)

theorem IsLimitRelation.add (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : IsAdmissible I x) (hx' : IsAdmissible I' x')
    (hd : Disjoint I I') :
    IsGaussianRealizable r (fun j => shift3 (![x, x', x.add x'] j)) (fun j => shift3 (![x, x', x.add x'] j))
      !![PartitionPath.quantileInner I x x, 0, PartitionPath.quantileInner I x x;
        0, PartitionPath.quantileInner I' x' x', PartitionPath.quantileInner I' x' x';
        PartitionPath.quantileInner I x x, PartitionPath.quantileInner I' x' x',
        PartitionPath.quantileInner I x x + PartitionPath.quantileInner I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := exists_common_chain_thresholds hx hx hx.comparable_self
  obtain ⟨c', hChainSelf, -, hCSpec, -⟩ := exists_common_chain_thresholds hx' hx' hx'.comparable_self
  obtain ⟨n, hR, hn⟩ := exists_chain_realizations c
  obtain ⟨n', hR', hn'⟩ := exists_chain_realizations c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ t, 0 ≤ α t ∧ 0 ≤ α' t := by intro t; fin_cases t <;> simp [α, α']
  have hz : ∀ z, shift3 z 0 = PartitionPath.zeroPath := fun _ => ite_eq_left le_rfl
  have hShiftAddEq : ∀ t y, shift3 (![x, x', x.add x'] t) y =
      (shift3 x (y * α t)).add (shift3 x' (y * α' t)) := by
    intro t y; fin_cases t <;> simp [α, α', hz, add_zero2, shift_add2]
  refine criterion_of_coordinate_model_limits F (fun j => exists_pow_eval_lower_bound (n j) (n' j)) (exists_pow_eval_lower_bound c.e c'.e) (fun i => ?_)
    (fun i => ?_) (fun t => exists_pow_eval_lower_bound (α t • ξ) (α' t • hChainSelf)) (fun t i => ?_) (fun t t' => ?_)
    fun b a m => ?_
  any_goals obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp only [append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  · exact c.entropy_drop_pos p
  · exact c'.entropy_drop_pos p
  · exact hn p
  · exact hn' p
  · exact mul_nonneg (hα t).1 (hξ.nonneg p)
  · exact mul_nonneg (hα t).2 (hCSpec.nonneg p)
  · rw [sum_fin_add_eq_sum_parts, hξ.quantileInner hξ hx hx, hCSpec.quantileInner hCSpec hx' hx']
    simp only [append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    fin_cases t <;> fin_cases t' <;> simp [α, α']
  simp only [hShiftAddEq]
  refine tendsto_of_mul_sandwich (h (I ∪ I') _ _ m (fun _ => (hx.shift3 _).add (hx'.shift3 _))
    fun _ => (hx.shift3 _).add (hx'.shift3 _)) fun η hη => ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventual_disjoint_path_estimate F hd
    (fun k => ⟨(shift3 x ((b k).2.1 * α (b k).1), shift3 x' ((b k).2.1 * α' (b k).1)), (b k).2.2⟩)
    (fun i => ⟨(shift3 x ((a i).2.1 * α (a i).1), shift3 x' ((a i).2.1 * α' (a i).1)), (a i).2.2⟩) m
    (fun _ => ⟨hx.shift3 _, hx'.shift3 _⟩) (fun _ => ⟨hx.shift3 _, hx'.shift3 _⟩) hη),
    Nat.hyperfilter_le_atTop (eventually_ge_atTop (#I + #I'))] with j hj hj'
  obtain ⟨R⟩ := hR j (by omega)
  obtain ⟨R'⟩ := hR' j (by omega)
  have hS : ∀ (p : Fin 3 × ℝ≥0 × ℝ) s, ∃ e, MutuallyComparable (((canonicalConfig I j (shift3 x (p.2.1 * α p.1))).mul
      (canonicalConfig I' j (shift3 x' (p.2.1 * α' p.1)))).up s) e ∧ MutuallyComparable e (((productConfig (exists_pow_eval_lower_bound (n j) (n' j)) j
      ((p.2.1 : ℝ) • exists_pow_eval_lower_bound (α p.1 • ξ) (α' p.1 • hChainSelf))).up s).comap2
      ((R.e.prodCongr R'.e).trans (appendCoordinatesEquiv (n j) (n' j)))) := fun p s => by
    rw [smul_append, smul_smul, smul_smul]
    obtain ⟨e, h₁, h₂⟩ := R.exists_product_comparison_bridge R' (hξ.shift3 (mul_nonneg p.2.1.2 (hα p.1).1))
      (hCSpec.shift3 (mul_nonneg p.2.1.2 (hα p.1).2)) (hx.shift3 _).1.1 (hx'.shift3 _).1.1
    exact ⟨e.up s, h₁.up s, h₂.up s⟩
  choose E hE hEPrimePos using hS
  have hQ := (matrix_ex_eq_of_mutual_comparison F one_pos (fun k => hE (b k) (-(b k).2.2))
    (fun i => hE (a i) (a i).2.2) m).trans
    ((matrix_ex_eq_of_mutual_comparison F one_pos (fun k => hEPrimePos (b k) _) (fun i => hEPrimePos (a i) _) m).trans
      (ex_matrix_pair_comap_equiv F _ 1 1 _ _ m))
  exact ⟨hj.1.trans_eq (congrArg (η * ·) hQ), hQ.symm.trans_le hj.2⟩

end AuxiliaryTheory.PlanarValuation
