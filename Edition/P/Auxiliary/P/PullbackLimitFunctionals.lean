/- Reading edition
Defines pulling schemes back along partition paths and limit functionals as limits of
pulled values, proving existence of these limits and invariance properties such as
equality, monotonicity and moves.
-/

module
public import P.Auxiliary.L.LimitFiltrationChainConvergence
import P.Auxiliary.S.SchemeComparisonAndShiftedUnitLimits

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.GramFactorization
open PartitionPath

variable {ρ κ ρ' κ' : Type}

def pullScheme (k : ℕ) (s : PathScheme CoordSlot ρ κ) : PathScheme BinaryIndex ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem is_standard_pull_scheme [DecidableEq ρ] {s : PathScheme CoordSlot ρ κ} (h : s.IsStandard PartitionPath.IsPosAdapted) (k : ℕ) :
    (pullScheme k s).IsStandard PartitionPath.IsPosAdapted := And.intro (fun i => imported_chain_pull (h.1 i) k) h.2

theorem pull_scheme_glue (k : ℕ) (s : PathScheme CoordSlot ρ κ) (u : Matrix ρ κ' ℤ) (s' : PathScheme CoordSlot ρ' κ') :
    pullScheme k (s.glueWith u s') = (pullScheme k s).glueWith u (pullScheme k s') := by
  simp only [pullScheme, PathScheme.glueWith, PathScheme.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

private theorem pull_scheme_sum (k : ℕ) (s : PathScheme CoordSlot ρ κ) (s' : PathScheme CoordSlot ρ' κ') :
    pullScheme k (s.directSum s') = (pullScheme k s).directSum (pullScheme k s') := pull_scheme_glue k s 0 s'

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : PointModel BinaryIndex}
  {f : Functional BinaryIndex} {f' : Functional CoordSlot}

theorem functional_dist_le_sum_dist (hf : NestedPowerBound PartitionPath.IsPosAdapted (integratedColumnDimension m.F) f) {v : Matrix ρ κ ℤ} (hWitness : HasStandardBasisColumns v)
    {x x' : κ → PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsPosAdapted) (hx' : ∀ i, (x' i).IsPosAdapted) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have key : ∀ y y' : κ → PartitionPath BinaryIndex, (∀ i, (y i).IsPosAdapted) → (∀ i, (y' i).IsPosAdapted) →
      f ⟨v, y, β⟩ - f ⟨v, y', β⟩ ≤ ∑ i, dist (m.F (y i)) (m.F (y' i)) := fun y y' hy hy' =>
    (NestedPowerBound.scheme_sub_le_sum_pair chainClosure_importedChain m.transform_limit_bound hf ⟨v, y, β⟩ y' (And.intro hy hWitness) hy').trans
      (Finset.sum_le_sum fun i _ => m.rep.tower_zero_bounds chainClosure_importedChain m.transform_limit_bound (hy i) (hy' i))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x x' hx hx', by simpa only [dist_comm] using key x' x hx' hx⟩

structure IsPullbackLimit (f : Functional BinaryIndex) (f' : Functional CoordSlot) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme CoordSlot ρ κ), s.IsStandard PartitionPath.IsPosAdapted →
    Tendsto (fun k => f (pullScheme k s)) atTop (𝓝 (f' s))

def limitFunctional (f : Functional BinaryIndex) : Functional CoordSlot := fun s => limUnder atTop fun k => f (pullScheme k s)

theorem is_pullback_limit_of_cauchy (hf : NestedPowerBound PartitionPath.IsPosAdapted (integratedColumnDimension m.F) f) : IsPullbackLimit f (limitFunctional f) := by
  refine ⟨fun s hs => ?_⟩
  have hC : CauchySeq fun k => f (pullScheme k s) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun p : ℕ × ℕ => ∑ i, dist (m.F ((s.x i).pull p.1)) (m.F ((s.x i).pull p.2))) (fun p => ?_) ?_
    · exact functional_dist_le_sum_dist hf hs.2 (fun i => imported_chain_pull (hs.1 i) p.1) (fun i => imported_chain_pull (hs.1 i) p.2) s.β
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        ((tendsto_filtration_pull m (hs.1 i)).comp tendsto_fst).dist ((tendsto_filtration_pull m (hs.1 i)).comp tendsto_snd)
  exact hC.tendsto_limUnder

theorem is_pullback_limit_integrated_column_dimension (m : PointModel BinaryIndex) : IsPullbackLimit (integratedColumnDimension m.F) (integratedColumnDimension (limitFiltration m)) := by
  refine ⟨fun s hs => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F ((s.x i).pull k)) (limitFiltration m (s.x i))) (fun k => ?_) ?_⟩
  · rw [Real.dist_eq, integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]
    exact abs_column_integral_sub_le_sum_dist m.mass hs.2 _ _ _
  · simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_filtration_pull m (hs.1 i)).dist (tendsto_const_nhds (x := limitFiltration m (s.x i)))

namespace IsPullbackLimit
variable (lim : IsPullbackLimit f f')
include lim

theorem eq {s : PathScheme CoordSlot ρ κ} {s' : PathScheme CoordSlot ρ' κ'} (hs : s.IsStandard PartitionPath.IsPosAdapted) (hs' : s'.IsStandard PartitionPath.IsPosAdapted)
    (h : ∀ k, f (pullScheme k s) = f (pullScheme k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : PathScheme CoordSlot ρ κ} {s' : PathScheme CoordSlot ρ' κ'} (hs : s.IsStandard PartitionPath.IsPosAdapted) (hs' : s'.IsStandard PartitionPath.IsPosAdapted)
    (h : ∀ k, f (pullScheme k s) ≤ f (pullScheme k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

private theorem eq_of_tendsto_pullback {s : PathScheme CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsPosAdapted) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (h : ∀ k, f (pullScheme k s) = u k) : f' s = a :=
  tendsto_nhds_unique (lim.tendsto s hs) (hu.congr fun k => (h k).symm)

theorem move (hf : NestedPowerBound PartitionPath.IsPosAdapted (integratedColumnDimension m.F) f) (s : PathScheme CoordSlot ρ κ) (g : Equiv.Perm (Config CoordSlot))
    (hs : s.IsStandard PartitionPath.IsPosAdapted) (hg : IsLocalRenaming g) : f' (s.mapPaths (PartitionPath.move g)) = f' s := by
  obtain ⟨h, hh, happ⟩ := exists_renamings_approximating_move m hs.1 hg
  have hs' : (s.mapPaths (PartitionPath.move g)).IsStandard PartitionPath.IsPosAdapted := And.intro (fun i => (happ i).chain) hs.2
  refine tendsto_nhds_unique (lim.tendsto _ hs') ((lim.tendsto s hs).congr_dist ?_)
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F (((s.x i).pull k).move (h k))) (m.F (((s.x i).move g).pull k))) (fun k => ?_) ?_
  · rw [← hf.additionLawsExistIff.move (pullScheme k s) (h k) (is_standard_pull_scheme hs k) (hh k)]
    exact functional_dist_le_sum_dist hf hs.2 (fun i => chainClosure_importedChain.move (imported_chain_pull (hs.1 i) k) (hh k))
      (fun i => imported_chain_pull (happ i).chain k) s.β
  · simpa using tendsto_finsetSum Finset.univ fun i _ => (happ i).tendsto.dist (tendsto_filtration_pull m (happ i).chain)

theorem additionLawsExistIff (hf : NestedPowerBound PartitionPath.IsPosAdapted (integratedColumnDimension m.F) f) : IsAdmissibleFunctional PartitionPath.IsPosAdapted f' where
  add s s' hs hs' := lim.eq_of_tendsto_pullback (PathScheme.IsStandard.directSum hs hs') ((lim.tendsto s hs).add (lim.tendsto s' hs')) fun k => by
    rw [pull_scheme_sum]
    exact hf.additionLawsExistIff.add _ _ (is_standard_pull_scheme hs k) (is_standard_pull_scheme hs' k)
  diag x β hx := lim.eq_of_tendsto_pullback (PathScheme.isStandard_diagonal hx β) tendsto_const_nhds fun k =>
    hf.additionLawsExistIff.diag (fun j => (x j).pull k) β fun j => imported_chain_pull (hx j) k
  mono s s' p p' q hs hs' e e' hWitness hq := lim.le hs' hs fun k =>
    hf.additionLawsExistIff.mono (pullScheme k s) (pullScheme k s') p p' q (is_standard_pull_scheme hs k) (is_standard_pull_scheme hs' k) e e' hWitness
      fun i i' hi => ⟨congrArg (PartitionPath.pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  sum_le_glue s u s' hs hs' hb := lim.le (PathScheme.IsStandard.directSum hs hs') hb fun k => by
    rw [pull_scheme_sum, pull_scheme_glue]
    exact hf.additionLawsExistIff.sum_le_glue _ u _ (is_standard_pull_scheme hs k) (is_standard_pull_scheme hs' k) (by rw [← pull_scheme_glue]; exact is_standard_pull_scheme hb k)
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' hOnOther hd := by
    have hs' : (s.mapPaths fun x => x.add x').IsStandard PartitionPath.IsPosAdapted :=
      And.intro (fun i => chainClosure_importedChain.add (hs.1 i) hx' (on i) hOnOther hd) hs.2
    refine lim.eq hs' hs fun k => ?_
    have e : pullScheme k (s.mapPaths fun x => x.add x') = (pullScheme k s).mapPaths fun y => y.add (x'.pull k) := by
      simp only [pullScheme, PathScheme.mapPaths, PartitionPath.pull_add]
    rw [e]
    exact hf.additionLawsExistIff.context (pullScheme k s) (CoordSlot.bitIndices k I) (CoordSlot.bitIndices k I') (x'.pull k) (is_standard_pull_scheme hs k)
      (fun i => (PartitionPath.pull_chain_and_adapted k (hs.1 i) (on i)).2) (imported_chain_pull hx' k) (PartitionPath.pull_chain_and_adapted k hx' hOnOther).2
      (PartitionPath.disjoint_binary_index_sets k hd k)
  raise s c hs := lim.eq_of_tendsto_pullback (s := s.withShifts fun i => s.β i + c) hs ((lim.tendsto s hs).add_const _) fun k =>
    hf.additionLawsExistIff.raise (pullScheme k s) c (is_standard_pull_scheme hs k)
end IsPullbackLimit

theorem prime_defects_limit_functional (m : PointModel BinaryIndex) : PrimeDefects PartitionPath.IsPosAdapted (integratedColumnDimension (limitFiltration m)) fun ℓ => limitFunctional (m.Δ ℓ) :=
  have lim := is_pullback_limit_integrated_column_dimension m
  have hPrimeGood : ∀ ℓ : ℕ, ℓ.Prime → IsPullbackLimit (m.Δ ℓ) (limitFunctional (m.Δ ℓ)) :=
    fun _ hℓ => is_pullback_limit_of_cauchy (m.transform_limit_bound.nestedBound_at_prime hℓ)
  { prime_functional_axioms := fun ℓ hℓ => (hPrimeGood ℓ hℓ).additionLawsExistIff (m.transform_limit_bound.nestedBound_at_prime hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (hPrimeGood ℓ hℓ).eq hs' hs fun k =>
      m.transfer_prime_family_laws.prime ℓ hℓ _ i (is_standard_pull_scheme hs k) (is_standard_pull_scheme hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((hPrimeGood ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.transfer_prime_family_laws.le ℓ hℓ _ (is_standard_pull_scheme hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, hWeight, hSupport⟩ := exists_support_of_tendsto atTop s.v s.β
        (fun k β => integratedColumnDimension m.F (pullScheme k (s.withShifts β))) (fun β => integratedColumnDimension (limitFiltration m) (s.withShifts β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (integratedColumnDimension m.F (pullScheme k s) - m.Δ ℓ (pullScheme k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (integratedColumnDimension (limitFiltration m) s - limitFunctional (m.Δ ℓ) s)) (fun β => lim.tendsto (s.withShifts β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((hPrimeGood ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.transfer_prime_family_laws.star _ (is_standard_pull_scheme hs k) P hP)
      exact ⟨sh, w, share, hWeight, hSupport.trans (le_add_of_nonneg_right hε.le)⟩ }

end AuxiliaryTheory.GramFactorization
