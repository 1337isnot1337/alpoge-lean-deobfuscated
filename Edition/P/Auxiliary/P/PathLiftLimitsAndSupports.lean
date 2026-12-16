/- Reading edition
Defines lifting of schemes along paths and lift limits of functionals, proves
compatibility with gluing and pairs, support monotonicity, and eventual invariance, and
transfers prime-family laws to the limits.
-/

module

public import P.Auxiliary.L.LimitConstructionInterfacePart2
import P.Auxiliary.S.SchemeComparisonAndShiftedUnitLimits

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.SchemeLimit
open PartitionPath
set_option linter.unusedSectionVars false

variable {N : Type} [SizedIndex N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : PathScheme N ρ κ) : PathScheme N ρ κ := s.mapPaths (lift ϱ I)

theorem up_glue (ϱ : ℝ) (s : PathScheme N ρ κ) (u : Matrix ρ κ' ℤ) (s' : PathScheme N ρ' κ') :
    up ϱ I (s.glueWith u s') = (up ϱ I s).glueWith u (up ϱ I s') := by
  exact congrArg (PathScheme.mk _ · _) (funext fun i => by cases i <;> rfl)
theorem up_pair (ϱ : ℝ) (x x' : PartitionPath N) (ϑ : ℝ) :
    up ϱ I (PathScheme.pairOfPaths x x' ϑ) = PathScheme.pairOfPaths (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  exact congrArg (PathScheme.mk _ · _) (funext fun b => by cases b <;> rfl)
theorem on_mono {s : PathScheme N ρ κ} (h : s.AllPathsAdaptedTo I) (le : I ⊆ I') : s.AllPathsAdaptedTo I' :=
  fun i => (h i).mono2 le
theorem on_glue {s : PathScheme N ρ κ} {s' : PathScheme N ρ' κ'} (h : s.AllPathsAdaptedTo I) (h' : s'.AllPathsAdaptedTo I)
    (u : Matrix ρ κ' ℤ) :
    (s.glueWith u s').AllPathsAdaptedTo I := by
  rintro (i | i)
  exacts [h i, h' i]
theorem on_pair {x x' : PartitionPath N} (h : x.AdaptedTo I) (h' : x'.AdaptedTo I) (ϑ : ℝ) :
    (PathScheme.pairOfPaths x x' ϑ).AllPathsAdaptedTo I := by
  rintro (_ | _)
  exacts [h, h']
theorem isStandard_pair {Q : PartitionPath N → Prop} {x x' : PartitionPath N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (PathScheme.pairOfPaths x x' ϑ).IsStandard Q :=
  ⟨by rintro (_ | _); exacts [h, h'], fun _ => ⟨false, fun _ => rfl⟩⟩
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : PathScheme N ρ κ} {s' : PathScheme N ρ' κ'}

theorem exists_on (hs : s.IsStandard IsFinitelyAdapted) : ∃ I, s.AllPathsAdaptedTo I :=
  PartitionPath.exists_common_support s.x hs.1
theorem exists_common_scheme_support (hs : s.IsStandard IsFinitelyAdapted) (hs' : s'.IsStandard IsFinitelyAdapted) : ∃ I, s.AllPathsAdaptedTo I ∧ s'.AllPathsAdaptedTo I := by
  obtain ⟨I, h⟩ := exists_on hs
  obtain ⟨J, h'⟩ := exists_on hs'
  exact ⟨I ∪ J, on_mono h Finset.subset_union_left, on_mono h' Finset.subset_union_right⟩
theorem eventually_standard_up (hs : s.IsStandard IsFinitelyAdapted) (on : s.AllPathsAdaptedTo I) :
    ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).IsStandard PartitionPath.IsPosAdapted :=
  (Filter.eventually_all.2 fun i => (on i).eventually_admissible_lift).mono fun _ h => ⟨h, hs.2⟩
variable {f f' : Functional N}

theorem eventually_up_add_disjoint_eq (hf : IsAdmissibleFunctional PartitionPath.IsPosAdapted f) (hs : s.IsStandard IsFinitelyAdapted) (on : s.AllPathsAdaptedTo I)
    {x' : PartitionPath N} (hOnOther : x'.AdaptedTo I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.mapPaths fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [eventually_standard_up hs on, hOnOther.eventually_admissible_lift, eventually_ge_atTop 0]
    with ϱ hWitness hc hGammaLe10
  exact (congrArg (fun x => f (PathScheme.mk s.v x s.β)) (funext fun i => lift_add_of_disjoint (on i) hOnOther hd hGammaLe10)).trans
    (hf.context (up ϱ I s) I I' (x'.lift ϱ I') hWitness (fun i => (on i).lift hGammaLe10) hc (hOnOther.lift hGammaLe10) hd)

private theorem eventually_up_union_eq (hf : IsAdmissibleFunctional PartitionPath.IsPosAdapted f) (hs : s.IsStandard IsFinitelyAdapted) (on : s.AllPathsAdaptedTo I)
    (J : Finset N) : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ J) s) = f (up ϱ I s) := by
  have h := eventually_up_add_disjoint_eq hf hs on (topPath_adapted (I := J \ I)) Finset.disjoint_sdiff
  cases s
  simpa [PathScheme.mapPaths, add_zero2] using h
theorem eventually_up_eq_of_on (hf : IsAdmissibleFunctional PartitionPath.IsPosAdapted f) (hs : s.IsStandard IsFinitelyAdapted) (on : s.AllPathsAdaptedTo I)
    (hOnOther : s.AllPathsAdaptedTo I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  filter_upwards [eventually_up_union_eq hf hs on I', eventually_up_union_eq hf hs hOnOther I] with ϱ h h'
  rw [Finset.union_comm] at h'
  exact h.symm.trans h'
structure IsLiftLimit (l : Filter ℝ) (f f' : Functional N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : PathScheme N ρ κ} {I : Finset N},
    s.IsStandard IsFinitelyAdapted → s.AllPathsAdaptedTo I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def liftLimit (l : Filter ℝ) (f : Functional N) : Functional N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.AllPathsAdaptedTo) s)

variable {l : Filter ℝ}

theorem is_lift_limit_of_exists_tendsto (hl : l ≤ atTop) (hf : IsAdmissibleFunctional PartitionPath.IsPosAdapted f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : PathScheme N ρ κ} {I : Finset N},
      s.IsStandard IsFinitelyAdapted → s.AllPathsAdaptedTo I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) :
    IsLiftLimit l f (liftLimit l f) := by
  refine ⟨fun hs on => ?_⟩
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hε := Classical.epsilon_spec ⟨_, on⟩
  obtain ⟨a, ha⟩ := conv hs hε
  unfold liftLimit
  rw [ha.limUnder_eq]
  exact ha.congr' ((eventually_up_eq_of_on hf hs hε on).filter_mono hl)
namespace IsLiftLimit
variable [l.NeBot] (lim : IsLiftLimit l f f') (hl : l ≤ atTop)
include lim hl

private theorem eq_of_eventually_eq_tendsto (hs : s.IsStandard IsFinitelyAdapted) (on : s.AllPathsAdaptedTo I) {g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = g ϱ) : f' s = a :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (h.filter_mono hl)) hg

theorem eq (hs : s.IsStandard IsFinitelyAdapted) (hs' : s'.IsStandard IsFinitelyAdapted) (on : s.AllPathsAdaptedTo I) (hOnOther : s'.AllPathsAdaptedTo I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  lim.eq_of_eventually_eq_tendsto hl hs on (lim.tendsto hs' hOnOther) h
theorem le (hs : s.IsStandard IsFinitelyAdapted) (hs' : s'.IsStandard IsFinitelyAdapted) (on : s.AllPathsAdaptedTo I) (hOnOther : s'.AllPathsAdaptedTo I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' hOnOther) (h.filter_mono hl)
theorem move (hf : IsAdmissibleFunctional PartitionPath.IsPosAdapted f) (s : PathScheme N ρ κ) (g : Equiv.Perm (Config N))
    (hs : s.IsStandard IsFinitelyAdapted)
    (hg : IsLocalRenaming g) : f' (s.mapPaths (PartitionPath.move g)) = f' s := by
  obtain ⟨J, hJ⟩ := hg
  obtain ⟨I, hI⟩ := exists_on hs
  have hK : Renaming g (I ∪ J) := hJ.mono Finset.subset_union_right
  have on : s.AllPathsAdaptedTo (I ∪ J) := on_mono hI Finset.subset_union_left
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨J, hJ⟩, hs.2⟩ hs
    (fun i => (on i).move hK.agreeOn_move.1 hK.agreeOn_move.2) on ?_
  filter_upwards [eventually_standard_up hs on] with ϱ hWitness
  exact (congrArg (fun x => f (PathScheme.mk s.v x s.β))
    (funext fun i => (move_lift hK ϱ (s.x i)).symm)).trans
    (hf.move _ g hWitness ⟨_, hK⟩)
theorem additionLawsExistIff (hf : IsAdmissibleFunctional PartitionPath.IsPosAdapted f) : IsAdmissibleFunctional IsFinitelyAdapted f' := by
  refine ⟨fun s s' hs hs' => ?_, fun x β hx => ?_, fun s s' p p' q hs hs' hpp hpp' hWitness hq => ?_,
    fun s u s' hs hs' hb => ?_, fun s g hs hg => lim.move hl hf s g hs hg,
    fun s I I' x' hs on _ hOnOther hd => ?_, fun s c hs => ?_⟩
  · obtain ⟨I, on, hOnOther⟩ := exists_common_scheme_support hs hs'
    refine lim.eq_of_eventually_eq_tendsto hl (hs.directSum hs') (on_glue on hOnOther 0)
      ((lim.tendsto hs on).add (lim.tendsto hs' hOnOther)) ?_
    filter_upwards [eventually_standard_up hs on, eventually_standard_up hs' hOnOther] with ϱ hWitness hv'
    rw [PathScheme.directSum, up_glue]
    exact hf.add _ _ hWitness hv'
  · have hs := PathScheme.isStandard_diagonal hx β
    obtain ⟨I, on⟩ := exists_on hs
    refine lim.eq_of_eventually_eq_tendsto hl hs on tendsto_const_nhds ?_
    filter_upwards [eventually_standard_up hs on] with ϱ hWitness
    exact hf.diag (fun j => (x j).lift ϱ I) β hWitness.1
  · obtain ⟨I, on, hOnOther⟩ := exists_common_scheme_support hs hs'
    refine lim.le hl hs' hs hOnOther on ?_
    filter_upwards [eventually_standard_up hs on, eventually_standard_up hs' hOnOther] with ϱ h₁ h₂
    exact hf.mono _ _ p p' q h₁ h₂ hpp hpp' hWitness fun i i' hi =>
      ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  · obtain ⟨I, on, hOnOther⟩ := exists_common_scheme_support hs hs'
    refine lim.le hl (hs.directSum hs') hb (on_glue on hOnOther 0) (on_glue on hOnOther u) ?_
    filter_upwards [eventually_standard_up hs on, eventually_standard_up hs' hOnOther,
      eventually_standard_up hb (on_glue on hOnOther u)] with ϱ h₁ h₂ h₃
    simp only [PathScheme.directSum, up_glue] at *
    exact hf.sum_le_glue _ u _ h₁ h₂ h₃
  · exact lim.eq hl ⟨fun i => ⟨_, (on i).add hOnOther hd⟩, hs.2⟩ hs (fun i => (on i).add hOnOther hd) on
      (eventually_up_add_disjoint_eq hf hs on hOnOther hd)
  · obtain ⟨I, on⟩ := exists_on hs
    refine lim.eq_of_eventually_eq_tendsto hl (s := s.withShifts fun i => s.β i + c) hs on
      ((lim.tendsto hs on).add_const _) ?_
    filter_upwards [eventually_standard_up hs on] with ϱ hWitness
    exact hf.raise _ c hWitness
theorem scaleColumn [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : PathScheme N ρ κ, s.IsStandard PartitionPath.IsPosAdapted → (s.scaleColumn i q c).IsStandard PartitionPath.IsPosAdapted →
      f (s.scaleColumn i q c) = f s)
    (hs : s.IsStandard IsFinitelyAdapted) (hs' : (s.scaleColumn i q c).IsStandard IsFinitelyAdapted) : f' (s.scaleColumn i q c) = f' s := by
  obtain ⟨I, on⟩ := exists_on hs
  refine lim.eq hl hs' hs on on ?_
  filter_upwards [eventually_standard_up hs on, eventually_standard_up hs' on] with ϱ hWitness hv'
  exact hf _ hWitness hv'
theorem transfer_prime_family_laws {Δ Δ' : ℕ → Functional N} (h : PrimeDefects PartitionPath.IsPosAdapted f Δ)
    (hPrimeRel : ∀ ℓ : ℕ, ℓ.Prime → IsLiftLimit l (Δ ℓ) (Δ' ℓ)) : PrimeDefects IsFinitelyAdapted f' Δ' := by
  refine ⟨fun ℓ hℓ => (hPrimeRel ℓ hℓ).additionLawsExistIff hl (h.prime_functional_axioms ℓ hℓ), ?_, ?_, ?_⟩
  · intro ℓ hℓ ρ κ _ _ _ _ s i hs hs'
    exact (hPrimeRel ℓ hℓ).scaleColumn hl (fun s hs hs' => h.prime ℓ hℓ s i hs hs') hs hs'
  · intro ℓ hℓ ρ κ _ _ _ s hs
    obtain ⟨I, on⟩ := exists_on hs
    refine le_of_tendsto_of_tendsto ((hPrimeRel ℓ hℓ).tendsto hs on) (lim.tendsto hs on) ?_
    exact ((eventually_standard_up hs on).mono fun ϱ hWitness => h.le ℓ hℓ _ hWitness).filter_mono hl
  intro ρ κ _ _ _ s hs P hP ε hε
  obtain ⟨I, on⟩ := exists_on hs
  obtain ⟨sh, hShift⟩ := (((eventually_standard_up hs on).filter_mono hl).mono fun ϱ hWitness =>
    h.star _ hWitness P hP ε hε).choice
  obtain ⟨w, hw⟩ := hShift.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hw := hw.filter_mono hU
  have hp := hw.mono fun _ h => h.2.1
  obtain ⟨W, -, hW⟩ := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (U.map w)
      (hw.mono fun _ h j _ i _ =>
      ⟨h.2.1.nonneg j i, (Finset.single_le_sum (fun k _ => h.2.1.nonneg j k)
        (Finset.mem_univ i)).trans_eq (h.2.1.row j)⟩)
  have e : ∀ j i, Tendsto (fun ϱ => w ϱ j i) U (𝓝 (W j i)) := fun j i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hW j) i
  have hc : Continuous fun w : ρ → κ → ℝ => transportEntropy s.v w := by
    unfold transportEntropy
    fun_prop
  refine ⟨fun i => ∑ j, W j i, W, fun β => ?_, ⟨fun j i => ge_of_tendsto (e j i)
      (hp.mono fun _ h => h.nonneg j i), fun j i hWitness =>
      tendsto_nhds_unique_of_eventuallyEq (e j i) tendsto_const_nhds
        (hp.mono fun _ h => h.supp j i hWitness), fun j =>
      tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun i _ => e j i) tendsto_const_nhds
      (hp.mono fun _ h => h.row j), fun _ => rfl⟩,
    le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub
      ((hPrimeRel ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _).mono_left hU)
      (((hc.tendsto W).comp hW).add_const ε) (hw.mono fun _ h => h.2.2)⟩
  exact le_of_tendsto_of_tendsto (((lim.tendsto hs on).mono_left hU).add
    (tendsto_finsetSum _ fun i _ => ((tendsto_finsetSum _ fun j _ => e j i).congr'
      (hp.mono fun _ h => h.col i)).mul_const _))
    ((lim.tendsto (s := s.withShifts β) hs on).mono_left hU) (hw.mono fun _ h => h.1 β)
end IsLiftLimit

end AuxiliaryTheory.SchemeLimit
