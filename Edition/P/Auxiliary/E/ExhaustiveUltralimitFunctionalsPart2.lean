/- Reading edition
Defines exhaustive families of index and level sets, shows validity holds eventually, and
constructs ultralimit functionals whose additive identities and inequalities pass to the
limit along an ultrafilter.
-/

module

public import P.Auxiliary.S.SchemeFunctionalAxiomsPart2
import P.Auxiliary.S.SchemeClassMonoidModuloBasisChangePart2
import P.Auxiliary.L.LocalPredicateClosurePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FunctionalUltralimits
open ConeCover

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset BinaryIndex} {E : ι → Finset ℝ}

variable (U I E) in
structure ExhaustiveFamily : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace ExhaustiveFamily
variable (ex : ExhaustiveFamily U I E)
include ex

theorem eventually_local {x : PartitionPath BinaryIndex} (hx : x.IsPosAdapted) : ∀ᶠ a in (U : Filter ι), Local2 (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := exists_breakpoint_set hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, PartitionPathRenaming.mono8 hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard PartitionPath.IsPosAdapted) :
    ∀ᶠ a in (U : Filter ι), s.IsStandard (Local2 (I a) (E a)) := by
  filter_upwards [eventually_all.2 fun i => ex.eventually_local (hs.1 i)] with a ha using ⟨ha, hs.2⟩

theorem rename {g : Equiv.Perm (Config BinaryIndex)} (hg : IsLocalRenaming g) :
    ∀ᶠ a in (U : Filter ι), Renaming g (I a) := by
  obtain ⟨I₀, hI⟩ := hg
  filter_upwards [ex.names I₀] with a ha using PartitionPathRenaming.renaming_mono hI ha

end ExhaustiveFamily

def admissibleDefect (I : Finset BinaryIndex) (E : Finset ℝ) (f J : Functional BinaryIndex) (ℓ : ℕ) : Prop :=
  LocalPrimeAxioms I E f J ℓ ∧ IsSumAdditive I E f ∧ IsDiagonalNormalized I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {J : Functional BinaryIndex} {ℓ : ℕ}

namespace admissibleDefect
variable {I : Finset BinaryIndex} {E : Finset ℝ} {f : Functional BinaryIndex} (h : admissibleDefect I E f J ℓ) {s : PathScheme BinaryIndex ρ κ}
  (hs : s.IsStandard (Local2 I E))
include h hs

theorem val_sum_le_log_card {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) :
    ∑ j, s.β (c j) ≤ f s := by
  have hd : ∀ j, Local2 I E (s.x (c j)) := fun j => hs.1 (c j)
  rw [← h.2.2 (fun j => s.x (c j)) (fun j => s.β (c j)) hd]
  refine PreservesSchemeData.le h.1.mono (is_standard_diagonal hd _) hs (e := Equiv.refl ρ) ⟨fun j i => ?_, fun _ => rfl,
    fun _ => rfl⟩
  simp [PathScheme.diagonal, Matrix.one_apply, hc]

theorem field_point_ext_of_base_change {t : PathScheme BinaryIndex ρ' κ'} (ht : t.IsStandard (Local2 I E)) {c : ℝ}
    (e : f (t.directSum s) = f (s.directSum s) + c) : f t = f s + c := by
  have h₁ := h.2.1 t s ht hs
  have h₂ := h.2.1 s s hs hs
  linarith

end admissibleDefect

def ultralimitFunctional (U : Ultrafilter ι) (f : ι → Functional BinaryIndex) : Functional BinaryIndex := fun s => exists_ultrafilter_limit U fun a => f a s

variable {f : ι → Functional BinaryIndex} (h : ∀ᶠ a in (U : Filter ι), admissibleDefect (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_ultralimitFunctional {s : PathScheme BinaryIndex ρ κ}
    (hs : ∀ᶠ a in (U : Filter ι), s.IsStandard (Local2 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (ultralimitFunctional U f s)) := by
  obtain ⟨a₀, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_ultrafilterLimit_of_bounded U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hsa
  exact abs_le_max_abs_abs (ha.val_sum_le_log_card hsa hc) (ha.1.le s hsa)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem ultralimit_eq_add_of_eventually {s : PathScheme BinaryIndex ρ κ} {t : PathScheme BinaryIndex ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.IsStandard (Local2 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : ultralimitFunctional U f t = ultralimitFunctional U f s + c :=
  ultrafilterLimit_eq_of_tendsto (((tendsto_ultralimitFunctional h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem ultralimit_mono_of_eventually {s : PathScheme BinaryIndex ρ κ} {t : PathScheme BinaryIndex ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.IsStandard (Local2 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.IsStandard (Local2 (I a) (E a)))
    (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) : ultralimitFunctional U f s ≤ ultralimitFunctional U f t :=
  le_of_tendsto_of_tendsto (tendsto_ultralimitFunctional h hs) (tendsto_ultralimitFunctional h ht) e

variable (ex : ExhaustiveFamily U I E)
include ex

theorem ultralimit_boxEstimates : IsAdmissibleFunctional PartitionPath.IsPosAdapted (ultralimitFunctional U f) where
  add s s' hs hs' := by
    have v := ex.valid hs
    have v' := ex.valid hs'
    refine ultrafilterLimit_eq_of_tendsto (((tendsto_ultralimitFunctional h v).add (tendsto_ultralimitFunctional h v')).congr' ?_)
    filter_upwards [h, v, v'] with a ha h₁ h₂ using (ha.2.1 s s' h₁ h₂).symm
  diag x β hx := by
    refine ultrafilterLimit_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_all.2 fun j => ex.eventually_local (hx j)] with a ha hl
    exact (ha.2.2 x β hl).symm
  mono s s' p p' q hs hs' hp hp' hWitness hq := by
    refine ultralimit_mono_of_eventually h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ hp hp' hWitness hq
  sum_le_glue s u s' hs hs' hb := by
    refine ultralimit_mono_of_eventually h (ex.valid (is_standard_sum4 hs hs')) (ex.valid hb) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hb] with a ha h₁ h₂ h₃
    exact ha.1.sum_le_glue s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (ultralimit_eq_add_of_eventually h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha h₁ hr
    refine ha.field_point_ext_of_base_change h₁ (t := s.mapPaths (PartitionPath.move g)) ⟨fun i => local_move (h₁.1 i) hr, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.move s s g h₁ h₁ hr
  context s I₁ I₂ x' hs hI hx' hxPrime5 hd := by
    refine (ultralimit_eq_add_of_eventually h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.eventually_local hx', ex.names I₁, ex.names I₂] with a ha h₁ hl e₁ e₂
    refine ha.field_point_ext_of_base_change h₁ (t := s.mapPaths fun x => x.add x')
      ⟨fun i => local_add (h₁.1 i) hl, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.context s s I₁ I₂ x' h₁ h₁ hI hl hxPrime5 hd e₁ e₂
  raise s c hs := by
    refine ultralimit_eq_add_of_eventually h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha h₁
    exact ha.field_point_ext_of_base_change h₁ (t := s.withShifts fun i => s.β i + c) h₁ (ha.1.raise s s c h₁ h₁)

omit h in
theorem ultralimit_primeDefects {P : ι → Finset ℕ}
    (primeDivisors : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → Functional BinaryIndex} (scaledGermValuation : ∀ a, ∀ ℓ ∈ P a, admissibleDefect (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, HasDefectEntropyBound (I a) (E a) J (P a) (Δ a)) :
    PrimeDefects PartitionPath.IsPosAdapted J fun ℓ => ultralimitFunctional U fun a => Δ a ℓ := by
  have hst (ℓ : ℕ) (hℓ : ℓ.Prime) : ∀ᶠ a in (U : Filter ι), admissibleDefect (I a) (E a) (Δ a ℓ) J ℓ :=
    (primeDivisors ℓ hℓ).mono fun a ha => scaledGermValuation a ℓ ha
  refine ⟨fun ℓ hℓ => ultralimit_boxEstimates (hst ℓ hℓ) ex, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, ?_⟩
  · intro _ _ _ _ _ _ s i hs hs'
    refine (ultralimit_eq_add_of_eventually (hst ℓ hℓ) (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [hst ℓ hℓ, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    rw [add_zero]
    exact ha.1.prime s i h₁ h₂
  · intro _ _ _ _ _ s hs
    refine le_of_tendsto (tendsto_ultralimitFunctional (hst ℓ hℓ) (ex.valid hs)) ?_
    filter_upwards [hst ℓ hℓ, ex.valid hs] with a ha h₁ using ha.1.le s h₁
  · intro _ _ _ _ _ s hs P₀ hP₀ ε hε
    beta_reduce
    have T := tendsto_finsetSum P₀ fun ℓ hℓ =>
      ((tendsto_ultralimitFunctional (hst ℓ (hP₀ ℓ hℓ)) (ex.valid hs)).const_sub (J s)).const_mul (Real.log ℓ)
    obtain ⟨a, hlt, hsub, h₁⟩ := ((T.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and
      (((eventually_all_finset P₀).2 fun ℓ hℓ => primeDivisors ℓ (hP₀ ℓ hℓ)).and (ex.valid hs))).exists
    obtain ⟨sh, w, hStar, hw, hle⟩ := star a s h₁ (ε / 2) (half_pos hε)
    refine ⟨sh, w, hStar, hw, ?_⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((scaledGermValuation a ℓ hℓ).1.le s h₁))
    linarith

end AuxiliaryTheory.PlanarValuation.FunctionalUltralimits
