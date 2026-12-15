/- Reading edition
Rewrites the integral of lattice distances between ceiling-constant supported filtrations
as a finite sum, then bounds the squared distance between a reduced generic fiber and its
reduction-compatible counterpart by that sum.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.Auxiliary.F.FiltrationDistanceMetricAxioms
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.I.IntegerStepFiltrationBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

namespace GenericFiberReduction2

theorem integral_dist_eq_sum_of_ceil_steps {M : Type*} [CompleteValuedLattice M] {x z : Filtration2 M} {R : ℕ}
    (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ)) (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ))
    (hxW : x.SupportedIn R) (hZSupported : z.SupportedIn R) :
    ∫ a, ValuedLattice.dist2 (x.step a) (z.step a) =
      ∑ j ∈ Finset.range (2 * R), ValuedLattice.dist2 (x.step (R - j)) (z.step (R - j)) := by
  set f : ℝ → ℝ := fun a => ValuedLattice.dist2 (x.step a) (z.step a) with hf
  have hint : Integrable f := FiltrationDistance.integrable_step_dist x z
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((R : ℝ) - j - 1) (R - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * R)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    simp only [hs, Set.mem_Ioc] at ha hb
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith
  have hIntSliceEq : ∀ j, ∫ a in s j, f a = f (R - j) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => f (R - j)) (fun a ha => ?_)]
    · simp [Real.volume_real_Ioc]
    · have hc : ⌈a⌉ = (R : ℤ) - j := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith [ha.1, ha.2]
      simp only [hf]
      rw [hx a, hz a, hc]
      push_cast
      rfl
  have hout : ∀ a ∉ ⋃ j ∈ Finset.range (2 * R), s j, f a = 0 := by
    intro a ha
    by_cases h1 : a ≤ -(R : ℝ)
    · simp only [hf]
      rw [hxW.low a h1, hZSupported.low a h1, ValuedLattice.valDist_self]
    by_cases h2 : (R : ℝ) < a
    · simp only [hf]
      rw [hxW.high a h2, hZSupported.high a h2, ValuedLattice.valDist_self]
    exfalso
    apply ha
    rw [not_le] at h1
    rw [not_lt] at h2
    have hc1 : -(R : ℤ) < ⌈a⌉ := by
      have h3 : ((-(R : ℤ) : ℤ) : ℝ) < (⌈a⌉ : ℝ) := by
        push_cast
        exact lt_of_lt_of_le h1 (Int.le_ceil a)
      exact_mod_cast h3
    have hCeilALeR : ⌈a⌉ ≤ (R : ℤ) := Int.ceil_le.2 (by exact_mod_cast h2)
    have hn : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℤ) = (R : ℤ) - ⌈a⌉ := Int.toNat_of_nonneg (by omega)
    have ht : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = (R : ℝ) - (⌈a⌉ : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hn
      push_cast at this
      exact this
    refine Set.mem_iUnion₂.2 ⟨((R : ℤ) - ⌈a⌉).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · simp only [hs, Set.mem_Ioc, ht]
      constructor
      · linarith [Int.ceil_lt_add_one a]
      · linarith [Int.le_ceil a]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn]
  exact Finset.sum_congr rfl fun j _ => hIntSliceEq j

end GenericFiberReduction2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem reduction_genericFiber_dist_sq_le {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (q : Place2 L)
    (E' : LocalModels.Data2 (h.A.res q.1.P).M k) (hE : E.IsReduction q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) :
    dist (h.restrictValue q (E.supportFiltration.eval2 ((p.1 : L), (p.2 : L)))) (E'.supportFiltration.eval2 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
      4 * E.degree2 * ∑ j ∈ Finset.range (2 * E.degree2),
        ValuedLattice.dist2 ((h.res q).red ((E.supportFiltration.eval2 ((p.1 : L), (p.2 : L))).step (E.degree2 - j)))
          ((E'.supportFiltration.eval2 (q.1.ι p.1, q.1.ι p.2)).step (E.degree2 - j)) := by
  classical
  have : Infinite L := CharZero.infinite L
  set y := E.supportFiltration.eval2 ((p.1 : L), (p.2 : L)) with hy
  set z := E'.supportFiltration.eval2 (q.1.ι p.1, q.1.ι p.2) with hz
  have hp0 : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hq
    have e1 : p.1 = 0 := by simpa using congrArg Prod.fst h0
    have e2 : p.2 = 0 := by simpa using congrArg Prod.snd h0
    simp [e1, e2]
  have hRadiusEq : E'.degree2 = E.degree2 := by
    simp only [LocalModels.Data2.degree2, hE.2.2]
  have hyI : LocalModels.IsIntegerStep y E.degree2 := LocalModels.Data2.supportFiltration_eval_boundedBy E.toData2 hp0
  have hzI : LocalModels.IsIntegerStep z E.degree2 := by
    rw [← hRadiusEq]
    exact LocalModels.Data2.supportFiltration_eval_boundedBy E' hq
  have hxs : ∀ a, (h.restrictValue q y).step a = (h.res q).red (y.step a) := fun a => by
    simp only [LocalExpansionData.restrictValue, Field.ReductionData6.restrictValue, Filtration2.step_map]
  have hbot : (h.res q).red (⊥ : h.W.M.Sub Unit) = ⊥ := by
    refine (ValuedLattice.eq_of_valDist_eq_zero ?_).symm
    rw [ValuedLattice.valDist_of_le bot_le]
    rw [sub_eq_zero]
    have e := (h.res q).dim_red (⊥ : h.W.M.Sub Unit)
    rw [← FiniteRankModel.val_eq_dim, ← FiniteRankModel.val_eq_dim] at e
    rw [e]
    simp only [FiniteRankModel.val_eq_dim, FiniteRankModel.dim_bot]
  have hyBounded := hyI.bounded2
  have hZSupported := hzI.bounded2
  have hxW : (h.restrictValue q y).SupportedIn E.degree2 :=
    ⟨fun a ha => by rw [hxs, hyBounded.low a ha, (h.res q).red_top],
      fun a ha => by rw [hxs, hyBounded.high a ha, hbot]⟩
  have hx' : ∀ a, (h.restrictValue q y).step a = (h.restrictValue q y).step (⌈a⌉ : ℤ) := fun a => by
    rw [hxs, hxs, ← hyI.1 a]
  obtain ⟨h1, -⟩ := Filtration2.dist_sq_and_norm_sq_sub_le hxW hZSupported
  rw [← FiltrationDistance.integral_step_dist_eq_joint, GenericFiberReduction2.integral_dist_eq_sum_of_ceil_steps hx' hzI.1 hxW hZSupported] at h1
  simp only [hxs] at h1
  have hS : 0 ≤ ∑ j ∈ Finset.range (2 * E.degree2),
      ValuedLattice.dist2 ((h.res q).red (y.step (E.degree2 - j))) (z.step (E.degree2 - j)) :=
    Finset.sum_nonneg fun j _ => ValuedLattice.valDist_nonneg _ _
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  calc _ ≤ _ := h1
    _ ≤ _ := by nlinarith

end ZeroEstimates.Field.ReductionErrorBounds
