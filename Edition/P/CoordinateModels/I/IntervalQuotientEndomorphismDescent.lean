/- Reading edition
Constructs induced matrix endomorphisms on quotient intervals of submodule systems and
proves existence, uniqueness, algebra compatibility, submodule transport, and kernel
characterization for endomorphisms descending to an interval quotient.
-/

module

public import P.Analytic.L.LibraryRootAggregator
import P.Auxiliary.G.GradedLiftIntervalOrderIso
import P.Auxiliary.Q.QuotientLatticeRepresentatives
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.RankData
open FiniteRankModel SubmoduleModel

variable {R : Type} [CommRing R]

section System
variable {M : SubmoduleModel.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem exists_graph_sub (t : Matrix κ κ M.endomorphismAlgebra) (B : M.Sub κ) :
    ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - endMatrixAction t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.comapEndMatrix (Matrix.fromCols (-t) 1)).comap2
    (selectionMatrix R (Sum.elim (Prod.mk (.inl ())) (Prod.mk (.inr ())))),
    fun x => Sub.mem_comap_reindex.trans (iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_)))⟩
  simp [endMatrixAction_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem exists_induced_quotient_matrix_map (hBA : B ≤ A) (t : Matrix κ κ M.endomorphismAlgebra) (hA : A.mapEndMatrix t ≤ A)
    (hB : B.mapEndMatrix t ≤ B) :
    ∃ g : (SubmoduleModel.exists_lattice_matrix_factorization A B hBA).endomorphismAlgebra, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨endMatrixAction t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  obtain ⟨X, hX⟩ := exists_graph_sub t B
  have hBX : B.rowProductSubmodule _ ≤ X := fun z hz =>
    (hX z).2 (sub_mem (Sub.mem_product_iff.1 hz _) (hB ⟨_, Sub.mem_product_iff.1 hz _, rfl⟩))
  refine ⟨⟨(B.1.comap A.1.subtype).mapQ (B.1.comap A.1.subtype)
    ((endMatrixAction t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩,
    (quotientOf hBA X).1, (quotientOf hBA X).2, fun y => ?_⟩, fun x => rfl⟩
  obtain ⟨x, rfl⟩ := QuotientLift.exists_measurable_rep y
  refine (QuotientLift.quotient_mk_mem_iff_mem_quotientEmbed (S := quotientOf hBA X) x).trans ?_
  rw [quotientEmbed_quotientOf, sup_eq_left.2 (le_inf hBX (SubobjectBounds.replicate_mono hBA))]
  refine (Submodule.mem_inf.trans (and_iff_left (Sub.mem_product_iff.2 fun i => (x i).2))).trans
    ((hX _).trans ?_)
  show _ ↔ Submodule.Quotient.mk (x (.inr ())) =
    Submodule.Quotient.mk (⟨endMatrixAction t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩ : A.1)
  rw [Submodule.Quotient.eq]
  exact Iff.rfl
end System

variable {M : FiniteRankModel.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev weightLevelSet (x : a.1) : (M.interval b a h).toSubmoduleModel.W := Submodule.Quotient.mk x

theorem mem_interval_map_iff {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.interval b a h).toSubmoduleModel.W} :
    y ∈ (intervalMap h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => weightLevelSet h x := by
  have key : ∀ v : a.1, (fun _ => weightLevelSet h v) ∈ (intervalMap h Unit S).1 ↔ v.1 ∈ (S ⊔ b).1 := fun v => by
    have := (QuotientLift.quotient_mk_mem_iff_mem_quotientEmbed (S := intervalMap h Unit S) fun _ => v).trans
      (SubobjectBounds.mem_gradedLift (T := intervalMap h Unit S) (x := v.1)).symm
    rwa [SubobjectBounds.interval_lift_interval_map, Sub.pow_unit, Sub.pow_unit, inf_eq_left.2 hS] at this
  constructor
  · intro hy
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => weightLevelSet h w := funext fun _ => hw.symm
    obtain ⟨s, hs, c, hc, e⟩ := Submodule.mem_sup.1 ((key w).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    show w.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def descendsTo (f : M.toSubmoduleModel.endomorphismAlgebra) (g : (M.interval b a h).toSubmoduleModel.endomorphismAlgebra) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (weightLevelSet h x) = weightLevelSet h y

theorem exists_descends (f : M.toSubmoduleModel.endomorphismAlgebra) (ha : a.mapEnd f ≤ a) (hb : b.mapEnd f ≤ b) :
    ∃ g, descendsTo h f g := by
  have e : ∀ y, endMatrixAction (fun _ _ => f : Matrix Unit Unit M.toSubmoduleModel.endomorphismAlgebra) y = fun k => f.1 (y k) :=
    fun y => funext fun k => (endMatrixAction_apply _ y k).trans (Fintype.sum_unique _)
  obtain ⟨g, hg⟩ := exists_induced_quotient_matrix_map h (fun _ _ => f)
    (fun z ⟨y, hy, hz⟩ => ha ⟨y, hy, (e y).symm.trans hz⟩)
    (fun z ⟨y, hy, hz⟩ => hb ⟨y, hy, (e y).symm.trans hz⟩)
  exact ⟨g, fun x y hxy => (hg x).trans (congrArg _ (Subtype.ext ((e x.1).trans hxy)))⟩

theorem quotient_endo_ext {g g' : (M.interval b a h).toSubmoduleModel.endomorphismAlgebra} (e : ∀ x, g.1 (weightLevelSet h x) = g'.1 (weightLevelSet h x)) :
    g = g' :=
  Subtype.ext (Submodule.linearMap_qext _ (LinearMap.ext e))

theorem descends_algebra_map (r : R) : descendsTo h (algebraMap R _ r) (algebraMap R _ r) := by
  intro x y e
  obtain rfl : y = r • x := Subtype.ext (by rw [← e]; ext k; simp)
  exact Module.algebraMap_end_apply R R (M.interval b a h).W r _

namespace descendsTo
variable {h} {f f' : M.toSubmoduleModel.endomorphismAlgebra} {g g' : (M.interval b a h).toSubmoduleModel.endomorphismAlgebra}

theorem apply (hg : descendsTo h f g) (ha : a.mapEnd f ≤ a) (x : a.1) :
    g.1 (weightLevelSet h x) = weightLevelSet h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ :=
  hg x _ rfl

theorem unique2 (hg : descendsTo h f g) (hg' : descendsTo h f g') (ha : a.mapEnd f ≤ a) : g = g' :=
  quotient_endo_ext h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : descendsTo h f g) (hg' : descendsTo h f' g') (ha' : a.mapEnd f' ≤ a) :
    descendsTo h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : descendsTo h f g) (hg' : descendsTo h f' g') (ha : a.mapEnd f ≤ a)
    (ha' : a.mapEnd f' ≤ a) :
    descendsTo h (f + f') (g + g') := fun x y e => by
  rw [show y = ⟨_, ha ⟨x.1, x.2, rfl⟩⟩ + ⟨_, ha' ⟨x.1, x.2, rfl⟩⟩ from Subtype.ext e.symm]
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem interval_map_map_of_descends (hg : descendsTo h f g) (ha : a.mapEnd f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (intervalMap h Unit S).mapEnd g = intervalMap h Unit (S.mapEnd f) := by
  have hLeA : S.mapEnd f ≤ a := ((Sub.gc_mapEnd_comapEnd f).monotone_l hS).trans ha
  refine SubmoduleModel.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_interval_map_iff h hS).1 hz
    exact (mem_interval_map_iff h hLeA).2
      ⟨⟨_, ha ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨x, ⟨s, hs, e⟩, rfl⟩ := (mem_interval_map_iff h hLeA).1 hy
    exact ⟨_, (mem_interval_map_iff h hS).2 ⟨⟨s, hS hs⟩, hs, rfl⟩, funext fun _ => hg _ _ e⟩

theorem descends_eq_zero_iff (hg : descendsTo h f g) (ha : a.mapEnd f ≤ a) : g = 0 ↔ a.mapEnd f ≤ b := by
  constructor
  · rintro rfl z ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (b.1.comap a.1.subtype)).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun hb => quotient_endo_ext h fun x =>
      (hg.apply ha x).trans ((Submodule.Quotient.mk_eq_zero _).2 (hb ⟨x.1, x.2, rfl⟩))
end descendsTo

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.RankData
