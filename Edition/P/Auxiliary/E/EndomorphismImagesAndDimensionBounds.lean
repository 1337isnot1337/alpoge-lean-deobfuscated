/- Reading edition
Proves mapEnd rules, commuting idempotent intersections, e and 1 - e complements, and
relativeDimension bounds yielding A ≤ B when eventually A ≤ B ⊔ T n with relativeDimension (T n) → 0.
-/

module

public import P.Auxiliary.E.EndomorphismStabilityAndCellSplitting

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem endoMap_le_iff {f : M.endomorphismAlgebra} {A B : M.Sub ι} :
    A.mapEnd f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem endoMap_sup (f : M.endomorphismAlgebra) (A B : M.Sub ι) : (A ⊔ B).mapEnd f = A.mapEnd f ⊔ B.mapEnd f :=
  (gc_mapEnd_comapEnd f).l_sup

theorem endoMap_bot (f : M.endomorphismAlgebra) : (⊥ : M.Sub ι).mapEnd f = ⊥ := (gc_mapEnd_comapEnd f).l_bot

theorem endoMap_smul_le (c : R) (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (c • f) ≤ A.mapEnd f :=
  endoMap_le_iff.2 fun x hx => (A.mapEnd f).1.smul_mem c ⟨x, hx, rfl⟩

theorem endoMap_neg (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  have le : ∀ g : M.endomorphismAlgebra, A.mapEnd (-g) ≤ A.mapEnd g := fun g => by simpa using endoMap_smul_le (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem endoMap_sub_le_sup (f g : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (f - g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  rw [sub_eq_add_neg, ← endoMap_neg g]
  exact mapEnd_add_le f (-g) A

theorem endoMap_sum_le {J : Type*} {s : Finset J} {f : J → M.endomorphismAlgebra} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.mapEnd (f j) ≤ B) : A.mapEnd (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.mapEnd g ≤ B) (fun g g' hg hg' => (mapEnd_add_le g g' A).trans (sup_le hg hg'))
    ((mapEnd_zero A).trans_le bot_le) h

theorem endoMap_mul_top_le (f g : M.endomorphismAlgebra) : (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f := by
  rw [mapEnd_mul]
  exact map_end_mono f le_top

theorem endoMap_top_eq_bot_iff {f : M.endomorphismAlgebra} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_zero ⊤⟩
  exact congrFun (mem_bot2.1 (endoMap_le_iff.1 h.le (fun _ => w) trivial)) ()

theorem endoMap_unit_then_inv (u : M.endomorphismAlgebraˣ) (A : M.Sub ι) : (A.mapEnd u.1).mapEnd u⁻¹.1 = A := by
  rw [← mapEnd_mul, Units.inv_mul, mapEnd_one]

theorem endoMap_inv_then_unit (u : M.endomorphismAlgebraˣ) (A : M.Sub ι) : (A.mapEnd u⁻¹.1).mapEnd u.1 = A := by
  rw [← mapEnd_mul, Units.mul_inv, mapEnd_one]

theorem mem_endoMap_top_iff_fixed {e : M.endomorphismAlgebra} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).mapEnd e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem endoMap_top_le_iff_mul_eq {e f : M.endomorphismAlgebra} (he : e * e = e) :
    (⊤ : M.Sub Unit).mapEnd f ≤ (⊤ : M.Sub Unit).mapEnd e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ endoMap_mul_top_le e f⟩
  exact (mem_endoMap_top_iff_fixed he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem inf_endoMap_top_eq_mul {e e' : M.endomorphismAlgebra} (he : e * e = e) (hePrime : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = (⊤ : M.Sub ι).mapEnd (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (endoMap_mul_top_le e e') (h ▸ endoMap_mul_top_le e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(mem_endoMap_top_iff_fixed hePrime).1 hx.2, (mem_endoMap_top_iff_fixed he).1 hx.1]

theorem isCompl_endoMap_one_sub {e : M.endomorphismAlgebra} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).mapEnd e) ((⊤ : M.Sub ι).mapEnd (1 - e)) := by
  have hIdem : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [inf_endoMap_top_eq_mul he hIdem.one_sub (by noncomm_ring), hIdem.mul_one_sub_self, mapEnd_zero]
  · simpa only [add_sub_cancel, mapEnd_one] using mapEnd_add_le e (1 - e) (⊤ : M.Sub ι)

end Sub
end SubmoduleModel

namespace FiniteRankModel
open SubmoduleModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]

theorem dim_endoMap_le (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) : relativeDimension (M := M) (S.mapEnd f) ≤ relativeDimension S := by
  linarith [dim_eq_endo_add_ker f S, dim_nonneg (M := M) (S ⊓ Sub.comapEnd f ⊥)]

theorem dim_endoMap_sub_le (f : M.toSubmoduleModel.endomorphismAlgebra) {S T : M.Sub ι} (h : T ≤ S) :
    relativeDimension (M := M) (S.mapEnd f) - relativeDimension (M := M) (T.mapEnd f) ≤ relativeDimension S - relativeDimension T := by
  linarith [dim_eq_endo_add_ker f S, dim_eq_endo_add_ker f T, dim_mono (M := M) (inf_le_inf_right (Sub.comapEnd f ⊥) h)]

theorem endoMap_iSup {J : Sort*} (f : M.toSubmoduleModel.endomorphismAlgebra) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).mapEnd f = ⨆ j, (A j).mapEnd f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.gc_mapEnd_comapEnd f)

theorem dim_sup_le_add (A B : M.Sub ι) : relativeDimension (A ⊔ B) ≤ relativeDimension A + relativeDimension B := by
  linarith [dim_sup_add_dim_inf A B, dim_nonneg (A ⊓ B)]

theorem dim_add_eq_mass_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) : relativeDimension A + relativeDimension B = M.mass2 := by
  rw [← dim_sup_add_dim_inf, h.sup_eq_top, h.inf_eq_bot, dim_bot, add_zero, mass2]

theorem le_of_eventually_le_sup_dim_tendsto {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => relativeDimension (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (eq_of_le_of_dim_le le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (relativeDimension B)) (h.mono fun n hn => ?_)
  exact (dim_mono (sup_le hn le_sup_left)).trans (dim_sup_le_add B (T n))
end FiniteRankModel

end AuxiliaryTheory
