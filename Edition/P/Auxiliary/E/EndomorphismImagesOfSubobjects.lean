/- Reading edition
Develops images of subobjects under endomorphisms, covering sups, negation, scalars, sums,
units and idempotents, and bounds dimensions of images, sup subadditivity and
complementary dimension sums equal to total mass.
-/

module

public import P.Auxiliary.I.InvariantSubspacesAndIdempotents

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
    A.mapEnd f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 := by
  rw [Sub.le_iff_pointwise]
  refine ⟨fun h x hx => h (Sub.mem_mapEnd.2 ⟨x, hx, rfl⟩), fun h y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Sub.mem_mapEnd.1 hy
  exact h x hx

theorem endoMap_sup (f : M.endomorphismAlgebra) (A B : M.Sub ι) : (A ⊔ B).mapEnd f = A.mapEnd f ⊔ B.mapEnd f :=
  (Sub.gc_mapEnd_comapEnd f).l_sup

theorem endoMap_bot (f : M.endomorphismAlgebra) : (⊥ : M.Sub ι).mapEnd f = ⊥ :=
  (Sub.gc_mapEnd_comapEnd f).l_bot

theorem endoMap_smul_le (c : R) (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (c • f) ≤ A.mapEnd f :=
  endoMap_le_iff.2 fun x hx => (A.mapEnd f).1.smul_mem c (Sub.mem_mapEnd.2 ⟨x, hx, rfl⟩)

theorem endoMap_neg (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  refine le_antisymm ?_ (by simpa using endoMap_smul_le (-1) (-f) A)
  simpa using endoMap_smul_le (-1) f A

theorem endoMap_sub_le_sup (f g : M.endomorphismAlgebra) (A : M.Sub ι) :
    A.mapEnd (f - g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  simpa only [sub_eq_add_neg, endoMap_neg] using Sub.mapEnd_add_le f (-g) A

theorem endoMap_sum_le {J : Type*} {s : Finset J} {f : J → M.endomorphismAlgebra} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.mapEnd (f j) ≤ B) : A.mapEnd (∑ j ∈ s, f j) ≤ B := by
  refine Finset.sum_induction f (fun g => A.mapEnd g ≤ B)
    (fun a b ha hb => (Sub.mapEnd_add_le _ _ _).trans (sup_le ha hb)) ?_ h
  simp [Sub.mapEnd_zero]

theorem endoMap_mul_top_le (f g : M.endomorphismAlgebra) :
    (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f := by
  rw [Sub.mapEnd_mul]
  exact Sub.map_end_mono f le_top

theorem endoMap_top_eq_bot_iff {f : M.endomorphismAlgebra} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ Sub.mapEnd_zero _⟩
  have hw : (fun _ : Unit => f.1 w) ∈ ((⊤ : M.Sub Unit).mapEnd f).1 :=
    Sub.mem_mapEnd.2 ⟨fun _ => w, by simp, rfl⟩
  rw [h, Sub.val_bot2, Submodule.mem_bot] at hw
  exact congrFun hw ()

theorem endoMap_unit_then_inv (u : M.endomorphismAlgebraˣ) (A : M.Sub ι) : (A.mapEnd u.1).mapEnd u⁻¹.1 = A := by
  rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]

theorem endoMap_inv_then_unit (u : M.endomorphismAlgebraˣ) (A : M.Sub ι) : (A.mapEnd u⁻¹.1).mapEnd u.1 = A := by
  rw [← Sub.mapEnd_mul, Units.mul_inv, Sub.mapEnd_one]

theorem mem_endoMap_top_iff_fixed {e : M.endomorphismAlgebra} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).mapEnd e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨fun hx => ?_, fun h => Sub.mem_mapEnd.2 ⟨x, by simp, funext h⟩⟩
  obtain ⟨y, -, rfl⟩ := Sub.mem_mapEnd.1 hx
  exact fun i => LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem endoMap_top_le_iff_mul_eq {e f : M.endomorphismAlgebra} (he : e * e = e) :
    (⊤ : M.Sub Unit).mapEnd f ≤ (⊤ : M.Sub Unit).mapEnd e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ endoMap_mul_top_le e f⟩
  have hw := h (Sub.mem_mapEnd.2 ⟨fun _ : Unit => w, by simp, rfl⟩)
  exact (mem_endoMap_top_iff_fixed he).1 hw ()

theorem inf_endoMap_top_eq_mul {e e' : M.endomorphismAlgebra} (he : e * e = e) (hOneLeE4 : e' * e' = e')
    (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = (⊤ : M.Sub ι).mapEnd (e * e') := by
  refine le_antisymm (Sub.le_iff_pointwise.2 fun x hx => ?_)
    (le_inf (endoMap_mul_top_le e e') (by rw [h]; exact endoMap_mul_top_le e' e))
  rw [Sub.val_inf, Submodule.mem_inf, mem_endoMap_top_iff_fixed he, mem_endoMap_top_iff_fixed hOneLeE4] at hx
  exact Sub.mem_mapEnd.2
    ⟨x, by simp, funext fun i => show e.1 (e'.1 (x i)) = x i by rw [hx.2, hx.1]⟩

theorem isCompl_endoMap_one_sub {e : M.endomorphismAlgebra} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).mapEnd e) ((⊤ : M.Sub ι).mapEnd (1 - e)) := by
  refine ⟨disjoint_iff_inf_le.2 (Sub.le_iff_pointwise.2 fun x hx => ?_),
    codisjoint_iff_le_sup.2 (Sub.le_iff_pointwise.2 fun x _ => ?_)⟩
  · rw [Sub.val_inf, Submodule.mem_inf, mem_endoMap_top_iff_fixed he,
      mem_endoMap_top_iff_fixed (IsIdempotentElem.one_sub he)] at hx
    rw [Sub.val_bot2, Submodule.mem_bot]
    exact funext fun i => by simpa [hx.1 i] using (hx.2 i).symm
  · rw [Sub.val_sup]
    exact Submodule.mem_sup.2 ⟨_, Sub.mem_mapEnd.2 ⟨x, by simp, rfl⟩,
      _, Sub.mem_mapEnd.2 ⟨x, by simp, rfl⟩, funext fun i => by simp⟩

end Sub
end SubmoduleModel

namespace FiniteRankModel
open SubmoduleModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]

theorem dim_endoMap_le (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) : size2 (M := M) (S.mapEnd f) ≤ size2 S := by
  linarith [dim_eq_endo_add_ker f S, dim_nonneg (S ⊓ SubmoduleModel.Sub.comapEnd f ⊥)]

theorem dim_endoMap_sub_le (f : M.toSubmoduleModel.endomorphismAlgebra) {S T : M.Sub ι} (h : T ≤ S) :
    size2 (M := M) (S.mapEnd f) - size2 (M := M) (T.mapEnd f) ≤ size2 S - size2 T := by
  linarith [dim_eq_endo_add_ker f S, dim_eq_endo_add_ker f T,
    dim_strictMono.monotone (inf_le_inf_right (SubmoduleModel.Sub.comapEnd f ⊥) h)]

theorem endoMap_iSup {J : Sort*} (f : M.toSubmoduleModel.endomorphismAlgebra) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).mapEnd f = ⨆ j, (A j).mapEnd f :=
  (SubmoduleModel.Sub.gc_mapEnd_comapEnd f).l_iSup

theorem dim_sup_le_add (A B : M.Sub ι) : size2 (A ⊔ B) ≤ size2 A + size2 B := by
  linarith [dim_sup_add_dim_inf A B, dim_nonneg (A ⊓ B)]

theorem dim_add_eq_mass_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) : size2 A + size2 B = M.mass2 := by
  have := dim_sup_add_dim_inf A B
  rw [h.sup_eq_top, h.inf_eq_bot, dim_bot, add_zero] at this
  exact this.symm

theorem le_of_eventually_le_sup_dim_tendsto {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => size2 (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  have hle : size2 (A ⊔ B) ≤ size2 B := ge_of_tendsto (by simpa using hT.const_add (size2 B)) (h.mono
    fun n hn => (dim_strictMono.monotone (sup_le hn le_sup_left)).trans (dim_sup_le_add B (T n)))
  exact sup_eq_right.1
    (by_contra fun hNe => not_le.2 (dim_strictMono (le_sup_right.lt_of_ne' hNe)) hle)
end FiniteRankModel

end AuxiliaryTheory
