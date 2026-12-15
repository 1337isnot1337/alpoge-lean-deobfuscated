/- Reading edition
Equips subspaces with the extended metric given by the symmetrized relation, proving
continuity of maps, meets, joins and block sums, compatibility with limits, closedness of
the order, and completeness.
-/

module

public import P.Auxiliary.A.AsymptoticRelationalDefect

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteCoordinates
variable {R : Type} [CommRing R] {M : StrictMeasuredSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem valDist_triangle (A B C : M.toSubmoduleModel.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (M.rel_triangle _ _ _) (M.rel_triangle _ _ _)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

theorem eq_of_valDist_eq_zero {A B : M.toSubmoduleModel.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B := by
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  exact le_antisymm (M.strict h1) (M.strict h2)

scoped instance submoduleEMetricSpace : EMetricSpace (M.toSubmoduleModel.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by simp [M.rel_eq_zero_of_le le_rfl]
  edist_comm A B := add_comm _ _
  edist_triangle := valDist_triangle
  eq_of_edist_eq_zero := eq_of_valDist_eq_zero

theorem edist_eq_rel_add_rel (A B : M.toSubmoduleModel.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem rel_le_edist (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ edist A B := le_self_add

theorem rel_le_edist_swap (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_rel_add_rel {α : Type*} {l : Filter α} {A : α → M.toSubmoduleModel.Sub ι} {B : M.toSubmoduleModel.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  _root_.tendsto_iff_edist_tendsto_0

theorem continuous_rel : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => M.rel p.1 p.2 := by
  refine _root_.continuous_of_le_add_edist 2 (by norm_num) fun p q => ?_
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.rel_triangle _ q.1 _).trans (by gcongr; exact M.rel_triangle _ _ _)
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) := by
        gcongr
        exacts [(rel_le_edist _ _).trans h1, (rel_le_edist_swap _ _).trans h2]
    _ = M.rel q.1 q.2 + 2 * edist p q := by ring

theorem continuous_of_rel_le {f : M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B => add_le_add (h A B) (h B A)).continuous

theorem continuous_of_rel_le_add {μ : Type} [Fintype μ]
    {f : M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub κ → M.toSubmoduleModel.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub κ => f p.1 p.2 := by
  refine (show LipschitzWith 2 _ from fun p q => ?_).continuous
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
        rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, edist_eq_rel_add_rel]
        calc _ ≤ M.rel p.1 q.1 + M.rel p.2 q.2 + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
              add_le_add (h _ _ _ _) (h _ _ _ _)
          _ = _ := by ring
    _ ≤ edist p q + edist p q := add_le_add h1 h2
    _ = (2 : NNReal) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

theorem continuous_map2 (t : Matrix κ ι R) : Continuous (SubmoduleModel.Sub.map (M := M.toSubmoduleModel) t) :=
  continuous_of_rel_le fun A B => M.rel_map_le t A B

theorem continuous_comap (t : Matrix κ ι R) : Continuous (SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) t) :=
  continuous_of_rel_le fun A B => M.rel_comap_le t A B

theorem continuous_inf : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => p.1 ⊓ p.2 :=
  continuous_of_rel_le_add (f := fun A B => A ⊓ B) fun _ _ _ _ => M.rel_inf_le_add _ _ _ _

theorem continuous_sup : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => p.1 ⊔ p.2 :=
  continuous_of_rel_le_add (f := fun A B => A ⊔ B) fun _ _ _ _ => M.rel_sup_le_add _ _ _ _

theorem continuous_block_sum : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub κ => p.1.blockSum p.2 :=
  continuous_of_rel_le_add (f := fun A B => A.blockSum B) fun _ _ _ _ => (M.rel_blockSum _ _ _ _).le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubmoduleModel.Sub ι} {S S' : M.toSubmoduleModel.Sub ι}
  {B : α → M.toSubmoduleModel.Sub κ} {T : M.toSubmoduleModel.Sub κ}

theorem tendsto_rel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_rel.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_map2 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_map2 t).tendsto S).comp h

theorem tendsto_comap2 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).comap2 t) l (𝓝 (T.comap2 t)) :=
  ((continuous_comap t).tendsto T).comp h

theorem tendsto_val_inf_apply (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  (continuous_inf.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_block_sum (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).blockSum (B x)) l (𝓝 (S.blockSum T)) :=
  by
    have hc := ((continuous_block_sum (M := M) (ι := ι) (κ := κ)).tendsto (S, T)).comp
      (h.prodMk_nhds h')
    simp only [Function.comp_def] at hc
    exact hc
end Tendsto

theorem isClosed_le2 : IsClosed {p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι | p.1 ≤ p.2} := by
  have h : ∀ p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι, p.1 ≤ p.2 ↔ M.rel p.1 p.2 = 0 :=
    fun p => ⟨M.rel_eq_zero_of_le, M.strict⟩
  simp_rw [h]
  exact isClosed_eq continuous_rel continuous_const

private theorem cauchy_seq_tendsto {u : ℕ → M.toSubmoduleModel.Sub ι} (hu : CauchySeq u) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  obtain ⟨E, hE⟩ := M.complete.exists_limit_of_cauchy u fun ε hε => by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn => (rel_le_edist _ _).trans (hN m hm n hn).le⟩
  exact ⟨E, tendsto_iff_rel_add_rel.2 hE⟩

theorem exists_limit_of_edist_sum_ne_top (u : ℕ → M.toSubmoduleModel.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) :=
  cauchy_seq_tendsto (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) h)

scoped instance submoduleCompleteSpace : CompleteSpace (M.toSubmoduleModel.Sub ι) :=
  EMetric.complete_of_cauchySeq_tendsto fun _ hu => cauchy_seq_tendsto hu
end FiniteCoordinates

end AuxiliaryTheory
