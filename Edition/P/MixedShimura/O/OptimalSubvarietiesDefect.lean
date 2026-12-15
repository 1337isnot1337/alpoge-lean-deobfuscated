/- Reading edition
Defines finiteness and intersection statements for optimal subvarieties, proves
monotonicity of dimension, defect formulas and existence of optimal subvarieties with
smaller defect, then derives these statements from the Zilber–Pink hypothesis.
-/

import P.MixedShimura.O.OptimalAndAtypicalSubvarietyFramework

set_option autoImplicit false
namespace MixedShimura2
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet2 : Set A → Prop)

def FiniteCofinalSpecialSubvarieties : Prop := ∀ V, Subvariety2 X 𝓕 V → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, SpecialSet2 Q ∧ Q ⊆ V) ∧
  ∀ S, SpecialSet2 S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q
def AtypicalIntersectionCovering : Prop := ∀ V S, Subvariety2 X 𝓕 V → IsLeast {S | SpecialSet2 S ∧ V ⊆ S} S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
  (∀ Q ∈ 𝒬, Subvariety2 X 𝓕 Q ∧ Q ⊂ V) ∧ ∀ T, SpecialSet2 T → dim X 𝓕 T + dim X 𝓕 V < dim X 𝓕 S → V ∩ T ⊆ ⋃₀ 𝒬

variable {X 𝓕 SpecialSet2} {R : A → A → Prop} {N : ℕ}
theorem Closed2.sub2 {W : Set A} (h : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem mem_upper_bounds_chains (hb : IsGreatest (chains2 X 𝓕 X) N) (W : Set A) : N ∈ upperBounds (chains2 X 𝓕 W) :=
  fun _ ⟨c, a, b⟩ => hb.2 ⟨c, a, fun i => ⟨(b i).1, (b i).1.1.sub2⟩⟩
theorem dim_mono2 (hb : IsGreatest (chains2 X 𝓕 X) N) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le' fun _ ⟨c, a, b⟩ => le_csSup ⟨N, mem_upper_bounds_chains hb W'⟩ ⟨c, a, fun i => ⟨(b i).1, (b i).2.trans h⟩⟩
theorem dim_lt_of_ssubset (hb : IsGreatest (chains2 X 𝓕 X) N) {W W' : Set A} (hW : Subvariety2 X 𝓕 W) (hW' : Subvariety2 X 𝓕 W')
    (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' := by
  obtain ⟨c, a, b⟩ : dim X 𝓕 W ∈ chains2 X 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, fun i j e => absurd e (by omega), fun _ => ⟨hW, subset_rfl⟩⟩ ⟨N, mem_upper_bounds_chains hb W⟩
  refine le_csSup ⟨N, mem_upper_bounds_chains hb W'⟩ ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (b _).2.trans_ssubset h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a i.castSucc_lt_succ
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hW'
    · simpa using ⟨(b i).1, (b i).2.trans h.subset⟩
theorem defect_eq_dim_sub_dim_of_least (hb : IsGreatest (chains2 X 𝓕 X) N) {W S : Set A} (h : IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S) :
    sectionMassDefect X 𝓕 SpecialSet2 W = dim X 𝓕 S - dim X 𝓕 W := by
  have : IsLeast {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} (dim X 𝓕 S) :=
    ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun n ⟨T, a, b, c⟩ => c ▸ dim_mono2 hb (h.2 ⟨a, b⟩)⟩
  rw [sectionMassDefect, this.csInf_eq]
theorem exists_optimal_with_defect_le (hb : IsGreatest (chains2 X 𝓕 X) N) {V P : Set A} (hP : Subvariety2 X 𝓕 P) (h : P ⊆ V) :
    ∃ W, Optimal2 X 𝓕 SpecialSet2 V W ∧ P ⊆ W ∧ sectionMassDefect X 𝓕 SpecialSet2 W ≤ sectionMassDefect X 𝓕 SpecialSet2 P := by
  have hBdd : BddAbove (dim X 𝓕 '' {W | Subvariety2 X 𝓕 W ∧ W ⊆ V ∧ P ⊆ W ∧ sectionMassDefect X 𝓕 SpecialSet2 W ≤ sectionMassDefect X 𝓕 SpecialSet2 P}) :=
    ⟨N, by rintro _ ⟨W, -, rfl⟩; exact csSup_le' (mem_upper_bounds_chains hb W)⟩
  obtain ⟨W, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨P, by exact ⟨hP, h, subset_rfl, le_rfl⟩⟩) hBdd
  refine ⟨W, ⟨a, b, fun W' x y z => not_le.1 fun hn => ?_⟩, c, d⟩
  exact absurd (le_csSup hBdd ⟨W', ⟨x, z, c.trans y.subset, hn.trans d⟩, rfl⟩) (e ▸ not_le.2 (dim_lt_of_ssubset hb a x y))

theorem ZilberPinkHolds2.finite_cofinal_special_subvarieties (h : ZilberPinkHolds2 X 𝓕 SpecialSet2 R N) : FiniteCofinalSpecialSubvarieties X 𝓕 SpecialSet2 := by
  obtain ⟨⟨-, -, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V hV => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | Optimal2 X 𝓕 SpecialSet2 V W ∧ SpecialSet2 W} ⊆ _),
    fun Q a => ⟨a.2, a.1.2.1⟩, fun S a b => ?_⟩
  obtain ⟨W, hWidthBound, periodVector3, cube_apply_eq_zero⟩ := exists_optimal_with_defect_le (SpecialSet2 := SpecialSet2) hb (h1 S a) b
  obtain ⟨T, hT⟩ := h2 W hWidthBound.1
  rw [defect_eq_dim_sub_dim_of_least hb hT, defect_eq_dim_sub_dim_of_least hb (S := S) ⟨⟨a, subset_rfl⟩, fun _ x => x.2⟩] at cube_apply_eq_zero
  refine ⟨W, ⟨hWidthBound, ?_⟩, periodVector3⟩
  by_cases e : W = T
  · exact e ▸ hT.1.1
  · have := dim_lt_of_ssubset hb hWidthBound.1 (h1 T hT.1.1) (hT.1.2.ssubset_of_ne e)
    omega
theorem ZilberPinkHolds2.optimal_finiteness_of_reflexive (h : ZilberPinkHolds2 X 𝓕 SpecialSet2 R N) (hR : ∀ p ∈ X, R p p) : AtypicalIntersectionCovering X 𝓕 SpecialSet2 := by
  obtain ⟨⟨h0, hc, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V S hV hS => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | Optimal2 X 𝓕 SpecialSet2 V W ∧ W ≠ V} ⊆ _),
    fun Q a => ⟨a.1.1, a.1.2.1.ssubset_of_ne a.2⟩, fun T a b p hp => ?_⟩
  have sub : ∀ W, Closed2 X 𝓕 W → p ∈ W → hull2 R {p} ⊆ W := fun W x y q ⟨p', hpEq, hRel⟩ => hc W x ▸ ⟨p', hpEq ▸ y, hRel⟩
  have hP := h0 p (hV.1.sub2 hp.1)
  obtain ⟨W, hWidthBound, periodVector3, cube_apply_eq_zero⟩ := exists_optimal_with_defect_le (SpecialSet2 := SpecialSet2) hb hP (sub V hV.1 hp.1)
  obtain ⟨T', hT⟩ := h2 _ hP
  have := dim_mono2 hb (hT.2 ⟨a, sub T (h1 T a).1 hp.2⟩)
  refine ⟨W, ⟨hWidthBound, fun e => ?_⟩, periodVector3 ⟨p, rfl, hR p (hV.1.sub2 hp.1)⟩⟩
  rw [e, defect_eq_dim_sub_dim_of_least hb hS, defect_eq_dim_sub_dim_of_least hb hT] at cube_apply_eq_zero
  omega
end MixedShimura2
