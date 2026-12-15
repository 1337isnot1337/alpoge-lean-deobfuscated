/- Reading edition
Separates even and odd coordinate indices, builds a shear renaming adding each odd
coordinate to its even partner via a nilpotent linear map, and gives an involutive
reflection swapping paired coordinates.
-/

module

public import P.AuxiliaryBounds.E.EvenOddShearGrowthClosure

import P.Auxiliary.A.AgreementSetoidsAndRenamings

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (renaming_of_involutive_permutation same_law_of_nondegenerate)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (linear_form_dependsOn_initial permuteIndex permuteSample rho_renaming_of_finite_support)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter

open scoped BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

variable {q : ℕ} {Γ Δ : Type}

private theorem coord_eq_iff_digit_eq {hq : 2 ≤ q} {l : ℕ} {ω ω' : SampleDomain} :
    coord2 q l ω = coord2 q l ω' ↔ ω (digitIndex q l) = ω' (digitIndex q l) := by
  have lt : ∀ ω : SampleDomain, (ω (digitIndex q l) : ℕ) < q := fun ω =>
    (ω (digitIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)
  rw [coord2, coord2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt
      (lt ω'), Fin.val_inj]

theorem rename_mul (g g' : RenamingGroup) (Z : SampleDomain → Γ) : rename2 (g * g') Z = rename2 g (rename2 g' Z) := rfl

theorem digitIndex_injective_iff {a b : ℕ} : digitIndex q a = digitIndex q b ↔ a = b := ⟨congrArg Prod.snd, congrArg _⟩

theorem even_embedding_ne_odd_embedding (a b : ℕ) : evenEmbedding a ≠ oddEmbedding b := by change 2 * a ≠ 2 * b + 1; omega

theorem mem_initial_coord_set_iff {ι : ℕ ↪ ℕ} {d : ℕ} {n : CoordSlot} :
    n ∈ initialCoordSet q ι d ↔ ∃ l < d, digitIndex q (ι l) = n := by
  simp [initialCoordSet, Finset.mem_image, Finset.mem_range]

theorem odd_digit_index_not_mem_even_initial_coords (d l : ℕ) : digitIndex q (oddEmbedding l) ∉ initialCoordSet q evenEmbedding d := fun h => by
  obtain ⟨m, -, e⟩ := mem_initial_coord_set_iff.1 h; exact even_embedding_ne_odd_embedding m l (digitIndex_injective_iff.1 e)

private theorem even_digit_index_not_mem_odd_initial_coords (d l : ℕ) : digitIndex q (evenEmbedding l) ∉ initialCoordSet q oddEmbedding d := fun h => by
  obtain ⟨m, -, e⟩ := mem_initial_coord_set_iff.1 h; exact even_embedding_ne_odd_embedding l m (digitIndex_injective_iff.1 e).symm

theorem disjoint_initialCoordSet {ι : ℕ ↪ ℕ} {I : Finset CoordSlot} (h : ∀ l, digitIndex q (ι l) ∉ I) (d : ℕ) :
    Disjoint I (initialCoordSet q ι d) :=
  Finset.disjoint_right.2 fun _ hn => by obtain ⟨l, -, rfl⟩ := mem_initial_coord_set_iff.1 hn; exact h l

theorem disjoint_even_odd_initial_coords (d d' : ℕ) : Disjoint (initialCoordSet q evenEmbedding d) (initialCoordSet q oddEmbedding d') :=
  disjoint_initialCoordSet (fun l => odd_digit_index_not_mem_even_initial_coords d l) d'

theorem coord_depends_on_of_digit_index_mem {I : Finset CoordSlot} {l : ℕ} (h : digitIndex q l ∈ I) : DependsOn (coord2 q l)
    (I : Set CoordSlot) :=
  fun _ _ e => by simp only [coord2, e _ h]

theorem renaming_ext_of_coord_eq (hq : 2 ≤ q) {g g' : RenamingGroup} {I : Finset CoordSlot} (hg : Renaming g.1 I)
    (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, digitIndex q l = n ∧ rename2 g (coord2 q l) = rename2 g' (coord2 q l)) : g = g' := by
  have off : ∀ {k : RenamingGroup}, Renaming k.1 I → ∀ ω, ∀ n ∉ I, k.1.symm ω n = ω n :=
    fun {k} hk ω n hn =>
    congrFun (Renaming.rename_eq_of_disjoint hk (Finset.disjoint_singleton_right.2 hn) (Z := fun ω : SampleDomain => ω n)
      (fun x y hxy => hxy n (by simp))) ω
  have e : g.1.symm = g'.1.symm := by
    refine Equiv.ext fun ω => funext fun n => ?_
    by_cases hn : n ∈ I
    · obtain ⟨l, rfl, hl⟩ := h n hn
      exact (coord_eq_iff_digit_eq (hq := hq)).1 (congrFun hl ω)
    · rw [off hg ω n hn, off hg' ω n hn]
  exact Subtype.ext (by simpa using congrArg Equiv.symm e)

theorem rename_triple_form_eq_sum {ι : ℕ ↪ ℕ} {g : RenamingGroup} {a : ℕ →₀ ZMod q} {f : ℕ → SampleDomain → ZMod q}
    (h : ∀ l ∈ a.support, rename2 g (coord2 q (ι l)) = f l) :
    rename2 g (tripleForm q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => show (a.sum fun l c => c * coord2 q (ι l) (g.1.symm ω)) = _ from
    Finsupp.sum_congr fun l hl => by rw [← h l hl]; rfl

theorem nondegenerate_pair_swap [Fintype Γ] [Fintype Δ] {A : SampleDomain → Γ} {B : SampleDomain → Δ}
    (h : Uniform2 (pair2 A B)) : Uniform2 (pair2 B A) :=
  Locality.nondegenerate_comp_equiv h (Equiv.prodComm Γ Δ)

theorem nondegenerate_update_unimodular [Fintype Γ] [AddCommGroup Γ] {A B : SampleDomain → Γ} (h : Uniform2 (pair2 A B)) :
    Uniform2 (pair2 (fun ω => A ω + B ω) B) :=
  Locality.nondegenerate_comp_equiv h
    ⟨fun x => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩

theorem same_law_of_nondegenerate [Fintype Γ] {A B : SampleDomain → Γ} (hA : Uniform2 A) (hB : Uniform2 B) : ApproxEqualJointLaws A B :=
  Locality.same_law_of_nondegenerate hA hB

def both (q : ℕ) (s : Finset ℕ) : Finset CoordSlot :=
  (s.image fun l => digitIndex q (evenEmbedding l)) ∪ s.image fun l => digitIndex q (oddEmbedding l)

theorem mem_both_iff {s : Finset ℕ} {n : CoordSlot} :
    n ∈ both q s ↔ ∃ l ∈ s, digitIndex q (evenEmbedding l) = n ∨ digitIndex q (oddEmbedding l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]

theorem rename_coord_eq_self_of_not_mem {g : RenamingGroup} {I : Finset CoordSlot} (hg : Renaming g.1 I) {l : ℕ}
    (h : digitIndex q l ∉ I) :
    rename2 g (coord2 q l) = coord2 q l :=
  Renaming.rename_eq_of_disjoint hg (Finset.disjoint_singleton_right.2 h)
      (coord_depends_on_of_digit_index_mem (Finset.mem_singleton_self _))

private theorem initial_coord_sets_subset_both (d : ℕ) :
    initialCoordSet q evenEmbedding d ⊆ both q (Finset.range d) ∧ initialCoordSet q oddEmbedding d ⊆ both q (Finset.range d) := by
  constructor <;> intro _ hn <;> obtain ⟨l, hl, rfl⟩ := mem_initial_coord_set_iff.1 hn <;>
    exact mem_both_iff.2 ⟨l, by simpa using hl, by simp⟩

def IsCoordinateShear (q : ℕ) (s : Finset ℕ) (σ : RenamingGroup) : Prop :=
  Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  rename2 σ (coord2 q (evenEmbedding l)) = (fun ω => coord2 q (evenEmbedding l) ω + coord2 q (oddEmbedding l) ω) ∧
    rename2 σ (coord2 q (oddEmbedding l)) = coord2 q (oddEmbedding l)

theorem level_shear_iff_coordinate_shear {p j d : ℕ} {σ : RenamingGroup} :
    IsInitialShear p j d σ ↔ IsCoordinateShear (p ^ (j + 1)) (Finset.range d) σ := by
  have e : initialCoordSet (p ^ (j + 1)) evenEmbedding d ∪ initialCoordSet (p ^ (j + 1)) oddEmbedding d =
      both (p ^ (j + 1)) (Finset.range d) := by
    ext n; simp only [Finset.mem_union, mem_initial_coord_set_iff, mem_both_iff, Finset.mem_range]; grind
  simp only [IsInitialShear, IsCoordinateShear, e, Finset.mem_range]

theorem nondegenerate_even_odd_coord_pair [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    Uniform2 (pair2 (fun ω (l : s) => coord2 q (evenEmbedding l) ω) fun ω (l : s) => coord2 q (oddEmbedding l) ω) := by
  let i : s ⊕ s ↪ ℕ := ⟨Sum.elim (fun l => evenEmbedding l) fun l => oddEmbedding l,
    (evenEmbedding.injective.comp Subtype.val_injective).sumElim (oddEmbedding.injective.comp Subtype.val_injective)
      fun a b => even_embedding_ne_odd_embedding a b⟩
  exact Locality.nondegenerate_comp_equiv (nondegenerate_coord_family hq i) (Equiv.sumArrowEquivProdArrow _ _ _)

private def evenToOdd (q : ℕ) (s : Finset ℕ) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ℕ →₀ ZMod q :=
  ∑ l ∈ s, (Finsupp.lapply (2 * l)).smulRight (Finsupp.single (2 * l + 1) 1)

private theorem even_to_odd_apply {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    evenToOdd q s x = ∑ l ∈ s, x (2 * l) • Finsupp.single (2 * l + 1) (1 : ZMod q) := by
  simp [evenToOdd]

private theorem even_to_odd_twice_eq_zero {s : Finset ℕ} (x : ℕ →₀ ZMod q) : evenToOdd q s (evenToOdd q s x) = 0 := by
  have h : ∀ a b : ℕ, (2 * a + 1 = 2 * b) ↔ False := fun a b => iff_false_intro (by omega)
  simp [even_to_odd_apply, h]

private theorem even_to_odd_single_eq_zero {s : Finset ℕ} {m : ℕ} (h : ∀ l ∈ s, m ≠ 2 * l) :
    evenToOdd q s (Finsupp.single m 1) = 0 := by
  rw [even_to_odd_apply]; exact Finset.sum_eq_zero fun l hl => by simp [h l hl]

private theorem even_to_odd_single_even {s : Finset ℕ} {l : ℕ} (hl : l ∈ s) :
    evenToOdd q s (Finsupp.single (2 * l) 1) = Finsupp.single (2 * l + 1) 1 := by
  rw [even_to_odd_apply,
    Finset.sum_eq_single l (fun b _ hb => by simp [Finsupp.single_apply]; omega) (absurd hl)]
  simp

private def shearEquiv5 (q : ℕ) (s : Finset ℕ) : finitaryLinearGroup (ZMod q) :=
  ⟨LinearEquiv.ofLinearMap (1 + evenToOdd q s) (1 - evenToOdd q s)
    (LinearMap.ext fun x => by simp [even_to_odd_twice_eq_zero]) (LinearMap.ext fun x => by simp [even_to_odd_twice_eq_zero]),
    Filter.eventually_atTop.2 ⟨2 * s.sup id + 1, fun n hn => by
      have h : ∀ l ∈ s, n ≠ 2 * l := fun l hl => by
        have := Finset.le_sup (f := id) hl; simp only [id] at this; omega
      simp [even_to_odd_single_eq_zero h]⟩⟩

private theorem shear_equiv_apply {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    (shearEquiv5 q s).1 x = x + evenToOdd q s x := rfl

theorem exists_coordinate_shear [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, IsCoordinateShear q s σ := by
  let ι := Function.Embedding.refl ℕ
  let g := shearEquiv5 q s
  let T := s.image (fun l => 2 * l) ∪ s.image (fun l => 2 * l + 1)
  have hc : ∀ m, coord2 q m = tripleForm q ι (Finsupp.single m 1) := fun m => (linear_form_single_one ι m).symm
  have hfix : ∀ m ∉ T, g.1 (Finsupp.single m 1) = Finsupp.single m 1 := fun m hm => by
    rw [shear_equiv_apply, even_to_odd_single_eq_zero fun l hl e => hm (by simp [T, e, hl]), add_zero]
  have hsupp : ∀ m ∈ T, (g.1 (Finsupp.single m 1)).support ⊆ T := fun m hm => by
    rcases Finset.mem_union.1 hm with h | h <;> obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    · rw [shear_equiv_apply, even_to_odd_single_even hl]
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
        refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ?_)
      all_goals simp [T, hl]
    · rw [shear_equiv_apply, even_to_odd_single_eq_zero (m := 2 * l + 1) fun l' _ => by omega, add_zero]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)
  have hT : T.image (fun m => digitIndex q (ι m)) ⊆ both q s := by
    simp only [T, Finset.image_union, Finset.image_image]; exact subset_rfl
  refine ⟨rho2 q ι g, Renaming.mono (rho_renaming_of_finite_support ι hq hfix) (Finset.union_subset hT
    ((Finset.image_subset_image (Finset.biUnion_subset.2 hsupp)).trans hT)),
    fun l hl => ⟨?_, ?_⟩⟩
  · rw [hc (evenEmbedding l), rho_apply_linear_form ι hq, show evenEmbedding l = 2 * l from rfl, shear_equiv_apply,
      even_to_odd_single_even hl, linear_form_add,
      linear_form_single_one, linear_form_single_one]
    rfl
  · rw [hc (oddEmbedding l), rho_apply_linear_form ι hq, show oddEmbedding l = 2 * l + 1 from rfl, shear_equiv_apply,
      even_to_odd_single_eq_zero (m := 2 * l + 1) fun l' _ => by omega, add_zero, linear_form_single_one]

namespace IsCoordinateShear

variable {s t : Finset ℕ} {σ σ' : RenamingGroup}

theorem rename_tripleForm_even_eq_add_odd (h : IsCoordinateShear q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    rename2 σ (tripleForm q evenEmbedding a) = fun ω => tripleForm q evenEmbedding a ω + tripleForm q oddEmbedding a ω := by
  funext ω
  simp only [rename2, Function.comp, tripleForm, Finsupp.sum, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).1 ω)

theorem rename_tripleForm_odd_eq (h : IsCoordinateShear q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    rename2 σ (tripleForm q oddEmbedding a) = tripleForm q oddEmbedding a := by
  funext ω
  simp only [rename2, Function.comp, tripleForm, Finsupp.sum]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).2 ω)

end IsCoordinateShear

theorem rename_rho_coord (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : finitaryLinearGroup (ZMod q)) (l : ℕ) :
    rename2 (rho2 q ι g) (coord2 q (ι l)) = tripleForm q ι (g.1 (Finsupp.single l 1)) := by
  rw [← linear_form_single_one ι l, rho_apply_linear_form ι hq]

theorem IsCoordinateShear.commute_even_odd_rho (hq : 2 ≤ q) {d : ℕ} {σ : RenamingGroup} (h : IsCoordinateShear q (Finset.range d) σ)
    {g : finitaryLinearGroup (ZMod q)}
    (hg : finitaryLinearGroup.Support2 g d) : σ * (rho2 q evenEmbedding g * rho2 q oddEmbedding g) = rho2 q evenEmbedding g * rho2 q oddEmbedding g * σ := by
  have hE := rho_renaming_of_supportedOn evenEmbedding hq hg
  have hO := rho_renaming_of_supportedOn oddEmbedding hq hg
  have hOddRenameFixesEven : ∀ l, rename2 (rho2 q oddEmbedding g) (coord2 q (evenEmbedding l)) = coord2 q (evenEmbedding l) :=
    fun l => rename_coord_eq_self_of_not_mem hO (even_digit_index_not_mem_odd_initial_coords d l)
  have hEvenRenameFixesOdd : ∀ l, rename2 (rho2 q evenEmbedding g) (coord2 q (oddEmbedding l)) = coord2 q (oddEmbedding l) :=
    fun l => rename_coord_eq_self_of_not_mem hE (odd_digit_index_not_mem_even_initial_coords d l)
  have hEvenRenameOddImage : ∀ l < d, rename2 (rho2 q evenEmbedding g) (tripleForm q oddEmbedding (g.1 (Finsupp.single l 1))) =
      tripleForm q oddEmbedding (g.1 (Finsupp.single l 1)) := fun l hl =>
    Renaming.rename_eq_of_disjoint hE (disjoint_even_odd_initial_coords d d) (linear_form_dependsOn_initial oddEmbedding (hg.2 l hl))
  have sub := initial_coord_sets_subset_both (q := q) d
  have hEvenOddMul := Renaming.mul (hE.mono sub.1) (hO.mono sub.2)
  refine renaming_ext_of_coord_eq hq (Renaming.mul h.1 hEvenOddMul) (Renaming.mul hEvenOddMul h.1) fun n hn => ?_
  obtain ⟨l, hl, rfl | rfl⟩ := mem_both_iff.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [rename_mul] <;>
    have hl' := Finset.mem_range.1 hl
  · have vadd : ∀ (k : RenamingGroup) (Z Z' : SampleDomain → ZMod q),
        rename2 k (fun ω => Z ω + Z' ω) = fun ω => rename2 k Z ω + rename2 k Z' ω :=
      fun _ _ _ => rfl
    rw [hOddRenameFixesEven, rename_rho_coord hq, h.rename_tripleForm_even_eq_add_odd (hg.2 l hl'), (h.2 l hl).1, vadd, vadd, hOddRenameFixesEven, rename_rho_coord
        hq, rename_rho_coord hq,
      hEvenRenameOddImage l hl']
  · rw [rename_rho_coord hq, hEvenRenameOddImage l hl', h.rename_tripleForm_odd_eq (hg.2 l hl'), (h.2 l hl).2, rename_rho_coord hq,
      hEvenRenameOddImage l hl']

def reflect2 (q d : ℕ) (n : CoordSlot) : CoordSlot :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n

theorem reflect_even_digit_index {d l : ℕ} (h : l < d) : reflect2 q d (digitIndex q (evenEmbedding l)) = digitIndex q (oddEmbedding l) := by
  simp only [reflect2, digitIndex, show evenEmbedding l = 2 * l from rfl, show oddEmbedding l = 2 * l + 1 from rfl]
  simp [show 2 * l < 2 * d by omega]; rfl

theorem reflect_odd_digit_index {d l : ℕ} (h : l < d) : reflect2 q d (digitIndex q (oddEmbedding l)) = digitIndex q (evenEmbedding l) := by
  simp only [reflect2, digitIndex, show evenEmbedding l = 2 * l from rfl, show oddEmbedding l = 2 * l + 1 from rfl]
  simp [show 2 * l + 1 < 2 * d by omega, show (2 * l + 1) % 2 = 1 by omega]; rfl

theorem reflect_fst (d : ℕ) (n : CoordSlot) : (reflect2 q d n).1 = n.1 := by
  unfold reflect2
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d <;> simp [h]

theorem reflect_eq_self_of_not_mem_both {d : ℕ} {n : CoordSlot} (h : n ∉ both q (Finset.range d)) :
    reflect2 q d n = n := by
  obtain ⟨a, b⟩ := n
  refine if_neg fun hab => h (mem_both_iff.2 ?_)
  obtain ⟨ha, hb⟩ : a = q - 2 ∧ b < 2 * d := hab
  subst ha
  refine ⟨b / 2, Finset.mem_range.2 (by omega), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one b with e | e
  exacts [.inl (Prod.ext rfl (show 2 * (b / 2) = b by omega)),
    .inr (Prod.ext rfl (show 2 * (b / 2) + 1 = b by omega))]

theorem reflect_involutive (q d : ℕ) : Function.Involutive (reflect2 q d) := by
  rintro ⟨a, b⟩
  by_cases h1 : a = q - 2
  · by_cases h2 : b < 2 * d
    · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have : b + 1 < 2 * d := by omega
        have : (b + 1) % 2 = 1 := by omega
        simp [reflect2, h1, h2, hb, *]; rfl
      · have : b - 1 < 2 * d := by omega
        have : (b - 1) % 2 = 0 := by omega
        have : b - 1 + 1 = b := by omega
        simp [reflect2, h1, h2, hb, *]; rfl
    · simp [reflect2, h2]; rfl
  · simp [reflect2, h1]; rfl

theorem exists_even_odd_intertwining_renaming (hq : 2 ≤ q) (d : ℕ) : ∃ τ : RenamingGroup,
    (∀ g : finitaryLinearGroup (ZMod q), finitaryLinearGroup.Support2 g d → τ * rho2 q evenEmbedding g = rho2 q oddEmbedding g * τ) ∧ ∀ l < d,
      (agreeOn {digitIndex q (evenEmbedding l)}).move τ.1 = agreeOn {digitIndex q (oddEmbedding l)} ∧
        (agreeOff {digitIndex q (evenEmbedding l)}).move τ.1 = agreeOff {digitIndex q (oddEmbedding l)} := by
  let t : ℕ → Equiv.Perm ℕ := fun k =>
    Function.Involutive.toPerm (fun m => (reflect2 q d (k, m)).2) fun m => by
    change (reflect2 q d (k, (reflect2 q d (k, m)).2)).2 = m
    rw [show ((k, (reflect2 q d (k, m)).2) : CoordSlot) = reflect2 q d (k, m) from Prod.ext
        (reflect_fst (q := q) d (k, m)).symm rfl]
    exact congrArg Prod.snd (reflect_involutive q d ((k, m) : CoordSlot))
  have ht : permuteIndex t = reflect2 q d := funext fun n => Prod.ext (reflect_fst (q := q) d n).symm rfl
  have inv : ∀ n, permuteIndex t (permuteIndex t n) = n := fun n => by rw [ht]; exact reflect_involutive q d n
  have hτ : Renaming (permuteSample t) (both q (Finset.range d)) :=
    Locality.renaming_of_involutive_permutation inv fun n hn => ht ▸ reflect_eq_self_of_not_mem_both hn
  let τ : RenamingGroup := ⟨permuteSample t, _, hτ⟩
  have hc : ∀ m, rename2 τ (coord2 q m) = coord2 q (reflect2 q d (digitIndex q m)).2 := fun m => rfl
  have hTauEvenToOdd : ∀ l < d, rename2 τ (coord2 q (evenEmbedding l)) = coord2 q (oddEmbedding l) := fun l hl => by
    rw [hc, reflect_even_digit_index hl]; rfl
  have hTauOddToEven : ∀ l < d, rename2 τ (coord2 q (oddEmbedding l)) = coord2 q (evenEmbedding l) := fun l hl => by
    rw [hc, reflect_odd_digit_index hl]; rfl
  refine ⟨τ, fun g hg => ?_, fun l hl => ⟨?_, ?_⟩⟩
  · have hE := rho_renaming_of_supportedOn evenEmbedding hq hg
    have hO := rho_renaming_of_supportedOn oddEmbedding hq hg
    have sub := initial_coord_sets_subset_both (q := q) d
    refine renaming_ext_of_coord_eq hq (Renaming.mul hτ (hE.mono sub.1)) (Renaming.mul (hO.mono sub.2) hτ)
      fun n hn => ?_
    obtain ⟨l, hl, rfl | rfl⟩ := mem_both_iff.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [rename_mul] <;>
      have hl' := Finset.mem_range.1 hl
    · rw [hTauEvenToOdd l hl', rename_rho_coord hq, rename_rho_coord hq,
        rename_triple_form_eq_sum fun m hm => hTauEvenToOdd m (Finset.mem_range.1 (hg.2 l hl' hm))]
      rfl
    · rw [hTauOddToEven l hl', rename_coord_eq_self_of_not_mem hE (odd_digit_index_not_mem_even_initial_coords d l), hTauOddToEven l hl',
        rename_coord_eq_self_of_not_mem hO (even_digit_index_not_mem_odd_initial_coords d l)]
  · ext a b
    simp only [PartitionPathRenaming.move_iff, PartitionPathRenaming.agree_on_iff, Finset.mem_singleton, forall_eq]
    have key : ∀ {x y : CoordSlot}, x = y → (a x = b x ↔ a y = b y) := by rintro x y rfl; rfl
    exact key (show permuteIndex t (digitIndex q (evenEmbedding l)) = digitIndex q (oddEmbedding l) by rw [ht, reflect_even_digit_index hl])
  · ext a b
    simp only [PartitionPathRenaming.move_iff, PartitionPathRenaming.agree_off_iff, Finset.mem_singleton]
    have e : ∀ n, permuteIndex t n = digitIndex q (evenEmbedding l) ↔ n = digitIndex q (oddEmbedding l) := fun n =>
      ⟨fun h' => (inv n).symm.trans (by rw [show permuteIndex t n = _ from h', ht, reflect_even_digit_index hl]),
        fun h' => by rw [show n = _ from h', ht, reflect_odd_digit_index hl]⟩
    constructor
    · intro H n hn
      have := H (permuteIndex t n) fun h' => hn ((e n).1 h')
      have key : ∀ {x y : CoordSlot}, x = y → (a x = b x → a y = b y) := by
        rintro x y rfl; exact id
      exact key (inv n) this
    · intro H n hn
      exact H _ fun h' =>
        hn ((inv n).symm.trans (by rw [show permuteIndex t n = _ from h', ht, reflect_odd_digit_index hl]))

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
