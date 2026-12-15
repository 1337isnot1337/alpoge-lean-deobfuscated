/- Reading edition
Characterizes closed sets via separating functions, relates the descending chain condition
to well-foundedness, and transfers Noetherian, general position, and optimality properties
across finite index subgroups.
-/

import P.SpecialSubvarieties.S.SaturationUnderGroupActions
set_option autoImplicit false
namespace Siegel4.FiniteIndexZilberPink
open Set Siegel2.F
variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

theorem closed_iff2 {W : Set A} : Closed2 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨_, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun _ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun z => c ⟨f, t hf, z, fun _ u => (e.subset u).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ h => h.1, Subset.antisymm (fun x u => ⟨h1 u, fun _ h => h.2 x u⟩)
    fun x u => by_contra fun n => let ⟨f, b1, b2, first_index_card_le_two_pow_T⟩ := h2 x u.1 n; b2 (u.2 f ⟨b1, first_index_card_le_two_pow_T⟩)⟩⟩
theorem closed_sInter {ι : Type} {I : Set ι} {W : ι → Set A} (h : ∀ i ∈ I, Closed2 X 𝓕 (W i)) :
    Closed2 X 𝓕 {x ∈ X | ∀ i ∈ I, x ∈ W i} := closed_iff2.2 ⟨fun _ u => u.1, fun x u n => by
  obtain ⟨i, hi, b⟩ : ∃ i ∈ I, x ∉ W i := by_contra fun c => n ⟨u, fun i hi => by_contra fun z => c ⟨i, hi, z⟩⟩
  obtain ⟨f, b1, b2, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 (h i hi)).2 x u b
  exact ⟨f, b1, b2, fun σ v => first_index_card_le_two_pow_T σ (v.2 i hi)⟩⟩
def DescendingChainClosed (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
def GeneralPosition2 (X : Set A) (𝓕 : Set (A → ℂ)) : Prop := ∀ V, Subvariety2 X 𝓕 V → ∀ 𝒵 : Set (Set A), 𝒵.Countable →
  (∀ Z ∈ 𝒵, Closed2 X 𝓕 Z) → V ⊆ ⋃₀ 𝒵 → ∃ Z ∈ 𝒵, V ⊆ Z
theorem descendingChain_iff_wellFoundedLT : DescendingChainClosed X 𝓕 ↔ WellFoundedLT {W // Closed2 X 𝓕 W} := by
  refine ⟨fun h => WellFounded.wellFounded_iff_has_min.2 fun s hs => ?_, fun h 𝒞 ⟨Y, hY⟩ hc => ?_⟩
  · obtain ⟨_, ⟨Y, hY, rfl⟩, m⟩ := h (Subtype.val '' s) (hs.image _) (forall_mem_image.2 fun Y _ => Y.2)
    exact ⟨Y, hY, fun Z hDataZ l => l.not_ge (m ⟨Z, hDataZ, rfl⟩ l.le)⟩
  · obtain ⟨Z, hDataZ, m⟩ := WellFounded.has_min h {Z | Z.1 ∈ 𝒞} ⟨⟨Y, hc Y hY⟩, hY⟩
    exact ⟨Z.1, hDataZ, fun W hW l => by_contra fun n => m ⟨W, hc W hW⟩ hW (lt_of_le_not_ge l n)⟩

structure PeriodRepresentation (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ)) : Prop where
  act : isActionOn a ⊤ X
  fin : Λ.FiniteIndex
  empty : Closed2 X 𝓕 ∅
  union : ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → Closed2 X 𝓕 (Y ∪ Z)
  mv : ∀ W, Closed2 X 𝓕 W → ∀ γ, Closed2 X 𝓕 (a γ '' W)
  inv : ∀ W, Closed2 X 𝓕 W → ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W
  cl : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a ⊤ W = W

variable (c : PeriodRepresentation a Λ X 𝓕 𝓕') {W : Set A}
include c
theorem PeriodRepresentation.mul (δ γ : G) (h : W ⊆ X) : a (δ * γ) '' W = a δ '' (a γ '' W) := by
  rw [image_image]
  exact image_congr fun x u => ((c.act x (h u)).2 γ trivial).2 δ trivial
theorem PeriodRepresentation.outputMatrix (h : Closed2 X 𝓕 W) (γ : G) : a (γ : G ⧸ Λ).out '' W = a γ '' W := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  have w := subset_of_closed3 h
  rw [hs, c.mul _ _ w]
  exact congrArg _ (Subset.antisymm (image_subset_iff.2 (c.inv W h s s.2)) fun x u =>
    image_mono (image_subset_iff.2 (c.inv W h _ (inv_mem s.2))) ((image_image_inv c.act trivial w).superset u))
theorem PeriodRepresentation.finite_top : FiniteOrbitClosed a ⊤ X 𝓕 := fun W h =>
  have := c.fin
  ⟨(finite_range fun q : G ⧸ Λ => a q.out '' W).subset fun _ ⟨γ, _, e⟩ => ⟨γ, (c.outputMatrix h γ).trans e.symm⟩,
    fun γ _ => c.mv W h γ⟩
theorem PeriodRepresentation.hom_isSaturated (h : Closed2 X 𝓕 W) : Closed2 X 𝓕' (hom_isSaturated a ⊤ W) := by
  refine (c.cl _).2 ⟨?_, orbit_orbit_of_le c.act (subset_of_closed3 h)⟩
  have k : ∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → Closed2 X 𝓕 (⋃₀ 𝒞) := fun 𝒞 f => by
    induction 𝒞, f using Set.Finite.induction_on with
    | empty => exact fun _ => sUnion_empty.symm ▸ c.empty
    | insert _ _ ih =>
      exact fun u => sUnion_insert _ _ ▸ c.union _ _ (forall_mem_insert.1 u).1 (ih (forall_mem_insert.1 u).2)
  rw [saturate_eq_sUnion]
  exact k _ (c.finite_top W h).1 fun _ ⟨γ, _, e⟩ => e ▸ c.mv W h γ
theorem PeriodRepresentation.descendingChain_of_finite_index (h : DescendingChainClosed X 𝓕') : DescendingChainClosed X 𝓕 := by
  have := c.fin
  have := descendingChain_iff_wellFoundedLT.1 h
  let Φ : {W // Closed2 X 𝓕 W} → Set (G ⧸ Λ) → {W // Closed2 X 𝓕' W} := fun W I =>
    ⟨_, c.hom_isSaturated (closed_sInter (I := I) fun q _ => c.mv W.1 W.2 q.out)⟩
  have m : Monotone Φ := fun W W' l I => saturate_mono fun x u => ⟨u.1, fun q hq => image_mono l (u.2 q hq)⟩
  refine descendingChain_iff_wellFoundedLT.2 (StrictMono.wellFoundedLT (f := Φ) fun W W' l => lt_of_le_not_ge (m l.le) fun e => l.not_ge fun x hx => ?_)
  have w := subset_of_closed3 W.2
  have w' := subset_of_closed3 W'.2
  obtain ⟨δ, -, y, ⟨-, hy⟩, rfl⟩ := e {q | x ∈ a q.out '' W'.1} (subset_saturate c.act (fun _ u => u.1) ⟨w' hx, fun _ u => u⟩)
  have one : ∀ V : {W // Closed2 X 𝓕 W}, a ((1 : G) : G ⧸ Λ).out '' V.1 = V.1 := fun V =>
    (c.outputMatrix V.2 1).trans ((image_congr fun x u => (c.act x (subset_of_closed3 V.2 u)).1).trans (image_id' _))
  have k : {q : G ⧸ Λ | a δ y ∈ a q.out '' W.1} = {q | a δ y ∈ a q.out '' W'.1} :=
    eq_of_subset_of_ncard_le (fun q u => image_mono l.le u) (ncard_le_ncard_of_injOn (δ • ·) (fun q hq => by
      have := c.outputMatrix W.2 (δ * q.out)
      rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_eq_mul, c.mul _ _ w] at this
      exact this.superset ⟨y, hy q hq, rfl⟩) (MulAction.injective δ).injOn)
  exact (one W).subset (k.superset ((one W').superset hx))
theorem PeriodRepresentation.strict (h : DescendingChainClosed X 𝓕) {Y Z : Set A} (hY : Closed2 X 𝓕 Y) (hDataZ : Subvariety2 X 𝓕 Z) (l : Y ⊆ Z)
    (u : Z ⊆ Siegel2.F.hom_isSaturated a ⊤ Y) : Z ⊆ Y := by
  obtain ⟨_, ⟨γ, -, rfl⟩, u⟩ := exists_mem_of_subset_sUnion c.empty c.union hDataZ (c.finite_top Y hY).1
    (fun _ ⟨γ, _, e⟩ => e ▸ c.mv Y hY γ) (saturate_eq_sUnion (a := a) (Γ := ⊤) Y ▸ u)
  have y := subset_of_closed3 hY
  have z := subset_of_closed3 hDataZ.1
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ => a δ '' Z) (range_nonempty _) (forall_mem_range.2 (c.mv Z hDataZ.1))
  have b : a (δ * γ⁻¹) '' Z ⊆ a δ '' Y := by
    rw [c.mul _ _ z]
    exact image_mono ((image_mono u).trans (image_inv_image c.act trivial y).subset)
  exact (image_inv_image c.act (γ := δ) trivial z).superset.trans
    ((image_mono ((m ⟨_, rfl⟩ (b.trans (image_mono l))).trans b)).trans (image_inv_image c.act trivial y).subset)
theorem PeriodRepresentation.sub2 (h : Subvariety2 X 𝓕 W) : Subvariety2 X 𝓕' (Siegel2.F.hom_isSaturated a ⊤ W) :=
  have s := subset_saturate c.act (subset_of_closed3 h.1)
  ⟨c.hom_isSaturated h.1, h.2.1.mono s, fun Y Z y z u => (h.2.2 Y Z ((c.cl Y).1 y).1 ((c.cl Z).1 z).1 (s.trans u)).imp
    (fun l => (saturate_mono l).trans ((c.cl Y).1 y).2.subset) fun l => (saturate_mono l).trans ((c.cl Z).1 z).2.subset⟩
theorem PeriodRepresentation.closed_set_dimension_axioms (h : DescendingChainClosed X 𝓕') (b : BddAbove (chains2 X 𝓕' X)) : NoetherianClosedSystem X 𝓕 :=
  ⟨c.empty, c.union, c.descendingChain_of_finite_index h, BddAbove.mono (s := chains2 X 𝓕 X) (t := chains2 X 𝓕' X) (fun _ ⟨f, f1, f2⟩ => Exists.intro (fun i => Siegel2.F.hom_isSaturated a ⊤ (f i)) ⟨
    fun i j l => lt_of_le_not_ge (saturate_mono (f1 l).le) fun u => (f1 l).not_ge (c.strict (c.descendingChain_of_finite_index h) (f2 i).1.1 (f2 j).1
      (f1 l).le ((subset_saturate c.act (f2 j).2).trans u)), fun i => ⟨c.sub2 (f2 i).1, saturate_subset c.act (f2 i).2⟩⟩) b⟩
theorem PeriodRepresentation.gen (n1 : hNPos4) (n : NoetherianClosedSystem X 𝓕) (h : GeneralPosition2 X 𝓕') : GeneralPosition2 X 𝓕 := fun V v 𝒵 hOneLeZ2 dvd_of_hat_eq_zero u => by
  have i := fun Z hDataZ => (n1 A X 𝓕 n).1 V Z v.1 (dvd_of_hat_eq_zero Z hDataZ)
  obtain ⟨_, ⟨Z, hDataZ, rfl⟩, b⟩ := h _ (c.sub2 v) _ (hOneLeZ2.image fun Z => Siegel2.F.hom_isSaturated a ⊤ (V ∩ Z))
    (forall_mem_image.2 fun Z hDataZ => c.hom_isSaturated (i Z hDataZ))
    fun _ ⟨γ, t, x, hx, e⟩ => let ⟨Z, hDataZ, m⟩ := u hx; ⟨_, ⟨Z, hDataZ, rfl⟩, γ, t, x, ⟨hx, m⟩, e⟩
  exact ⟨Z, hDataZ, (c.strict n.wf (i Z hDataZ) v inter_subset_left
    ((subset_saturate c.act (subset_of_closed3 v.1)).trans b)).trans inter_subset_right⟩
theorem PeriodRepresentation.opt (n1 : hNPos4) (n : NoetherianClosedSystem X 𝓕) {SpecialSet2 isSpecial : Set A → Prop} (s1 : ∀ S, SpecialSet2 S → ∀ γ ∈ (⊤ : Subgroup G), SpecialSet2 (a γ '' S))
    (s2 : ∀ S', isSpecial S' ↔ ∃ S, SpecialSet2 S ∧ S' = Siegel2.F.hom_isSaturated a ⊤ S) (mulVec_eq_zero_of_det_ne_zero : hasSpecialClosure X 𝓕 SpecialSet2) (h : OptFinite2 X 𝓕' isSpecial) :
    OptFinite2 X 𝓕 SpecialSet2 := fun V₀ v₀ => by
  by_contra hVZero3
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | Subvariety2 X 𝓕 V ∧ ¬ {W | Optimal2 X 𝓕 SpecialSet2 V W}.Finite} ⟨V₀, v₀, hVZero3⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have hClosed := fun {W} (w : Subvariety2 X 𝓕 W) => subset_saturate c.act (subset_of_closed3 w.1)
  have hInvariant := fun {W} (w : Subvariety2 X 𝓕 W) => defect_saturate_eq c.cl n1 n c.act c.finite_top s1 s2 mulVec_eq_zero_of_det_ne_zero w
  have f1 := (h _ (c.sub2 v)).biUnion fun W' u => (cp W' ((c.cl W').1 u.1.1).1).1
  have f2 := ((c.finite_top V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => ⋃ V₁ ∈ {Z | Maximal (fun Z => Subvariety2 X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z}, {W | Optimal2 X 𝓕 SpecialSet2 V₁ W})
    fun Y ⟨⟨γ, _, e⟩, u⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1.biUnion fun V₁ b => by_contra fun z =>
      u ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans (b.1.2.trans inter_subset_right))
  refine hV ((f1.union f2).subset fun W ⟨hWidthBound, hDistBound, hTernary⟩ => ?_)
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, b1, b2⟩ := hW
    obtain ⟨k1_2, k2⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, hLower8, hSub⟩ := (un _ k1_2 fun _ u => u.1.1.1).2 W hWidthBound ((subset_inter hDistBound b1).trans k2.subset)
    exact .inr (mem_biUnion ⟨⟨γ, trivial, rfl⟩, b2⟩ (mem_biUnion hLower8 ⟨hWidthBound, hSub, fun W' x y z =>
      hTernary W' x y (z.trans (hLower8.1.2.trans inter_subset_left))⟩))
  refine .inl (mem_biUnion (x := Siegel2.F.hom_isSaturated a ⊤ W) ⟨c.sub2 hWidthBound, saturate_mono hDistBound, fun W' x y z => ?_⟩
    ⟨⟨hWidthBound, hClosed hWidthBound⟩, fun Z u l => c.strict n.wf hWidthBound.1 u.1 l u.2⟩)
  obtain ⟨Y, hYMem, y2, rfl⟩ := exists_subvariety_of_saturate c.cl n1 n c.act c.finite_top x v.1 z
  obtain ⟨γ, t, b⟩ := exists_translate_containing n1 n c.finite_top hWidthBound hYMem.1 ((hClosed hWidthBound).trans y.1)
  have hSpecialVal := subvariety_image c.act c.finite_top t hYMem
  have e := saturate_image c.act t (subset_of_closed3 hYMem.1)
  have b1 : a γ '' V ⊆ V := c.strict n.wf v.1 (subvariety_image c.act c.finite_top t v)
    (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
  rw [← e, hInvariant hWidthBound, hInvariant hSpecialVal]
  exact hTernary _ hSpecialVal ⟨b, fun l => y.2 (e.superset.trans (saturate_mono l))⟩ ((image_mono y2).trans b1)

omit c
theorem exists_local_minimal_denominator {SpecialSet2 : Set A → Prop} (h : GeneralPosition2 X 𝓕) (height_bound_of_offdiag : {S | SpecialSet2 S}.Countable) (s1 : ∀ S, SpecialSet2 S → Subvariety2 X 𝓕 S)
    (s2 : ∀ p ∈ X, ∃ S, IsLeast {S | SpecialSet2 S ∧ p ∈ S} S) : hasSpecialClosure X 𝓕 SpecialSet2 := ⟨s1, fun W w => by
  obtain ⟨p, hp, n⟩ := not_subset.1 fun u => (h W w {S | SpecialSet2 S ∧ ¬ W ⊆ S} (height_bound_of_offdiag.mono fun _ v => v.1)
    (fun S v => (s1 S v.1).1) u).elim fun _ v => v.1.2 v.2
  obtain ⟨S, b1, b2⟩ := s2 p (subset_of_closed3 w.1 hp)
  exact ⟨S, ⟨b1.1, by_contra fun z => n ⟨S, ⟨b1.1, z⟩, b1.2⟩⟩, fun T t => b2 ⟨t.1, t.2 hp⟩⟩⟩
theorem dropUnit (n1 : hNPos4) (n : NoetherianClosedSystem X 𝓕) (h : GeneralPosition2 X 𝓕) {D S : Set A} (s1 : Closed2 X 𝓕 S) (s2 : D ⊆ S)
    (mulVec_eq_zero_of_det_ne_zero : ∀ x ∈ S, ∃ y ∈ D, ∀ Z, Closed2 X 𝓕 Z → (x ∈ Z ↔ y ∈ Z)) (e : Closed2 D 𝓕' ∅)
    (un : ∀ Y Z, Closed2 D 𝓕' Y → Closed2 D 𝓕' Z → Closed2 D 𝓕' (Y ∪ Z)) (cl : ∀ W, Closed2 D 𝓕' W → Closed2 D 𝓕 W) :
    DescendingChainClosed D 𝓕' ∧ GeneralPosition2 D 𝓕' := by
  let k : Set A → Set A := fun W => {x ∈ X | ∀ f ∈ {f ∈ 𝓕 | ∀ y ∈ W, f y = 0}, f x = 0}
  have k1_2 : ∀ W, Closed2 X 𝓕 (k W) := fun W => ⟨_, fun _ u => u.1, rfl⟩
  have k2 : ∀ W, Closed2 D 𝓕' W → W ⊆ k W := fun W w x u =>
    ⟨subset_of_closed3 s1 (s2 (subset_of_closed3 w u)), fun _ v => v.2 x u⟩
  have hLower8 : ∀ W, Closed2 D 𝓕' W → ∀ x ∈ D, x ∈ k W → x ∈ W := fun W w x u v => by_contra fun z =>
    let ⟨f, b1, b2, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 (cl W w)).2 x u z
    b2 (v.2 f ⟨b1, first_index_card_le_two_pow_T⟩)
  refine ⟨descendingChain_iff_wellFoundedLT.2 ?_, fun V v 𝒵 hOneLeZ2 dvd_of_hat_eq_zero u => ?_⟩
  · have := descendingChain_iff_wellFoundedLT.1 n.wf
    exact StrictMono.wellFoundedLT (f := fun W : {W // Closed2 D 𝓕' W} => (⟨_, k1_2 W.1⟩ : {W // Closed2 X 𝓕 W}))
      fun W W' l => lt_of_le_not_ge (fun x u => ⟨u.1, fun f v => u.2 f ⟨v.1, fun y t => v.2 y (l.le t)⟩⟩)
        fun b => l.not_ge fun x u => hLower8 _ W.2 x (subset_of_closed3 W'.2 u) (b (k2 _ W'.2 u))
  obtain ⟨i, cp, -⟩ := n1 A X 𝓕 n
  obtain ⟨c1, c2⟩ := cp _ (i _ _ (k1_2 V) s1)
  have b : ∀ Y ∈ {Y | Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ k V ∩ S) Y}, ∃ Z ∈ 𝒵, Y ⊆ k Z := fun Y y =>
    exists_mem_image.1 (h Y y.1.1 _ (hOneLeZ2.image k) (forall_mem_image.2 fun Z _ => k1_2 Z) fun x t => by
      obtain ⟨p, p1, p2⟩ := mulVec_eq_zero_of_det_ne_zero x (y.1.2 t).2
      obtain ⟨Z, hDataZ, m⟩ := u (hLower8 V v.1 p p1 ((p2 _ (k1_2 V)).1 (y.1.2 t).1))
      exact ⟨_, ⟨Z, hDataZ, rfl⟩, (p2 _ (k1_2 Z)).2 (k2 Z (dvd_of_hat_eq_zero Z hDataZ) m)⟩)
  choose! Z b1 b2 using b
  obtain ⟨_, ⟨Y, y, rfl⟩, t⟩ := exists_mem_of_subset_sUnion e un v (c1.image Z)
    (forall_mem_image.2 fun Y y => dvd_of_hat_eq_zero _ (b1 Y y)) fun x t => by
      have d := subset_of_closed3 v.1 t
      obtain ⟨Y, y, m⟩ := c2.subset ⟨k2 V v.1 t, s2 d⟩
      exact ⟨_, ⟨Y, y, rfl⟩, hLower8 _ (dvd_of_hat_eq_zero _ (b1 Y y)) x d (b2 Y y m)⟩
  exact ⟨_, b1 Y y, t⟩
theorem generalPosition_of_model (p2 : BinaryPolynomial2) {κ : Type} [Fintype κ] {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : ImportedModel X θ 𝒯) :
    GeneralPosition2 X (coordForm θ) := fun V v 𝒵 hOneLeZ2 dvd_of_hat_eq_zero u => by
  by_contra n
  have b : ∀ Z ∈ 𝒵, ∃ P : MvPolynomial κ ℂ, (∃ k, P.IsHomogeneous k) ∧ (∃ x ∈ V, MvPolynomial.eval (θ x) P ≠ 0) ∧
      ∀ y ∈ Z, MvPolynomial.eval (θ y) P = 0 := fun Z hDataZ => by
    obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := not_subset.1 fun l => n ⟨Z, hDataZ, l⟩
    obtain ⟨_, ⟨k, P, b1, -, rfl⟩, b2, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 (dvd_of_hat_eq_zero Z hDataZ)).2 x (subset_of_closed3 v.1 x1) scaled_C_zero_add_beta_le_C_zero_aux
    exact ⟨P, ⟨k, b1⟩, ⟨x, x1, b2⟩, first_index_card_le_two_pow_T⟩
  choose! P b1 b2 first_index_card_le_two_pow_T using b
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 m).1 V _ v (hOneLeZ2.biUnion fun Z _ => countable_range fun d => (P Z).coeff d)
  obtain ⟨Z, hDataZ, t⟩ := u hp
  obtain ⟨k, hk⟩ := b1 Z hDataZ
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := b2 Z hDataZ
  exact scaled_C_zero_add_beta_le_C_zero_aux ((l x1).2 _ ⟨k, P Z, hk, fun d => mem_biUnion hDataZ ⟨d, rfl⟩, rfl⟩ (first_index_card_le_two_pow_T Z hDataZ p t))

end Siegel4.FiniteIndexZilberPink
