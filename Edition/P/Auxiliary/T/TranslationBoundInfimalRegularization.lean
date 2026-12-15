/- Reading edition
Studies translation bounds for real functions on monoids, passes to the Grothendieck group
to obtain a subadditive extension, and regularizes by infimal convolution over a submonoid
preserving subadditivity and superdoubling.
-/

module

public import P.Auxiliary.M.MinimalSubadditiveAdditiveMinorant

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ConeCover

open Algebra

variable {M : Type*} [AddCommMonoid M]

def IsTranslationBound (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem IsTranslationBound.refl2 (q : M → ℝ) (a : M) : IsTranslationBound q a a 0 := fun u => by rw [add_zero]

theorem IsTranslationBound.add (h : IsTranslationBound q a b c) (h' : IsTranslationBound q a' b' c') :
    IsTranslationBound q (a + a') (b + b') (c + c') := fun u => by
  have := h (a' + u)
  have := h' (b + u)
  abel_nf at *
  linarith

theorem IsTranslationBound.add_left2 (h : IsTranslationBound q a b c) (z : M) : IsTranslationBound q (z + a) (z + b) c := fun u => by
  have := h (z + u)
  abel_nf at *
  linarith

theorem grothendieck_of_eq_iff :
    GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨z, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨⟨z, trivial⟩, h⟩⟩

theorem exists_add_of_eq_of (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨x, hx⟩ := (AddLocalization.addMonoidOf ⊤).surj ξ
  exact ⟨x.1, x.2, hx⟩

theorem le_of_shifted_translation_bound (hDouble3 : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ}
    (hw : ∀ u, q u + r ≤ q (w + u)) (h : IsTranslationBound q (a + w) w c) : q a ≤ c := by
  have hn (n : ℕ) : q (w + n • a) ≤ q w + n * c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul', add_left_comm, ← add_assoc]
      push_cast
      linarith [h (n • a)]
  have hk (k : ℕ) : 2 ^ k * q a ≤ q (2 ^ k • a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_two, mul_two, add_nsmul]
      linarith [hDouble3 (2 ^ k • a)]
  by_contra! hlt
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) one_lt_two
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hk'
  have := hn (2 ^ k)
  push_cast at this
  linarith [hw (2 ^ k • a), hk k]

theorem exists_subadditive_group_majorant (hsub : ∀ a b, q (a + b) ≤ q a + q b)
    (hDouble3 : ∀ a, 2 * q a ≤ q (a + a)) (hExistsBound4 : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, IsSubadditive p ∧
      (∀ a b c, IsTranslationBound q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  obtain ⟨S, hS⟩ : ∃ S : GrothendieckAddGroup M → Set ℝ, ∀ ξ c, c ∈ S ξ ↔
      ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ IsTranslationBound q a b c :=
    ⟨fun ξ c => ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ IsTranslationBound q a b c,
      fun _ _ => Iff.rfl⟩
  have hSNonempty (ξ) : (S ξ).Nonempty := by
    obtain ⟨a, b, hab⟩ := exists_add_of_eq_of ξ
    obtain ⟨r, hr⟩ := hExistsBound4 b
    exact ⟨q a - r, (hS _ _).2 ⟨a, b, hab, fun u => by linarith [hsub a u, hr u]⟩⟩
  have hAddMemS {ξ η c c'} (hc : c ∈ S ξ) (hc' : c' ∈ S η) : c + c' ∈ S (ξ + η) := by
    obtain ⟨a, b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨a', b', hab', h'⟩ := (hS _ _).1 hc'
    exact (hS _ _).2 ⟨_, _, by rw [map_add, map_add, ← hab, ← hab']; abel, h.add h'⟩
  have hbdd (ξ) : BddBelow (S ξ) := by
    obtain ⟨c', hc'⟩ := hSNonempty (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := hAddMemS hc hc'
    rw [add_neg_cancel, hS] at this
    obtain ⟨a, b, hab, h⟩ := this
    rw [zero_add, eq_comm, grothendieck_of_eq_iff] at hab
    obtain ⟨z, hz⟩ := hab
    have := h.add_left2 z 0
    rw [hz] at this
    linarith
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_,
    fun a b c h => csInf_le (hbdd _) ((hS _ _).2 ⟨a, b, sub_add_cancel _ _, h⟩),
    fun a => le_csInf (hSNonempty _) fun c hc => ?_⟩
  · exact sub_le_iff_le_add.1 (le_csInf (hSNonempty ξ) fun c hc => sub_le_comm.1
      (le_csInf (hSNonempty η) fun c' hc' => sub_le_iff_le_add'.2 (csInf_le (hbdd _) (hAddMemS hc hc'))))
  · obtain ⟨a', b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨z, hz⟩ := grothendieck_of_eq_iff.1 ((map_add _ _ _).trans hab)
    obtain ⟨r, hr⟩ := hExistsBound4 (z + b)
    refine le_of_shifted_translation_bound hDouble3 hr fun u => ?_
    have := h.add_left2 z u
    rw [← hz] at this
    abel_nf at this ⊢
    linarith

def diagonal_equalizer_stable (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section diagonal_equalizer_stable
variable {X : AddSubmonoid (M × ℝ)}
  (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem inf_shift_le_of_mem (a : M) {x : M × ℝ} (hx : x ∈ X) : diagonal_equalizer_stable X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem IsTranslationBound.diagonal_equalizer_stable (h : IsTranslationBound q a b c) : IsTranslationBound (diagonal_equalizer_stable X q) a b c := fun u =>
  sub_le_iff_le_add.1 (le_ciInf fun x => by
    have := h (u + x.1.1)
    simp only [← add_assoc] at this
    linarith [inf_shift_le_of_mem hb (a + u) x.2])

theorem inf_shift_subadditive (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    diagonal_equalizer_stable X q (a + b) ≤ diagonal_equalizer_stable X q a + diagonal_equalizer_stable X q b :=
  sub_le_iff_le_add.1 (le_ciInf fun x => sub_le_comm.1 (le_ciInf fun y => by
    have h1 := inf_shift_le_of_mem hb (a + b) (add_mem x.2 y.2)
    have := hsub (a + x.1.1) (b + y.1.1)
    rw [add_add_add_comm] at this
    simp only [Prod.fst_add, Prod.snd_add] at h1
    linarith))

theorem inf_shift_double_lower_bound (hsub : ∀ a b, q (a + b) ≤ q a + q b) (hDouble3 : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * diagonal_equalizer_stable X q a ≤ diagonal_equalizer_stable X q (a + a) :=
  le_ciInf fun x => by
    have := hDouble3 (a + x.1.1)
    rw [add_add_add_comm, ← add_assoc] at this
    linarith [hsub (a + a + x.1.1) x.1.1, hX _ x.2, inf_shift_le_of_mem hb a x.2]

theorem inf_shift_add_le_of_mem {x : M × ℝ} (hx : x ∈ X) (u : M) : diagonal_equalizer_stable X q u + x.2 ≤ diagonal_equalizer_stable X q (x.1 + u) :=
  le_ciInf fun y => by
    have := inf_shift_le_of_mem hb u (add_mem hx y.2)
    simp only [Prod.fst_add, Prod.snd_add, ← add_assoc] at this
    rw [add_comm u] at this
    linarith

end diagonal_equalizer_stable

end AuxiliaryTheory.PlanarValuation.ConeCover
