/- Reading edition
Shows that closed sets correspond under a map whose defining functions match zero loci,
and uses this correspondence to transfer the Zilber–Pink type statement from the target to
the source.
-/

import P.MixedShimura.O.OptimalAndAtypicalSubvarietyFramework

set_option autoImplicit false
namespace MixedShimura3.C
open MixedShimura2
variable {A B : Type} {X : Set A} {Y : Set B} {φ : A → B} {𝓕 : Set (A → ℂ)} {𝓖 : Set (B → ℂ)}

theorem closed_preimage (hφ : Set.MapsTo φ X Y) (h2 : ∀ f' ∈ 𝓖, ∃ f ∈ 𝓕, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) (W : Set B) :
    Closed2 Y 𝓖 W → Closed2 X 𝓕 (X ∩ φ ⁻¹' W) := by
  rintro ⟨U, hU, rfl⟩
  refine ⟨{f ∈ 𝓕 | ∃ f' ∈ U, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0}, fun f hf => hf.1, Set.ext fun p =>
    ⟨fun h => ⟨h.1, fun f ⟨_, f', a, b⟩ => (b p h.1).2 (h.2.2 f' a)⟩, fun h => ⟨h.1, hφ h.1, fun f' a => ?_⟩⟩⟩
  obtain ⟨f, b, c⟩ := h2 f' (hU a)
  exact (c p h.1).1 (h.2 f ⟨b, f', a, c⟩)

theorem exists_closed_preimage_rep (hφ : Set.MapsTo φ X Y) (h1 : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓖, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) (W : Set A) :
    Closed2 X 𝓕 W → ∃ W', Closed2 Y 𝓖 W' ∧ W = X ∩ φ ⁻¹' W' := by
  rintro ⟨U, hU, rfl⟩
  refine ⟨_, ⟨{f' ∈ 𝓖 | ∃ f ∈ U, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0}, fun f hf => hf.1, rfl⟩, Set.ext fun p =>
    ⟨fun h => ⟨h.1, hφ h.1, fun f' ⟨_, f, a, b⟩ => (b p h.1).1 (h.2 f a)⟩, fun h => ⟨h.1, fun f a => ?_⟩⟩⟩
  obtain ⟨f', b, c⟩ := h1 f (hU a)
  exact (c p h.1).2 (h.2.2 f' ⟨b, f, a, c⟩)

theorem transfer_of_domain_lifts {S : Set A → Prop} {T : Set B → Prop} {R : A → A → Prop} {R' : B → B → Prop} {n : ℕ} (hφ : φ '' X = Y)
    (c1 : ∀ W, Closed2 Y 𝓖 W → Closed2 X 𝓕 (X ∩ φ ⁻¹' W)) (c2 : ∀ W, Closed2 X 𝓕 W → ∃ W', Closed2 Y 𝓖 W' ∧ W = X ∩ φ ⁻¹' W')
    (hS : ∀ W, S W ↔ ∃ W', T W' ∧ W = X ∩ φ ⁻¹' W') (hR : ∀ p ∈ X, ∀ q, R p q ↔ q ∈ X ∧ R' (φ p) (φ q)) :
    ZilberPinkHolds2 Y 𝓖 T R' n → ZilberPinkHolds2 X 𝓕 S R n := by
  intro ⟨⟨hTraceBounds, topGram, hRatioBound, derivFourthValue, hZAux⟩, hSBound, hCompare⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Set B → Set A, ∀ W, X ∩ φ ⁻¹' W = Φ W := ⟨_, fun _ => rfl⟩
  simp only [hΦ] at hS c1 c2
  have mem : ∀ W p, p ∈ Φ W ↔ p ∈ X ∧ φ p ∈ W := fun W p => by rw [← hΦ]; rfl
  have hImage : ∀ p ∈ X, φ p ∈ Y := fun p hp => hφ ▸ ⟨p, hp, rfl⟩
  have hClosedSub : ∀ W, Closed2 Y 𝓖 W → W ⊆ Y := by
    rintro _ ⟨U, -, rfl⟩
    exact fun p hp => hp.1
  have mono : ∀ {W Z}, W ⊆ Z → Φ W ⊆ Φ Z := fun h p hp => (mem _ _).2 ⟨((mem _ _).1 hp).1, h ((mem _ _).1 hp).2⟩
  have sub : ∀ {W Z}, Closed2 Y 𝓖 W → (Φ W ⊆ Φ Z ↔ W ⊆ Z) := fun {W Z} hW => ⟨fun h q hq => by
    obtain ⟨p, hp, rfl⟩ := hφ.ge (hClosedSub W hW hq)
    exact ((mem _ _).1 (h ((mem _ _).2 ⟨hp, hq⟩))).2, mono⟩
  have hSsubIff : ∀ {W Z}, Closed2 Y 𝓖 W → Closed2 Y 𝓖 Z → (Φ W ⊂ Φ Z ↔ W ⊂ Z) := fun hW hClosedZ => by
    rw [Set.ssubset_def, Set.ssubset_def, sub hW, sub hClosedZ]
  have un : ∀ W Z, Φ W ∪ Φ Z = Φ (W ∪ Z) := fun W Z => Set.ext fun p => by
    simp only [Set.mem_union, mem, and_or_left]
  have it : ∀ W Z, Φ W ∩ Φ Z = Φ (W ∩ Z) := fun W Z => Set.ext fun p => by
    simp only [Set.mem_inter_iff, mem]; tauto
  have v1 : ∀ W, Subvariety2 Y 𝓖 W → Subvariety2 X 𝓕 (Φ W) := by
    rintro W ⟨a, ⟨q, hq⟩, b⟩
    obtain ⟨p, hp, rfl⟩ := hφ.ge (hClosedSub W a hq)
    refine ⟨c1 W a, ⟨p, (mem _ _).2 ⟨hp, hq⟩⟩, fun U V hU hV h => ?_⟩
    obtain ⟨U, u, rfl⟩ := c2 U hU
    obtain ⟨V, v, rfl⟩ := c2 V hV
    rw [un, sub a] at h
    exact (b U V u v h).imp mono mono
  have v2 : ∀ W, Subvariety2 X 𝓕 W → ∃ W', Subvariety2 Y 𝓖 W' ∧ W = Φ W' := by
    rintro W ⟨a, ⟨p, hp⟩, b⟩
    obtain ⟨W, w, rfl⟩ := c2 W a
    exact ⟨W, ⟨w, ⟨_, ((mem _ _).1 hp).2⟩, fun U V u v h =>
      (b _ _ (c1 U u) (c1 V v) (un U V ▸ mono h)).imp (sub w).1 (sub w).1⟩, rfl⟩
  have ch : ∀ W, chains2 X 𝓕 (Φ W) = chains2 Y 𝓖 W := fun W => Set.ext fun k => by
    constructor
    · rintro ⟨c, a, b⟩
      choose c' d e using fun i => v2 _ (b i).1
      exact ⟨c', fun i j hij => (hSsubIff (d i).1 (d j).1).1 (e i ▸ e j ▸ a hij),
        fun i => ⟨d i, (sub (d i).1).1 (e i ▸ (b i).2)⟩⟩
    · rintro ⟨c, a, b⟩
      exact ⟨fun i => Φ (c i), fun i j hij => (hSsubIff (b i).1.1 (b j).1.1).2 (a hij), fun i => ⟨v1 _ (b i).1, mono (b i).2⟩⟩
  have hDimEq : ∀ W, dim X 𝓕 (Φ W) = dim Y 𝓖 W := fun W => congrArg sSup (ch W)
  have hDegreeEq : ∀ W, Closed2 Y 𝓖 W → sectionMassDefect X 𝓕 S (Φ W) = sectionMassDefect Y 𝓖 T W := fun W w => by
    have : {k | ∃ U, S U ∧ Φ W ⊆ U ∧ dim X 𝓕 U = k} = {k | ∃ U, T U ∧ W ⊆ U ∧ dim Y 𝓖 U = k} := Set.ext fun k => by
      constructor
      · rintro ⟨U, a, b, c⟩
        obtain ⟨U, u, rfl⟩ := (hS U).1 a
        exact ⟨U, u, (sub w).1 b, (hDimEq U).symm.trans c⟩
      · rintro ⟨U, a, b, c⟩
        exact ⟨Φ U, (hS _).2 ⟨U, a, rfl⟩, mono b, (hDimEq U).trans c⟩
    rw [sectionMassDefect, sectionMassDefect, this, hDimEq]
  have a1 : ∀ U V W, Atypical2 Y 𝓖 T U V W → Atypical2 X 𝓕 S (Φ U) (Φ V) (Φ W) := by
    rintro U V W ⟨Z, a, b, ⟨⟨c, d⟩, e⟩, f⟩
    refine ⟨Φ Z, (hS _).2 ⟨Z, a, rfl⟩, mono b, ⟨⟨v1 W c, (it V Z).symm ▸ mono d⟩, fun W' h h' => ?_⟩, by
      simpa only [hDimEq] using f⟩
    obtain ⟨W', w, rfl⟩ := v2 W' h.1
    exact mono (e ⟨w, (sub w.1).1 (it V Z ▸ h.2)⟩ ((sub c.1).1 h'))
  have a2 : ∀ U V W, Atypical2 X 𝓕 S (Φ U) (Φ V) W → ∃ W', Atypical2 Y 𝓖 T U V W' ∧ W = Φ W' := by
    rintro U V W ⟨Z, a, b, ⟨⟨c, d⟩, e⟩, f⟩
    obtain ⟨Z, z, rfl⟩ := (hS Z).1 a
    obtain ⟨W, w, rfl⟩ := v2 W c
    exact ⟨W, ⟨Z, z, (sub (hRatioBound Z z).1).1 b, ⟨⟨w, (sub w.1).1 (it V Z ▸ d)⟩, fun W' h h' =>
      (sub h.1.1).1 (e ⟨v1 W' h.1, (it V Z).symm ▸ mono h.2⟩ (mono h'))⟩, by simpa only [hDimEq] using f⟩, rfl⟩
  refine ⟨⟨fun p hp => ?_, fun W hW => ?_, fun U hU => ?_, ?_, fun W hW => ?_⟩, fun V hV => ?_, fun U V hU hV h => ?_⟩
  · have : hull2 R {p} = Φ (hull2 R' {φ p}) := Set.ext fun q => by simp [hull2, mem, hR p hp]
    exact this ▸ v1 _ (hTraceBounds _ (hImage p hp))
  · obtain ⟨W, w, rfl⟩ := c2 W hW
    refine Set.ext fun q => ⟨?_, fun h => ?_⟩
    · rintro ⟨p, a, b⟩
      obtain ⟨c, d⟩ := (mem _ _).1 a
      obtain ⟨e, f⟩ := (hR p c q).1 b
      exact (mem _ _).2 ⟨e, (topGram W w).le ⟨_, d, f⟩⟩
    · obtain ⟨c, d⟩ := (mem _ _).1 h
      obtain ⟨p', e, f⟩ := (topGram W w).ge d
      obtain ⟨p, hp, rfl⟩ := hφ.ge (hClosedSub W w e)
      exact ⟨p, (mem _ _).2 ⟨hp, e⟩, (hR p hp q).2 ⟨c, f⟩⟩
  · obtain ⟨U, u, rfl⟩ := (hS U).1 hU
    exact v1 U (hRatioBound U u)
  · have : Φ Y = X := Set.ext fun p => (mem _ _).trans ⟨And.left, fun h => ⟨h, hImage p h⟩⟩
    have e := ch Y
    rw [this] at e
    exact e ▸ derivFourthValue
  · obtain ⟨W, w, rfl⟩ := v2 W hW
    obtain ⟨U, ⟨a, b⟩, c⟩ := hZAux W w
    refine ⟨Φ U, ⟨(hS _).2 ⟨U, a, rfl⟩, mono b⟩, fun U' h => ?_⟩
    obtain ⟨U', u, rfl⟩ := (hS U').1 h.1
    exact mono (c ⟨u, (sub w.1).1 h.2⟩)
  · obtain ⟨V, v, rfl⟩ := v2 V hV
    refine ((hSBound V v).image Φ).subset ?_
    rintro W ⟨a, b, c⟩
    obtain ⟨W, w, rfl⟩ := v2 W a
    refine ⟨W, ⟨w, (sub w.1).1 b, fun W' w' d e => ?_⟩, rfl⟩
    rw [← hDegreeEq W w.1, ← hDegreeEq W' w'.1]
    exact c _ (v1 W' w') ((hSsubIff w.1 w'.1).2 d) (mono e)
  · obtain ⟨U, u, rfl⟩ := (hS U).1 hU
    obtain ⟨V, v, rfl⟩ := v2 V hV
    obtain ⟨𝒬, a, b, c⟩ := hCompare U V u v ((sub v.1).1 h)
    refine ⟨Φ '' 𝒬, a.image Φ, ?_, fun W hW => ?_⟩
    · rintro _ ⟨W, w, rfl⟩
      exact a1 U V W (b W w)
    · obtain ⟨W, w, rfl⟩ := a2 U V W hW
      obtain ⟨Z, z, e⟩ := c W w
      exact ⟨Φ Z, ⟨Z, z, rfl⟩, mono e⟩

end MixedShimura3.C
