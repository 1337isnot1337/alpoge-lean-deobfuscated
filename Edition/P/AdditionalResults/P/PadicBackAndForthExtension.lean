/- Reading edition
Establishes partial matchings between valued fields preserving integrality and power
classes, shows they start on ℚ, and extends them to countable subfields containing any
given element under a saturation hypothesis.
-/

import P.AdditionalResults.N.NestedBallRootsAndImmediateExtension

namespace Computable2.PadicBackAndForth

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'}

theorem exists_countable_algClosed_subfield4 {S : Set K} (hS : S.Countable) :
    ∃ A : Subfield K, (A : Set K).Countable ∧ S ⊆ A ∧ ∀ y, IsAlgebraic A y → y ∈ A := by
  have : Countable (Subfield.closure S) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl))
  refine ⟨(algebraicClosure (Subfield.closure S) K).toSubfield,
    (Algebraic.countable (Subfield.closure S) K).mono fun y hy => mem_algebraicClosure_iff.1 hy,
    fun y hy => (algebraicClosure (Subfield.closure S) K).algebraMap_mem
      ⟨y, Subfield.subset_closure hy⟩,
    fun y hy => mem_algebraicClosure_iff.2 ?_⟩
  exact IsAlgebraic.restrictScalars (S := algebraicClosure (Subfield.closure S) K) _ hy

variable (h : PadicValuationAxioms p O) (h' : PadicValuationAxioms p O')
include h h'

theorem partialMatch_iff_comparable {k : Type} [Field k] (f : k →+* K) (f' : k →+* K') :
    PreservesValuationAndPowers O O' f f' ↔ ∀ c, SamePowerClass (f c) (f' c) := by
  constructor
  · exact fun m c => same_power_class_of_pow_imp h h' (by simp) fun n d _ => by simpa using (m.pow n (d * c)).1
  · intro hs
    let _ := f.toAlgebra
    let _ := f'.toAlgebra
    refine ⟨fun c => ?_, fun n c => ?_⟩
    · have := valuation_le_iff2 h h' hs c 1
      rwa [map_one, map_one, map_one, map_one, O.valuation_le_one_iff, O'.valuation_le_one_iff]
        at this
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [eq_comm (a := (1 : K)), eq_comm (a := (1 : K')), map_eq_one_iff _ f.injective,
          map_eq_one_iff _ f'.injective]
      · exact ⟨(hs c).exists_root_of_pow_eq h h' hn, (hs c).symm.exists_root_of_pow_eq h' h hn⟩

theorem embed2 (f : ℚ →+* K) (f' : ℚ →+* K') : PreservesValuationAndPowers O O' f f' := by
  have := h.char
  have := h'.char
  have hz : ∀ z : ℤ, SamePowerClass (z : K) (z : K') := fun z => same_power_class_of_pow_imp h h' (by simp) fun n d hn => by
    simpa using exists_pow_eq_int h h' hn (c := d * z)
  refine (partialMatch_iff_comparable h h' f f').2 fun c => ?_
  simpa [Rat.cast_def, div_eq_mul_inv] using (hz c.num).mul ((hz c.den).inv2 h h')

theorem extend_countable_subfield (hr : IsCountablySaturated O') {k : Type} [Field k]
    [Countable k] {f : k →+* K} {f' : k →+* K'} (hm : PreservesValuationAndPowers O O' f f') (x : K) :
    ∃ (k₁ : Type) (_ : Field k₁) (_ : Countable k₁) (j : k →+* k₁) (g : k₁ →+* K)
      (g' : k₁ →+* K'), g.comp j = f ∧ g'.comp j = f' ∧ PreservesValuationAndPowers O O' g g' ∧ x ∈ Set.range g := by
  obtain ⟨A, A1, A2, hA3⟩ := exists_countable_algClosed_subfield4 ((Set.countable_range f).insert x)
  obtain ⟨G, hGSub, hGMax, G2⟩ := zorn_le_nonempty₀
    {R : Subring (K × K') | ∀ z ∈ R, SamePowerClass z.1 z.2 ∧ z.1 ∈ A}
    (fun c hc ch y hy => ⟨sSup c, fun z hz => by
      obtain ⟨R, hR, hz⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hz
      exact hc hR z hz, fun _ => le_sSup⟩) (f.prod f').range (by
      rintro _ ⟨c, rfl⟩
      exact ⟨(partialMatch_iff_comparable h h' f f').1 hm c, A2 (Or.inr ⟨c, rfl⟩)⟩)
  have hNonzero : ∀ {z}, z ∈ G → z.1 ≠ 0 → z.2 ≠ 0 := fun hz => mt (hGMax _ hz).1.1.2
  let F : Subring (K × K') :=
    { carrier := {z | ∃ a ∈ G, ∃ b ∈ G, b.1 ≠ 0 ∧ z = (a.1 / b.1, a.2 / b.2)}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hbNe8, rfl⟩ ⟨c, hc, d, hd, d0, rfl⟩
        exact ⟨_, G.mul_mem ha hc, _, G.mul_mem hb hd, mul_ne_zero hbNe8 d0,
          Prod.ext (div_mul_div_comm ..) (div_mul_div_comm ..)⟩
      one_mem' := ⟨1, G.one_mem, 1, G.one_mem, one_ne_zero, by simp [Prod.ext_iff]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hbNe8, rfl⟩ ⟨c, hc, d, hd, d0, rfl⟩
        exact ⟨_, G.add_mem (G.mul_mem ha hd) (G.mul_mem hb hc), _, G.mul_mem hb hd,
          mul_ne_zero hbNe8 d0, Prod.ext (div_add_div _ _ hbNe8 d0) (div_add_div _ _ (hNonzero hb hbNe8) (hNonzero hd d0))⟩
      zero_mem' := ⟨0, G.zero_mem, 1, G.one_mem, one_ne_zero, by simp [Prod.ext_iff]⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, hbNe8, rfl⟩
        exact ⟨_, G.neg_mem ha, b, hb, hbNe8, Prod.ext (neg_div _ _).symm (neg_div _ _).symm⟩ }
  have hF : F ≤ G := G2 (by
    rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact ⟨by simpa only [div_eq_mul_inv] using (hGMax a ha).1.mul ((hGMax b hb).1.inv2 h h'),
      A.div_mem (hGMax a ha).2 (hGMax b hb).2⟩) fun z hz => ⟨z, hz, 1, G.one_mem, one_ne_zero, by simp⟩
  have hG : IsField G := ⟨exists_pair_ne _, mul_comm, fun {a} ha => by
    have a1 : a.1.1 ≠ 0 := fun e => ha (Subtype.ext (Prod.ext e ((hGMax _ a.2).1.1.1 e)))
    exact ⟨⟨_, hF ⟨1, G.one_mem, a, a.2, a1, rfl⟩⟩,
      Subtype.ext (Prod.ext (mul_div_cancel₀ _ a1) (mul_div_cancel₀ _ (hNonzero a.2 a1)))⟩⟩
  let _ := hG.toField
  let g : G →+* K := (RingHom.fst _ _).comp G.subtype
  let g' : G →+* K' := (RingHom.snd _ _).comp G.subtype
  let φ : G →+* A := g.codRestrict A fun z => (hGMax _ z.2).2
  have : Countable A := A1
  have : Countable G := φ.injective.countable
  let _ := g.toAlgebra
  let _ := g'.toAlgebra
  have hs : ∀ c, SamePowerClass (g c) (g' c) := fun c => (hGMax _ c.2).1
  have key : ∀ (y : K) (y' : K'), y ∈ A → (∀ q : G[X], SamePowerClass (aeval y q) (aeval y' q)) →
      y ∈ Set.range g := fun y y' hy H => by
    have : ((eval₂RingHom g y).prod (eval₂RingHom g' y')).range ≤ G := G2 (by
      rintro _ ⟨q, rfl⟩
      refine ⟨H q, ?_⟩
      show eval₂ g y q ∈ A
      rw [eval₂_eq_sum_range]
      exact sum_mem fun i _ => A.mul_mem (hGMax _ (q.coeff i).2).2 (pow_mem hy i))
      fun z hz => ⟨C ⟨z, hz⟩, Prod.ext (eval₂_C g y) (eval₂_C g' y')⟩
    exact ⟨⟨_, this ⟨X, rfl⟩⟩, eval₂_X g y⟩
  obtain ⟨x', hx⟩ := exists_similar_image (k := G) h h' hs (fun y y' ⟨q, q0, hq⟩ => key y y' (hA3 y
    ⟨q.map φ, Polynomial.map_ne_zero q0, by rw [aeval_def, eval₂_map]; exact hq⟩)) hr x
  exact ⟨G, inferInstance, this, (f.prod f').codRestrict G fun c => hGSub ⟨c, rfl⟩, g, g', rfl, rfl,
    (partialMatch_iff_comparable h h' g g').2 hs, key x x' (A2 (Or.inl rfl)) hx⟩

end Computable2.PadicBackAndForth

namespace Computable2

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'}

theorem partialMatch_rat (h : PadicValuationAxioms p O) (h' : PadicValuationAxioms p O') (f : ℚ →+* K) (f' : ℚ →+* K') :
    PreservesValuationAndPowers O O' f f' :=
  PadicBackAndForth.embed2 h h' f f'

theorem partialMatch_extend (h : PadicValuationAxioms p O) (h' : PadicValuationAxioms p O') (hr : IsCountablySaturated O') {k : Type} [Field k]
    [Countable k] {f : k →+* K} {f' : k →+* K'} (hm : PreservesValuationAndPowers O O' f f') (x : K) :
    ∃ (k₁ : Type) (_ : Field k₁) (_ : Countable k₁) (j : k →+* k₁) (g : k₁ →+* K)
      (g' : k₁ →+* K'), g.comp j = f ∧ g'.comp j = f' ∧ PreservesValuationAndPowers O O' g g' ∧ x ∈ Set.range g :=
  PadicBackAndForth.extend_countable_subfield h h' hr hm x

end Computable2
