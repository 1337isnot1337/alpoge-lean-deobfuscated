/- Reading edition
Proves that adjoining a transcendental to independent base values stays independent, and
that integral scaled parameters force at least two coordinates and algebraicity over the
coordinate field.
-/

module

public import P.AbelianHeights.C.ConeConstructionIngredients
public import P.Arithmetic.R.RationalBaseChangeForNormalization
public import P.Vojta.B.BoundedSolutionsOverGeneratedFields

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

open MvPolynomial ArithmeticCore.V.Vojta
open scoped IntermediateField.algebraAdjoinAdjoin

private theorem algebraicIndependent_option_transcendental (E : IndependentParameterField) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (X : L)
    (hX : Transcendental E.K X) :
    AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim X fun i => algebraMap E.K L (E.y i)) := by
  have hy : AlgebraicIndependent ℚ (fun i => algebraMap E.K L (E.y i)) :=
    E.indep.map' (f := IsScalarTower.toAlgHom ℚ E.K L) (algebraMap E.K L).injective
  refine AlgebraicIndependent.option_iff.mpr ⟨hy, fun halg => hX ?_⟩
  obtain ⟨p, hp0, hpX⟩ := halg
  have hle : Algebra.adjoin ℚ (Set.range fun i => algebraMap E.K L (E.y i)) ≤
      (IsScalarTower.toAlgHom ℚ E.K L).range :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ⟨E.y i, rfl⟩)
  have hlift : p.map (algebraMap _ L) ∈ Polynomial.lifts (algebraMap E.K L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨k, hk⟩ := hle (p.coeff n).2
    exact ⟨k, hk⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hlift
  refine ⟨q, fun h0 => hp0 ?_, ?_⟩
  · rw [h0, Polynomial.map_zero] at hq
    exact Polynomial.map_injective (algebraMap _ L) (fun a b h => Subtype.ext h)
      (by rw [← hq, Polynomial.map_zero])
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpX

private theorem algOfSize_map2 {τ K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {g : ℕ} {y : τ → K}
    {x : K} (h : AlgOfSize2 g y x) : AlgOfSize2 g (fun i => φ (y i)) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hf : (fun o : Option τ => o.elim (φ x) fun i => φ (y i)) = fun o => φ.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [hf, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem mem_closure_iff_mem_algebraicClosure {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L) (x : L) :
    x ∈ (AlgebraicIndependent.matroid ℚ L).closure (Set.range t) ↔ x ∈ algebraicClosure (gen t) L := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    mem_algebraicClosure_iff, ← IntermediateField.isAlgebraic_adjoin_iff]

private theorem mem_alg_closure_of_alg_of_size {L τ : Type} [Field L] [CharZero L] {r g : ℕ} (t : Fin r → L) (y : τ → L)
    (hyi : AlgebraicIndependent ℚ y) (hy : ∀ i, y i ∈ algebraicClosure (gen t) L) {x : L}
    (hx : AlgOfSize2 g y x) : x ∈ algebraicClosure (gen t) L := by
  have h1 : x ∈ (AlgebraicIndependent.matroid ℚ L).closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact Size2.SpanBounds.is_algebraic_adjoin_of_alg_of_size9 hyi hx
  have hsub : Set.range y ⊆ (AlgebraicIndependent.matroid ℚ L).closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩; exact (mem_closure_iff_mem_algebraicClosure t _).mpr (hy i)
  have h2 := ((AlgebraicIndependent.matroid ℚ L).closure_subset_closure hsub).trans
    ((AlgebraicIndependent.matroid ℚ L).closure_closure (Set.range t)).subset h1
  exact (mem_closure_iff_mem_algebraicClosure t x).mp h2

private theorem two_le_rank_of_independent_pair {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L) (f : Option Unit → L)
    (hf : AlgebraicIndependent ℚ f) (hs : ∀ o, f o ∈ algebraicClosure (gen t) L) : 2 ≤ r := by
  classical
  have hFNeq : f none ≠ f (some ()) := fun h => by simpa using hf.injective h
  have hI : (AlgebraicIndependent.matroid ℚ L).Indep (Set.range f) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hf.to_subtype_range
  have hsub : Set.range f ⊆ (AlgebraicIndependent.matroid ℚ L).closure (Set.range t) := by
    rintro _ ⟨o, rfl⟩; exact (mem_closure_iff_mem_algebraicClosure t _).mpr (hs o)
  have hPairSub : ({f none, f (some ())} : Set L) ⊆ Set.range f := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨none, rfl⟩
    · exact ⟨some (), rfl⟩
  have hRangeCard : (Set.range t).encard ≤ r := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have h2 : ((2 : ℕ) : ℕ∞) ≤ r := by
    calc ((2 : ℕ) : ℕ∞) = ({f none, f (some ())} : Set L).encard := (Set.encard_pair hFNeq).symm
      _ ≤ (Set.range f).encard := Set.encard_le_encard hPairSub
      _ ≤ (AlgebraicIndependent.matroid ℚ L).eRk ((AlgebraicIndependent.matroid ℚ L).closure (Set.range t)) :=
        hI.encard_le_eRk_of_subset hsub
      _ = (AlgebraicIndependent.matroid ℚ L).eRk (Set.range t) := Matroid.eRk_closure_eq _ _
      _ ≤ (Set.range t).encard := Matroid.eRk_le_encard _ _
      _ ≤ r := hRangeCard
  exact_mod_cast h2

public theorem transcendence_rank_facts : TranscendenceRankInput := by
  intro E L _ _ _ X hX
  refine ⟨algebraicIndependent_option_transcendental E L X hX, ?_⟩
  intro _ g ι w i₀ r t hw hc ht hTDeg hYMem9
  have hint : ∀ x, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) x →
      x ∈ algebraicClosure (gen t) L := fun x h => by
    rw [mem_algebraicClosure_iff]; exact Specialization12.algebraic_gen_of_integral_adjoin h
  have hc' : algebraMap E.K L (w i₀) ≠ 0 := (map_ne_zero _).mpr hc
  have hXNeZero : X ≠ 0 := fun h => hX (by rw [h]; exact isAlgebraic_zero)
  have ha := hint _ hTDeg
  have hy : ∀ i, algebraMap E.K L (E.y i) ∈ algebraicClosure (gen t) L := fun i => by
    have hb := hint _ (hYMem9 i)
    have he : algebraMap E.K L (E.y i) =
        X * algebraMap E.K L (w i₀) * algebraMap E.K L (E.y i) * (X * algebraMap E.K L (w i₀))⁻¹ := by
      rw [mul_comm (X * algebraMap E.K L (w i₀)) (algebraMap E.K L (E.y i)),
        mul_inv_cancel_right₀ (mul_ne_zero hXNeZero hc')]
    rw [he]; exact mul_mem hb (inv_mem ha)
  have hind := algebraicIndependent_option_transcendental E L X hX
  have hyi : AlgebraicIndependent ℚ (fun i => algebraMap E.K L (E.y i)) :=
    (AlgebraicIndependent.option_iff.mp hind).1
  have hw' : ∀ l, algebraMap E.K L (w l) ∈ algebraicClosure (gen t) L := fun l =>
    mem_alg_closure_of_alg_of_size t _ hyi hy (algOfSize_map2 (algebraMap E.K L) (hw l))
  have hXm : X ∈ algebraicClosure (gen t) L := by
    have he : X = X * algebraMap E.K L (w i₀) * (algebraMap E.K L (w i₀))⁻¹ := by
      rw [mul_inv_cancel_right₀ hc']
    rw [he]; exact mul_mem ha (inv_mem (hw' i₀))
  have halg : ∀ x, x ∈ algebraicClosure (gen t) L → IsAlgebraic (gen t) x := fun x h =>
    (mem_algebraicClosure_iff).mp h
  refine ⟨?_, halg _ hXm, fun l => halg _ (mul_mem hXm (hw' l))⟩
  obtain ⟨i⟩ := ‹Nonempty E.τ›
  have hinj : Function.Injective (fun o : Option Unit => o.map fun _ => i) := by
    intro a b h
    rcases a with _ | ⟨⟨⟩⟩ <;> rcases b with _ | ⟨⟨⟩⟩
    · rfl
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rfl
  have hcomp := hind.comp _ hinj
  refine two_le_rank_of_independent_pair t _ hcomp fun o => ?_
  rcases o with _ | ⟨⟨⟩⟩
  · show X ∈ algebraicClosure (gen t) L
    exact hXm
  · show algebraMap E.K L (E.y i) ∈ algebraicClosure (gen t) L
    exact hy i

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift
