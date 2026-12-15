/- Reading edition
Relates homogeneous dimension counts to regularity of a linear form modulo an ideal, finds
an integral linear form that is generically regular, and assembles these into the weighted
simplex statement.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ProjectiveVarieties2
namespace WeightedSimplexProof
open Module
variable {N : ℕ} {L : Type} [Field L]
theorem comp {l : Poly2 N L} (hl : l.IsHomogeneous 1) (k : ℕ) (c : Poly2 N L) : homogeneousComponent (k + 1) (l * c) = l * homogeneousComponent k c := by
  induction c using MvPolynomial.induction_on' with
  | monomial α a =>
    have h : (monomial α a : Poly2 N L).IsHomogeneous α.degree := isHomogeneous_monomial a rfl
    rw [homogeneousComponent_of_mem (hl.mul h), homogeneousComponent_of_mem h]
    by_cases e : k = α.degree
    · rw [ite_eq_left e, ite_eq_left (by omega)]
    · rw [ite_eq_right e, ite_eq_right (by omega), mul_zero]
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
theorem split {I : Ideal (Poly2 N L)} (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {l f : Poly2 N L} (hl : l.IsHomogeneous 1) {k : ℕ} (hf : f.IsHomogeneous (k + 1)) (h : f ∈ I ⊔ Ideal.span {l}) :
    ∃ c : Poly2 N L, c.IsHomogeneous k ∧ f - l * c ∈ I := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
  have := congrArg (homogeneousComponent (k + 1)) e
  rw [map_add, comp hl, homogeneousComponent_of_mem hf, ite_eq_left rfl] at this
  exact ⟨_, homogeneousComponent_isHomogeneous k c, (eq_sub_of_add_eq this) ▸ hI a ha _⟩
theorem dim {U : Type} [AddCommGroup U] [Module L U] (f : U →ₗ[L] U) (hf : Function.Injective f ∨ f = 0) (V W : Submodule L U) [FiniteDimensional L V] [FiniteDimensional L W] :
    finrank L ↥(W ⊔ V.map f) + finrank L ↥(V ⊓ W.comap f) = finrank L W + finrank L V := by
  rcases hf with hf | rfl
  · rw [(Submodule.equivMapOfInjective f hf (V ⊓ W.comap f)).finrank_eq, (Submodule.equivMapOfInjective f hf V).finrank_eq, ← Submodule.map_inf_eq_map_inf_comap, inf_comm,
      Submodule.finrank_sup_add_finrank_inf_eq]
  · rw [Submodule.map_zero, Submodule.comap_zero, sup_bot_eq, inf_top_eq]
theorem finiteDimensional_inf_homogeneousSubmodule (I : Ideal (Poly2 N L)) (k : ℕ) : FiniteDimensional L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree (Fin N) L k) fun _ h => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le h.2)
theorem nonZeroDivisor_iff_rank_eq {I : Ideal (Poly2 N L)} (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {l : Poly2 N L} (hl : l.IsHomogeneous 1) (k : ℕ) :
    (∀ f : Poly2 N L, f.IsHomogeneous k → l * f ∈ I → f ∈ I) ↔ homogeneousRank (I ⊔ Ideal.span {l}) (k + 1) + homogeneousRank I k = homogeneousRank I (k + 1) + homogeneousRank (⊤ : Ideal (Poly2 N L)) k := by
  have _i := finiteDimensional_inf_homogeneousSubmodule I (k + 1)
  have _j := finiteDimensional_inf_homogeneousSubmodule (⊤ : Ideal (Poly2 N L)) k
  have hm : ∀ f : Poly2 N L, f.IsHomogeneous k → (l * f).IsHomogeneous (k + 1) := fun f h => add_comm 1 k ▸ hl.mul h
  have h1 := dim (LinearMap.mulLeft L l) ((eq_or_ne l 0).symm.imp (fun h => mul_right_injective₀ h) fun h => by rw [h, LinearMap.mulLeft_zero_eq_zero])
    ((⊤ : Ideal (Poly2 N L)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) (I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1))
  have h2 : (I ⊔ Ideal.span {l}).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1) = (I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1)) ⊔
      ((⊤ : Ideal (Poly2 N L)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k).map (LinearMap.mulLeft L l) := by
    refine le_antisymm (fun f h => ?_) (sup_le (fun f h => ⟨Ideal.mem_sup_left h.1, h.2⟩) ?_)
    · obtain ⟨c, hc, m⟩ := split hI hl h.2 h.1
      exact Submodule.mem_sup.2 ⟨f - l * c, ⟨m, IsHomogeneous.sub h.2 (hm c hc)⟩, l * c, ⟨c, ⟨trivial, hc⟩, rfl⟩, sub_add_cancel _ _⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ⟨c, rfl⟩), hm c hc.2⟩
  have le : I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k ≤ ((⊤ : Ideal (Poly2 N L)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) ⊓
      (I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1)).comap (LinearMap.mulLeft L l) := fun f h => ⟨⟨trivial, h.2⟩, I.mul_mem_left l h.1, hm f h.2⟩
  unfold homogeneousRank
  rw [h2, ← h1, add_right_inj]
  refine ⟨fun h => by rw [le_antisymm le fun f p => ⟨h f p.1.2 p.2.1, p.1.2⟩], fun h f p q => ?_⟩
  exact ((Submodule.eq_of_le_of_finrank_eq le h).ge (show f ∈ _ from ⟨⟨trivial, p⟩, q, hm f p⟩)).1
def intLinearForm (R : Type) [CommRing R] (l : Fin N → ℤ) : Poly2 N R := ∑ i, C (l i : R) * X i
theorem isHomogeneous_intLinearForm (R : Type) [CommRing R] (l : Fin N → ℤ) : (intLinearForm R l).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
variable {A J : Type} [CommRing A]
theorem gen_option_elim_eq_sup (φ : A →+* L) (G : J → Poly2 N A) (l : Fin N → ℤ) : gen (quarterMin φ fun o : Option J => o.elim (intLinearForm A l) G) = gen (quarterMin φ G) ⊔ Ideal.span {intLinearForm L l} := by
  have : map φ (intLinearForm A l) = intLinearForm L l := by simp only [intLinearForm, map_sum, map_mul, map_X, map_intCast]
  rw [gen, Option.range_eq, Ideal.span_insert, sup_comm, ← this]
  rfl
theorem gen_one_eq_top (φ : A →+* L) : gen (quarterMin φ fun _ : Unit => (1 : Poly2 N A)) = ⊤ := (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨(), map_one _⟩)
theorem one2 (gb : GeneratorLaws) (fr : GridBoundary) (al : LinearFormNonZeroDivisor) [IsDomain A] [CharZero A] [Fintype J] (G : J → Poly2 N A) (d : J → ℕ) (h : ∀ j, (G j).IsHomogeneous (d j)) :
    ∃ (l : Fin N → ℤ) (e : ℕ), HoldsGenerically A fun L _ φ => ∀ k ≥ e, ∀ f : Poly2 N L, f.IsHomogeneous k → intLinearForm L l * f ∈ gen (quarterMin φ G) → f ∈ gen (quarterMin φ G) := by
  have _i : CharZero (FractionRing A) := charZero_of_injective_algebraMap (IsFractionRing.injective A _)
  obtain ⟨l, e, hl⟩ := al N (FractionRing A) J (quarterMin (algebraMap A _) G) d fun j => (h j).map _
  obtain ⟨u, u0, hu⟩ := fr N A (FractionRing A) J G d h
  obtain ⟨v, v0, hWitness⟩ := fr N A (FractionRing A) (Option J) (fun o => o.elim (intLinearForm A l) G) (fun o => o.elim 1 d) (by rintro (_ | j); exacts [isHomogeneous_intLinearForm A l, h j])
  obtain ⟨w, hW, hw⟩ := fr N A (FractionRing A) Unit (fun _ => 1) (fun _ => 0) fun _ => isHomogeneous_one _ _
  refine ⟨l, e, u * v * w, mul_ne_zero (mul_ne_zero u0 v0) hW, fun L _ φ n k hk => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at n
  have p := hu L φ n.1.1
  have q := hWitness L φ n.1.2
  have r := hw L φ n.2
  simp only [gen_option_elim_eq_sup, gen_one_eq_top] at p q r
  rw [nonZeroDivisor_iff_rank_eq ((gb N L J (quarterMin φ G)).2.1 d fun j => (h j).map φ).1 (isHomogeneous_intLinearForm L l), p, p, q, r]
  exact (nonZeroDivisor_iff_rank_eq ((gb N _ J (quarterMin (algebraMap A (FractionRing A)) G)).2.1 d fun j => (h j).map _).1 (isHomogeneous_intLinearForm _ l) k).1 (hl k hk)
end WeightedSimplexProof
open WeightedSimplexProof in
theorem weighted_simplex_of_generator_laws : GeneratorLaws → GridBoundary → LinearFormNonZeroDivisor → RegularityCriterion → weightedSimplex := by
  intro gb fr al hAux N A J _ _ _ _ G d h
  obtain ⟨l, e, u, u0, hu⟩ := one2 gb fr al G d h
  obtain ⟨l', e', v, v0, hWitness⟩ := one2 gb fr al (fun o : Option J => o.elim (intLinearForm A l) G) (fun o => o.elim 1 d) (by rintro (_ | j); exacts [isHomogeneous_intLinearForm A l, h j])
  refine ⟨max e e', u * v, mul_ne_zero u0 v0, fun L _ φ n => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have q := hWitness L φ n.2
  simp only [gen_option_elim_eq_sup] at q
  exact hAux N _ L _ (intLinearForm L l) (intLinearForm L l') (isHomogeneous_intLinearForm L l) (isHomogeneous_intLinearForm L l') ((gb N L J (quarterMin φ G)).2.1 d fun j => (h j).map φ).1 fun k hk f hf =>
    ⟨hu L φ n.1 k ((le_max_left _ _).trans hk) f hf, q k ((le_max_right _ _).trans hk) f hf⟩
end ProjectiveVarieties2
