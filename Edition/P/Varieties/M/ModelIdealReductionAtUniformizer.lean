/- Reading edition
Shows model ideals are prime, saturated and contain no coordinate variable, and that their
integral models over a discrete valuation ring stay prime and flat with saturated prime
reduction modulo a uniformizer.
-/

import P.Varieties.V.ValuationModelsOfProjectiveForms
import P.Varieties.R.RankMinorsAndHomogeneousDeterminants

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.W.ModelReduction
open MvPolynomial IsLocalRing
theorem pow_mem_sup_span_of_approx {B : Type} [CommRing B] [IsNoetherianRing B] {J : Ideal B} (pr : J.IsPrime) {x p f : B} (h : ∀ k : ℕ, ∃ (e : ℕ) (g : B), x ^ e * f - p ^ k * g ∈ J) (n : f ∉ J) :
    ∃ e : ℕ, x ^ e ∈ J ⊔ Ideal.span {p} := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Ideal B, ∀ k g, g ∈ A k ↔ ∃ (e : ℕ) (c : B), x ^ e * p ^ k * g - f * c ∈ J :=
    ⟨fun k => ⟨⟨⟨{g | ∃ (e : ℕ) (c : B), x ^ e * p ^ k * g - f * c ∈ J}, fun ⟨e, c, a⟩ ⟨e', c', b⟩ => ⟨e + e', x ^ e' * c + x ^ e * c', by
      convert J.add_mem (J.mul_mem_left (x ^ e') a) (J.mul_mem_left (x ^ e) b) using 1
      ring⟩⟩, 0, 0, by simp⟩, fun r g ⟨e, c, a⟩ => ⟨e, r * c, by
        convert J.mul_mem_left r a using 1
        rw [smul_eq_mul]
        ring⟩⟩, fun _ _ => Iff.rfl⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian B B) ⟨A, monotone_nat_of_le_succ fun k g m => by
    obtain ⟨e, c, a⟩ := (hA _ _).1 m
    refine (hA _ _).2 ⟨e, p * c, ?_⟩
    convert J.mul_mem_left p a using 1
    ring⟩
  obtain ⟨e, g, a⟩ := h (k + 1)
  obtain ⟨e', c, b⟩ := (hA k g).1 ((hk _ k.le_succ).ge ((hA (k + 1) g).2 ⟨0, x ^ e, by
    convert J.neg_mem a using 1
    ring⟩))
  have q : (x ^ (e' + e) - c * p) * f ∈ J := by
    convert J.add_mem (J.mul_mem_left (x ^ e') a) (J.mul_mem_left p b) using 1
    ring
  exact ⟨e' + e, Submodule.mem_sup.2 ⟨_, (pr.mem_or_mem q).resolve_right n, _, Ideal.mem_span_singleton'.2 ⟨c, rfl⟩, sub_add_cancel _ _⟩⟩
variable {N n d a b : ℕ} {K : Type} [Field K] {I : Ideal (Poly2 N K)}
theorem model_homogeneousComponent_mem (m : importedIsModel n d a b I) {f : Poly2 N K} (hf : f ∈ I) (k : ℕ) : homogeneousComponent k f ∈ I := by
  have s : ∀ g ∈ Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}, ∀ q k, homogeneousComponent k (q * g) ∈ Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} := fun g h => by
    induction h using Submodule.span_induction with
    | mem g h => exact fun q k => (ProjectiveVarieties2.GeneratedIdeal.homogeneousComponent_mul_isHomogeneous q h.2 k).symm ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span h)
    | zero => exact fun q k => by simp
    | add g g' _ _ u v => exact fun q k => by rw [mul_add, map_add]; exact add_mem (u q k) (v q k)
    | smul r g _ u => exact fun q k => by rw [smul_eq_mul, ← mul_assoc]; exact u _ k
  refine (m.cut _).2 fun l => ((m.cut f).1 hf l).imp fun e he => ?_
  have := s _ he 1 (k + e)
  rwa [one_mul, mul_comm, ProjectiveVarieties2.GeneratedIdeal.homogeneousComponent_mul_isHomogeneous f (isHomogeneous_X_pow l e), if_pos (Nat.le_add_left e k), Nat.add_sub_cancel, mul_comm] at this
theorem isPrime_saturated_of_isModel (hSaturation4 : SaturationLaws) (m : importedIsModel n d a b I) : I.IsPrime ∧ hom_isSaturated I = I ∧ ∀ l, X l ∉ I := by
  have e : I = hom_isSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
  have s : hom_isSaturated I = I := (congrArg hom_isSaturated e).trans ((hSaturation4 N K _).2.1.trans e.symm)
  obtain ⟨P, pp, hP, h1⟩ := m.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (Poly2 N K) from RingHom.ext map_id, Ideal.map_id] at hP
  obtain rfl : P = I := (Ideal.ext hP : P = hom_isSaturated I).trans s
  exact ⟨pp, s, fun l h => X_ne_zero l (h1 _ h (isHomogeneous_X K l))⟩
theorem exists_canonical_comap_valuationSubring (hSaturation4 : SaturationLaws) (O : ValuationSubring K) [IsDiscreteValuationRing O] (m : importedIsModel n d a b I) {J : Ideal (Poly2 N O)} (hIndexJ : J = I.comap (map O.subtype))
    (int : ∃ P : Ideal (Poly2 N (ResidueField O)), P.IsPrime ∧ (∀ f, f ∈ P ↔ IsSaturated2 (J.map (map (residue O))) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0) (π : O) (ir : Irreducible π) :
    J.IsPrime ∧ Flat J ∧ (hom_isSaturated (J ⊔ Ideal.span {C π})).IsPrime ∧ ∀ l, X l ∉ hom_isSaturated (J ⊔ Ideal.span {C π}) ∧ ∀ (f : Poly2 N O) (m : ℕ), f ∉ J →
      f.IsHomogeneous m → ∃ (k e : ℕ) (f₀ : Poly2 N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ hom_isSaturated (J ⊔ Ideal.span {C π}) ∧ X l ^ e * f - C π ^ k * f₀ ∈ J := by
  have hResult := (isPrime_saturated_of_isModel hSaturation4 m).1
  have hJMemIff : ∀ f, f ∈ J ↔ map O.subtype f ∈ I := fun f => hIndexJ ▸ Iff.rfl
  have hJPrime : J.IsPrime := hIndexJ ▸ Ideal.comap_isPrime _ _
  have hom : ∀ f ∈ J, ∀ k, homogeneousComponent k f ∈ J := fun f h k => (hJMemIff _).2 (by
    convert model_homogeneousComponent_mem m ((hJMemIff f).1 h) k using 1
    ext α
    rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map, apply_ite O.subtype, map_zero])
  obtain ⟨P, pp, hP, h1⟩ := int
  have e : (J.map (map (residue O))).comap (map (residue O)) = J ⊔ Ideal.span {C π} := by
    rw [Ideal.comap_map_of_surjective _ (map_surjective _ residue_surjective), ← RingHom.ker_eq_comap_bot, ker_map, ker_residue, ir.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hCompEq : hom_isSaturated (J ⊔ Ideal.span {C π}) = P.comap (map (residue O)) := Ideal.ext fun f => by
    rw [Ideal.mem_comap, hP, ← e]
    exact forall_congr' fun l => exists_congr fun k => by rw [Ideal.mem_comap, map_mul, map_pow, map_X]
  have p0 : (hom_isSaturated (J ⊔ Ideal.span {C π})).IsPrime := hCompEq ▸ Ideal.comap_isPrime _ _
  have hXNotMem : ∀ l, X l ∉ hom_isSaturated (J ⊔ Ideal.span {C π}) := fun l h => by
    rw [hCompEq, Ideal.mem_comap, map_X] at h
    exact X_ne_zero l (h1 _ h (isHomogeneous_X _ l))
  refine ⟨hJPrime, fun u f u0 h => (hJPrime.mem_or_mem h).resolve_left fun c => hResult.ne_top (I.eq_top_of_isUnit_mem ((hJMemIff _).1 c) ?_), p0, fun l => ⟨hXNotMem l, fun f r binaryEquiv hf => by_contra fun no => ?_⟩⟩
  · rw [map_C]
    exact (Ne.isUnit fun z => u0 (Subtype.ext z)).map C
  have st : ∀ k : ℕ, ∃ (e : ℕ) (g : Poly2 N O), g.IsHomogeneous (e + r) ∧ X l ^ e * f - C π ^ k * g ∈ J := fun k => by
    induction k with
    | zero => exact ⟨0, f, by rwa [zero_add], by simp⟩
    | succ k ih =>
      obtain ⟨e, g, hg, q⟩ := ih
      obtain ⟨e', s⟩ := (by_contra fun c => no ⟨k, e, g, hg, c, q⟩ : g ∈ hom_isSaturated _) l
      obtain ⟨j, jJ, _, ht, s⟩ := Submodule.mem_sup.1 s
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
      have s' := congrArg (homogeneousComponent (e' + (e + r))) s
      rw [map_add, mul_comm t, homogeneousComponent_C_mul, homogeneousComponent_of_mem ((isHomogeneous_X_pow l e').mul hg), if_pos rfl] at s'
      refine ⟨e' + e, homogeneousComponent (e' + (e + r)) t, add_assoc e' e r ▸ homogeneousComponent_isHomogeneous _ _, ?_⟩
      convert J.add_mem (J.mul_mem_left (X l ^ e') q) (J.mul_mem_left (C π ^ k) (hom j jJ (e' + (e + r)))) using 1
      linear_combination (-C π ^ k) * s'
  obtain ⟨e, q⟩ := pow_mem_sup_span_of_approx hJPrime (fun k => (st k).imp fun _ h => h.imp fun _ h => h.2) binaryEquiv
  exact hXNotMem l (p0.mem_of_pow_mem e ((hSaturation4 N O _).1 q))
end ProjectiveVarieties2.W.ModelReduction
