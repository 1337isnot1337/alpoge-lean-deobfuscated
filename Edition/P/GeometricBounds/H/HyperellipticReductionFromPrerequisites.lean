/- Reading edition
Uses the bundled curve arithmetic prerequisites and normalized polynomial pairs to
construct a specialization map for hyperelliptic reduction at finite places.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace hyperelliptic_reduction_from_inputs
open IsDedekindDomain

section Lifting5
variable {O : Type} [CommRing O] (G₀ : O[X])

def quadraticRelation : O[X][X] := X ^ 2 - C G₀

variable {M : Type} [CommRing M] (i : O →+* M) (t z : M)

def lift (h : z ^ 2 = eval₂ i t G₀) : AdjoinRoot (quadraticRelation G₀) →+* M :=
  AdjoinRoot.lift (eval₂RingHom i t) z (by simp [quadraticRelation, h])

lemma lift_mk_linear (h : z ^ 2 = eval₂ i t G₀) (P Q : O[X]) :
    lift G₀ i t z h (AdjoinRoot.mk _ (C P + C Q * X)) = eval₂ i t P + eval₂ i t Q * z := by
  simp [lift]

lemma lift_of2 (h : z ^ 2 = eval₂ i t G₀) (P : O[X]) :
    lift G₀ i t z h (AdjoinRoot.of _ P) = eval₂ i t P := by
  simp [lift]

lemma lift_root2 (h : z ^ 2 = eval₂ i t G₀) : lift G₀ i t z h (AdjoinRoot.root _) = z := by
  simp [lift]

lemma quadratic_relation_monic : (quadraticRelation G₀).Monic := monic_X_pow_sub_C _ two_ne_zero

variable [Nontrivial O]

lemma nat_degree_quadratic_relation : (quadraticRelation G₀).natDegree = 2 := natDegree_X_pow_sub_C

lemma exists_linear_repr_adjoin_root (r : AdjoinRoot (quadraticRelation G₀)) :
    ∃ P Q : O[X], r = AdjoinRoot.mk _ (C P + C Q * X) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨(p %ₘ quadraticRelation G₀).coeff 0, (p %ₘ quadraticRelation G₀).coeff 1, ?_⟩
  have hNonzero : quadraticRelation G₀ ≠ 1 := by
    intro h; have := nat_degree_quadratic_relation G₀; rw [h] at this; simp at this
  have hDegLeOne : (p %ₘ quadraticRelation G₀).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p (quadratic_relation_monic G₀) hNonzero
    rw [nat_degree_quadratic_relation] at this; omega
  have h2 := eq_X_add_C_of_natDegree_le_one hDegLeOne
  rw [add_comm, ← h2, AdjoinRoot.mk_eq_mk]
  refine ⟨p /ₘ quadraticRelation G₀, ?_⟩
  have := modByMonic_add_div p (quadraticRelation G₀)
  linear_combination (-1 : O[X][X]) * this

end Lifting5

section Loc
variable {R K L : Type} [CommRing R] [Field K] [Field L] (φ : R →+* K) (ψ : R →+* L)

def sub2 : Subring K where
  carrier := {f | ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], ?_⟩
    simp only [map_add, map_mul]; linear_combination (φ b') * h + (φ b) * h'
  mul_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
    simp only [map_mul]; linear_combination (f' * φ b') * h + φ a * h'
  neg_mem' := by
    rintro f ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by simp only [map_neg]; linear_combination -h⟩

variable {φ ψ} (hValuationRing3 : ∀ f : K, f ∈ sub2 φ ψ ∨ f⁻¹ ∈ sub2 φ ψ)

def fractionValuationSubring2 : ValuationSubring K := { sub2 φ ψ with mem_or_inv_mem' := hValuationRing3 }

lemma mem_fraction_valuation_subring_iff {f : K} : f ∈ fractionValuationSubring2 hValuationRing3 ↔ ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a := Iff.rfl

def fractionReduction3 (f : fractionValuationSubring2 hValuationRing3) : L :=
  ψ ((mem_fraction_valuation_subring_iff hValuationRing3).1 f.2).choose / ψ ((mem_fraction_valuation_subring_iff hValuationRing3).1 f.2).choose_spec.choose

variable (hφ : Function.Injective φ)
include hφ

lemma reduced_fraction_eq_of_cross_mul {f : K} {a b a' b' : R} (hb : ψ b ≠ 0) (h : f * φ b = φ a) (hb' : ψ b' ≠ 0)
    (h' : f * φ b' = φ a') : ψ a / ψ b = ψ a' / ψ b' := by
  have : a * b' = a' * b := hφ (by simp only [map_mul, ← h, ← h']; ring)
  rw [div_eq_div_iff hb hb', ← map_mul, this, map_mul]

lemma fraction_reduction_eq_div2 (f : fractionValuationSubring2 hValuationRing3) {a b : R} (hb : ψ b ≠ 0) (h : f.1 * φ b = φ a) :
    fractionReduction3 hValuationRing3 f = ψ a / ψ b := by
  have hs := ((mem_fraction_valuation_subring_iff hValuationRing3).1 f.2).choose_spec.choose_spec
  exact reduced_fraction_eq_of_cross_mul hφ hs.1 hs.2 hb h

def fractionReductionMap : fractionValuationSubring2 hValuationRing3 →+* L where
  toFun := fractionReduction3 hValuationRing3
  map_one' := by rw [fraction_reduction_eq_div2 hValuationRing3 hφ 1 (a := 1) (b := 1) (by simp) (by simp)]; simp
  map_zero' := by rw [fraction_reduction_eq_div2 hValuationRing3 hφ 0 (a := 0) (b := 1) (by simp) (by simp)]; simp
  map_mul' f f' := by
    obtain ⟨a, b, hb, h⟩ := (mem_fraction_valuation_subring_iff hValuationRing3).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (mem_fraction_valuation_subring_iff hValuationRing3).1 f'.2
    rw [fraction_reduction_eq_div2 hValuationRing3 hφ f hb h, fraction_reduction_eq_div2 hValuationRing3 hφ f' hb' h',
      fraction_reduction_eq_div2 hValuationRing3 hφ (f * f') (a := a * a') (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, MulMemClass.coe_mul]
            linear_combination (f'.1 * φ b') * h + φ a * h')]
    rw [map_mul, map_mul, mul_div_mul_comm]
  map_add' f f' := by
    obtain ⟨a, b, hb, h⟩ := (mem_fraction_valuation_subring_iff hValuationRing3).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (mem_fraction_valuation_subring_iff hValuationRing3).1 f'.2
    rw [fraction_reduction_eq_div2 hValuationRing3 hφ f hb h, fraction_reduction_eq_div2 hValuationRing3 hφ f' hb' h',
      fraction_reduction_eq_div2 hValuationRing3 hφ (f + f') (a := a * b' + a' * b) (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, map_add, AddMemClass.coe_add]
            linear_combination (φ b') * h + (φ b) * h')]
    rw [div_add_div _ _ hb hb']; simp only [map_add, map_mul]; ring

lemma fraction_reduction_map_apply_image (a : R) (hm : φ a ∈ fractionValuationSubring2 hValuationRing3) : fractionReductionMap hValuationRing3 hφ ⟨φ a, hm⟩ = ψ a := by
  change fractionReduction3 hValuationRing3 _ = _
  rw [fraction_reduction_eq_div2 hValuationRing3 hφ _ (a := a) (b := 1) (by simp) (by simp)]; simp

lemma inv_mem_fraction_reduction_range (ℓ : L) (hℓ : ℓ ∈ (fractionReductionMap hValuationRing3 hφ).range) : ℓ⁻¹ ∈ (fractionReductionMap hValuationRing3 hφ).range := by
  obtain ⟨f, rfl⟩ := hℓ
  obtain ⟨a, b, hb, h⟩ := (mem_fraction_valuation_subring_iff hValuationRing3).1 f.2
  change (fractionReduction3 hValuationRing3 f)⁻¹ ∈ _
  rw [fraction_reduction_eq_div2 hValuationRing3 hφ f hb h]
  by_cases ha : ψ a = 0
  · rw [ha, zero_div, inv_zero]; exact zero_mem _
  have hφa : φ a ≠ 0 := fun h0 => ha (by rw [hφ (h0.trans (map_zero φ).symm), map_zero])
  have hm : φ b / φ a ∈ fractionValuationSubring2 hValuationRing3 := (mem_fraction_valuation_subring_iff hValuationRing3).2 ⟨b, a, ha, div_mul_cancel₀ _ hφa⟩
  refine ⟨⟨_, hm⟩, ?_⟩
  change fractionReduction3 hValuationRing3 _ = _
  rw [fraction_reduction_eq_div2 hValuationRing3 hφ _ ha (div_mul_cancel₀ _ hφa), inv_div]

end Loc

section Places
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

abbrev ring : ValuationSubring F := w.maximalIdeal.valuationSubringAtPrime F

lemma mem_ring_iff_finite_place_le_one (a : F) : a ∈ ring w ↔ w a ≤ 1 := by
  have : w a ≤ 1 ↔ w.maximalIdeal.valuation F a ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)
  rw [this, ring, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact Valuation.mem_valuationSubring_iff _ _

abbrev ResidueField5 : Type := IsLocalRing.ResidueField (ring w)

instance : Finite (ResidueField5 w) := by
  have : Finite (𝓞 F ⧸ w.maximalIdeal.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.maximalIdeal.ne_bot
  exact Finite.of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal w.maximalIdeal.asIdeal (ring w)).toEquiv

abbrev residueMap3 : ring w →+* ResidueField5 w := IsLocalRing.residue _

lemma residue_eq_zero_iff_finite_place_lt_one (a : ring w) : residueMap3 w a = 0 ↔ w a.1 < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  have h1 := (ring w).mem_nonunits_iff_exists_mem_maximalIdeal (a := a.1)
  rw [(ring w).mem_nonunits_iff_or, mem_ring_iff_finite_place_le_one] at h1
  by_cases h0 : a.1 = 0
  · have : a = 0 := Subtype.ext h0
    simp [this]
  have hpos : 0 < w a.1 := FinitePlace.pos_iff.2 h0
  rw [map_inv₀, not_le, one_lt_inv₀ hpos] at h1
  constructor
  · intro h
    rcases h1.2 ⟨a.2, h⟩ with h2 | h2
    · exact absurd h2 h0
    · exact h2
  · intro h
    obtain ⟨_, hm⟩ := h1.1 (Or.inr h)
    exact hm

lemma exists_common_scale_with_nonzero_reduction (p q : F[X]) (h : p ≠ 0 ∨ q ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ P Q : (ring w)[X],
    p = C c * P.map (ring w).subtype ∧ q = C c * Q.map (ring w).subtype ∧
      (P.map (residueMap3 w) ≠ 0 ∨ Q.map (residueMap3 w) ≠ 0) := by
  classical
  have hNonzero : (p.coeffs ∪ q.coeffs).Nonempty := by
    rcases h with h | h
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_left
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_right
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun d => w d) hNonzero
  have hc0 : c ≠ 0 := by
    rcases Finset.mem_union.1 hc with hc | hc <;>
    · obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc; exact mem_support_iff.1 hn
  have hwc : 0 < w c := FinitePlace.pos_iff.2 hc0
  have hbound : ∀ r : F[X], (∀ n, r.coeff n ≠ 0 → r.coeff n ∈ p.coeffs ∪ q.coeffs) →
      ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring := by
    intro r hr d hd
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hd
    rw [coeff_C_mul]
    have : r.coeff n ≠ 0 := by intro h0; apply mem_support_iff.1 hn; rw [coeff_C_mul, h0, mul_zero]
    change _ ∈ ring w
    rw [mem_ring_iff_finite_place_le_one, map_mul, map_inv₀, inv_mul_le_iff₀ hwc, mul_one]
    exact hmax _ (hr n this)
  have hp := hbound p (fun n hn => Finset.mem_union_left _ (coeff_mem_coeffs hn))
  have hq := hbound q (fun n hn => Finset.mem_union_right _ (coeff_mem_coeffs hn))
  have back : ∀ r : F[X], r = C c * (C c⁻¹ * r) := fun r => by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have one : ∀ (r : F[X]) (hr : ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring) (n : ℕ),
      c = r.coeff n → ((C c⁻¹ * r).toSubring _ hr).map (residueMap3 w) ≠ 0 := by
    intro r hr n hn h0
    have h1 : ((C c⁻¹ * r).toSubring _ hr).coeff n = 1 :=
      Subtype.ext (by rw [coeff_toSubring, coeff_C_mul, ← hn, inv_mul_cancel₀ hc0]; rfl)
    have := congrArg (fun P => P.coeff n) h0
    simp only [coeff_map, coeff_zero] at this
    rw [h1, map_one] at this
    exact one_ne_zero this
  refine ⟨c, hc0, (C c⁻¹ * p).toSubring _ hp, (C c⁻¹ * q).toSubring _ hq, ?_, ?_, ?_⟩
  · exact (back p).trans (congrArg _ (map_toSubring _ _ hp).symm)
  · exact (back q).trans (congrArg _ (map_toSubring _ _ hq).symm)
  · rcases Finset.mem_union.1 hc with hc' | hc'
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inl (one p hp n hn)
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inr (one q hq n hn)

end Places

lemma eval_map_int_cast2 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : B) (G : ℤ[X]) :
    eval₂ f t (G.map (Int.castRingHom A)) = eval₂ (Int.castRingHom B) t G := by
  rw [eval₂_map]; congr 1; exact RingHom.ext_int _ _

theorem good_reduction_of_matching_and_normality : CurveReductionReduction := by
  intro b F K _ _ _ _ G N x y w hG hN hH
  have hBasic := b.matching2
  have hNormal := b.normal
  have hNF : (N : F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hN; exact zero_ne_one hN
  obtain ⟨hTwoNe, hSepSpec, hDegBound⟩ := hG F hNF
  have hNAux : (N : ResidueField5 w) ≠ 0 := by
    rw [← map_intCast (residueMap3 w), Ne, residue_eq_zero_iff_finite_place_lt_one, not_lt]
    have : ((N : ring w) : F) = N := by push_cast; rfl
    rw [this, hN]
  obtain ⟨hTwoPowKappaLe, hKappa, hCardBound⟩ := hG (ResidueField5 w) hNAux
  obtain ⟨L, _, _, xBar, yb, hErrorBound⟩ := hBasic (ResidueField5 w) (G.map (Int.castRingHom _))
  have hNormalF := hNormal F K _ x y hTwoNe hSepSpec hDegBound hH
  have hNormalRed := hNormal (ResidueField5 w) L _ xBar yb hTwoPowKappaLe hKappa hCardBound hErrorBound
  let gMapped : (ring w)[X] := G.map (Int.castRingHom _)
  let i : ring w →+* K := (algebraMap F K).comp (ring w).subtype
  let j : ring w →+* L := (algebraMap (ResidueField5 w) L).comp (residueMap3 w)
  have hy : y ^ 2 = eval₂ i x gMapped := by rw [hH.2.1, aeval_def, eval_map_int_cast2, eval_map_int_cast2]
  have hyb : yb ^ 2 = eval₂ j xBar gMapped := by rw [hErrorBound.2.1, aeval_def, eval_map_int_cast2, eval_map_int_cast2]
  obtain ⟨φ, hPhiDef⟩ : ∃ φ, φ = lift gMapped i x y hy := ⟨_, rfl⟩
  obtain ⟨ψ, hPsiDef⟩ : ∃ ψ, ψ = lift gMapped j xBar yb hyb := ⟨_, rfl⟩
  have hPhiMk : ∀ P Q : (ring w)[X], φ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval x (P.map (ring w).subtype) + aeval x (Q.map (ring w).subtype) * y := by
    intro P Q; rw [hPhiDef, lift_mk_linear, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have hPsiMk : ∀ P Q : (ring w)[X], ψ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval xBar (P.map (residueMap3 w)) + aeval xBar (Q.map (residueMap3 w)) * yb := by
    intro P Q; rw [hPsiDef, lift_mk_linear, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have hφc : ∀ o : ring w, φ (AdjoinRoot.of _ (C o)) = algebraMap F K o := by
    intro o; rw [hPhiDef, lift_of2, eval₂_C]; rfl
  have hPsiOf : ∀ o : ring w, ψ (AdjoinRoot.of _ (C o)) = algebraMap (ResidueField5 w) L (residueMap3 w o) := by
    intro o; rw [hPsiDef, lift_of2, eval₂_C]; rfl
  have hPhiX : φ (AdjoinRoot.of _ X) = x := by rw [hPhiDef, lift_of2, eval₂_X]
  have hPsiX : ψ (AdjoinRoot.of _ X) = xBar := by rw [hPsiDef, lift_of2, eval₂_X]
  have hPhiRoot : φ (AdjoinRoot.root _) = y := by rw [hPhiDef, lift_root2]
  have hPsiRoot : ψ (AdjoinRoot.root _) = yb := by rw [hPsiDef, lift_root2]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨P, Q, rfl⟩ := exists_linear_repr_adjoin_root gMapped r
    rw [hPhiMk] at hr
    obtain ⟨hP, hQ⟩ := hNormalF.2.1 _ _ hr
    rw [Polynomial.map_eq_zero_iff Subtype.val_injective] at hP hQ
    simp [hP, hQ]
  have hSpecNonzero : ∀ P Q : (ring w)[X], P.map (residueMap3 w) ≠ 0 ∨ Q.map (residueMap3 w) ≠ 0 →
      ψ (AdjoinRoot.mk _ (C P + C Q * X)) ≠ 0 := by
    intro P Q h h0
    rw [hPsiMk] at h0
    obtain ⟨h1, h2⟩ := hNormalRed.2.1 _ _ h0
    tauto
  have hDecomp : ∀ (p q : F[X]) (c : F) (P Q : (ring w)[X]), p = C c * P.map (ring w).subtype →
      q = C c * Q.map (ring w).subtype →
        aeval x p + aeval x q * y = algebraMap F K c * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
    intro p q c P Q hp hq
    rw [hPhiMk, hp, hq]; simp only [map_mul, aeval_C]; ring
  have hValuationRing3 : ∀ f : K, f ∈ sub2 φ ψ ∨ f⁻¹ ∈ sub2 φ ψ := by
    intro f
    by_cases hf : f = 0
    · left; rw [hf]; exact zero_mem _
    obtain ⟨⟨p, q, s, hs, hfEq⟩, -⟩ := hNormalF.2.2 f
    have hxs : aeval x s ≠ 0 := fun h0 => hH.1 ⟨s, hs, h0⟩
    have hpq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at hfEq
      simp only [map_zero, zero_mul, add_zero, mul_eq_zero] at hfEq
      tauto
    obtain ⟨c₁, hc₁, S₁, S₂, hS₁, hS₂, hsEq⟩ := exists_common_scale_with_nonzero_reduction w s 0 (Or.inl hs)
    obtain ⟨c₂, hc₂, P, Q, hP, hQ, hpqEq⟩ := exists_common_scale_with_nonzero_reduction w p q hpq
    have e1 := hDecomp s 0 c₁ S₁ S₂ hS₁ hS₂
    have e2 := hDecomp p q c₂ P Q hP hQ
    simp only [map_zero, zero_mul, add_zero] at e1
    have hcOneNe : algebraMap F K c₁ ≠ 0 := (_root_.map_ne_zero _).2 hc₁
    have key : f * φ (AdjoinRoot.mk _ (C S₁ + C S₂ * X)) =
        algebraMap F K (c₂ / c₁) * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
      have h3 := hfEq
      rw [e1, e2] at h3
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff hcOneNe]
      linear_combination h3
    by_cases hc : w (c₂ / c₁) ≤ 1
    · left
      refine ⟨AdjoinRoot.of _ (C ⟨_, (mem_ring_iff_finite_place_le_one w _).2 hc⟩) * AdjoinRoot.mk _ (C P + C Q * X),
        AdjoinRoot.mk _ (C S₁ + C S₂ * X), hSpecNonzero _ _ hsEq, ?_⟩
      rw [map_mul, hφc, key]
    · right
      have hc' : w (c₂ / c₁)⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc))
      refine ⟨AdjoinRoot.of _ (C ⟨_, (mem_ring_iff_finite_place_le_one w _).2 hc'⟩) * AdjoinRoot.mk _ (C S₁ + C S₂ * X),
        AdjoinRoot.mk _ (C P + C Q * X), hSpecNonzero _ _ hpqEq, ?_⟩
      have hRatioNe : algebraMap F K (c₂ / c₁) ≠ 0 := (_root_.map_ne_zero _).2 (div_ne_zero hc₂ hc₁)
      rw [map_mul, hφc]
      change _ = algebraMap F K (c₂ / c₁)⁻¹ * _
      rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ hRatioNe, mul_left_comm, ← key, ← mul_assoc,
        inv_mul_cancel₀ hf, one_mul]
  have hmem : ∀ r, φ r ∈ fractionValuationSubring2 hValuationRing3 := fun r => (mem_fraction_valuation_subring_iff hValuationRing3).2 ⟨r, 1, by simp, by simp⟩
  have hconst : ∀ a : F, algebraMap F K a ∈ fractionValuationSubring2 hValuationRing3 ↔ w a ≤ 1 := by
    intro a
    constructor
    · rintro ⟨c, b, hb, h⟩
      by_contra hlt
      rw [not_le] at hlt
      have ha : a ≠ 0 := by rintro rfl; rw [map_zero] at hlt; linarith
      have hlt' : w a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
      have hres : residueMap3 w ⟨a⁻¹, (mem_ring_iff_finite_place_le_one w _).2 hlt'.le⟩ = 0 := (residue_eq_zero_iff_finite_place_lt_one w _).2 hlt'
      have hbc : b = AdjoinRoot.of _ (C ⟨a⁻¹, (mem_ring_iff_finite_place_le_one w _).2 hlt'.le⟩) * c := by
        apply hφ
        rw [map_mul, hφc, ← h]
        change _ = algebraMap F K a⁻¹ * _
        rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero _).2 ha), one_mul]
      apply hb
      rw [hbc, map_mul, hPsiOf, hres, map_zero, zero_mul]
    · intro ha
      have := hmem (AdjoinRoot.of _ (C ⟨a, (mem_ring_iff_finite_place_le_one w _).2 ha⟩))
      rwa [hφc] at this
  let ρ := fractionReductionMap hValuationRing3 hφ
  have hRhoPhi : ∀ r, ρ ⟨φ r, hmem r⟩ = ψ r := fun r => fraction_reduction_map_apply_image hValuationRing3 hφ r (hmem r)
  have hsurj : Function.Surjective ρ := by
    let S : Subalgebra (ResidueField5 w) L :=
      { ρ.range.toSubsemiring with
        algebraMap_mem' := by
          intro c
          obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
          exact ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, by rw [hRhoPhi, hPsiOf]⟩ }
    let E : IntermediateField (ResidueField5 w) L :=
      S.toIntermediateField (fun ℓ hℓ => inv_mem_fraction_reduction_range hValuationRing3 hφ ℓ hℓ)
    have hE : adjoin (ResidueField5 w) {xBar, yb} ≤ E := by
      rw [adjoin_le_iff]
      rintro ℓ (rfl | rfl)
      · exact ⟨⟨_, hmem (AdjoinRoot.of _ X)⟩, by rw [hRhoPhi, hPsiX]⟩
      · exact ⟨⟨_, hmem (AdjoinRoot.root _)⟩, by rw [hRhoPhi, hPsiRoot]⟩
    rw [hErrorBound.2.2] at hE
    intro ℓ
    exact hE (IntermediateField.mem_top (x := ℓ))
  have hx : x ∈ fractionValuationSubring2 hValuationRing3 := hPhiX ▸ hmem _
  have hRhoX : ρ ⟨x, hx⟩ = xBar := by
    have : (⟨x, hx⟩ : fractionValuationSubring2 hValuationRing3) = ⟨φ (AdjoinRoot.of _ X), hmem _⟩ := Subtype.ext hPhiX.symm
    rw [this, hRhoPhi, hPsiX]
  have hy' : y ∈ fractionValuationSubring2 hValuationRing3 := hPhiRoot ▸ hmem _
  have hRhoY : ρ ⟨y, hy'⟩ = yb := by
    have : (⟨y, hy'⟩ : fractionValuationSubring2 hValuationRing3) = ⟨φ (AdjoinRoot.root _), hmem _⟩ := Subtype.ext hPhiRoot.symm
    rw [this, hRhoPhi, hPsiRoot]
  refine ⟨fractionValuationSubring2 hValuationRing3, ResidueField5 w, L, inferInstance, inferInstance, inferInstance, ρ, hx, hy',
    inferInstance, hNAux, ⟨hconst, hsurj, ?_, ?_, ?_⟩, ?_⟩
  · ext ℓ
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hwa : w a ≤ 1 := (hconst a).1 (ha ▸ f.2)
      have : f = ⟨φ (AdjoinRoot.of _ (C ⟨a, (mem_ring_iff_finite_place_le_one w _).2 hwa⟩)), hmem _⟩ :=
        Subtype.ext (ha.symm.trans (hφc ⟨a, (mem_ring_iff_finite_place_le_one w _).2 hwa⟩).symm :)
      rw [this, hRhoPhi, hPsiOf]
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, ⟨o.1, (hφc o).symm⟩, ?_⟩
      rw [hRhoPhi, hPsiOf]
  · rw [hRhoX]
    rintro ⟨c, hc⟩
    exact hErrorBound.1 (hc ▸ isAlgebraic_algebraMap c)
  · rw [hRhoX, hNormalRed.1, hNormalF.1]
  · rw [hRhoX, hRhoY]
    exact hErrorBound

end hyperelliptic_reduction_from_inputs

theorem hyperelliptic_reduction_from_inputs : CurveReductionReduction := by
  exact hyperelliptic_reduction_from_inputs.good_reduction_of_matching_and_normality

end ArithmeticCore.MilnorWood2.Algebra3
