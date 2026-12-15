/- Reading edition
Constructs a finite set of algebraic frame and torsion values when j is algebraic, and
relates weighted local frame congruences to ramification and height estimates.
-/

module
public import P.AdditionalResults.V.ValuationBoundsForHeckeFrameLifts
public import P.AdditionalResults.N.NonCMHeckeValuesAndFrobeniusLifts
public import P.Consequences.H.HeightAfterSubtracting1728Part2
public import P.Consequences.N.NumberFieldHeightPlaceExpansion
public import P.Consequences.F.FiniteProjectiveVanishingSupportPart2
public import P.Consequences.H.HeightInvarianceViaEmbeddingProductsPart2

@[expose] public section

open ArithmeticResults StatementData UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace LargeGaloisImages.I
open H A
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]

def scaledOrbitSet (p : ℕ) (τ : ℍ) : Set ℂ := {z | z ^ 3 = modularJ τ} ∪ {z | z ^ 2 = modularJ τ - 1728} ∪ (frickeTorsionValue p · τ) '' {a | a ≠ 0}

theorem frame_and_torsion_values_finite (τ : ℍ) : (scaledOrbitSet p τ).Finite :=
  have h : ∀ (n : ℕ) (t : ℂ), {z | z ^ (n + 1) = t}.Finite := fun n t =>
    (Polynomial.nthRoots (n + 1) t).finite_toSet.subset fun _ => (Polynomial.mem_nthRoots n.succ_pos).2
  ((h 2 _).union (h 1 _)).union (Set.toFinite _)

theorem frame_and_torsion_values_integral {τ : ℍ} (h : IsIntegral ℚ (modularJ τ)) : ∀ z ∈ scaledOrbitSet p τ, IsIntegral ℚ z := fun z hz => isIntegral_of_mem_valuationSubrings fun O o => by
  rcases hz with (e | e) | ⟨a, ha, rfl⟩
  · exact mem_of_pow_mem3 (n := 3) (by simp) (e.out ▸ o _ h)
  · exact mem_of_pow_mem3 (n := 2) (by simp) (e.out ▸ sub_mem (o _ h) (natCast_mem O 1728))
  · exact torsion_value_mem_of_j_mem (o _ (by simpa using isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (6 * p)⁻¹))) (o _ h) ha

theorem mem_subfield_of_torsion_subset {F : Subfield ℂ} {τ : ℍ} (h : scaledOrbitSet p τ ⊆ F) {Q : SixthRootPoint} (c : WithoutComplexMultiplication2 Q.τ) (e : modularJ Q.τ = modularJ τ) :
    Q.c₄ ∈ F ∧ Q.c₆ ∈ F ∧ modularJ τ ∈ F ∧ ∀ a b, b ≠ 0 → frickeTorsionValue p a Q.τ = frickeTorsionValue p b τ → Q.x p a ∈ F := by
  have hcFourMem : Q.c₄ ∈ F := h (.inl (.inl ((j_eq_c4_cube Q).symm.trans e)))
  have hcSixMem : Q.c₆ ∈ F := h (.inl (.inr (e ▸ (j_sub_1728_eq_c6_sq Q).symm)))
  refine ⟨hcFourMem, hcSixMem, e ▸ j_eq_c4_cube Q ▸ pow_mem hcFourMem 3, fun a b hb x => ?_⟩
  have hcFourNe : Q.c₄ ≠ 0 := fun z => (j_ne_zero_and_1728_of_non_cm c).1 (by simp [j_eq_c4_cube, z])
  have hcSixNe : Q.c₆ ≠ 0 := fun z => (j_ne_zero_and_1728_of_non_cm c).2 (sub_eq_zero.1 (by simp [j_sub_1728_eq_c6_sq, z]))
  have := natCast_ne_zero3 (N := p)
  convert div_mem (h (.inr ⟨b, hb, x.symm⟩)) (mul_mem (mul_mem (natCast_mem F (12 * p)) hcFourMem) hcSixMem) using 1
  rw [scaledTorsionX_eq]; push_cast; field_simp

theorem zeta {O : ValuationSubring ℂ} (h : O.valuation p = 1) {a b : ZMod p}
    (n : O.valuation (ZMod.stdAddChar a - ZMod.stdAddChar b) < 1) : a = b := by
  by_contra c
  have m : ∀ x : ZMod p, O.valuation (ZMod.stdAddChar x) ≤ 1 := fun x => valuation_le_one_of_mem3 (mem_of_pow_mem3 (Fact.out : p.Prime).ne_zero (by
    rw [← AddChar.map_nsmul_eq_pow]; simp [one_mem]))
  have k : ∀ i : ℕ, O.valuation (ZMod.stdAddChar ((i : ZMod p) * (a - b)) - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := valuation_mul_sub_mul_lt_one3 ((map_mul _ _ _).trans_le (mul_le_one' (m _) (m _))) (m (-b)) (valuation_mul_sub_mul_lt_one3 (m _) (m b) ih n)
        (show O.valuation (ZMod.stdAddChar (-b) - _) < 1 by simp)
      simp only [one_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
      convert this using 4
      push_cast; ring
  have := Valuation.map_sum_lt O.valuation one_ne_zero fun (x : ZMod p) (_ : x ∈ univ) => k x.val
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero, c, h] at this

theorem valuation_eq_exp_neg_order3 {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : x ≠ 0) : w.valuation L x = WithZero.exp (-projectiveVanishingOrder w x) := by
  rw [projectiveVanishingOrder, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 h)]

theorem valuation_natCast_eq_one_of_not_dvd3 (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (h : ¬F.residueChar2 w ∣ n) : w.valuation L n = 1 := by
  simpa using F.valuation_eq_one_of_not_mem3 w (mt (F.natCast_mem_iff_dvd w n).1 h)

abbrev withinBounds (p : ℕ) (ι : L →+* ℂ) (j j' : L) (P : SixthRootPoint) (w : HeightOneSpectrum (𝓞 L)) (s : Finset SixthRootPoint) (k : SixthRootPoint → ℕ) : Prop :=
  P ∉ s ∧ Set.InjOn (fun Q : SixthRootPoint => (Q.c₄, Q.c₆)) (insert P s : Finset SixthRootPoint) ∧ ∀ Q ∈ s,
    projectiveVanishingOrder w (6 * p : L) = 0 ∧ 0 ≤ projectiveVanishingOrder w j ∧ 0 ≤ projectiveVanishingOrder w j' ∧ 1 ≤ k Q ∧ CongruentAtPlace ι w (k Q) Q.c₄ P.c₄ ∧
      CongruentAtPlace ι w (k Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → CongruentAtPlace ι w 1 (Q.x p a) (P.x p a)

theorem exists_vanishingOrder_le_sum [IsGalois ℚ L] (hW : FinitePlaceFacts2) (hE : Ext) (hC : GaloisConjugateTorsion) (Φ : ModularPolynomialCongruence) (hp : 37 ≤ p) (ι : L →+* ℂ) {τ : ℍ} (c : WithoutComplexMultiplication2 τ)
    {j : L} (hj : ι j = modularJ τ) {T : Type} {Q : T → SixthRootPoint} {U : T → Sub p} {j' : T → L} (hj' : ∀ t, ι (j' t) = modularJ (Q t).τ)
    (hGaloisAction5 : ∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (modularJ τ) = modularJ (Q t).τ ∧
      (∀ a, a ≠ 0 → ρ (frickeTorsionValue p a τ) = frickeTorsionValue p (N *ᵥ a) (Q t).τ) ∧ ρ (rootOfUnity p) = rootOfUnity p ^ N.det.val)
    (w : HeightOneSpectrum (𝓞 L)) {y : ℕ} (ly : F.residueChar2 w ^ 2 ≤ y) (h6 : ¬F.residueChar2 w ∣ 6 * p)
    (hRootRange : rootOfUnity p ∈ ι.fieldRange) (r1 : scaledOrbitSet p τ ⊆ ι.fieldRange) (r2 : ∀ t, scaledOrbitSet p (Q t).τ ⊆ ι.fieldRange)
    (hFrameRange : ∀ B, scaledOrbitSet p (heckeAction (F.residueChar2 w) B τ) ⊆ ι.fieldRange) (ex : ∀ t X, IsMobiusTransform X τ (Q t).τ → X.det ≠ F.residueChar2 w)
    (fx : ∀ ρ, IsInertia w ρ → ρ j = j) (v0 : w.valuation L j = 1) (v1 : w.valuation L (j - 1728) = 1) :
    ∃ t s k, withinBounds p ι j (j' t) (Q t) w s k ∧ (hEvalSingle w : ℝ) ≤ ∑ R ∈ s, (lo y (U t) τ R.τ * k R : ℝ) := by
  have hl := F.residueChar_prime w
  obtain ⟨O, o⟩ := (hW L).2.2.2 ι w
  have lt : ∀ x, O.valuation (ι x) < 1 ↔ w.valuation L x < 1 := fun x => O.mem_nonunits_iff.symm.trans (o x).2
  have le : ∀ x z, z ≠ 0 → (O.valuation (ι x) ≤ O.valuation (ι z) ↔ w.valuation L x ≤ w.valuation L z) := fun x z h => by
    rw [← div_le_one₀ (by simpa [zero_lt_iff] using h), ← div_le_one₀ (b := w.valuation L z) (by simpa [zero_lt_iff] using h),
      ← map_div₀, ← map_div₀, ← map_div₀, O.valuation_le_one_iff, (o _).1]
  have eq : ∀ x, w.valuation L x = 1 → O.valuation (ι x) = 1 := fun x h =>
    le_antisymm (valuation_le_one_of_mem3 ((o x).1.2 h.le)) (not_lt.1 (mt (lt x).1 h.not_lt))
  obtain ⟨σ, f1, f2⟩ := exists_frobenius_lift2 w
  obtain ⟨ρ, hρ⟩ := (hE L ι).1 (ι.comp σ.toRingEquiv.toRingHom)
  have fr : ∀ z ∈ ι.fieldRange, z ∈ O → O.valuation (ρ z - z ^ F.residueChar2 w) < 1 := by
    rintro _ ⟨x, rfl⟩ h
    simpa [hρ] using (lt _).2 (f1 x ((o x).1.1 h))
  obtain ⟨t, N, hN, e, ex', ζ⟩ := hGaloisAction5 ρ
  obtain ⟨P, rfl⟩ := exists_frame_over τ
  have v6 := valuation_natCast_eq_one_of_not_dvd3 w h6
  have h : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p : ℕ)⁻¹).1.2 (by rw [map_inv₀, v6, inv_one])
  have u0 := eq _ v0
  have u1 := eq _ v1
  have hValZero := eventually_eq_of_pow (by rw [map_pow, u0, one_pow]) (fr _ ⟨_, rfl⟩ (mem_maxIdeal_iff u0.le))
  have hValOne := eventually_eq_of_pow (by rw [map_pow, u1, one_pow]) (fr _ ⟨_, rfl⟩ (mem_maxIdeal_iff u1.le))
  simp only [map_sub, map_ofNat, hj, e] at u0 u1 hValZero hValOne
  have hMemU := mem_maxIdeal_iff u0.le
  have hValJ : w.valuation L (j' t) = 1 := le_antisymm ((o _).1.1 (mem_maxIdeal_iff (hj' t ▸ hValZero.le))) (not_lt.1 fun z =>
    hValZero.not_lt (hj' t ▸ (lt _).2 z))
  rw [j_eq_c4_cube, map_pow, pow_eq_one_iff_left (by simp)] at u0 hValZero
  rw [j_sub_1728_eq_c6_sq, map_pow, pow_eq_one_iff_left (by simp)] at u1 hValOne
  have hCastNe : (F.residueChar2 w : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have hDetEq : N.det = F.residueChar2 w := zeta (valuation_two_three_p_eq_one h).2.2 (by
    have := fr _ hRootRange (cyclotomic_mem_valuation_subring (N := p) (Subring.subset_closure rfl))
    rwa [ζ, rootOfUnity, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one, nsmul_one,
      ZMod.natCast_zmod_val] at this)
  obtain ⟨S, s1, s2⟩ := hecke_reduction_lift Φ hl h6 (by simpa using (lt _).2 (F.valuation_residueChar_lt_one w)) h u0 u1 hValZero hValOne hDetEq
    (fun a ha => ex' a ha ▸ fr _ (r1 (.inr ⟨a, ha, rfl⟩)) (torsion_value_mem_of_j_mem h hMemU ha))
    (by simpa [← e, ← hj, hρ] using (le _ _ hCastNe).2 (f2 j v0.le fx))
  have : Nonempty SixthRootPoint := ⟨P⟩
  choose! R X x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hNotTorsion n_pos n_le_T hRelation57 using fun B b => (s2 B b).2
  have ne : ∀ B ∈ S, modularJ (R B).τ ≠ modularJ (Q t).τ := fun B b z => by
    obtain ⟨g, z⟩ := (j_invariant_core_facts.1.2 _ _).1 z
    exact ex t _ (z ▸ affineCompatible_mul (affineCompatible_sl2_smul g _) (x1 B b)) (by rw [det_mul, g.2, one_mul, scaled_C_zero_add_beta_le_C_zero_aux B b])
  have inj : ∀ B ∈ S, ∀ B' ∈ S, modularJ (R B).τ = modularJ (R B').τ → B = B' := fun B b B' b' z =>
    hecke_j_injective_of_non_cm hl c ((hNotTorsion B b).symm.trans (z.trans (hNotTorsion B' b')))
  have g1 := fun B b => mem_subfield_of_torsion_subset (hFrameRange B) (D.non_cm_of_affine_compatible c (x1 B b)) (hNotTorsion B b)
  have g2 := mem_subfield_of_torsion_subset (r2 t) (D.non_cm_of_conjugate_j hC c e) rfl
  obtain ⟨d, hd⟩ : ∃ d : SixthRootPoint → L, ∀ B ∈ S, ι (d (R B)) = modularJ (R B).τ - modularJ (Q t).τ :=
    ⟨fun R => Function.invFun ι (modularJ R.τ - modularJ (Q t).τ), fun B b =>
      Function.invFun_eq (sub_mem (hNotTorsion B b ▸ (g1 B b).2.2.1) g2.2.2.1)⟩
  have d0 : ∀ B ∈ S, d (R B) ≠ 0 := fun B b z => ne B b (sub_eq_zero.1 (by rw [← hd B b, z, map_zero]))
  have d1 : ∀ B ∈ S, 0 < projectiveVanishingOrder w (d (R B)) := fun B b => by
    have := (lt _).1 (hd B b ▸ hNotTorsion B b ▸ (s2 B b).1)
    rwa [valuation_eq_exp_neg_order3 (d0 B b), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at this
  have cg : ∀ B ∈ S, ∀ z z', z - z' ∈ ι.fieldRange → O.valuation (z - z') = O.valuation (modularJ (R B).τ - modularJ (Q t).τ) →
      CongruentAtPlace ι w (projectiveVanishingOrder w (d (R B))).toNat z z' := fun B b z z' ⟨a, ha⟩ k => ⟨a, ha, by
    rw [Int.toNat_of_nonneg (d1 B b).le, ← valuation_eq_exp_neg_order3 (d0 B b), ← le _ _ (d0 B b), hd B b, ← k]
    exact (congrArg _ ha).le⟩
  refine ⟨t, S.image R, fun R => (projectiveVanishingOrder w (d R)).toNat, ⟨fun z => ?_, fun a ha b hb z => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨B, b, z⟩ := mem_image.1 z
    exact ne B b (by rw [z])
  · have z : modularJ a.τ = modularJ b.τ := by rw [j_eq_c4_cube, j_eq_c4_cube, (Prod.mk.inj z).1]
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at ha hb
    rcases ha with rfl | ⟨B, x, rfl⟩ <;>      rcases hb with rfl | ⟨B', x', rfl⟩
    exacts [rfl, absurd z.symm (ne _ x'),     absurd z (ne _ x), congrArg R (inj _ x _ x' z)]
  · obtain ⟨B, b, rfl⟩ := mem_image.1 ha
    refine ⟨by simpa [projectiveVanishingOrder] using congrArg WithZero.log v6, by simp [projectiveVanishingOrder, v0], by simp [projectiveVanishingOrder, hValJ],
      Int.lt_toNat.2 (d1 B b), cg B b _ _ (sub_mem (g1 B b).1 g2.1) (n_pos B b),
      cg B b _ _ (sub_mem (g1 B b).2.1 g2.2.1) (n_le_T B b), fun a ha => ?_⟩
    obtain ⟨k, a', n, z⟩ := hRelation57 B b a ha
    obtain ⟨x, hx⟩ := sub_mem ((g1 B b).2.2.2 a a' n z) (g2.2.2.2 a a ha rfl)
    refine ⟨x, hx, ?_⟩
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    have := (lt x).1 (hx ▸ k)
    rw [valuation_eq_exp_neg_order3 x0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    rw [valuation_eq_exp_neg_order3 x0, WithZero.exp_le_exp]; omega
  · rw [prod_congr rfl fun B b => by rw [← hNotTorsion B b, ← hd B b], ← map_prod, ← map_prod, ← map_natCast ι, le _ _ hCastNe,
      valuation_eq_exp_neg_order3 hCastNe, valuation_eq_exp_neg_order3 (prod_ne_zero_iff.2 d0), WithZero.exp_le_exp, neg_le_neg_iff, F.vanishingOrder_prod2 _ _ _ d0] at s1
    rw [sum_image fun B b B' b' z => inj B b B' b' (by rw [z])]
    refine (Int.cast_le.2 s1).trans ?_
    push_cast
    refine sum_le_sum fun B b => ?_
    rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (d1 B b).le]
    refine le_mul_of_one_le_left (Int.cast_nonneg (d1 B b).le) (Nat.one_le_cast.2 (le_lo_of_small_multiples c (x1 B b) (fun z => h6 ?_)
      (cubic_constant_bound_le_n B b ▸ hN) (by omega) (by rw [scaled_C_zero_add_beta_le_C_zero_aux B b]; exact_mod_cast (by simpa using ly))))
    rw [← cubic_constant_bound_le_n B b, z, det_zero, eq_comm, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hl] at hDetEq
    exact hDetEq ▸ dvd_mul_left _ _

theorem weightedSum_finset_sum {ι : Type} (s : Finset ι) (b : ι → HeightOneSpectrum (𝓞 L) → ℝ) (h : ∀ i ∈ s, (b i).support.Finite) :
    finiteHeightSum (∑ i ∈ s, b i) = ∑ i ∈ s, finiteHeightSum (b i) := by
  simp only [finiteHeightSum, Finset.sum_apply, sum_mul, ← sum_div]
  rw [finsum_sum_comm]
  exact fun i hi => (h i hi).subset fun w => left_ne_zero_of_mul

theorem positive_order_sum_le_height (x : L) : finiteHeightSum (fun w => max 0 (projectiveVanishingOrder w x : ℝ)) ≤ ht x := by
  rw [finiteHeightSum, div_le_iff₀' (Nat.cast_pos.2 finrank_pos), show ht x = ht x⁻¹ by rw [ht, ht, Height.logHeight₁_inv],
    degree_mul_height_eq_place_sum]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => posLog_nonneg) (le_of_eq ?_)
  simp [projectiveVanishingOrder]

end
end LargeGaloisImages.I
