/- Reading edition
Combines an atlas, the rational cone alternative, absolute value extension and germ
existence to show that either control holds or a normalized germ atlas of nonpositive
index weight exists.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.U.UniformizerOrderBounds

noncomputable section

open Matrix IntermediateField Set UniformBounds2 DerivationHeights.Frame2.J

namespace ProjectiveVarieties2.K

open UniformizerOrderBounds in
theorem dichotomy_of_inputs : ImportedAssumptions → AdmissibleSetExistence2 → RationalConeAlternative → AbsoluteValueExtension → Germ → ControlOrDestabilizingDichotomy := by
  intro o uniformFlagBound prodReducesZero idealUnit castIntegralMatrix k E _ _ _ _ n q z D y μ a relfinrankBounds l x al
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := uniformFlagBound k E n q z D y μ a relfinrankBounds
  choose u i hd using fun p : 𝒜 => h1 p.1 p.2
  have hFiniteLift : ∀ {S : ValuationSubring E → Prop}, {O ∈ 𝒜 | S O}.Finite → {p : 𝒜 | S p.1}.Finite := fun h =>
    (h.preimage Subtype.val_injective.injOn).subset fun p hp => ⟨p.2, hp⟩
  have hf : ∀ f, {p : 𝒜 | f ∉ p.1}.Finite := fun f => hFiniteLift (h2 f)
  have fa : ∀ {m : ℕ} (y : Fin m → E), {p : 𝒜 | ¬ ∀ j, y j ∈ p.1}.Finite := fun y =>
    (finite_iUnion fun j => hf (y j)).subset fun p hp => by simpa using hp
  obtain ⟨ord, t, Γ, H, K, ho, ht', hΓ, hH, hK, H0, un, hSpec⟩ := exists_uniform_height_conductor_bound o.left_supplement_of_base o.dvr_of_transcendence_center o.hOrderBound9 o.level2 a (fun p : 𝒜 => p.1) u i hd hf (hFiniteLift h3)
    (fun p => μ p.1) ((fa y).subset fun p hp hn => hp (relfinrankBounds.2.1 _ hn)) x al
  rcases prodReducesZero 𝒜 Γ H K H0 un with ⟨N, hN, γ, m, le⟩ | ⟨w, hwPos5, hClosure11, hSumEq49, wK⟩
  · obtain ⟨g, hgProp, hg⟩ := hSpec N γ m le
    exact .inl ⟨N, hN, g, hgProp, hundred_le_lam fun j => h4 N _ fun O hO π hπ => hg j ⟨O, hO⟩ π hπ⟩
  refine .inr ?_
  have hLocal := fun p : 𝒜 => o.dvr_of_transcendence_center k E a.fg _ p.1 (u p) (i p) (hd p).1
  choose v hNonarch3 hπ hWitness using fun p : {p : 𝒜 // 0 < w p} =>
    idealUnit E (AlgebraicClosure E) p.1.1 (u p.1 (i p.1)) (w p.1) (hLocal p.1).1.1 (hd p.1).2 p.2
  choose F ξ hg using fun p : {p : 𝒜 // 0 < w p} =>
    castIntegralMatrix k E (AlgebraicClosure E) n (μ p.1.1) p.1.1 (u p.1) (i p.1) (v p) a.fg (hd p.1).1 (hd p.1).2 (hNonarch3 p) (hWitness p)
  have hValLeOne : ∀ p, ∀ b ∈ p.1.1, v p (algebraMap E (AlgebraicClosure E) b) ≤ 1 := fun p b hb => by
    have := (hWitness p b 1).2 (by rw [map_one]; exact (p.1.1.valuation_le_one_iff _).2 hb)
    rwa [map_one, map_one] at this
  have hFiniteSub : ∀ {S : 𝒜 → Prop}, {p | S p}.Finite → {p : {p : 𝒜 // 0 < w p} | S p.1}.Finite := fun h =>
    h.preimage Subtype.val_injective.injOn
  let A : ProductFormulaStructure E (AlgebraicClosure E) :=
    { P := {p : 𝒜 // 0 < w p}
      e := fun _ => algebraMap E _
      v := v
      hNonarch3 := hNonarch3
      nat := fun p c c0 => by
        have hCastNe : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0
        have e : p.1.1.valuation (algebraMap k E c) = p.1.1.valuation 1 := by
          rw [map_one]
          exact valuation_eq_one_of_mem_inv_mem7 ((map_ne_zero _).2 hCastNe) ((hLocal p.1).1.2 _) (by rw [← map_inv₀]; exact (hLocal p.1).1.2 _)
        have := le_antisymm ((hWitness p _ _).2 e.le) ((hWitness p _ _).2 e.ge)
        rwa [map_natCast, map_natCast, map_one, map_one] at this
      fin := fun b => (hFiniteSub (hf b)).subset fun p hp hb => absurd (hValLeOne p b hb) (not_le.2 hp)
      prod := fun b hbMem => by
        obtain ⟨γ, m, hγ⟩ := hΓ b hbMem
        have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (v p (algebraMap E (AlgebraicClosure E) b)) = -(w p.1 * γ p.1) := fun p => by
          rw [(ho p.1).log_abs_eq_neg_mul_ord (hπ p) (hWitness p) hbMem, hγ, Rat.cast_intCast]
        rw [finsum_congr e, finsum_neg_distrib, weightedPlaceSum2 w hwPos5, hClosure11 γ m, neg_zero] }
  let X : ValuationGermData k (AlgebraicClosure E) n μ := ⟨A, fun p => p.1.1, F, ξ, fun _ => rfl, hg⟩
  have dl : ∀ p : {p : 𝒜 // 0 < w p}, (X.co z p).det ≠ 0 ∧ Real.log (v p (X.co z p).det) = -(w p.1 * K p.1) := fun p => by
    obtain ⟨u', i', D', s, d', h', a', hA, -, hs⟩ := (hg p).frame
    have := log_abs_det_eq_ord_formula o.left_supplement_of_base o.dvr_of_transcendence_center o.hOrderBound9 a (hd p.1).1 (ho p.1) (hπ p) (hWitness p) d' h' a' (A := X.co z p) (fun j b => hA j (z b)) hs
    refine ⟨this.1, this.2.trans ?_⟩
    rw [hK]; push_cast; rfl
  refine ⟨X, ⟨fun p => (dl p).1, (hFiniteSub ((fa z).union K.support.finite_toSet)).subset fun p hp => ?_⟩, ?_, ?_⟩
  · by_contra hn
    have n1 : ∀ j, z j ∈ p.1.1 := not_not.1 fun h => hn (.inl h)
    have hKZero : K p.1 = 0 := Finsupp.notMem_support_iff.1 fun h => hn (.inr h)
    refine hp ⟨fun j b => ((hg p).keep j _ ((hg p).sub (z b))).2 (hValLeOne p _ (n1 b)), ?_⟩
    have e := (dl p).2
    rw [hKZero, Rat.cast_zero, mul_zero, neg_zero] at e
    exact Real.eq_one_of_pos_of_log_eq_zero ((v p).pos (dl p).1) e
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (⨆ j, v p (algebraMap E (AlgebraicClosure E) (SmoothHypersurfaces2.one2 x j))) = w p.1 * H p.1 :=
      fun p => by
        rw [iSup_abs_eq_at_height_index (ht' p.1) (hWitness p), (ho p.1).log_abs_eq_neg_mul_ord (hπ p) (hWitness p) (ne_zero_of_valuation_eq_height (ht' p.1)), hH]
        push_cast; ring
    exact (finsum_congr e).trans ((weightedPlaceSum2 w hwPos5 H).trans hSumEq49)
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (norm2 (v p) (X.co z p * (1 : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E)))) = -(w p.1 * K p.1) := fun p => by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        ((o.loc _ (Fin n) (Fin n) Unit (v p) (hNonarch3 p)).1 1 (X.co z p) 1).2.2.2 id (fun j hj => absurd ⟨j, rfl⟩ hj), submatrix_id_id]
      exact (dl p).2
    refine le_trans (le_of_eq ?_) wK
    refine (congrArg Neg.neg (finsum_congr e)).trans ?_
    rw [finsum_neg_distrib, neg_neg, weightedPlaceSum2 w hwPos5]

end ProjectiveVarieties2.K
