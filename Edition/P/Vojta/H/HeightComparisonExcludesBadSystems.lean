/- Reading edition
Proves that Cantor pairing is monotone in `nat_pair_mono` and that `HasBoundedScaledRatios`
persists when its final bound increases in `bounded_scaled_ratios_mono`. In
`not_bad_of_height_le`, an odd-coordinate `logSupFirstMoment` value bounded by the
corresponding even-coordinate value excludes `searchCertificateExists`. The main theorem
`height_comparison_main` proves `uniformSearchBoundStatement` by encoding the possible cases
in `S`, showing that `S` is Diophantine, obtaining a `selector`, and bounding the selector
by the computable function `W`.
-/

import P.Vojta.H.HeightGapIntegralityCertificates
noncomputable section
namespace ArithmeticCore.Vojta
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable
open scoped Classical

namespace HeightComparison2

theorem nat_pair_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  refine le_trans (b := Nat.pair a' b) ?_ ?_
  · rcases ha.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left b h).le
  · rcases hb.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right a' h).le

theorem bounded_scaled_ratios_mono (hMono33 : IntegralityBoundAxioms) {r m n N N' : ℕ} {x : ℕ → ℂ} (h : N ≤ N') (hp : HasBoundedScaledRatios r x m n N) :
    HasBoundedScaledRatios r x m n N' := by
  obtain ⟨f, hf, hb⟩ := hp
  exact ⟨f, hf, fun i hi j hj l hl => (hb i hi j hj l hl).imp_right (hMono33.mono h)⟩

theorem not_bad_of_height_le (hEmbedding11 : ComplexEmbeddingFacts) (hCertificate4 : certificate_gives_heightGap) (hBasePair : ExistsLevelDownwardClosedSubfield) {E : List SignedPolynomialCode} {r n N : ℕ}
    (H : ∀ (L : Subfield ℂ) (τ : ℂ), ValuedFunctionFields.FunctionFieldBase L τ → ∀ x, Proj E r x → HasNonzeroEvenAndOddCoordinates r x →
      logSupFirstMoment L τ (fun i : Fin r => x (2 * i + 1)) ≤ logSupFirstMoment L τ fun i : Fin r => x (2 * i)) : ¬searchCertificateExists E r n N := by
  rintro ⟨γ, p, -, ⟨t0, ht0Spec⟩, hWitness2⟩
  obtain ⟨τ, -, hτ⟩ := hEmbedding11.avoid ℕ γ ∅ Set.countable_empty
  have hpNeZero : p.val (prepend τ γ) ≠ 0 := fun h0 => hτ ((hEmbedding11.relation γ τ).2 ⟨p, h0, t0, ht0Spec⟩)
  obtain ⟨x, hpx, hxSpec, hnx⟩ := hWitness2 τ hpNeZero
  obtain ⟨L, hB, hγ⟩ := hBasePair γ τ hτ
  have e : (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) = γ := funext fun i => rfl
  have hRelation : oddIntegralityCertificate r x n N (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) τ := by
    rw [e]
    exact hnx
  exact absurd (H L τ hB x hpx hxSpec) (not_le.2 (hCertificate4 L ℂ τ hB r n N x _ hxSpec hRelation))

end HeightComparison2

open HeightComparison2 in
theorem height_comparison_main : uniformSearchBoundStatement := by
  intro T hEmbedding11 SL C sepImageBound hMono33 hCertificate4 hBasePair heightBound Ei
  let S : (List SignedPolynomialCode × ℕ × ℕ) × ℕ → (ℕ → ℂ) → Prop := fun q x => ¬Proj q.1.1 q.1.2.1 x ∨ ¬HasNonzeroEvenAndOddCoordinates q.1.2.1 x ∨
    HasBoundedScaledRatios q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 ∨
      searchCertificateExists q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2
  have pE : Primrec fun q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have pr : Primrec fun q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pm : Primrec fun q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hUnpairFst : Primrec fun q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ => (Nat.unpair q.2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hUnpairSnd : Primrec fun q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ => (Nat.unpair q.2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hSndComputable : Computable fun p : ((List SignedPolynomialCode × ℕ × ℕ) × ℕ) × ℕ => p.2 := Computable.snd
  have h1 : IsDiophantineRel fun (q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ) x => Proj q.1.1 q.1.2.1 x :=
    T.exElim.comp heightBound.proj (v := fun p : ((List SignedPolynomialCode × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1)) (Primrec.pair pE pr).to_comp hSndComputable
  have h2 : IsDiophantineRel fun (q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ) x => HasNonzeroEvenAndOddCoordinates q.1.2.1 x :=
    T.exElim.comp heightBound.recursive (v := fun p : ((List SignedPolynomialCode × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ => q.1.2.1) pr.to_comp hSndComputable
  have h3 : IsDiophantineRel fun (q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ) x =>
      HasBoundedScaledRatios q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.exElim.comp heightBound.pos (v := fun p : ((List SignedPolynomialCode × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ =>
      (q.1.2.1, q.1.2.2, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pr (Primrec.pair pm (Primrec.pair hUnpairFst hUnpairSnd))).to_comp hSndComputable
  have h4 : IsDiophantineRel fun (q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      searchCertificateExists q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.exElim.comp heightBound.searchSpec (v := fun p : ((List SignedPolynomialCode × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SignedPolynomialCode × ℕ × ℕ) × ℕ =>
      (q.1.1, q.1.2.1, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pE (Primrec.pair pr (Primrec.pair hUnpairFst hUnpairSnd))).to_comp hSndComputable
  have hS : IsDiophantineRel S :=
    T.exElim.or (C _ _ h1) (T.exElim.or (C _ _ h2) (T.exElim.or h3 h4))
  have hExistsC : ∀ a x, ∃ c, S (a, c) x := by
    intro a x
    by_cases hp : Proj a.1 a.2.1 x
    · by_cases hl : HasNonzeroEvenAndOddCoordinates a.2.1 x
      · obtain ⟨n, N, h⟩ := Ei a.1 a.2.1 a.2.2 x hp hl
        refine ⟨Nat.pair n N, Or.inr (Or.inr ?_)⟩
        simp only [Nat.unpair_pair]
        exact h
      · exact ⟨0, Or.inr (Or.inl hl)⟩
    · exact ⟨0, Or.inl hp⟩
  obtain ⟨selector, hSelector, exists_case_witness⟩ := sepImageBound (List SignedPolynomialCode × ℕ × ℕ) S hS hExistsC
  let selectFn : ℕ → ℕ := fun k => ((decode₂ (List SignedPolynomialCode × ℕ × ℕ) k).map selector).getD 0
  have hN1 : Computable selectFn :=
    Computable.option_getD (Computable.option_map Primrec.decode₂.to_comp (hSelector.comp Computable.snd).to₂)
      (Computable.const 0)
  let G : ℕ → ℕ := fun b => Nat.pair b (Nat.pair b b)
  have hG : Computable G :=
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)).to_comp
  let W : ℕ → ℕ := fun b => ∑ i ∈ Finset.range (G b + 1), selectFn i
  have hW : Computable W := (computable_prefix_sum hN1).comp hG
  have hbound : ∀ (E : List SignedPolynomialCode) (r m : ℕ), selector (E, r, m) ≤ W (encode E + r + m) := by
    intro E r m
    have hk : encode (E, r, m) ≤ G (encode E + r + m) := by
      simp only [Encodable.encode_prod_val, Encodable.encode_nat, G]
      exact nat_pair_mono (by omega) (nat_pair_mono (by omega) (by omega))
    have h1 : selectFn (encode (E, r, m)) = selector (E, r, m) := by
      show ((decode₂ (List SignedPolynomialCode × ℕ × ℕ) (encode (E, r, m))).map selector).getD 0 = selector (E, r, m)
      rw [Encodable.encodek₂]
      rfl
    rw [← h1]
    exact Finset.single_le_sum (f := selectFn) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨W, ShiftChainCondition.of_computable hW, fun E r m H x hp hl => ?_⟩
  obtain ⟨c, hc, hs⟩ := exists_case_witness (E, r, m) x
  rcases hs with h | h | h | h
  · exact absurd hp h
  · exact absurd hl h
  · exact ⟨(Nat.unpair c).1, bounded_scaled_ratios_mono hMono33 ((Nat.unpair_right_le c).trans (hc.trans (hbound E r m))) h⟩
  · exact absurd h (not_bad_of_height_le hEmbedding11 hCertificate4 hBasePair H)

end ArithmeticCore.Vojta
