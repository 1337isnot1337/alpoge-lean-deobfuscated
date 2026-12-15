/- Reading edition
Relates good reduction to local norm tests and combines computable prime bounds with
height hypotheses to enumerate good reduction encodings.
-/

import P.Periods.G.GoodReductionForIsomorphicRealizations
import P.Periods.G.GoodReductionCertificateEnumerationPart2
import P.Periods.P.PeriodEncodingUniquenessAndSearch

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField IntermediateField AbelianVarietyArithmetic.ArithmeticAuxiliaries

section
variable {K : ComplexSubfield} [NumberField K] {g k m n : ℕ} {c : ThetaCertificate g k m} {A : AbelianVariety3 K}

omit [NumberField K] in
theorem norm_eq_one_iff_not_mem {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (x : 𝓞 K) : ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge, le_antisymm (hStepLe3 (E.e.comp (algebraMap K AlgNumbers)) x)⟩

theorem ThetaCertificate.IsValidCertificate2.good_reduction_away_iff_enumeration (v : c.IsValidCertificate2 K n) (d : c.PresentsVariety A) (x : 𝓞 K) :
    c.GoodReductionAwayFrom K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → GoodReduction3 A w := by
  have odd {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) : ¬ placeDividesInt w 2 := fun o =>
    (norm_eq_one_iff_not_mem E _).1 h (w.asIdeal.mul_mem_right x (by simpa [placeDividesInt] using o))
  refine ⟨fun h w E u => (v.good_reduction_iff_enumeration d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (norm_eq_one_iff_not_mem E' _).2 ((norm_eq_one_iff_not_mem E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.separation2 a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : CoordinateRankEmbedding (embeddingPrime (ι.comp (algebraMap K AlgNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
    (v.good_reduction_iff_enumeration d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

variable [Primcodable AlgNumbers]

theorem exists_computable_prime_bound (field : fieldOpsComputable) : ∃ N : (AlgNumbers × AlgNumbers) × ℕ → ℕ, Computable N ∧
    ∀ (α δ : AlgNumbers) (b : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ N ((α, δ), b) ∧ b ≤ N ((α, δ), b) ∧
      (discr ℚ⟮α⟯).natAbs ≤ N ((α, δ), b) ∧ ∀ (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p), δ ≠ 0 →
        N ((α, δ), b) < p → 1 ≤ ‖ι (2 * δ)‖ := by
  have : Computable2.tailComplementSum.ComputableArith := ⟨field.1, field.2⟩
  obtain ⟨S, hS, s⟩ := Computable2.GaloisConjugacy.exists_computable_conjugate_closure
  obtain ⟨Φ, hΦ, d⟩ := Computable2.degree_discr_bound_of_small_generator
  have h : Computable fun x : (AlgNumbers × AlgNumbers) × ℕ => (S [x.1.1, 2 * x.1.2]).2 :=
    Computable2.tailComplementSum.snd (hS.comp (Computable.list_cons.comp (Computable2.tailComplementSum.toPaired .fst) (Computable.list_cons.comp (field.2.comp (.const 2) (Computable2.tailComplementSum.snd .fst)) (.const []))))
  refine ⟨_, Computable2.tailComplementSum.add (Computable2.tailComplementSum.add (Computable2.tailComplementSum.add (.const 2) .snd) h) (hΦ.1.comp h), fun α δ b _ =>
    ⟨by dsimp only; omega, by dsimp only; omega, le_add_left (d _ _ (AdjoinSimple.gen ℚ α) ?_ ?_).2,
      fun p _ ι o l => one_le_padic_norm_of_large_prime ι (((s _).2 _).1 ((s [α, 2 * δ]).1 _ (by simp)))
        (mul_ne_zero two_ne_zero o) (by dsimp only at l; omega)⟩⟩
  · exact lift_injective _ (by rw [lift_top, lift_adjoin_simple]; rfl)
  · exact (Computable2.sizeAtMost_ringHom_iff (algebraMap ℚ⟮α⟯ AlgNumbers)).1 (((s _).2 _).1 ((s [α, 2 * δ]).1 α (by simp)))

theorem exists_enumerator_of_complete_bound (field : fieldOpsComputable) {β : ℕ → ℕ} (complete : HasComputableCertificateBound β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → EnumeratesGoodReductionEncodings R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := certificate_enum_of_computable_preds (fun f => computable_certificate_predicates f) field
  obtain ⟨N, hN, level⟩ := exists_computable_prime_bound field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)), Computable2.tailComplementSum.list_flat_map
    (Computable2.tailComplementSum.computable_list_range4 (Computable2.tailComplementSum.add .snd (.const 1)))
    (h := fun (x : (AlgNumbers × AlgNumbers) × ℕ) g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)))
    (hR.comp ((((Computable2.tailComplementSum.toPaired (Computable2.tailComplementSum.toPaired .fst)).pair (field.2.comp (.const 2) (Computable2.tailComplementSum.snd (Computable2.tailComplementSum.toPaired .fst)))).pair
      (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, hLevelThird, hLevelBound⟩ := level α δ b
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 ℚ⟮α⟯, (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgNumbers) = 2 * δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, valid, test, certificate_valid⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, hValid13, -⟩ := valid.exists_realization
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)),
      hx ▸ (valid.good_reduction_away_iff_enumeration hValid13 x).1 (hx ▸ test)⟩, certificate_valid A hValid13⟩
  · obtain ⟨k, m, c, valid, small, hValid13⟩ := complete _ _ A h₂ (le_min (deg.trans (hb _ h₃)) (deg.trans h₃)) hLevelThird
      ⟨good.1.trans (hb _ h₃), fun w E l => good.2 w E (le_antisymm
        (hx ▸ hStepLe3 (E.e.comp (algebraMap ℚ⟮α⟯ AlgNumbers)) (2 * x)) (hLevelBound _ E.e o l))⟩
    obtain ⟨y, hy, certificate_valid⟩ := (search α (2 * δ) _ _ _).2 k m c valid
      (hx ▸ (valid.good_reduction_away_iff_enumeration hValid13 x).2 (hx ▸ good.2)) small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, certificate_valid A hValid13⟩

theorem exists_enumerator_of_height_bounds (field : fieldOpsComputable) (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) (b : ℕ) :
    ∃ R, Computable R ∧ EnumeratesGoodReductionEncodings R b :=
  have ⟨_, _, h, level⟩ := exists_divisible_theta_estimates h
  (exists_enumerator_of_complete_bound field ((eightfold_height_of_divisible_levels h level b).certificate_bound_of_eightfold_height (.const b))).imp
    fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable AlgNumbers] in
theorem good_reduction_enumeration_holds : goodReductionEnumerationStatement := fun field => ⟨fun h => exists_enumerator_of_height_bounds field (.inl h), fun h =>
  (exists_enumerator_of_complete_bound field ((eightfold_height_of_effective_tangent h).certificate_bound_of_eightfold_height .id)).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end PeriodLatticeRealization
