/- Reading edition
Proves that intertwining additive maps commute with integer polynomial actions and applies
the reduction subgroup hypotheses to torsion and arithmetic actions.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.L.LogCotangentIntermediateStatements
public import P.Consequences.A.AlgebraicallyClosedValuationResidueField
public import P.Consequences.R.ReducedProjectiveGroupCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace ReductionPolynomialActionStatement
open Polynomial

theorem map_aeval_of_intertwining {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (A : Module.End ℤ M)
    (B : Module.End ℤ N) (h : ∀ m, g (A m) = B (g m)) (P : ℤ[X]) (m : M) :
    g (aeval A P m) = aeval B P (g m) := by
  have hIntertwinePow : ∀ (k : ℕ) (m : M), g ((A ^ k) m) = (B ^ k) (g m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ]
  induction P using Polynomial.induction_on' generalizing m with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial k a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, hIntertwinePow]

theorem polynomial_action_of_reduction_data : ReductionPolynomialActionStatement := by
  intro hTransform hCE hRG hA S O hO hTorsion q σ hq hσ
  obtain ⟨H, H₁, hH, hH₁, hIterAux⟩ := hRG S O hO
  obtain ⟨law, c, hc⟩ := exists_reduced_projective_coords S O hO H H₁ hH hIterAux
  haveI := isAlgClosed_residueField O
  have hSigmaMem : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have hSigmaUnit : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have haMem : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hSigmaMem a haMem)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a haMem
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have hSigmaMax : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have hdMem : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d hdMem) h2
    rwa [sub_add_cancel] at this
  have hFrobRed : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← reduce_pow O ha, reduce_eq_iff_sub_valuation_lt_one O (hSigmaMem a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have hSigmaPt : ∀ y, S.isNormalizedIntegral O y → S.isNormalizedIntegral O fun l => σ (y l) := fun y hy =>
    ⟨fun l => hSigmaMem _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, hSigmaUnit _ hy.2.choose_spec.2⟩
  have hActH : ∀ p ∈ H, S.act2 σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, hSigmaPt y hyp⟩
  have hActHOne : ∀ p ∈ H₁, S.act2 σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, hSigmaPt x hxp,
      fun l => ?_⟩
    · have := S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · show O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact hSigmaMax _ (hxy l)
  let actionH : H →+ H := ((S.act2 σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => hActH p p.2
  let Hσ : Module.End ℤ H := actionH.toIntLinearMap
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap actionH := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact hActHOne _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ actionH hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x hxMem
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 hxMem
    refine (hc _ _).2 ⟨Hσ p, rfl, fun l => σ (y l), S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      hSigmaPt y hyp, ?_⟩
    funext l
    exact (hFrobRed (y l) (hyp.1 l)).symm
  obtain ⟨H₀, hcomp⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨n, hnPos, hn⟩ := ProductCompatibility.isGenericDivisibleSubgroup.exists_smul_mem_of_finiteIndex S hcomp
  have hH0Div : isDivisibleSubgroup H₀ := hcomp.2.2.1
  let W : AddSubgroup (S.G.RationalPoint2 S.E) := (AddCommGroup.torsion (S.G.RationalPoint2 S.E)).map (nsmulAddMonoidHom n)
  have hMemW : ∀ w, w ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ n • u = w := fun w => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have hTorsion8 : ∀ w ∈ W, IsOfFinAddOrder w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (hMemW w).1 hw
    exact hu.nsmul
  have hWLeH : W ≤ H := fun w hw => (hH w).2 (hTorsion w (hTorsion8 w hw))
  have hWStable : ∀ w ∈ W, S.act2 σ w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (hMemW w).1 hw
    obtain ⟨N, hN, hNsmulZero3⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (hMemW _).2 ⟨S.act2 σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, (map_nsmul _ _ _).symm⟩
    rw [← map_nsmul, hNsmulZero3, map_zero]
  let s : Module.End ℤ W :=
    (((S.act2 σ).toAddMonoidHom.comp W.subtype).codRestrict W fun w => hWStable w w.2).toIntLinearMap
  let f : W →+ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion hWLeH)
  have hFComm : ∀ w, f (s w) = π (f w) := fun w => rfl
  have hTopDiv : isDivisibleSubgroup (⊤ : AddSubgroup W) := by
    intro m hm w _
    obtain ⟨u, hu, hw⟩ := (hMemW w).1 w.2
    obtain ⟨t, -, hmt⟩ := hH0Div (m * n) (mul_ne_zero hm hnPos) (n • u) (hn u (AddSubgroup.mem_top u))
    have htFinOrder : IsOfFinAddOrder t := by
      obtain ⟨N, hN, hNsmulZero3⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * (m * n), Nat.mul_pos hN
        (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hnPos)), ?_⟩
      calc (N * (m * n)) • t = N • ((m * n) • t) := (smul_smul _ _ _).symm
        _ = N • (n • u) := by rw [hmt]
        _ = n • (N • u) := smul_comm _ _ _
        _ = 0 := by rw [hNsmulZero3, smul_zero]
    refine ⟨⟨n • t, (hMemW _).2 ⟨t, htFinOrder, rfl⟩⟩, AddSubgroup.mem_top _, Subtype.ext ?_⟩
    change m • n • t = (w : S.G.RationalPoint2 S.E)
    rw [smul_smul, hmt, hw]
  have hTorsionW : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨N, hN, hNsmulZero⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (hTorsion8 w w.2)
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext hNsmulZero⟩
  have hFiniteKer : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite := fun m hm =>
    ((hTransform S m hm).preimage Subtype.val_injective.injOn).subset fun w hw => congrArg Subtype.val hw
  obtain ⟨F₀, hF₀, hFZeroSpec2⟩ := hA (IsLocalRing.ResidueField O) S.r S.G.n law (H ⧸ H₁.addSubgroupOf H) c q π hq hπ
    W s f hFComm hTopDiv hTorsionW hFiniteKer
  refine ⟨C (n : ℤ) * F₀, fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, R, hR, hab⟩ := hF₀ j hj
    refine ⟨a, C (n : ℤ) * b, n * R, mul_ne_zero (by exact_mod_cast hnPos) hR, ?_⟩
    rw [C_mul, ← hab]
    ring
  · have hw : n • u ∈ W := (hMemW _).2 ⟨u, hu, rfl⟩
    let P : H := ⟨n • u, hWLeH hw⟩
    have hsub := map_aeval_of_intertwining H.subtype Hσ (S.act2 σ) (fun _ => rfl) F₀ P
    have hQuotResult := map_aeval_of_intertwining (QuotientAddGroup.mk' (H₁.addSubgroupOf H)) Hσ π (fun _ => rfl) F₀ P
    have h0 : QuotientAddGroup.mk' (H₁.addSubgroupOf H) (aeval Hσ F₀ P) = 0 := by
      rw [hQuotResult]
      exact hFZeroSpec2 ⟨n • u, hw⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    have key : aeval (S.act2 σ) (C (n : ℤ) * F₀) u = aeval (S.act2 σ) F₀ (n • u) := by
      rw [map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_nsmul, natCast_zsmul]
    rw [key]
    have := (hH₁ _).1 h0
    rw [AddSubgroup.coe_subtype] at hsub
    rw [hsub] at this
    exact this

end ReductionPolynomialActionStatement
end ArithmeticResults.LogCotangent2
