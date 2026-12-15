/- Reading edition
Shows weighted bases are stable under unimodular transformations and can be adjusted so
entries beyond ν vanish on special fibers, then proves the model data reduction.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace model_data_reduction_proof

theorem mul_mem_nonunits_left {K : Type} [Field K] (A : ValuationSubring K) {x y : K} (hx : x ∈ A)
    (hy : y ∈ A.nonunits) : x * y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  have hx' := (A.valuation_le_one_iff x).2 hx
  calc A.valuation x * A.valuation y ≤ 1 * A.valuation y := by gcongr
    _ < 1 := by rwa [one_mul]

theorem mem_comap_nonunits_iff {K L : Type} [Field K] [Field L] (f : K →+* L) (V : ValuationSubring L)
    (x : K) : x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem ne_zero_and_inv_mem_of_not_mem_nonunits {K : Type} [Field K] (A : ValuationSubring K) {x : K}
    (hx : x ∉ A.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ A := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx
  push Not at hx
  exact hx

theorem exists_constant_sub_mem_nonunits {F K : Type} [Field F] [Field K] [Algebra F Qbar] [Algebra Qbar K] [Algebra F K]
    [IsScalarTower F Qbar K] (O : ValuationSubring F) (V : ValuationSubring K)
    (hV : ∀ a : O, algebraMap F K a ∈ V) (b : K) (hb : b ∈ V) (p : Polynomial O) (hp : p.Monic)
    (hpb : p.eval₂ ((algebraMap F K).comp O.subtype) b ∈ V.nonunits) :
    ∃ a : Qbar, b - algebraMap Qbar K a ∈ V.nonunits := by
  set q := p.map ((algebraMap F Qbar).comp O.subtype) with hq
  have hqm : q.Monic := hp.map _
  have hcomp : (algebraMap Qbar K).comp ((algebraMap F Qbar).comp O.subtype) =
      (algebraMap F K).comp O.subtype := by
    ext a; simp [IsScalarTower.algebraMap_apply F Qbar K]
  have hsplit : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
  have heval : p.eval₂ ((algebraMap F K).comp O.subtype) b =
      (q.roots.map fun r => b - algebraMap Qbar K r).prod := by
    rw [← hcomp, ← Polynomial.eval₂_map, ← hq]
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval₂_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hRootsMem : ∀ r ∈ q.roots, algebraMap Qbar K r ∈ V := by
    intro r hr
    have hr0 : q.eval r = 0 := (Polynomial.mem_roots hqm.ne_zero).1 hr
    let φ : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V.toSubring hV
    have hint : IsIntegral V (algebraMap Qbar K r) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap V K).comp φ = (algebraMap F K).comp O.subtype := by
        ext a; rfl
      rw [this, ← hcomp, ← Polynomial.eval₂_map, ← hq]
      have h2 := Polynomial.hom_eval₂ q (RingHom.id Qbar) (algebraMap Qbar K) r
      rw [RingHom.comp_id] at h2
      rw [← h2]
      change algebraMap Qbar K (q.eval r) = 0
      simp [hr0]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hy]; exact y.2
  by_contra hNonzero
  push Not at hNonzero
  have hValProd : V.valuation (q.roots.map fun r => b - algebraMap Qbar K r).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hmem : b - algebraMap Qbar K r ∈ V := V.sub_mem hb (hRootsMem r hr)
    have hle := (V.valuation_le_one_iff _).2 hmem
    have hnl : ¬ V.valuation (b - algebraMap Qbar K r) < 1 := by
      rw [← ValuationSubring.mem_nonunits_iff]; exact hNonzero r
    exact le_antisymm hle (not_lt.1 hnl)
  rw [heval, ValuationSubring.mem_nonunits_iff, hValProd] at hpb
  exact lt_irrefl _ hpb


section basis

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)

theorem sum_smul_div_pow_mem_chart {w N : ℕ} {G : Fin N → K} (hG : IsSectionBasis O d B θ w G) (c : Fin N → O) (i : Fin n) :
    (∑ j, ((c j : O) : F) • G j) / θ i ^ w ∈ B i :=
  (hG.2.2 (fun j => (c j : F))).1 (fun j => (c j).2) i

theorem basis_div_pow_mem {w N : ℕ} {G : Fin N → K} (hG : IsSectionBasis O d B θ w G) (j : Fin N)
    (i : Fin n) : G j / θ i ^ w ∈ B i := by
  have h := sum_smul_div_pow_mem_chart O d B θ hG (Pi.single j 1) i
  have hs : ∑ k, (((Pi.single j 1 : Fin N → O) k : O) : F) • G k = G j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rwa [hs] at h

theorem sum_smul_sum_eq_vec_mul {N : ℕ} (G : Fin N → K) (γ : Matrix (Fin N) (Fin N) F) (c : Fin N → F) :
    ∑ j, c j • ∑ k, γ j k • G k = ∑ k, (Matrix.vecMul c γ) k • G k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

theorem vec_mul_mem_valuation_ring {N : ℕ} (γ : Matrix (Fin N) (Fin N) O) (c : Fin N → F)
    (hc : ∀ j, c j ∈ O) (k : Fin N) : Matrix.vecMul c (γ.map (↑)) k ∈ O := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact O.sum_mem fun j _ => O.mul_mem _ _ (hc j) (γ j k).2

theorem weightedBasis_unimodular_transform {w N : ℕ} {G : Fin N → K} (hG : IsSectionBasis O d B θ w G)
    (γ : Matrix (Fin N) (Fin N) O) (hγ : IsUnit γ.det) :
    IsSectionBasis O d B θ w (fun j => ∑ k, ((γ j k : O) : F) • G k) := by
  set gammaF : Matrix (Fin N) (Fin N) F := γ.map (↑) with hMemF2
  set gammaInvF : Matrix (Fin N) (Fin N) F := γ⁻¹.map (↑) with hDeltaNe
  have hMapMul5 : ∀ M M' : Matrix (Fin N) (Fin N) O,
      (M * M').map (fun x : O => (x : F)) = M.map (↑) * M'.map (↑) := fun M M' =>
    Matrix.map_mul (f := O.subtype)
  have h1 : gammaF * gammaInvF = 1 := by
    rw [hMemF2, hDeltaNe, ← hMapMul5, Matrix.mul_nonsing_inv _ hγ]; simp
  have h2 : gammaInvF * gammaF = 1 := by
    rw [hMemF2, hDeltaNe, ← hMapMul5, Matrix.nonsing_inv_mul _ hγ]; simp
  have hsum : ∀ c : Fin N → F, ∑ j, c j • (fun j => ∑ k, ((γ j k : O) : F) • G k) j =
      ∑ k, (Matrix.vecMul c gammaF) k • G k := fun c => sum_smul_sum_eq_vec_mul G gammaF c
  have hVecMulRight : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c gammaF) gammaInvF = c := by
    intro c; rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  have hVecMulLeft : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c gammaInvF) gammaF = c := by
    intro c; rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  have hSpanIff3 : ∀ φ, φ ∈ Submodule.span F (Set.range G) ↔
      φ ∈ Submodule.span F (Set.range fun j => ∑ k, ((γ j k : O) : F) • G k) := by
    intro φ
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨Matrix.vecMul b gammaInvF, by rw [hsum, hVecMulLeft]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.vecMul c gammaF, (hsum c).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hsum] at hc
    have h0 := Fintype.linearIndependent_iff.1 hG.1 _ hc
    have : Matrix.vecMul c gammaF = 0 := funext h0
    intro j
    rw [← hVecMulRight c, this, Matrix.zero_vecMul]; rfl
  · intro φ
    rw [hG.2.1 φ, hSpanIff3]
  · intro a
    rw [hsum, ← hG.2.2]
    constructor
    · intro ha k; exact vec_mul_mem_valuation_ring O γ a ha k
    · intro ha j
      rw [← hVecMulRight a]
      exact vec_mul_mem_valuation_ring O γ⁻¹ _ ha j

end basis


section lam

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)
  (ch : ValuationSubring K → Fin n)

def lam {N : ℕ} (G : Fin N → K) (w : ℕ) : Submodule O (Fin N → O) where
  carrier := {c | Vanishes O d B θ ch (fun i => (∑ k, ((c k : O) : F) • G k) / θ i ^ w)}
  add_mem' := by
    intro c c' hc hc' W hW hs
    have h1 := hc W hW hs
    have h2 := hc' W hW hs
    simp only [Pi.add_apply]
    push_cast
    simp only [add_smul, Finset.sum_add_distrib, add_div]
    exact W.nonunits.add_mem h1 h2
  zero_mem' := by
    intro W _ _
    simp
  smul_mem' := by
    intro c x hx W hW hs
    have h1 := hx W hW hs
    have heq : (∑ k, (((c • x) k : O) : F) • G k) / θ (ch W) ^ w =
        algebraMap F K c * ((∑ k, ((x k : O) : F) • G k) / θ (ch W) ^ w) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [mul_smul, ← Finset.smul_sum]
      rw [Algebra.smul_def, mul_div_assoc]
    simp only at h1 ⊢
    rw [heq]
    exact mul_mem_nonunits_left W ((hW c).2 c.2) h1

theorem exists_basis_vanishing_beyond (hMatrixExists2 : ExistsInvertibleMatrixWithTailRows) {ν N w : ℕ} (hA : IsEtaleAtlas O d B θ ch ν)
    {G : Fin N → K} (hG : IsSectionBasis O d B θ w G) :
    ∃ G' : Fin N → K, IsSectionBasis O d B θ w G' ∧
      ∀ j : Fin N, ν ≤ j → Vanishes O d B θ ch (fun i => G' j / θ i ^ w) := by
  obtain ⟨γ, hγ, hGammaSpec⟩ := hMatrixExists2 O N ν (lam O d B θ ch G w) (by
    intro h
    obtain ⟨a, hu, hWitness⟩ := hA.count (fun k i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w)
      (fun k i => sum_smul_div_pow_mem_chart O d B θ hG (h k) i)
    refine ⟨a, hu, ?_⟩
    change Vanishes O d B θ ch (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w)
    have heq : (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w) =
        ∑ k, a k • (fun i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.sum_div,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show algebraMap O K (a x) = algebraMap F K (a x) from rfl]
      ring
    rw [heq]; exact hWitness)
  exact ⟨_, weightedBasis_unimodular_transform O d B θ hG γ hγ, fun j hj => hGammaSpec j hj⟩

end lam

theorem span_map_span_eq_span_range {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F Qbar] [Algebra K₀ K]
    [Algebra Qbar K] [Algebra F K₀] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F Qbar K]
    {N : ℕ} (G : Fin N → K₀) :
    Submodule.span Qbar (algebraMap K₀ K '' (Submodule.span F (Set.range G) : Set K₀)) =
      Submodule.span Qbar (Set.range (algebraMap K₀ K ∘ G)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : algebraMap K₀ K (c j • G j) = algebraMap F Qbar (c j) • algebraMap K₀ K (G j) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨G j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩

end model_data_reduction_proof
theorem model_data_reduction_proof : ModelDataReduction := by
  intro hDiscr hSubobject hMatrixExists2 hFinal hRRestrict hPatch F K₀ _ _ _ _ hF K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O n ν
    B θ ch hg hO hRangeMem8 hA
  have hONeTop : O ≠ ⊤ := by
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.maximalIdeal.ne_bot
    have hlt : l (algebraMap (𝓞 F) F x) < 1 := by
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact (NumberField.FinitePlace.norm_lt_one_iff_mem F l.maximalIdeal x).2 hxm
    have hy0 : algebraMap (𝓞 F) F x ≠ 0 := fun h =>
      hx0 (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    have hpos : 0 < l (algebraMap (𝓞 F) F x) := NumberField.FinitePlace.pos_iff.2 hy0
    intro htop
    have hmem : (algebraMap (𝓞 F) F x)⁻¹ ∈ O := htop ▸ ValuationSubring.mem_top _
    have hle := (hO _).1 hmem
    rw [map_inv₀] at hle
    have := (one_lt_inv₀ hpos).2 hlt
    linarith
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hx
    have h1 := hD t
    rw [ht, X.hD] at h1
    simp at h1
  have hB : ∀ w, ∃ G : Fin (dim (ValuedFunctionFields.genus2 Qbar K) w) → K₀,
      (2 ≤ w → IsSectionBasis O d B θ w G) ∧
      (2 ≤ w → ∀ j : Fin (dim (ValuedFunctionFields.genus2 Qbar K) w), ν ≤ j →
        Vanishes O d B θ ch (fun i => G j / θ i ^ w)) := by
    intro w
    by_cases hw : 2 ≤ w
    · obtain ⟨e, he, hSpanIff3⟩ := (hRRestrict F K₀ hF K X d hadj hx hD w).2.2 hw hg
      obtain ⟨G, hG⟩ := hSubobject F K₀ hF O d hONeTop hd n ν B θ ch hA w _ e he hSpanIff3
      obtain ⟨G', hG', hFrobNonunit⟩ := model_data_reduction_proof.exists_basis_vanishing_beyond O d B θ ch hMatrixExists2 hA hG
      exact ⟨G', fun _ => hG', fun _ => hFrobNonunit⟩
    · exact ⟨0, fun h => absurd h hw, fun h => absurd h hw⟩
  choose genElem2 hMemIff35 using hB
  choose witness21 hSpec85 using fun i => hFinal F K₀ hF O d hONeTop hd (B i) (θ i) (hA.patch i)
  refine ⟨fun w j => algebraMap K₀ K (genElem2 w j),
    (Finset.univ.biUnion witness21).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (hRangeMem8 _).2 ⟨_, rfl⟩⟩
    rw [(hRRestrict F K₀ hF K X d hadj hx hD w).1]
    have hSetEq17 : {φ | IsRegular3 d w φ} = (Submodule.span F (Set.range (genElem2 w)) : Set K₀) := by
      ext φ; exact ((hMemIff35 w).1 hw).2.1 φ
    rw [hSetEq17, model_data_reduction_proof.span_map_span_eq_span_range]; rfl
  intro v hWitness
  have hValLeIff : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (hWitness a).trans (hO a).symm
  refine ⟨fun w hw a U hUCover hUSpec => hPatch F K₀ hF K X d hadj hx hD O n B θ hONeTop hA.patch w _ (genElem2 w)
    ((hMemIff35 w).1 hw) v hValLeIff a U hUCover hUSpec, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with hCast2
  have hMemComap : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have hAlgMapMemIff : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F Qbar K, hV]; exact hValLeIff a
  have hOSubW : IsCompatible6 O W := by
    intro a; rw [hMemComap, ← IsScalarTower.algebraMap_apply]; exact hAlgMapMemIff a
  set i := ch W with hi
  have hBSub : (B i : Set K₀) ⊆ W := hA.cover W hOSubW
  have P := hA.patch i
  obtain ⟨c, hcMem, u, hθ⟩ := P.log W hBSub
  have hThetaLog : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have hThetaNeZero : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have hDivMem : ∀ w, 2 ≤ w → ∀ j, genElem2 w j / θ i ^ w ∈ B i := fun w hw j =>
    model_data_reduction_proof.basis_div_pow_mem O d B θ ((hMemIff35 w).1 hw) j i
  have hMapMul5 : ∀ w j, algebraMap K₀ K (genElem2 w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (genElem2 w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), hThetaNeZero,
    ⟨algebraMap K₀ K c, (hMemComap c).1 hcMem, algebraMap K₀ K u, by rw [pow_one]; exact hThetaLog⟩, ?_, ?_⟩
  · intro w hw j
    rw [hMapMul5]; exact (hMemComap _).1 (hBSub (hDivMem w hw j))
  intro hT
  have hWNotMem : W ∉ witness21 i := by
    intro hMem
    apply hT
    have hSetEq17 : {φ ∈ V | C.IsDefinedOver F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, hRangeMem8]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (hMemComap f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(hMemComap f).1 hf, f, rfl⟩
    rw [hSetEq17]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hMem⟩, rfl⟩
  have hBAux := hSpec85 i W hWNotMem hOSubW hBSub
  have hResidueApprox : ∀ b ∈ B i, ∃ a : Qbar, algebraMap K₀ K b - algebraMap Qbar K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, hpProp, hpb⟩ := hBAux b hb
    refine model_data_reduction_proof.exists_constant_sub_mem_nonunits O V (fun a => (hAlgMapMemIff a).2 a.2) _ ((hMemComap b).1 (hBSub hb)) p hpProp ?_
    rw [hCast2, model_data_reduction_proof.mem_comap_nonunits_iff] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := hResidueApprox _ (hDivMem w hw j)
    exact ⟨a, by rw [hMapMul5]; exact ha⟩
  have hSplitTwo : algebraMap K₀ K (genElem2 2 j) =
      algebraMap K₀ K (genElem2 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← hMapMul5, div_mul_cancel₀ _ (pow_ne_zero _ hThetaNeZero)]
  have hq : algebraMap K₀ K (genElem2 2 j / θ i ^ 2) ∈ V := (hMemComap _).1 (hBSub (hDivMem 2 le_rfl j))
  by_cases hAllNonunit : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have hFrobNonunit : genElem2 2 j / θ i ^ 2 ∈ W.nonunits := (hMemIff35 2).2 le_rfl j hj W hOSubW hAllNonunit
    rw [hCast2, model_data_reduction_proof.mem_comap_nonunits_iff] at hFrobNonunit
    have h2 := model_data_reduction_proof.mul_mem_nonunits_left V (V.pow_mem ((hMemComap c).1 hcMem) 2) hFrobNonunit
    refine ⟨algebraMap K₀ K (genElem2 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [hSplitTwo, hThetaLog]; ring
  ·
    push Not at hAllNonunit
    obtain ⟨b, hb, hbProp⟩ := hAllNonunit
    obtain ⟨a, ha⟩ := hResidueApprox b hb
    set u' := algebraMap K₀ K b - algebraMap Qbar K a with hu'
    have hDerivU : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [hCast2, model_data_reduction_proof.mem_comap_nonunits_iff] at hbProp
    obtain ⟨hs0, hValLt⟩ := model_data_reduction_proof.ne_zero_and_inv_mem_of_not_mem_nonunits V hbProp
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, hDerivU]
    have hDuNeZero : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply hDuNeZero; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact model_data_reduction_proof.mul_mem_nonunits_left V hValLt ha
    have hThetaFactor : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := model_data_reduction_proof.mul_mem_nonunits_left V hq hc'
    have h2 := model_data_reduction_proof.mul_mem_nonunits_left V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (genElem2 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (genElem2 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (genElem2 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [hSplitTwo, hThetaFactor]; ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
