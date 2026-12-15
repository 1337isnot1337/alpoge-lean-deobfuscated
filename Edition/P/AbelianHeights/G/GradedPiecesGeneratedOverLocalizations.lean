/- Reading edition
Shows each graded monomial piece over a localization of a weighted ring admits linear
functionals and finitely many generators expressing every element, assembling size bounds
and a partition of unity from powers.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.T.ThetaConeScaledDerivationConstruction
public import P.AbelianHeights.W.WeightComponentsViaScalingAutomorphism
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.AbelianHeights2 Fintype
open scoped Nat

variable {g : ℕ}

private theorem bounded_mono192 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem bounded_one3 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem bounded_prod_X {ι : Type} {m : ℕ} (γ : Fin m → ι) :
    Bounded2 m (∏ i, X (γ i) : MvPolynomial ι ℤ) := by
  have hX := (polynomial_bound_properties2 ι ι 1 1 0 0).2.2.1
  have := ((polynomial_bound_properties2 ι (Fin m) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun i => X (γ i))
    fun i _ => hX (γ i)).2
  simpa using this

private theorem bounded_weightedHomogeneousComponent {Λ : Type} {wt : Λ → ℕ} {g : ℕ} {P : MvPolynomial Λ ℤ} (hP : Bounded2 g P)
    (d : ℕ) : Bounded2 g (weightedHomogeneousComponent wt d P) := by
  classical
  have hsub : (weightedHomogeneousComponent wt d P).support ⊆ P.support := by
    rw [support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent wt d P).support,
        ((weightedHomogeneousComponent wt d P).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent wt d P).support, (P.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := ha
        rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha'
        simp [coeff_weightedHomogeneousComponent, ha'.2]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem alg_of_size_mono2 {K τ : Type} [Field K] {y₀ : τ → K} {g g' : ℕ} (h : g ≤ g') {z : K}
    (hz : AlgOfSize2 g y₀ z) : AlgOfSize2 g' y₀ z := by
  obtain ⟨P, hP0, hP, hPz⟩ := hz
  exact ⟨P, hP0, bounded_mono192 h hP, hPz⟩

private theorem alg_of_size_aeval_of_bounded5 {G : ℕ → ℕ} (hGrowth47 : Size2.QuotientClosure G) (E : IndependentParameterField) {Λ : Type} (x : Λ → E.K)
    {g : ℕ} (hx : ∀ l, AlgOfSize2 g E.y (x l)) {P : MvPolynomial Λ ℤ} (hP : Bounded2 g P) :
    AlgOfSize2 (G g) E.y (aeval x P) :=
  (hGrowth47 E g Λ).1 x _ hx ⟨P, 1, hP, bounded_one3 g, by simp, by simp⟩

private theorem aeval_mem_adjoinWithInverse {Λ K : Type} [Field K] [CharZero K] (N : ℕ) (x : Λ → K)
    (P : MvPolynomial Λ ℤ) : aeval x P ∈ adjoinWithInverse N x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

private theorem exists_pow_combination_eq_one {A θ : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (hSpanTop7 : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ u : θ → A, ∑ a, u a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ hSpanTop7 n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)


theorem graded_piece_functionals_and_generators {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : Good G) (hA : IsAdmissibleGrowth G) {s : ℕ}
    (hSmallModel : IsSizedOverIndependent s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded2 s (H i)) (hEvalNeZero33 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (hNormNe9 : 0 < N) (hN : (G^[25] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (wt : Λ → ℕ) (hwt : ∀ l, wt l ≤ s)
    (hgr : ∀ F : MvPolynomial Λ ℤ, aeval w F = 0 → ∀ d, aeval w (weightedHomogeneousComponent wt d F) = 0)
    (σ : K →+* K) (hSigmaScale2 : ∀ l, σ (algebraMap R K (w l)) = 2 ^ wt l * algebraMap R K (w l))
    (hyFixed : ∀ a, σ (y a) = y a)
    {θ : Type} [Fintype θ] (t : θ → Λ) (ht : ∀ a, wt (t a) = 1)
    (hSpanTop7 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (adjoinInverse K (D i)) (w (t a))) = ⊤) (m : ℕ)
    (hm : m ≤ G^[21] s) (hp : ∀ i, Module.Projective (adjoinInverse K (D i)) (gradedPiece (adjoinInverse K (D i)) y m)) :
    ∃ (L d : ℕ) (V : Fin L → (Fin m → ι) → MvPolynomial Λ ℤ)
      (l : ∀ i, Fin L → gradedPiece (adjoinInverse K (D i)) y m →ₗ[adjoinInverse K (D i)] adjoinInverse K (D i)),
      L ≤ G^[40] s ∧ d ≤ G^[40] s ∧ (∀ j γ, Bounded2 (G^[40] s) (V j γ) ∧ (V j γ).IsWeightedHomogeneous wt d) ∧
      (∀ i j γ, l i j ⟨indexedProduct y γ, monomialProduct_mem_gradedPiece _ _ _⟩ = algebraMap R (adjoinInverse K (D i)) (aeval w (V j γ))) ∧
      ∀ i, ∃ t' : Fin L → gradedPiece (adjoinInverse K (D i)) y m, ∀ u, u = ∑ j, l i j u • t' j := by
  classical
  obtain ⟨⟨⟨-, hGrowth47, -⟩, -⟩, -, ⟨-, -, hAPart, -⟩⟩ := hA
  obtain ⟨τ, _, y₀, h₀, hYZero, hcard, hsz'⟩ := hSmallModel
  let E : IndependentParameterField := IndependentParameterField.mk K τ y₀ h₀
  set x : Λ → K := fun l => algebraMap R K (w l) with hxDef
  have hx : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval x P := fun P =>
    (aeval_algebraMap_apply K w P).symm
  have hxs : ∀ l, AlgOfSize2 s y₀ (x l) := fun l => hsz' (Sum.inl l)
  have hYSize : ∀ a, AlgOfSize2 s y₀ (y a) := fun a => hsz' (Sum.inr a)
  have hCardLambda : Fintype.card Λ ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have hCardIota : Fintype.card ι ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have it : ∀ n, G (G^[n] s) = G^[n + 1] s := fun n => (Function.iterate_succ_apply' G n s).symm
  have up : ∀ {i j : ℕ} {z : ℕ}, z ≤ G^[i] s → i ≤ j → z ≤ G^[j] s := fun hz hij => hG.up hz hij
  have hs : ∀ n, s ≤ G^[n] s := fun n => hG.le_growth_iterate n s
  have hmono : ∀ γ : Fin m → ι, AlgOfSize2 (G^[22] s) y₀ (indexedProduct y γ) := by
    intro γ
    rw [← it 21]
    exact (hGrowth47 E (G^[21] s) ι).1 y _ (fun a => alg_of_size_mono2 (hs 21) (hYSize a))
      ⟨∏ i, X (γ i), 1, bounded_mono192 hm (bounded_prod_X γ), bounded_one3 _, by simp,
        by simp [indexedProduct, map_prod]⟩
  have hCardFun : Fintype.card (Fin m → ι) ≤ G^[22] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.twice_pow_le (hCardIota.trans (hs 21)) hm
  have hfx : ∀ n, E.StructuralData (G^[n] s) x := fun n =>
    ⟨hYZero.trans (hs n), hCardLambda.trans (hs n), fun l => alg_of_size_mono2 (hs n) (hxs l)⟩
  let v₁ : (Fin m → ι) × Unit → K := fun p => indexedProduct y p.1
  have hGraded1 : E.StructuralData (G^[22] s) v₁ :=
    ⟨hYZero.trans (hs 22), by simpa [Fintype.card_prod] using hCardFun, fun p => hmono p.1⟩
  obtain ⟨b₁, hBSize, hBound1, hDvd11⟩ := hAPart E (G^[22] s) Λ (Fin m → ι) Unit x v₁ (hfx 22) hGraded1 hCardFun
  have hBounded1 : ∀ i j, Bounded2 (G^[23] s) (b₁ i j) := fun i j => by rw [← it 22]; exact hBSize i j
  let v₂ : (Fin m → ι) × Fin (G (G^[22] s)) → K := fun p => aeval x (b₁ p.2 p.1)
  have hGraded2_2 : E.StructuralData (G^[24] s) v₂ := by
    refine ⟨hYZero.trans (hs 24), ?_, fun p => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, it 22]
      exact hG.val_prod_le_add (up hCardFun (by norm_num)) le_rfl
    · rw [← it 23]
      exact alg_of_size_aeval_of_bounded5 hGrowth47 E x (fun l => alg_of_size_mono2 (hs 23) (hxs l)) (hBounded1 _ _)
  obtain ⟨c, hCSize, hBound2_4, hCEval⟩ :=
    hAPart E (G^[24] s) Λ (Fin m → ι) (Fin (G (G^[22] s))) x v₂ (hfx 24) hGraded2_2 (up hCardFun (by norm_num))
  have hCBounded : ∀ i j, Bounded2 (G^[25] s) (c i j) := fun i j => by rw [← it 24]; exact hCSize i j
  have hR : ∀ (N : ℕ) (r : R), algebraMap R K r ∈ adjoinWithInverse N x := fun N r => by
    obtain ⟨P, rfl⟩ := hw r
    rw [hx]
    exact aeval_mem_adjoinWithInverse N x P
  have hVanish20 : ∀ j, PreservesMonomialRelations R y m fun γ => aeval x (c j γ) := by
    intro j b hb
    obtain ⟨z, hz⟩ := hDvd11 (G (G^[22] s))! (Nat.factorial_ne_zero _) dvd_rfl
      (fun γ => ⟨_, hR _ (b γ)⟩) (fun _ => by simpa [v₁] using hb)
    calc ∑ γ, algebraMap R K (b γ) * aeval x (c j γ)
        = ∑ γ, (∑ k, (z k : K) * aeval x (b₁ k γ)) * aeval x (c j γ) :=
          Finset.sum_congr rfl fun γ _ => by rw [← hz γ]
      _ = ∑ k, (z k : K) * ∑ γ, aeval x (c j γ) * v₂ (γ, k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => by ring
      _ = 0 := by simp only [hBound2_4 j, mul_zero, Finset.sum_const_zero]
  set D₀ := s * G^[25] s + 1 with hDAux
  let T := Fin (G (G^[24] s)) × Fin D₀ × Set.range t
  let polyFamily : T → (Fin m → ι) → MvPolynomial Λ ℤ := fun q γ =>
    X (q.2.2 : Λ) ^ (D₀ - q.2.1) * weightedHomogeneousComponent wt q.2.1 (c q.1 γ)
  let eT := Fintype.equivFin T
  let V : Fin (Fintype.card T) → (Fin m → ι) → MvPolynomial Λ ℤ := fun j => polyFamily (eT.symm j)
  have hVanishK : ∀ j, PreservesMonomialRelations R y m fun γ => algebraMap R K (aeval w (V j γ)) := by
    intro j
    have := (isStageIndex_weightedComponent hw σ hSigmaScale2 hyFixed (hVanish20 (eT.symm j).1) (eT.symm j).2.1).const_mul2
      (x (eT.symm j).2.2 ^ (D₀ - (eT.symm j).2.1))
    simpa [hx, V, polyFamily] using this
  have hHomogSplit : ∀ j γ, aeval x (c j γ) = ∑ d' : Fin D₀, aeval x (weightedHomogeneousComponent wt d' (c j γ)) := by
    intro j γ
    rw [← map_sum, Fin.sum_univ_eq_sum_range (fun d => weightedHomogeneousComponent wt d (c j γ)) D₀,
      sum_weightedHomogeneousComponent_eq _ fun a ha => ?_]
    have := weight_le_mul_totalDegree hwt ha
    have h2 := Nat.mul_le_mul_left s (hCBounded j γ).1
    omega
  have hD0 : ∀ i, D i ≠ 0 := by
    intro i h0
    have := congrArg (algebraMap R K) (hD i)
    rw [h0, map_zero, map_mul, map_natCast, hx] at this
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => hEvalNeZero33 i (hinj (by rw [h, map_zero]))
    exact mul_ne_zero (by exact_mod_cast hNormNe9.ne') hHK this.symm
  have hgen : ∀ i, ∀ a : (Fin m → ι) → adjoinInverse K (D i), (∀ b : (Fin m → ι) → adjoinInverse K (D i),
      ∑ γ, (b γ : K) * indexedProduct y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
      ∃ z : Fin (Fintype.card T) → adjoinInverse K (D i), ∀ γ,
        (a γ : K) = ∑ j, (z j : K) * algebraMap R K (aeval w (V j γ)) := by
    intro i a ha
    have hDEval : algebraMap R K (D i) = (N : K) * aeval x (H i) := by rw [hD, map_mul, map_natCast, hx]
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => hEvalNeZero33 i (hinj (by rw [h, map_zero]))
    have hNNe : (N : K) ≠ 0 := by exact_mod_cast hNormNe9.ne'
    have hInvMem : (algebraMap R K (D i))⁻¹ ∈ adjoinInverse K (D i) := Algebra.subset_adjoin rfl
    have hNInvMem : (N : K)⁻¹ ∈ adjoinInverse K (D i) := by
      have e : (N : K)⁻¹ = aeval x (H i) * (algebraMap R K (D i))⁻¹ := by
        rw [hDEval]; field_simp
      rw [e, ← hx]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) hInvMem
    have hHInvMem : (aeval x (H i))⁻¹ ∈ adjoinInverse K (D i) := by
      have e : (aeval x (H i))⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
        rw [hDEval]; field_simp
      rw [e]
      exact mul_mem (natCast_mem _ N) hInvMem
    have hle : ∀ z ∈ adjoinWithInverse N x, z ∈ adjoinInverse K (D i) := by
      intro z hz
      refine (Subring.closure_le (t := (adjoinInverse K (D i)).toSubring)).2 ?_ hz
      rintro _ (rfl | ⟨l, rfl⟩)
      · exact hNInvMem
      · exact Subalgebra.algebraMap_mem _ (w l)
    have hcoe : ∀ r : R, ((algebraMap R (adjoinInverse K (D i)) r : adjoinInverse K (D i)) : K) = algebraMap R K r := fun r => rfl
    have h1 : ∀ k, ∑ γ, (a γ : K) * v₂ (γ, k) = 0 := by
      intro k
      have := ha (fun γ => algebraMap R _ (aeval w (b₁ k γ))) (by
        simp only [hcoe, hx]
        exact hBound1 k ())
      rw [← this]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hcoe, hx, mul_comm]
    obtain ⟨e, r, hr⟩ := exists_clear_denominators7 hinj (hD0 i) a
    have ha' : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) ∈ adjoinWithInverse N x := fun γ =>
      mul_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) e) (hR N (r γ))
    have hScaleEq : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) = aeval x (H i) ^ e * a γ := fun γ => by
      rw [hr, hDEval, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNNe, one_pow, one_mul]
    obtain ⟨z, hz⟩ := hCEval N hNormNe9.ne' (by rw [it 24]; exact hN) (fun γ => ⟨_, ha' γ⟩) (fun k => by
      simp only [hScaleEq]
      simp_rw [mul_assoc, ← Finset.mul_sum, h1 k, mul_zero])
    have hSpanTop : Ideal.span (Set.range fun l : Set.range t => algebraMap R (adjoinInverse K (D i)) (w l)) = ⊤ := by
      rw [← hSpanTop7 i]
      congr 1
      ext u
      constructor
      · rintro ⟨⟨_, a₀, rfl⟩, rfl⟩
        exact ⟨a₀, rfl⟩
      · rintro ⟨a₀, rfl⟩
        exact ⟨⟨_, a₀, rfl⟩, rfl⟩
    choose u hu using fun d' : Fin D₀ => exists_pow_combination_eq_one _ hSpanTop (D₀ - d')
    have hu' : ∀ d' : Fin D₀, ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') = 1 := fun d' => by
      simpa using congrArg Subtype.val (hu d')
    let fracFamily : T → adjoinInverse K (D i) := fun q =>
      (⟨_, hHInvMem⟩ : adjoinInverse K (D i)) ^ e * ⟨z q.1, hle _ (z q.1).2⟩ * u q.2.1 q.2.2
    refine ⟨fun j => fracFamily (eT.symm j), fun γ => ?_⟩
    have key : (a γ : K) = (aeval x (H i))⁻¹ ^ e * ∑ j, (z j : K) * ∑ d' : Fin D₀,
        aeval x (weightedHomogeneousComponent wt d' (c j γ)) * ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') := by
      simp_rw [hu', mul_one, ← hHomogSplit, ← hz γ]
      change _ = _ * ((N : K)⁻¹ ^ e * algebraMap R K (r γ))
      rw [hScaleEq, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHK, one_pow, one_mul]
    calc (a γ : K) = _ := key
      _ = ∑ q : Fin (G (G^[24] s)) × Fin D₀ × Set.range t, (fracFamily q : K) * algebraMap R K (aeval w (polyFamily q γ)) := by
        simp only [hx, polyFamily, fracFamily]
        simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        simp only [map_mul, map_pow, aeval_X]
        ring
      _ = _ := (Equiv.sum_comp eT.symm _).symm
  choose l hl hsplit using fun i => by
    haveI := hp i
    exact exists_functionals_and_generators hinj (hD0 i) (fun j γ => aeval w (V j γ)) hVanishK (hgen i)
  have hDZeroLe : D₀ ≤ G^[27] s := by
    have h1 : s * G^[25] s ≤ G^[26] s := hG.val_prod_le_add (hs 25) le_rfl
    have h2 : 1 ≤ G^[26] s := by have := hG.add_le_iterate 26 s; omega
    exact hG.val_add_le h1 h2
  have hCardT : Fintype.card T ≤ G^[29] s := by
    have hθ : Fintype.card (Set.range t) ≤ s :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hCardLambda
    show Fintype.card (Fin (G (G^[24] s)) × Fin D₀ × Set.range t) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [it 24]
    have h3 : D₀ * Fintype.card (Set.range t) ≤ G^[28] s := hG.val_prod_le_add hDZeroLe (hθ.trans (hs 27))
    exact hG.val_prod_le_add (hG.iterate_growth_le_tower (by norm_num) le_rfl) h3
  refine ⟨Fintype.card T, D₀, V, l, up hCardT (by norm_num), up hDZeroLe (by norm_num), fun j γ => ⟨?_, ?_⟩, hl,
    hsplit⟩
  · have hCoeff := (polynomial_bound_properties2 Λ Λ 1 1 (X ((eT.symm j).2.2 : Λ)) 0).2.2.2.2.2.2.2.1
      ((polynomial_bound_properties2 Λ Λ 1 1 0 0).2.2.1 _) (D₀ - (eT.symm j).2.1)
    have hmul := (polynomial_bound_properties2 Λ Λ ((D₀ - (eT.symm j).2.1) * 1) (G^[25] s) (X ((eT.symm j).2.2 : Λ) ^
      (D₀ - (eT.symm j).2.1))
      (weightedHomogeneousComponent wt (eT.symm j).2.1 (c (eT.symm j).1 γ))).2.2.2.2.2.2.1 hCoeff
      (bounded_weightedHomogeneousComponent (wt := wt) (hCBounded (eT.symm j).1 γ) (eT.symm j).2.1)
    refine bounded_mono192 ?_ hmul
    have h4 : (D₀ - (eT.symm j).2.1) * 1 ≤ G^[27] s := by rw [mul_one]; exact (Nat.sub_le _ _).trans hDZeroLe
    exact up (hG.val_add_le h4 (hG.iterate_growth_le_tower (by norm_num) le_rfl)) (by norm_num)
  · obtain ⟨a₀, ha₀⟩ := (eT.symm j).2.2.2
    have hX := ((isWeightedHomogeneous_X (R := ℤ) wt ((eT.symm j).2.2 : Λ)).pow (D₀ - (eT.symm j).2.1)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous ((eT.symm j).2.1 : ℕ) (c (eT.symm j).1 γ))
    convert hX using 1
    rw [← ha₀, ht, smul_eq_mul, mul_one]
    have := (eT.symm j).2.1.2
    omega

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
