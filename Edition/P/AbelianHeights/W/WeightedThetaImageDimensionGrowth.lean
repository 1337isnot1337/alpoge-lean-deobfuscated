/- Reading edition
Bounds dimensions of images of weighted homogeneous polynomials evaluated at scaled theta
constants and frames, summing degree-wise bounds K·k^n into cumulative bounds to prove the
target growth statement.
-/

module
public import P.AbelianHeights.T.ThetaFrameConeIdealAndClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Module

variable {g M : ℕ}

private abbrev SiegelPoint (g : ℕ) : Type := {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ}

private def scaledThetaFrameValues (M : ℕ) (p : ℂ × SiegelPoint g) : ThetaCharacteristic g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => p.1 * thetaConstant M p.2.1 c)
    (fun f => p.1 ^ thetaFrameExponent g * thetaFrameDeterminant M p.2.1 f)

private def thetaFrameEvaluation (g M : ℕ) :
    MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ →ₗ[ℂ] (ℂ × SiegelPoint g → ℂ) :=
  LinearMap.pi fun p => (aeval (scaledThetaFrameValues M p)).toLinearMap

private def evalOnSiegel (g M : ℕ) :
    MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ →ₗ[ℂ] (SiegelPoint g → ℂ) :=
  LinearMap.pi fun τ => (aeval (thetaFrameCoordinates M τ.1)).toLinearMap

private def scaledPowerEmbedding (g k : ℕ) : (SiegelPoint g → ℂ) →ₗ[ℂ] (ℂ × SiegelPoint g → ℂ) :=
  LinearMap.pi fun p => p.1 ^ k • LinearMap.proj p.2

private def weightedDimensionBound2 (g M : ℕ) (K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ),
    (∀ G ∈ s, G.IsWeightedHomogeneous (thetaFrameWeight g M) k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} =>
      aeval (thetaFrameCoordinates M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

private lemma scaledCoordinates_eq_weight_pow (M : ℕ) (p : ℂ × SiegelPoint g) :
    scaledThetaFrameValues M p = fun x => p.1 ^ thetaFrameWeight g M x * thetaFrameCoordinates M p.2.1 x := by
  funext x
  cases x <;> simp [scaledThetaFrameValues, thetaFrameWeight, thetaFrameCoordinates]

private lemma frameWeight_ne_zero (x : ThetaCharacteristic g M ⊕ Frame g M) :
    thetaFrameWeight g M x ≠ 0 := by
  cases x <;> simp [thetaFrameWeight, thetaFrameExponent]

private lemma frameWeight_le_exponent (x : ThetaCharacteristic g M ⊕ Frame g M) :
    thetaFrameWeight g M x ≤ thetaFrameExponent g := by
  rcases x with x | x
  · simp only [thetaFrameWeight, Sum.elim_inl, thetaFrameExponent]
    omega
  · simp [thetaFrameWeight]

private lemma aeval_scale_of_is_weighted_homogeneous {σ : Type*} {w : σ → ℕ}
    {G : MvPolynomial σ ℂ} {k : ℕ} (hG : G.IsWeightedHomogeneous w k) (s : ℂ) (v : σ → ℂ) :
    aeval (fun i => s ^ w i * v i) G = s ^ k * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.1 hd)
  calc G.coeff d * ∏ i ∈ d.support, (s ^ w i * v i) ^ d i
      = G.coeff d * ((∏ i ∈ d.support, s ^ (d i * w i)) * ∏ i ∈ d.support, v i ^ d i) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm (w i)]
    _ = s ^ k * (G.coeff d * ∏ i ∈ d.support, v i ^ d i) := by
        rw [Finset.prod_pow_eq_pow_sum, ← hw, Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]
        ring

private lemma evalScaled_eq_power_mul_eval {G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous (thetaFrameWeight g M) k) :
    thetaFrameEvaluation g M G = scaledPowerEmbedding g k (evalOnSiegel g M G) := by
  funext p
  change aeval (scaledThetaFrameValues M p) G = p.1 ^ k * aeval (thetaFrameCoordinates M p.2.1) G
  rw [scaledCoordinates_eq_weight_pow]
  exact aeval_scale_of_is_weighted_homogeneous hG _ _

private lemma card_le_of_linearIndependent_eval {K : ℝ} (hK : weightedDimensionBound2 g M K) {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} [Fintype ι] (G : ι → MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ)
    (hG : ∀ i, (G i).IsWeightedHomogeneous (thetaFrameWeight g M) k)
    (hli : LinearIndependent ℂ (evalOnSiegel g M ∘ G)) :
    (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  have hinj : Function.Injective G := hli.injective.of_comp
  have hcard : (Finset.univ.image G).card = Fintype.card ι :=
    Finset.card_image_of_injective _ hinj
  have hon : LinearIndepOn ℂ (evalOnSiegel g M) (Set.range G) := by
    have h := (linearIndepOn_univ_iff.2 hli).image_of_comp G (evalOnSiegel g M)
    rwa [Set.image_univ] at h
  have hImageRange : ((Finset.univ.image G : Finset _) : Set _) = Set.range G := by simp
  rw [← hImageRange] at hon
  rw [← hcard]
  refine hK k hk _ ?_ hon
  intro G' hG'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hG'
  exact hG i

private def weightedImage (g M k : ℕ) : Submodule ℂ (ℂ × SiegelPoint g → ℂ) :=
  (weightedHomogeneousSubmodule ℂ (thetaFrameWeight g M) k).map (thetaFrameEvaluation g M)

private lemma rank_weightedImage_zero_le_one : Module.rank ℂ (weightedImage g M 0) ≤ (1 : ℕ) := by
  have hle : weightedImage g M 0 ≤ ℂ ∙ (fun _ => 1 : ℂ × SiegelPoint g → ℂ) := by
    rintro _ ⟨G, hG, rfl⟩
    have hG' : G.IsWeightedHomogeneous (thetaFrameWeight g M) 0 :=
      (mem_weightedHomogeneousSubmodule _ _ _ _).1 hG
    have hC := hG'.weightedHomogeneousComponent_same
    rw [weightedHomogeneousComponent_zero (hw := frameWeight_ne_zero)] at hC
    refine Submodule.mem_span_singleton.2 ⟨G.coeff 0, ?_⟩
    rw [← hC]
    funext p
    simp [thetaFrameEvaluation]
  calc Module.rank ℂ (weightedImage g M 0)
      ≤ Module.rank ℂ (ℂ ∙ (fun _ => 1 : ℂ × SiegelPoint g → ℂ)) := Submodule.rank_mono hle
    _ ≤ (1 : ℕ) := by simpa using rank_span_le ({fun _ => 1} : Set (ℂ × SiegelPoint g → ℂ))

private lemma rank_weightedImage_le {K : ℝ} (hK : weightedDimensionBound2 g M K) {k : ℕ} (hk : 1 ≤ k) :
    Module.rank ℂ (weightedImage g M k) ≤ (⌊K * (k : ℝ) ^ (g * (g + 1) / 2)⌋₊ : ℕ) := by
  refine rank_le fun s hs => ?_
  have hmem : ∀ v : s, ∃ G, G ∈ weightedHomogeneousSubmodule ℂ (thetaFrameWeight g M) k ∧
      thetaFrameEvaluation g M G = ((v : weightedImage g M k) : ℂ × SiegelPoint g → ℂ) :=
    fun v => Submodule.mem_map.1 (v : weightedImage g M k).2
  choose G hMem68 hGAux5 using hmem
  have hhom : ∀ v, (G v).IsWeightedHomogeneous (thetaFrameWeight g M) k :=
    fun v => (mem_weightedHomogeneousSubmodule _ _ _ _).1 (hMem68 v)
  have hli : LinearIndependent ℂ (evalOnSiegel g M ∘ G) := by
    refine LinearIndependent.of_comp (scaledPowerEmbedding g k) ?_
    have hcomp : (scaledPowerEmbedding g k ∘ evalOnSiegel g M ∘ G) =
        (weightedImage g M k).subtype ∘ fun v : s => (v : weightedImage g M k) := by
      funext v
      simp only [Function.comp_apply, Submodule.subtype_apply]
      rw [← evalScaled_eq_power_mul_eval (hhom v), hGAux5 v]
    rw [hcomp]
    exact hs.map' _ (Submodule.ker_subtype _)
  have h := card_le_of_linearIndependent_eval hK hk G hhom hli
  simp only [Fintype.card_coe] at h
  exact Nat.le_floor h

private lemma finiteDimensional_of_rank_le {V : Submodule ℂ (ℂ × SiegelPoint g → ℂ)} {b : ℕ}
    (h : Module.rank ℂ V ≤ b) : FiniteDimensional ℂ V ∧ finrank ℂ V ≤ b :=
  ⟨Module.rank_lt_aleph0_iff.1 (h.trans_lt (Cardinal.natCast_lt_aleph0)),
    Module.finrank_le_of_rank_le h⟩

private def cumulativeWeightedImage (g M : ℕ) : ℕ → Submodule ℂ (ℂ × SiegelPoint g → ℂ)
  | 0 => weightedImage g M 0
  | L + 1 => cumulativeWeightedImage g M L ⊔ weightedImage g M (L + 1)

private lemma weightedImage_le_cumulative {k L : ℕ} (h : k ≤ L) : weightedImage g M k ≤ cumulativeWeightedImage g M L := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ L ih =>
    rcases Nat.lt_or_ge k (L + 1) with hk | hk
    · exact (ih (by omega)).trans le_sup_left
    · obtain rfl : k = L + 1 := by omega
      exact le_sup_right

private lemma finrank_cumulative_le {K : ℝ} (hK : weightedDimensionBound2 g M K) (hK0 : 0 ≤ K) (L : ℕ) :
    FiniteDimensional ℂ (cumulativeWeightedImage g M L) ∧
      (finrank ℂ (cumulativeWeightedImage g M L) : ℝ) ≤ 1 + K * (L : ℝ) ^ (g * (g + 1) / 2 + 1) := by
  set n := g * (g + 1) / 2
  induction L with
  | zero =>
    obtain ⟨h1, h2⟩ := finiteDimensional_of_rank_le (rank_weightedImage_zero_le_one (g := g) (M := M))
    refine ⟨h1, ?_⟩
    change (finrank ℂ (weightedImage g M 0) : ℝ) ≤ 1 + K * ((0 : ℕ) : ℝ) ^ (n + 1)
    have h3 : (finrank ℂ (weightedImage g M 0) : ℝ) ≤ 1 := by exact_mod_cast h2
    simpa using h3
  | succ L ih =>
    obtain ⟨hf, hb⟩ := ih
    obtain ⟨hf', hb'⟩ := finiteDimensional_of_rank_le (rank_weightedImage_le hK (k := L + 1) (by omega))
    have hfl := Nat.floor_le (a := K * ((L + 1 : ℕ) : ℝ) ^ n) (by positivity)
    have hsum := Submodule.finrank_add_le_finrank_add_finrank (cumulativeWeightedImage g M L)
      (weightedImage g M (L + 1))
    refine ⟨Submodule.finiteDimensional_sup _ _, ?_⟩
    change (finrank ℂ ↥(cumulativeWeightedImage g M L ⊔ weightedImage g M (L + 1)) : ℝ) ≤ _
    have hcast : (finrank ℂ ↥(cumulativeWeightedImage g M L ⊔ weightedImage g M (L + 1)) : ℝ) ≤
        (finrank ℂ (cumulativeWeightedImage g M L) : ℝ) + (finrank ℂ (weightedImage g M (L + 1)) : ℝ) := by
      exact_mod_cast hsum
    have hFinrankLe : (finrank ℂ (weightedImage g M (L + 1)) : ℝ) ≤ K * ((L : ℝ) + 1) ^ n := by
      have h4 : (finrank ℂ (weightedImage g M (L + 1)) : ℝ) ≤
          (⌊K * ((L + 1 : ℕ) : ℝ) ^ n⌋₊ : ℝ) := by exact_mod_cast hb'
      push_cast at h4 hfl
      linarith
    have hPowMono : (L : ℝ) ^ n ≤ ((L : ℝ) + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h5 : K * (L : ℝ) ^ (n + 1) ≤ K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowMono (by positivity)) hK0
    have hDistrib : K * ((L : ℝ) * ((L : ℝ) + 1) ^ n) + K * ((L : ℝ) + 1) ^ n =
        K * ((L : ℝ) + 1) ^ (n + 1) := by ring
    push_cast
    linarith

private lemma weightedComponent_eq_zero_of_large {σ : Type*} {w : σ → ℕ}
    {W k : ℕ} (hw : ∀ i, w i ≤ W) (G : MvPolynomial σ ℂ) (hk : W * G.totalDegree < k) :
    weightedHomogeneousComponent w k G = 0 := by
  refine weightedHomogeneousComponent_eq_zero' k G fun d hd => ?_
  have h1 : Finsupp.weight w d ≤ W * d.sum (fun _ e => e) := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_right _ (hw i)
  exact ((h1.trans (Nat.mul_le_mul_left W (le_totalDegree hd))).trans_lt hk).ne

private lemma evalScaled_mem_cumulative {G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ}
    {L : ℕ} (hL : thetaFrameExponent g * G.totalDegree ≤ L) : thetaFrameEvaluation g M G ∈ cumulativeWeightedImage g M L := by
  classical
  have hsupp : (Function.support fun k => weightedHomogeneousComponent (thetaFrameWeight g M) k G)
      ⊆ (Finset.range (L + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hKLe4
    exact hk (weightedComponent_eq_zero_of_large frameWeight_le_exponent G
      (hL.trans_lt (by omega)))
  have hG := sum_weightedHomogeneousComponent (thetaFrameWeight g M) G
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hG
  rw [← hG, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  exact weightedImage_le_cumulative (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    (Submodule.mem_map_of_mem (weightedHomogeneousComponent_mem _ _ _))

theorem dimension_growth_from_degree_bound : algebraicDependenceFromDimBound := by
  classical
  intro hS g M
  obtain ⟨K₀, hK₀⟩ := hS g M
  set n := g * (g + 1) / 2
  intro q
  by_contra hNonzero
  set K := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : weightedDimensionBound2 g M K := fun k hk s hs hli =>
    (hK₀ k hk s hs hli).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hKerBot : LinearMap.ker ((thetaFrameEvaluation g M).comp (aeval q).toLinearMap) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun R hR => ?_
    by_contra hMaxNonneg5
    refine hNonzero ⟨R, hMaxNonneg5, ?_⟩
    rw [thetaConeIdeal, mem_vanishingIdeal_iff]
    rintro x ⟨τ, hτ, s, rfl⟩
    simpa [thetaFrameEvaluation, scaledThetaFrameValues] using congr_fun hR (s, ⟨τ, hτ⟩)
  set D := ∑ j, (q j).totalDegree
  set c := thetaFrameExponent g * ((n + 2) * D) with hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K * (c : ℝ) ^ (n + 1) < m :=
    ⟨⌈K * (c : ℝ) ^ (n + 1)⌉₊ + 1, by push_cast; linarith [Nat.le_ceil (K * (c : ℝ) ^ (n + 1))]⟩
  let exponentMap : (Fin (n + 2) → Fin (m + 1)) → (Fin (n + 2) →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
  have hExpInj : Function.Injective exponentMap := by
    intro a b hab
    have h := Finsupp.equivFunOnFinite.symm.injective hab
    funext i
    exact Fin.ext (congr_fun h i)
  have hmono : ∀ a, aeval q (monomial (exponentMap a) (1 : ℂ)) = ∏ i, q i ^ (a i : ℕ) := by
    intro a
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [exponentMap]
  have hDegreeLe : ∀ a, thetaFrameExponent g * (aeval q (monomial (exponentMap a) (1 : ℂ))).totalDegree ≤ c * m := by
    intro a
    rw [hmono]
    have h : (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ (n + 2) * (m * D) := by
      calc (∏ i, q i ^ (a i : ℕ)).totalDegree ≤ ∑ i, (q i ^ (a i : ℕ)).totalDegree :=
            totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin (n + 2), m * D := Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.lt_succ_iff.1 (a i).2)
              (Finset.single_le_sum (fun j _ => Nat.zero_le ((q j).totalDegree))
                (Finset.mem_univ i)))
        _ = (n + 2) * (m * D) := by simp
    calc thetaFrameExponent g * (∏ i, q i ^ (a i : ℕ)).totalDegree
        ≤ thetaFrameExponent g * ((n + 2) * (m * D)) := Nat.mul_le_mul_left _ h
      _ = c * m := by rw [hc]; ring
  obtain ⟨hfin, hbound⟩ := finrank_cumulative_le hK hK0 (c * m)
  let f : (Fin (n + 2) → Fin (m + 1)) → cumulativeWeightedImage g M (c * m) :=
    fun a => ⟨thetaFrameEvaluation g M (aeval q (monomial (exponentMap a) 1)), evalScaled_mem_cumulative (hDegreeLe a)⟩
  have hli : LinearIndependent ℂ f := by
    refine LinearIndependent.of_comp (cumulativeWeightedImage g M (c * m)).subtype ?_
    have h := ((basisMonomials (Fin (n + 2)) ℂ).linearIndependent.comp exponentMap hExpInj).map' _ hKerBot
    convert h using 1
    funext a
    simp [f, coe_basisMonomials]
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have hCountBound : ((m : ℝ) + 1) ^ (n + 2) ≤ 1 + K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at h hbound
    have h' : K * ((c : ℝ) * m) ^ (n + 1) = K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) := by ring
    linarith
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h1 : K * (c : ℝ) ^ (n + 1) * (m : ℝ) ^ (n + 1) < (m : ℝ) * (m : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right hm (by positivity)
  have h2 : (m : ℝ) ^ (n + 1) ≤ ((m : ℝ) + 1) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (n + 1) := one_le_pow₀ (by linarith)
  have h4 : ((m : ℝ) + 1) ^ (n + 2) = (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) + ((m : ℝ) + 1) ^ (n + 1) :=
    by ring
  have h5 : (m : ℝ) * (m : ℝ) ^ (n + 1) ≤ (m : ℝ) * ((m : ℝ) + 1) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left h2 hm0.le
  linarith

end ArithmeticCore.AbelianHeights2
