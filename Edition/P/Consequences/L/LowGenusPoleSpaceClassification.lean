/- Reading edition
Builds the subspaces of elements with pole order at most j under a Laurent embedding,
proves algebraic closure properties and leading-term reductions, and classifies fields
with large pole spaces into degree one or cubic cases.
-/

module

public import P.Consequences.I.IntegralPointCountingInputs
public import P.Consequences.L.LocalEstimatesForRelativeHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open Polynomial IntermediateField Module ArithmeticResults.Curves2

namespace RationalOrCubicModel

variable {K : Type} [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ)

theorem order_smul_eq {c : ℚ} (hc : c ≠ 0) (x : LaurentSeries ℚ) : (c • x).order = x.order := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← HahnSeries.C_mul_eq_smul, HahnSeries.order_mul (HahnSeries.C_ne_zero hc) hx, HahnSeries.order_C, zero_add]

theorem embedding_algebraMap_eq_C (c : ℚ) : ι (algebraMap ℚ K c) = HahnSeries.C c := by
  rw [AlgHom.commutes, eq_ratCast (algebraMap ℚ (LaurentSeries ℚ)) c,
    eq_ratCast (HahnSeries.C : ℚ →+* LaurentSeries ℚ) c]

theorem embedding_smul (c : ℚ) (f : K) : ι (c • f) = c • ι f := by
  rw [Algebra.smul_def, map_mul, embedding_algebraMap_eq_C, HahnSeries.C_mul_eq_smul]

theorem order_algebraMap_nonneg (c : ℚ) : 0 ≤ (ι (algebraMap ℚ K c)).order := by
  rw [embedding_algebraMap_eq_C, HahnSeries.order_C]

def poleSubmodule (j : ℕ) : Submodule ℚ K where
  carrier := {f | HasBoundedSinglePole ι j f}
  zero_mem' := ⟨by simp, fun O _ => .inl (zero_mem O)⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨?_, fun O hO => ?_⟩
    · rw [map_add]
      by_cases h : ι f + ι g = 0
      · rw [h, HahnSeries.order_zero]; omega
      · exact le_trans (le_min hf hg) (HahnSeries.min_order_le_order_add h)
    · rcases hf' O hO with h₁ | h₁
      · rcases hg' O hO with h₂ | h₂
        · exact .inl (add_mem h₁ h₂)
        · exact .inr h₂
      · exact .inr h₁
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨?_, fun O hO => ?_⟩
    · by_cases hc : c = 0
      · simp [hc]
      · rw [embedding_smul, order_smul_eq hc]; exact hf
    · rcases hf' O hO with h₁ | h₁
      · exact .inl (by rw [Algebra.smul_def]; exact mul_mem (hO c) h₁)
      · exact .inr h₁

theorem mem_poleSpace_iff {j : ℕ} {f : K} : f ∈ poleSubmodule ι j ↔ HasBoundedSinglePole ι j f := Iff.rfl

theorem poleSpace_mono {i j : ℕ} {f : K} (hf : f ∈ poleSubmodule ι i) (hij : i ≤ j) : f ∈ poleSubmodule ι j :=
  ⟨by have := hf.1; omega, hf.2⟩

theorem algebraMap_mem_poleSpace (j : ℕ) (c : ℚ) : algebraMap ℚ K c ∈ poleSubmodule ι j :=
  ⟨le_trans (by omega) (order_algebraMap_nonneg ι c), fun _ hO => .inl (hO c)⟩

theorem one_mem_poleSpace (j : ℕ) : (1 : K) ∈ poleSubmodule ι j := by
  simpa using algebraMap_mem_poleSpace ι j 1

theorem mul_mem_poleSpace_add {i j : ℕ} {f g : K} (hf : f ∈ poleSubmodule ι i) (hg : g ∈ poleSubmodule ι j) : f * g ∈ poleSubmodule ι (i + j) := by
  refine ⟨?_, fun O hO => ?_⟩
  · rw [map_mul]
    by_cases h₁ : ι f = 0
    · rw [h₁, zero_mul, HahnSeries.order_zero]; omega
    by_cases h₂ : ι g = 0
    · rw [h₂, mul_zero, HahnSeries.order_zero]; omega
    rw [HahnSeries.order_mul h₁ h₂]
    have := hf.1; have := hg.1; push_cast; omega
  · rcases hf.2 O hO with h₁ | h₁
    · rcases hg.2 O hO with h₂ | h₂
      · exact .inl (mul_mem h₁ h₂)
      · exact .inr h₂
    · exact .inr h₁

theorem pow_mem_poleSpace {j : ℕ} {f : K} (hf : f ∈ poleSubmodule ι j) (k : ℕ) : f ^ k ∈ poleSubmodule ι (k * j) := by
  induction k with
  | zero => simpa using algebraMap_mem_poleSpace ι 0 1
  | succ k ih => rw [pow_succ, add_one_mul]; exact mul_mem_poleSpace_add ι ih hf

theorem exists_const_of_mem_poleSpace_zero (hK : IsCurveFunctionField ℚ K) {f : K} (hf : f ∈ poleSubmodule ι 0) :
    ∃ c : ℚ, algebraMap ℚ K c = f := by
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases hf.2 O (fun c => hO ⟨c, rfl⟩) with h | h
    · exact h
    · exact (h f).2 (by simpa using hf.1)
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hm, hp⟩ := (mem_integralClosure_iff _ _).1 (Subalgebra.mem_toSubring.1 hmem)
  have hlift : p.map (Subring.closure (Set.range (algebraMap ℚ K))).subtype ∈ lifts (algebraMap ℚ K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact RingHom.mem_range.1 ((Subring.closure_le.2 fun x hx => RingHom.mem_range.2 hx :
      Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range) (p.coeff n).2)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift (hm.map _)
  refine hK.2 f ⟨q, hqm.ne_zero, ?_⟩
  rw [aeval_def, ← eval_map, hq, eval_map]
  exact hp

theorem mem_lower_of_order_ne {k : ℕ} {f : K} (hf : f ∈ poleSubmodule ι (k + 1))
    (ho : (ι f).order ≠ -((k + 1 : ℕ) : ℤ)) : f ∈ poleSubmodule ι k :=
  ⟨by have := hf.1; omega, hf.2⟩

theorem sub_leading_mem_lower {k : ℕ} {f w : K} (hf : f ∈ poleSubmodule ι (k + 1)) (hw : w ∈ poleSubmodule ι (k + 1))
    (hwo : (ι w).order = -((k + 1 : ℕ) : ℤ)) :
    f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w ∈ poleSubmodule ι k := by
  have hw0 : ι w ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at hwo; omega
  have hWeightLeFour : (ι w).coeff (-((k + 1 : ℕ) : ℤ)) ≠ 0 := by
    rw [← hwo, ← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.2 hw0
  have hg : f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w ∈ poleSubmodule ι (k + 1) :=
    sub_mem hf (Submodule.smul_mem _ _ hw)
  refine mem_lower_of_order_ne ι hg fun heq => ?_
  have hc : (ι (f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w)).coeff
      (-((k + 1 : ℕ) : ℤ)) = 0 := by
    rw [map_sub, embedding_smul, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul, div_mul_cancel₀ _ hWeightLeFour,
      sub_self]
  have h0 : ι (f - ((ι f).coeff (-((k + 1 : ℕ) : ℤ)) / (ι w).coeff (-((k + 1 : ℕ) : ℤ))) • w) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.order_zero] at heq; omega
  exact HahnSeries.leadingCoeff_ne_zero.2 h0 (by rw [HahnSeries.leadingCoeff_eq, heq, hc])

theorem poleSpace_le_of_leading_terms (hK : IsCurveFunctionField ℚ K) (W : Submodule ℚ K) (hW : (1 : K) ∈ W) (m : ℕ)
    (hStepDistLe : ∀ k < m, ∀ f ∈ poleSubmodule ι (k + 1), (ι f).order = -((k + 1 : ℕ) : ℤ) →
      ∃ w ∈ W, w ∈ poleSubmodule ι (k + 1) ∧ (ι w).order = -((k + 1 : ℕ) : ℤ)) : poleSubmodule ι m ≤ W := by
  induction m with
  | zero =>
    intro f hf
    obtain ⟨c, rfl⟩ := exists_const_of_mem_poleSpace_zero ι hK hf
    rw [Algebra.algebraMap_eq_smul_one]
    exact W.smul_mem c hW
  | succ m ih =>
    have ih' := ih fun k hk => hStepDistLe k (by omega)
    intro f hf
    by_cases ho : (ι f).order = -((m + 1 : ℕ) : ℤ)
    · obtain ⟨w, hwW, hw, hwo⟩ := hStepDistLe m (by omega) f hf ho
      have := W.add_mem (ih' (sub_leading_mem_lower ι hf hw hwo))
        (W.smul_mem ((ι f).coeff (-((m + 1 : ℕ) : ℤ)) / (ι w).coeff (-((m + 1 : ℕ) : ℤ))) hwW)
      rwa [sub_add_cancel] at this
    · exact ih' (mem_lower_of_order_ne ι hf ho)

theorem mem_of_isIntegral_of_le {O : ValuationSubring K} {P : Subalgebra ℚ K} (hP : ∀ x ∈ P, x ∈ O) {x : K}
    (hx : IsIntegral P x) : x ∈ O := by
  obtain ⟨p, hm, hp⟩ := hx
  let φ : P →+* Subring.closure (O : Set K) :=
    { toFun := fun a => ⟨a, Subring.subset_closure (hP a a.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 : x ∈ (integralClosure (Subring.closure (O : Set K)) K).toSubring :=
    ⟨p.map φ, hm.map φ, by rw [eval₂_map]; exact hp⟩
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  exact h1 ⟨O, subset_rfl⟩

theorem finrank_le_of_le_span {n : ℕ} (b : Fin n → K) {V : Submodule ℚ K}
    (h : V ≤ Submodule.span ℚ (Set.range b)) : finrank ℚ V ≤ n := by
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range b)
  exact (Submodule.finrank_mono h).trans ((finrank_range_le_card b).trans (by simp))

theorem adjoin_eq_top_of_simple_pole (hK : IsCurveFunctionField ℚ K) {s : K} (hs : s ∈ poleSubmodule ι 1) (hso : (ι s).order = -1) : ℚ⟮s⟯ = ⊤ := by
  have hPowBound8 : ∀ k : ℕ, s ^ k ∈ poleSubmodule ι k ∧ (ι (s ^ k)).order = -((k : ℕ) : ℤ) := fun k =>
    ⟨by simpa using pow_mem_poleSpace ι hs k, by rw [map_pow, HahnSeries.order_pow, hso]; simp⟩
  have hW : ∀ m, poleSubmodule ι m ≤ Subalgebra.toSubmodule (Algebra.adjoin ℚ {s}) := fun m =>
    poleSpace_le_of_leading_terms ι hK _ (Subalgebra.one_mem _) m fun k _ _ _ _ =>
      ⟨s ^ (k + 1), Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℚ s) _, (hPowBound8 (k + 1)).1,
        (hPowBound8 (k + 1)).2⟩
  have hStepError : Transcendental ℚ s := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 s halg
    have := order_algebraMap_nonneg ι c
    rw [hc, hso] at this
    omega
  have halg : Algebra.IsAlgebraic ℚ⟮s⟯ K := PointHeightBoundReduction.algebraic_over_adjoin_of_transcendental hK hStepError
  refine eq_top_iff.2 fun f _ => ?_
  have hf : IsAlgebraic (Algebra.adjoin ℚ {s}) f :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic f)
  obtain ⟨y, hy0, hyi⟩ := hf.exists_integral_multiple
  have hgf : y • f = (y : K) * f := rfl
  have hg : y • f ∈ poleSubmodule ι (-(ι (y • f)).order).toNat := by
    refine ⟨by have := Int.self_le_toNat (-(ι (y • f)).order); omega, fun O hO => ?_⟩
    rcases hs.2 O hO with h | h
    · refine .inl (mem_of_isIntegral_of_le (fun x hx => ?_) hyi)
      let S : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := hO }
      exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 h) : Algebra.adjoin ℚ {s} ≤ S) hx
    · exact .inr h
  have hgmem : y • f ∈ ℚ⟮s⟯ := algebra_adjoin_le_adjoin ℚ _ (hW _ hg)
  have hyPreimage : (y : K) ∈ ℚ⟮s⟯ := algebra_adjoin_le_adjoin ℚ _ y.2
  have hValNeZero : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have : f = y • f / y := by rw [hgf, mul_div_cancel_left₀ _ hValNeZero]
  rw [this]
  exact div_mem hgmem hyPreimage

end RationalOrCubicModel

open RationalOrCubicModel in
theorem genus_le_one_dichotomy : RationalOrCubicModel := by
  intro K _ _ ι hK hV
  by_cases hSAux : ∃ s, HasBoundedSinglePole ι 1 s ∧ (ι s).order = -1
  · obtain ⟨s, hs, hso⟩ := hSAux
    exact .inl ⟨s, hs, hso, adjoin_eq_top_of_simple_pole ι hK hs hso⟩
  right
  push Not at hSAux
  have hBase4 : ∀ f ∈ poleSubmodule ι (0 + 1), (ι f).order = -((0 + 1 : ℕ) : ℤ) → False := fun f hf ho =>
    hSAux f hf (by simpa using ho)
  obtain ⟨u, hu, huo⟩ : ∃ u ∈ poleSubmodule ι 2, (ι u).order = -2 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨V, hVr, hVProp6⟩ := hV 2
    have hle : V ≤ Submodule.span ℚ (Set.range ![(1 : K)]) := by
      intro f hf
      have h1 : f ∈ poleSubmodule ι 1 := mem_lower_of_order_ne ι (k := 1) (hVProp6 f hf) (by simpa using hnone f (hVProp6 f hf))
      have h0 : f ∈ poleSubmodule ι 0 := mem_lower_of_order_ne ι (k := 0) h1 (by simpa using hSAux f h1)
      obtain ⟨c, rfl⟩ := exists_const_of_mem_poleSpace_zero ι hK h0
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
    have := finrank_le_of_le_span _ hle
    omega
  obtain ⟨v, hWitness, hvo⟩ : ∃ v ∈ poleSubmodule ι 3, (ι v).order = -3 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨V, hVr, hVProp6⟩ := hV 3
    have hReductionBound : poleSubmodule ι 2 ≤ Submodule.span ℚ (Set.range ![(1 : K), u]) :=
      poleSpace_le_of_leading_terms ι hK (Submodule.span ℚ (Set.range ![(1 : K), u])) (Submodule.subset_span ⟨0, rfl⟩) 2 fun k hk f hf ho => by
        interval_cases k
        · exact (hBase4 f hf ho).elim
        · exact ⟨u, Submodule.subset_span ⟨1, rfl⟩, hu, by rw [huo]; norm_num⟩
    have hle : V ≤ Submodule.span ℚ (Set.range ![(1 : K), u]) := fun f hf =>
      hReductionBound (mem_lower_of_order_ne ι (k := 2) (hVProp6 f hf) (by simpa using hnone f (hVProp6 f hf)))
    have := finrank_le_of_le_span _ hle
    omega
  have hu0 : ι u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at huo; omega
  have hNz2 : ι v ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at hvo; omega
  have hReductionBound : poleSubmodule ι 6 ≤ Submodule.span ℚ (Set.range ![(1 : K), u, v, u ^ 2, u * v, u ^ 3]) :=
    poleSpace_le_of_leading_terms ι hK (Submodule.span ℚ (Set.range ![(1 : K), u, v, u ^ 2, u * v, u ^ 3]))
      (Submodule.subset_span ⟨0, rfl⟩) 6 fun k hk f hf ho => by
      interval_cases k
      · exact (hBase4 f hf ho).elim
      · exact ⟨u, Submodule.subset_span ⟨1, rfl⟩, hu, by rw [huo]; norm_num⟩
      · exact ⟨v, Submodule.subset_span ⟨2, rfl⟩, hWitness, by rw [hvo]; norm_num⟩
      · exact ⟨u ^ 2, Submodule.subset_span ⟨3, rfl⟩, poleSpace_mono ι (pow_mem_poleSpace ι hu 2) (by norm_num),
          by rw [map_pow, HahnSeries.order_pow, huo]; norm_num⟩
      · exact ⟨u * v, Submodule.subset_span ⟨4, rfl⟩, poleSpace_mono ι (mul_mem_poleSpace_add ι hu hWitness) (by norm_num),
          by rw [map_mul, HahnSeries.order_mul hu0 hNz2, huo, hvo]; norm_num⟩
      · exact ⟨u ^ 3, Submodule.subset_span ⟨5, rfl⟩, poleSpace_mono ι (pow_mem_poleSpace ι hu 3) (by norm_num),
          by rw [map_pow, HahnSeries.order_pow, huo]; norm_num⟩
  have hVSpec3 : v ^ 2 ∈ poleSubmodule ι 6 := poleSpace_mono ι (pow_mem_poleSpace ι hWitness 2) (by norm_num)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hReductionBound hVSpec3)
  simp [Fin.sum_univ_six] at hc
  have h5 : c 5 ≠ 0 := by
    intro h5
    rw [h5, zero_smul, add_zero] at hc
    have hmem : v ^ 2 ∈ poleSubmodule ι 5 := by
      rw [← hc]
      refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;> refine Submodule.smul_mem _ _ ?_
      · exact one_mem_poleSpace ι 5
      · exact poleSpace_mono ι hu (by norm_num)
      · exact poleSpace_mono ι hWitness (by norm_num)
      · exact poleSpace_mono ι (pow_mem_poleSpace ι hu 2) (by norm_num)
      · exact poleSpace_mono ι (mul_mem_poleSpace_add ι hu hWitness) (by norm_num)
    have := hmem.1
    rw [map_pow, HahnSeries.order_pow, hvo] at this
    norm_num at this
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨u', rfl⟩ : ∃ u' : K, u' = c 5 • u := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : K, v' = c 5 • (v - (c 4 / 2) • u - (c 2 / 2) • (1 : K)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℚ[X], P = X ^ 3 + (C (c 3 + c 4 ^ 2 / 4) * X ^ 2 + C (c 5 * (c 1 + c 2 * c 4 / 2)) * X +
      C (c 5 ^ 2 * (c 0 + c 2 ^ 2 / 4))) := ⟨_, rfl⟩
  have hSmulMem10 : c 5 • u ∈ poleSubmodule ι 2 := Submodule.smul_mem _ _ hu
  have hSmulOrder : (ι (c 5 • u)).order = -2 := by rw [embedding_smul, order_smul_eq h5, huo]
  have hVPrimeMem : v' ∈ poleSubmodule ι 3 := by
    rw [hv']
    exact Submodule.smul_mem _ _ (sub_mem (sub_mem hWitness (Submodule.smul_mem _ _ (poleSpace_mono ι hu (by norm_num))))
      (Submodule.smul_mem _ _ (one_mem_poleSpace ι 3)))
  have hVPrimeSq : v' ^ 2 = aeval (c 5 • u) P := by
    rw [hv', hP]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, mul_one, map_div₀, map_ofNat]
      at hc ⊢
    linear_combination (-(algebraMap ℚ K (c 5)) ^ 2) * hc
  have hdeg : P.natDegree = 3 := by rw [hP]; compute_degree!
  have hMon : P.Monic := by rw [hP]; monicity!
  refine ⟨c 5 • u, v', P, hSmulMem10, hVPrimeMem, hSmulOrder, hMon, hdeg, ?_, hVPrimeSq⟩
  rw [PerfectField.separable_iff_squarefree]
  intro p hp
  by_contra hpu
  have hP0 : P ≠ 0 := hMon.ne_zero
  have hp0 : p ≠ 0 := by rintro rfl; rw [mul_zero, zero_dvd_iff] at hp; exact hP0 hp
  have hDeg5 : p.natDegree = 1 := by
    have h1 := natDegree_le_of_dvd hp hP0
    rw [natDegree_mul hp0 hp0, hdeg] at h1
    have h2 : p.natDegree ≠ 0 := fun h => hpu (by
      rw [eq_C_of_natDegree_eq_zero h]
      exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun h' => hp0 (by rw [eq_C_of_natDegree_eq_zero h, h', C_0])))
    omega
  obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hp0, hDeg5]; rfl)
  obtain ⟨q, hq⟩ : (X - C r) ^ 2 ∣ P := by
    rw [pow_two]; exact (mul_dvd_mul (dvd_iff_isRoot.2 hr) (dvd_iff_isRoot.2 hr)).trans hp
  have hqPos2 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hP0 hq
  have hqAux : q.natDegree = 1 := by
    have := congrArg natDegree hq
    rw [hdeg, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero r)) hqPos2, natDegree_pow, natDegree_X_sub_C] at this
    omega
  have hqLower : q.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hqPos2
    rwa [leadingCoeff, hqAux] at this
  have hA1 : algebraMap ℚ K (q.coeff 1) ≠ 0 := (_root_.map_ne_zero _).2 hqLower
  have hqf := eq_X_add_C_of_natDegree_le_one hqAux.le
  have hUnitPow : c 5 • u - algebraMap ℚ K r ≠ 0 := by
    intro h
    have := order_algebraMap_nonneg ι r
    rw [← sub_eq_zero.1 h, hSmulOrder] at this
    norm_num at this
  obtain ⟨g, hg⟩ : ∃ g : K, g = v' / (c 5 • u - algebraMap ℚ K r) := ⟨_, rfl⟩
  have hg2 : g ^ 2 = algebraMap ℚ K (q.coeff 1) * (c 5 • u) + algebraMap ℚ K (q.coeff 0) := by
    have h := hVPrimeSq
    rw [hq, map_mul, map_pow, map_sub, aeval_X, aeval_C, hqf] at h
    rw [hg, div_pow, h, mul_div_cancel_left₀ _ (pow_ne_zero 2 hUnitPow)]
    simp only [map_add, map_mul, aeval_X, aeval_C]
  have hconst : ∀ k : ℚ, g ≠ algebraMap ℚ K k := by
    intro k hk
    rw [hk] at hg2
    have hSmulEqCast : c 5 • u = algebraMap ℚ K ((k ^ 2 - q.coeff 0) / q.coeff 1) := by
      rw [map_div₀, map_sub, map_pow, eq_div_iff hA1]
      linear_combination -hg2
    have := order_algebraMap_nonneg ι ((k ^ 2 - q.coeff 0) / q.coeff 1)
    rw [← hSmulEqCast, hSmulOrder] at this
    norm_num at this
  have hg0 : g ≠ 0 := by simpa using hconst 0
  have hUpperEstimate : ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
      g ∈ O ∨ ∀ w, w ∈ O ↔ 0 ≤ (ι w).order := by
    intro O hO
    rcases hSmulMem10.2 O hO with h₁ | h₁
    · left
      have hsq : g ^ 2 ∈ O := by rw [hg2]; exact add_mem (mul_mem (hO _) h₁) (hO _)
      rcases O.mem_or_inv_mem g with h₂ | h₂
      · exact h₂
      · have : g = g ^ 2 * g⁻¹ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hg0, mul_one]
        rw [this]; exact mul_mem hsq h₂
    · exact .inr h₁
  have hlo : -2 ≤ 2 * (ι g).order := by
    have hmem : g ^ 2 ∈ poleSubmodule ι 2 := by
      rw [hg2]
      exact add_mem (by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hSmulMem10) (algebraMap_mem_poleSpace ι 2 _)
    have := hmem.1
    rw [map_pow, HahnSeries.order_pow] at this
    simpa using this
  by_cases hnn : 0 ≤ (ι g).order
  · obtain ⟨k, hk⟩ := exists_const_of_mem_poleSpace_zero ι hK ⟨by simpa using hnn, hUpperEstimate⟩
    exact hconst k hk.symm
  · exact hSAux g ⟨by push_cast; omega, hUpperEstimate⟩ (by omega)

end ArithmeticResults.IntegralPointCounting
