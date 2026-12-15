/- Reading edition
Defines when an element has poles bounded by a power of x over all valuation rings, proves
closure properties and integrality, and shows such elements are fractions A(x,y)/B(x) of
controlled degree.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open Polynomial IntermediateField Module ArithmeticResults.Curves2

namespace BoundedFractionRepresentation

variable {K : Type} [Field K] [Algebra ℚ K]

def poleOrderLe (x : K) (N : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → (x ∈ O → g ∈ O) ∧ (x ∉ O → g / x ^ N ∈ O)

omit [Algebra ℚ K] in
private lemma inv_mem_of_not_mem {O : ValuationSubring K} {x : K} (hx : x ∉ O) : x⁻¹ ∈ O :=
  (O.mem_or_inv_mem x).resolve_left hx

omit [Algebra ℚ K] in
private lemma ne_zero_of_not_mem {O : ValuationSubring K} {x : K} (hx : x ∉ O) : x ≠ 0 :=
  fun h => hx (h ▸ O.zero_mem)

lemma poleOrderLe.mono {x g : K} {N M : ℕ} (h : poleOrderLe x N g) (hNM : N ≤ M) : poleOrderLe x M g := by
  intro O hO
  refine ⟨(h O hO).1, fun hx => ?_⟩
  have hx0 := ne_zero_of_not_mem hx
  have : g / x ^ M = g / x ^ N * x⁻¹ ^ (M - N) := by
    rw [inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_cancel' hNM]
  rw [this]
  exact mul_mem ((h O hO).2 hx) (pow_mem (inv_mem_of_not_mem hx) _)

lemma poleOrderLe.mul {x g h : K} {N M : ℕ} (hg : poleOrderLe x N g) (hh : poleOrderLe x M h) :
    poleOrderLe x (N + M) (g * h) := by
  intro O hO
  refine ⟨fun hx => mul_mem ((hg O hO).1 hx) ((hh O hO).1 hx), fun hx => ?_⟩
  rw [pow_add, mul_div_mul_comm]
  exact mul_mem ((hg O hO).2 hx) ((hh O hO).2 hx)

lemma poleOrderLe.pow {x g : K} {N : ℕ} (hg : poleOrderLe x N g) (j : ℕ) : poleOrderLe x (N * j) (g ^ j) := by
  induction j with
  | zero => intro O _; simp [O.one_mem]
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hg

lemma poleOrderLe_self (x : K) : poleOrderLe x 1 x := by
  intro O _
  refine ⟨id, fun hx => ?_⟩
  rw [pow_one, div_self (ne_zero_of_not_mem hx)]
  exact O.one_mem

lemma poleOrderLe_three_of_cases {x f : K} (hf : ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    f ∈ O ∨ (x ∉ O ∧ f / x ^ 3 ∈ O)) : poleOrderLe x 3 f := by
  intro O hO
  rcases hf O hO with h | ⟨hx, h⟩
  · refine ⟨fun _ => h, fun hx => ?_⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem h (pow_mem (inv_mem_of_not_mem hx) _)
  · exact ⟨fun h' => absurd h' hx, fun _ => h⟩

private lemma aeval_mem_of_mem2 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {z : K} (hz : z ∈ O)
    (p : ℚ[X]) : aeval z p ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hO _) (pow_mem hz _)

omit [Algebra ℚ K] in
private lemma mem_of_monic_root {O : ValuationSubring K} {p : K[X]} (hp : p.Monic) (hc : ∀ i, p.coeff i ∈ O) {z : K}
    (hz : p.eval z = 0) : z ∈ O := by
  have hl : p ∈ lifts (algebraMap O K) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have : IsIntegral O z := ⟨q, hqm, by rw [eval₂_eq_eval_map, hq, hz]⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact hw ▸ w.2

private lemma aeval_mul_inv_pow_eq_reflect {x : K} (hx : x ≠ 0) {c : ℚ[X]} {n : ℕ} (hc : c.natDegree ≤ n) :
    aeval x c * x⁻¹ ^ n = aeval x⁻¹ (reflect n c) := by
  let := invertibleOfNonzero hx
  have h := eval₂_reflect_mul_pow (algebraMap ℚ K) x n c hc
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

lemma poleOrderLe_of_monic_root {P : ℚ[X][X]} {x y : K} {n : ℕ} (hP : P.Monic) (hn : DegreeLe2 P n)
    (hy : P.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0) : poleOrderLe x n y := by
  intro O hO
  set p : K[X] := P.map (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom with hp
  have hpPow : p.Monic := hP.map _
  have hpy : p.eval y = 0 := by rw [hp, eval_map]; exact hy
  have hcoeff : ∀ i, p.coeff i = aeval x (P.coeff i) := fun i => by simp [hp, coeff_map]
  refine ⟨fun hx => mem_of_monic_root hpPow (fun i => hcoeff i ▸ aeval_mem_of_mem2 hO hx _) hpy, fun hx => ?_⟩
  have hx0 := ne_zero_of_not_mem hx
  have hi := inv_mem_of_not_mem hx
  rw [div_eq_inv_mul, ← inv_pow]
  refine mem_of_monic_root ((monic_scaleRoots_iff _).2 hpPow) (fun i => ?_) (by rw [scaleRoots_eval_mul, hpy, mul_zero])
  rw [coeff_scaleRoots]
  rcases lt_or_ge i p.natDegree with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    rw [hk, show i + k + 1 - i = k + 1 by omega, pow_succ', ← mul_assoc, hcoeff,
      aeval_mul_inv_pow_eq_reflect hx0 (hn.2 i)]
    exact mul_mem (aeval_mem_of_mem2 hO hi _) (pow_mem (pow_mem hi _) _)
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    rcases h.lt_or_eq with h | h
    · rw [coeff_eq_zero_of_natDegree_lt h]; exact O.zero_mem
    · rw [← h, ← leadingCoeff, hpPow.leadingCoeff]; exact O.one_mem


private lemma isIntegral_of_forall_valuationSubring2 {A : Subalgebra ℚ K} {g : K}
    (h : ∀ O : ValuationSubring K, (∀ a ∈ A, a ∈ O) → g ∈ O) : IsIntegral A g := by
  by_contra hg
  have hg' : g ∉ (integralClosure A K).toSubring := hg
  obtain ⟨V, hSubset2, hgV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hg'
  exact hgV (h V fun a ha => hSubset2 (isIntegral_algebraMap (x := (⟨a, ha⟩ : A))))

private lemma isIntegral_of_poleOrderLe {x g : K} {N : ℕ} (h : poleOrderLe x N g) : IsIntegral (Algebra.adjoin ℚ {x}) g :=
  isIntegral_of_forall_valuationSubring2 fun O hO => (h O fun c => hO _ (Subalgebra.algebraMap_mem _ c)).1
    (hO x (Algebra.subset_adjoin (Set.mem_singleton x)))

private lemma isIntegral_inv_of_poleOrderLe {x g : K} {N : ℕ} (h : poleOrderLe x N g) :
    IsIntegral (Algebra.adjoin ℚ {x⁻¹}) (g / x ^ N) := by
  refine isIntegral_of_forall_valuationSubring2 fun O hO => ?_
  have hc : ∀ c : ℚ, algebraMap ℚ K c ∈ O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
  have hi : x⁻¹ ∈ O := hO _ (Algebra.subset_adjoin (Set.mem_singleton _))
  by_cases hx : x ∈ O
  · rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ((h O hc).1 hx) (pow_mem hi _)
  · exact (h O hc).2 hx

private lemma natDegree_le_of_transcendental_eq {t : K} (ht : Transcendental ℚ t) {p q : ℚ[X]} {M e : ℕ}
    (h : aeval t p = t ^ M * aeval t⁻¹ q / t ^ e) : p.natDegree ≤ M := by
  have hPos12 : t ≠ 0 := fun h0 => ht (h0 ▸ isAlgebraic_zero)
  let := invertibleOfNonzero (inv_ne_zero hPos12)
  set r := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap ℚ K) t⁻¹ r q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have hr' : aeval t⁻¹ q * t ^ r = aeval t (reflect r q) := by
    rw [aeval_def, aeval_def, ← hr, mul_assoc, ← mul_pow, inv_mul_cancel₀ hPos12, one_pow, mul_one]
  have key : aeval t (p * X ^ (e + r)) = aeval t (X ^ M * reflect r q) := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, h, ← hr', pow_add]
    field_simp
  have heq := (transcendental_iff_injective.1 ht) key
  by_cases hp0 : p = 0
  · simp [hp0]
  have h1 := natDegree_mul_X_pow (n := e + r) hp0
  have h2 : (X ^ M * reflect r q).natDegree ≤ M + r :=
    natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le M) (natDegree_reflect_le.trans (max_le le_rfl le_rfl)))
  rw [heq] at h1
  omega

private lemma aeval_mem_intermediateField {S : IntermediateField ℚ K} {z : K} (hz : z ∈ S) (p : ℚ[X]) : aeval z p ∈ S := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (S.algebraMap_mem _) (pow_mem hz _)

private lemma coords_eq_of_basis_sum_eq {t : K} {ι : Type} [Fintype ι] (ω : Basis ι ℚ⟮t⟯ K) {u w : ι → K} (hu : ∀ l, u l ∈ ℚ⟮t⟯)
    (hw : ∀ l, w l ∈ ℚ⟮t⟯) (h : ∑ l, u l * ω l = ∑ l, w l * ω l) (l : ι) : u l = w l := by
  have := Fintype.linearIndependent_iff.1 ω.linearIndependent (fun l => ⟨u l, hu l⟩ - ⟨w l, hw l⟩) (by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, AddSubgroupClass.coe_sub, sub_mul,
      Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h) l
  exact congrArg Subtype.val (sub_eq_zero.1 this)

private lemma mem_span_of_poleOrderLe (𝓑 : IntegralBasisData ℚ K)
    (h1 : ∀ f : K, IsIntegral (Algebra.adjoin ℚ {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → ℚ[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (h2 : ∀ f : K, IsIntegral (Algebra.adjoin ℚ {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → ℚ[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l))
    {M : ℕ} {g : K} (hg : poleOrderLe 𝓑.t M g) :
    g ∈ Submodule.span ℚ (Set.range fun p : Fin (𝓑.m + 1) × Fin (M + 1) => 𝓑.t ^ (p.2 : ℕ) * 𝓑.ω p.1) := by
  obtain ⟨c, hc⟩ := h1 g (isIntegral_of_poleOrderLe hg)
  obtain ⟨c', hc'⟩ := h2 (g / 𝓑.t ^ M) (isIntegral_inv_of_poleOrderLe hg)
  have hPos12 : 𝓑.t ≠ 0 := fun h0 => 𝓑.transcendental (h0 ▸ isAlgebraic_zero)
  have hmem : 𝓑.t ∈ ℚ⟮𝓑.t⟯ := mem_adjoin_simple_self ℚ 𝓑.t
  have hg' : g = ∑ l, (𝓑.t ^ M * aeval 𝓑.t⁻¹ (c' l) / 𝓑.t ^ 𝓑.d l) * 𝓑.ω l := by
    have : g = 𝓑.t ^ M * (g / 𝓑.t ^ M) := by field_simp
    rw [this, hc', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hIndexWeightEq : ∀ l, (c l).natDegree ≤ M := fun l => natDegree_le_of_transcendental_eq 𝓑.transcendental
    (coords_eq_of_basis_sum_eq 𝓑.ω (fun l => aeval_mem_intermediateField hmem _)
      (fun l => div_mem (mul_mem (pow_mem hmem _) (aeval_mem_intermediateField (inv_mem hmem) _)) (pow_mem hmem _))
      (hc.symm.trans hg') l)
  rw [hc]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (hIndexWeightEq l)), Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, ⟨i, Finset.mem_range.1 hi⟩), rfl⟩)

private lemma linearIndependent_pow_of_transcendental {t : K} (ht : Transcendental ℚ t) :
    LinearIndependent ℚ fun i : ℕ => t ^ i := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h0 : aeval t (∑ j ∈ s, monomial j (g j)) = aeval t (0 : ℚ[X]) := by
    simpa [map_sum, aeval_monomial, Algebra.smul_def] using hg
  have := congrArg (coeff · i) ((transcendental_iff_injective.1 ht) h0)
  simpa [finsetSum_coeff, coeff_monomial, hi] using this

private lemma linearIndependent_monomials_of_model {P : ℚ[X][X]} {x y : K} (hM : importedIsModel P x y) (D : ℕ) :
    LinearIndependent ℚ fun p : Fin (D + 1) × Fin P.natDegree => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) := by
  have hfin : FiniteDimensional ℚ⟮x⟯ K := Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)
  have hint : IsIntegral ℚ⟮x⟯ y := IsIntegral.of_finite _ _
  have htop : ℚ⟮x⟯⟮y⟯ = ⊤ := by
    have h := adjoin_simple_adjoin_simple ℚ (E := K) (α := x) y
    rw [hM.adjoin_eq] at h
    exact eq_top_iff.2 fun z _ => (SetLike.ext_iff.1 h z).2 mem_top
  have hIndexWeightEq : (minpoly ℚ⟮x⟯ y).natDegree = P.natDegree := by
    rw [← adjoin.finrank hint, htop, IntermediateField.finrank_top', hM.natDegree_eq]
  have hc : LinearIndependent ℚ⟮x⟯ fun j : Fin P.natDegree => y ^ (j : ℕ) :=
    (linearIndependent_pow y).comp (Fin.cast hIndexWeightEq.symm) (Fin.cast_injective _)
  have hx : LinearIndependent ℚ fun i : Fin (D + 1) => x ^ (i : ℕ) :=
    (linearIndependent_pow_of_transcendental hM.transcendental).comp _ Fin.val_injective
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hmem : ∀ j : Fin P.natDegree, (∑ i : Fin (D + 1), g (i, j) • x ^ (i : ℕ)) ∈ ℚ⟮x⟯ := fun j =>
    sum_mem fun i _ => by
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self ℚ x) _)
  have h1 := Fintype.linearIndependent_iff.1 hc (fun j => ⟨_, hmem j⟩) (by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    rw [← hg, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [Algebra.smul_def]; ring)
  exact Fintype.linearIndependent_iff.1 hx (fun i => g (i, p.2)) (congrArg Subtype.val (h1 p.2)) p.1


end BoundedFractionRepresentation

open BoundedFractionRepresentation in
theorem fraction_representation_of_reduced (reduced : TwoChartIntegralBasisExistence) : BoundedFractionRepresentation := by
  intro K _ _ P x y f n hP hM hK hn hf
  obtain ⟨𝓑, rfl, h1, h2⟩ := reduced ℚ K hK _ hM.transcendental
  have hdn : P.natDegree ≤ n := hn.1
  have hcard : 𝓑.m + 1 = P.natDegree := by
    rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  set d := P.natDegree
  set D := (n + 2) ^ 3 with hD
  let v : (Fin (D + 1) × Fin d) ⊕ Fin (D + 1) → K :=
    Sum.elim (fun p => 𝓑.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) (fun i => 𝓑.t ^ (i : ℕ) * f)
  have hy := poleOrderLe_of_monic_root hP hn hM.root
  have hx := poleOrderLe_self 𝓑.t
  have hWitness : ∀ i, v i ∈ Submodule.span ℚ
      (Set.range fun p : Fin (𝓑.m + 1) × Fin (D + n * n + 3 + 1) => 𝓑.t ^ (p.2 : ℕ) * 𝓑.ω p.1) := by
    rintro (⟨i, j⟩ | i)
    · refine mem_span_of_poleOrderLe 𝓑 h1 h2 (((hx.pow i).mul (hy.pow j)).mono ?_)
      have hj : n * (j : ℕ) ≤ n * n := Nat.mul_le_mul_left n ((Nat.le_of_lt j.2).trans hdn)
      have hi : (i : ℕ) ≤ D := Nat.le_of_lt_succ i.2
      linarith
    · exact mem_span_of_poleOrderLe 𝓑 h1 h2 (((hx.pow i).mul (poleOrderLe_three_of_cases hf)).mono (by have := i.2; omega))
  have hOneLe : ¬ LinearIndependent ℚ v := by
    intro hli
    have := FiniteDimensional.span_of_finite ℚ
      (Set.finite_range fun p : Fin (𝓑.m + 1) × Fin (D + n * n + 3 + 1) => 𝓑.t ^ (p.2 : ℕ) * 𝓑.ω p.1)
    have hle := (LinearIndependent.of_comp (Submodule.subtype _)
      (v := fun i => (⟨v i, hWitness i⟩ : Submodule.span ℚ _)) hli).fintype_card_le_finrank
    have hS := finrank_range_le_card (R := ℚ)
      fun p : Fin (𝓑.m + 1) × Fin (D + n * n + 3 + 1) => 𝓑.t ^ (p.2 : ℕ) * 𝓑.ω p.1
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hle hS
    have hS' : (𝓑.m + 1) * (D + n * n + 3 + 1) = d * (D + n * n + 3 + 1) := by rw [hcard]
    have imported_bound_spec : (D + 1) * d + (D + 1) ≤ d * (D + n * n + 3 + 1) := hle.trans (hS.trans hS'.le)
    have h3 : d * (n * n + 3) ≤ n * (n * n + 3) := Nat.mul_le_mul_right _ hdn
    have h4 : n * (n * n + 3) < D + 1 := by rw [hD]; nlinarith
    nlinarith [imported_bound_spec, h3, h4]
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hOneLe
  rw [Fintype.sum_sum_type] at hg
  simp only [v, Sum.elim_inl, Sum.elim_inr] at hg
  refine ⟨∑ p : Fin (D + 1) × Fin d, C (C (-g (.inl p)) * X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ),
    ∑ i : Fin (D + 1), C (g (.inr i)) * X ^ (i : ℕ), ⟨?_, fun k => ?_, fun hB => ?_, ?_, fun _ _ => trivial,
      fun _ => trivial⟩, ?_⟩
  · exact lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun p _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt p.2.2)) (Nat.sub_lt hM.natDegree_pos one_pos)
  · rw [finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ p.1.2)
    · simp
  · have hB' : ∑ i : Fin (D + 1), g (.inr i) • 𝓑.t ^ (i : ℕ) = 0 := by
      simpa [map_sum, Algebra.smul_def] using congrArg (aeval 𝓑.t) hB
    have hr := Fintype.linearIndependent_iff.1
      ((linearIndependent_pow_of_transcendental hM.transcendental).comp _ Fin.val_injective) _ hB'
    have hl := Fintype.linearIndependent_iff.1 (linearIndependent_monomials_of_model hM D) _ (by simpa [hr] using hg)
    rcases i₀ with p | i
    · exact hi₀ (hl p)
    · exact hi₀ (hr i)
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.2)
  · simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, aevalAeval_C, aevalAeval_Y, map_neg, Finset.sum_mul,
      neg_mul, Finset.sum_neg_distrib, Algebra.smul_def] at hg ⊢
    simp only [mul_assoc] at hg ⊢
    linear_combination hg

end ArithmeticResults.IntegralPointCounting
