import EffectiveSubspace.SpineB
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Branch B1 Helpers: Successive Minima, Compound Matrices, and Local Elimination

Reading edition of project 11 helper modules in topological order:
- `P.M99340` (lines 11–212): twisted-norm successive minima existence (`exists_successive_minima_family`)
- `P.M01130` (lines 11–317): local determinants and successive minima lower bounds
- `P.M18701` (lines 11–76): lattice box covolume bound (`prod_le_det_mul_covolume`)
- `P.M43837` (lines 11–280): congruence lattice covolume (`exists_local_lattice_covolume_le`)
- `P.M89326` (lines 11–402): mixed-embedding successive minima product bound
- `P.M80769` (lines 11–162): Cauchy–Binet and compound matrix action laws
- `P.M46662` (lines 11–355): compound matrices and bounded nonzero annihilators
- `P.M76405` (lines 11–270): local norms and weighted exterior coordinate bounds
- `P.M23981` (lines 11–256): filtration product and logarithmic bounds
- `P.M66031` (lines 11–34): filtration exponential product formula
- `P.M18636` (lines 11–288): integral spans and local elimination
-/

open scoped BigOperators Classical
open Matrix Module NumberField

noncomputable section

namespace EffectiveSubspaceReading.BranchB1

/-! ## Twisted-Norm Successive Minima (`P.M99340`) -/

section TwistedNormSuccessiveMinima

open Filter Topology

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M99340 · lines 13–212
theorem weighted_coord_le_weightedSupNorm (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (z : Fin n → K) (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ weightedSupNorm A b z :=
  le_trans (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove i)
    (le_ciSup (f := fun w => ⨆ i, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove w)

theorem exists_nonzero_single_mem_adelicLattice (A : AdelicFrame K n)
    (a : FinitePlace K → Fin n → ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ j, Pi.single j c ∈ adelicLattice A a := by
  classical
  set N : ℕ := ∏ u ∈ A.T, Ideal.absNorm u.maximalIdeal.asIdeal
  have hNNeZero : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ =>
    fun h => u.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hValNLtOne : ∀ v ∈ A.T, v (N : K) < 1 := by
    intro v hv
    have hmem : (N : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
      obtain ⟨c, hc⟩ : Ideal.absNorm v.maximalIdeal.asIdeal ∣ N := Finset.dvd_prod_of_mem _ hv
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have h := (FinitePlace.norm_lt_one_iff_mem (K := K) (v := v.maximalIdeal) (N : 𝓞 K)).2 hmem
    rwa [FinitePlace.norm_embedding_eq, map_natCast] at h
  have hP : ∀ v : FinitePlace K, 0 < finitePlaceNorm v := fun v => by
    unfold finitePlaceNorm
    exact_mod_cast Nat.pos_of_ne_zero fun h =>
      v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hEventuallyFinBound : ∀ᶠ e in atTop, ∀ v ∈ A.T, ∀ i j,
      v (A.fin v i j) * v (N : K) ^ e < finitePlaceNorm v ^ (-(a v i : ℤ)) := by
    rw [eventually_all_finset]
    intro v hv
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have ht : Tendsto (fun e : ℕ => v (A.fin v i j) * v (N : K) ^ e) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v _) (hValNLtOne v hv)).const_mul
        (v (A.fin v i j))
    exact ht.eventually (gt_mem_nhds (zpow_pos (hP v) _))
  obtain ⟨e, he⟩ := hEventuallyFinBound.exists
  refine ⟨((N ^ e : ℕ) : K), Nat.cast_ne_zero.mpr (pow_ne_zero _ hNNeZero), fun j => ⟨?_, ?_⟩⟩
  · intro i
    rw [Pi.single_apply]
    split_ifs
    · exact isIntegral_natCast _
    · exact isIntegral_zero
  · intro v hv i
    have h1 : (A.fin v *ᵥ Pi.single j ((N ^ e : ℕ) : K)) i = A.fin v i j * (N : K) ^ e := by
      simp [Matrix.mulVec, dotProduct_single]
    rw [h1, map_mul, map_pow]
    exact (he v hv i j).le

theorem exists_adelicLattice_outside_subspace (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) : ∃ z ∈ adelicLattice A a, z ∉ W := by
  classical
  obtain ⟨c, hc, hCSpec⟩ := exists_nonzero_single_mem_adelicLattice A a
  have hj : ∃ j : Fin n, (Pi.single j (1 : K) : Fin n → K) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  obtain ⟨j, hj⟩ := hj
  refine ⟨Pi.single j c, hCSpec j, fun h => hj ?_⟩
  have h' : c • (Pi.single j (1 : K) : Fin n → K) ∈ W := by
    rwa [← Pi.single_smul, smul_eq_mul, mul_one]
  exact (Submodule.smul_mem_iff W hc).mp h'

theorem finite_adelicLattice_of_norm_le (A : AdelicFrame K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) (B : ℝ) :
    {z | z ∈ adelicLattice A a ∧ weightedSupNorm A b z ≤ B}.Finite := by
  set B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  set c : InfinitePlace K → Fin n → ℝ := fun w j =>
    ∑ i, w ((A.inf w)⁻¹ j i) * (Real.exp (b w i) * B')
  have hc0 : ∀ w j, 0 ≤ c w j := fun w j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg w _) (mul_nonneg (Real.exp_pos _).le hB0)
  set D : ℝ := ∑ w, ∑ j, c w j
  have hCoordBound : ∀ z, weightedSupNorm A b z ≤ B → ∀ w j, w (z j) ≤ c w j := by
    intro z hz w j
    have hM : IsUnit (A.inf w).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA w)
    have hz' : z = (A.inf w)⁻¹ *ᵥ (A.inf w *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    have hi : ∀ i, w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * B' := by
      intro i
      have h1 := weighted_coord_le_weightedSupNorm A b z w i
      have h2 : w ((A.inf w *ᵥ z) i) =
          Real.exp (b w i) * (Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (h1.trans (hz.trans (le_max_left _ _))) (Real.exp_pos _).le
    have hCoordSumEq : z j = ∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i := by
      conv_lhs => rw [hz']
      rfl
    calc w (z j) = ‖w.embedding (∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [InfinitePlace.norm_embedding_eq, ← hCoordSumEq]
      _ ≤ ∑ i, ‖w.embedding ((A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [map_sum]
          exact norm_sum_le _ _
      _ = ∑ i, w ((A.inf w)⁻¹ j i) * w ((A.inf w *ᵥ z) i) := by
          simp only [map_mul, norm_mul, InfinitePlace.norm_embedding_eq]
      _ ≤ c w j := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hi i) (apply_nonneg w _)
  refine (Set.Finite.pi (t := fun _ : Fin n =>
      {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ D})
      fun _ => Embeddings.finite_of_norm_le K ℂ D).subset ?_
  rintro z ⟨hZMem, hZBound⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro j
  refine ⟨hZMem.1 j, fun φ => ?_⟩
  rw [← InfinitePlace.apply]
  calc (InfinitePlace.mk φ) (z j) ≤ c (InfinitePlace.mk φ) j := hCoordBound z hZBound _ j
    _ ≤ ∑ j', c (InfinitePlace.mk φ) j' :=
        Finset.single_le_sum (fun j' _ => hc0 _ j') (Finset.mem_univ j)
    _ ≤ D := Finset.single_le_sum (f := fun w => ∑ j', c w j')
        (fun w _ => Finset.sum_nonneg fun j' _ => hc0 w j') (Finset.mem_univ _)

theorem exists_min_weighted_norm_outside_subspace (A : AdelicFrame K n)
    (hA : ∀ w, IsUnit (A.inf w)) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) :
    ∃ y ∈ adelicLattice A a, y ∉ W ∧ ∀ z ∈ adelicLattice A a, z ∉ W →
      weightedSupNorm A b y ≤ weightedSupNorm A b z := by
  obtain ⟨z₀, hz₀, hZNotMem⟩ := exists_adelicLattice_outside_subspace A a hW
  have hfin : {z | (z ∈ adelicLattice A a ∧ z ∉ W) ∧
      weightedSupNorm A b z ≤ weightedSupNorm A b z₀}.Finite :=
    (finite_adelicLattice_of_norm_le A hA a b (weightedSupNorm A b z₀)).subset
      fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, hYNotMem⟩, hYLeZ⟩, hMin⟩ :=
    Set.exists_min_image _ (weightedSupNorm A b) hfin ⟨z₀, ⟨hz₀, hZNotMem⟩, le_rfl⟩
  refine ⟨y, hy, hYNotMem, fun z hz hZNotMem2 => ?_⟩
  by_cases h : weightedSupNorm A b z ≤ weightedSupNorm A b z₀
  · exact hMin z ⟨⟨hz, hZNotMem2⟩, h⟩
  · exact hYLeZ.trans (not_le.mp h).le

def successiveSpan (g : Submodule K (Fin n → K) → Fin n → K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | k + 1 => successiveSpan g k ⊔ K ∙ g (successiveSpan g k)

omit [NumberField K] in
theorem finrank_successiveSpan (g : Submodule K (Fin n → K) → Fin n → K)
    (hg : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → g U ∉ U) :
    ∀ k ≤ n, Module.finrank K (successiveSpan g k) = k
  | 0, _ => finrank_bot K _
  | k + 1, hk => by
    have ih := finrank_successiveSpan g hg k (by omega)
    have hNonzero : successiveSpan g k ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fin_fun] at ih
      omega
    have hy := hg _ hNonzero
    have hy0 : g (successiveSpan g k) ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
    have hinf : successiveSpan g k ⊓ K ∙ g (successiveSpan g k) = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hy0).mpr hy)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (successiveSpan g k)
      (K ∙ g (successiveSpan g k))
    rw [hinf, finrank_bot, add_zero, ih, finrank_span_singleton hy0] at h
    exact h

omit [NumberField K] in
theorem prefixSpan_eq_successiveSpan (g : Submodule K (Fin n → K) → Fin n → K) :
    ∀ k ≤ n, prefixSpan (fun i : Fin n => g (successiveSpan g i.val)) k = successiveSpan g k
  | 0, _ => by simp [prefixSpan, successiveSpan]
  | k + 1, hk => by
    have ih := prefixSpan_eq_successiveSpan g k (by omega)
    have hs : {j : Fin n | j.val < k + 1} = insert ⟨k, hk⟩ {j : Fin n | j.val < k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    unfold prefixSpan at ih ⊢
    rw [hs, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
    rfl

theorem exists_successive_minima_family : SuccessiveMinimaExists := by
  intro n R K _ _ L T fI fF hF a b
  set A := AdelicFrame.ofLinearForms L T fI fF
  have hA : ∀ w, IsUnit (A.inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hex : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → ∃ y ∈ adelicLattice A a, y ∉ U ∧
      ∀ z ∈ adelicLattice A a, z ∉ U → weightedSupNorm A b y ≤ weightedSupNorm A b z :=
    fun U hU => exists_min_weighted_norm_outside_subspace A hA a b hU
  choose! g hgl hgU hRoot4 using hex
  set x : Fin n → Fin n → K := fun i => g (successiveSpan g i.val)
  have hrank := finrank_successiveSpan g hgU
  have hGAux := prefixSpan_eq_successiveSpan g
  have hNonzero : ∀ k < n, successiveSpan g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  refine ⟨x, fun k => weightedSupNorm A b (x k), ?_, fun k => ?_⟩
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : successiveSpan g n = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank n le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin n | j.val < n} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← hGAux n le_rfl]
      rfl
    · simp
  · have hk := hNonzero k.val k.isLt
    refine ⟨hgl _ hk, rfl, fun z hz hzf => ?_⟩
    rw [hGAux k.val k.isLt.le] at hzf
    exact hRoot4 _ hk z hz hzf

end TwistedNormSuccessiveMinima

/-! ## Local Determinants and Successive Minima (`P.M01130`) -/

section LocalDeterminantsAndSuccessiveMinima

open Finset

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M01130 · lines 13–317
theorem abv_det_le_factorial_mul_products {A : Type*} [CommRing A] [Nontrivial A]
    (abv : AbsoluteValue A ℝ) (Y : Matrix (Fin n) (Fin n) A) (c l : Fin n → ℝ)
    (_hc : ∀ i, 0 ≤ c i) (_hl : ∀ j, 0 ≤ l j) (hY : ∀ i j, abv (Y i j) ≤ c i * l j) :
    abv Y.det ≤ n.factorial * ((∏ i, c i) * ∏ j, l j) := by
  calc abv Y.det = abv (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, Y (σ i) i) :=
        congr_arg abv (det_apply _)
    _ ≤ ∑ σ : Equiv.Perm (Fin n), abv (Equiv.Perm.sign σ • ∏ i, Y (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, abv (Y (σ i) i) :=
        sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, (c (σ i) * l i) :=
        sum_le_sum fun σ _ => prod_le_prod₀ (fun i _ => abv.nonneg _) fun i _ => hY _ _
    _ = ∑ _σ : Equiv.Perm (Fin n), (∏ i, c i) * ∏ j, l j := by
        refine sum_congr rfl fun σ _ => ?_
        rw [prod_mul_distrib, Equiv.prod_comp σ c]
    _ = n.factorial * ((∏ i, c i) * ∏ j, l j) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem finitePlace_sum_le (v : FinitePlace K) {ι : Type*} (s : Finset ι) (f : ι → K)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun y => v y ≤ M)
    (fun p q hp hq => (FinitePlace.add_le v p q).trans (max_le hp hq)) (by simpa using hM) hf

private theorem finite_place_det_le_prod (v : FinitePlace K) (Y : Matrix (Fin n) (Fin n) K)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hY : ∀ i j, v (Y i j) ≤ c i) : v Y.det ≤ ∏ i, c i := by
  rw [det_apply]
  refine finitePlace_sum_le v _ _ _ (prod_nonneg fun i _ => hc i) fun σ _ => ?_
  rw [FinitePlace.coe_apply, AbsoluteValue.map_units_int_smul, AbsoluteValue.map_prod]
  calc ∏ i, v.val (Y (σ i) i) ≤ ∏ i, c (σ i) :=
        prod_le_prod₀ (fun i _ => v.val.nonneg _) fun i _ => hY _ _
    _ = ∏ i, c i := Equiv.prod_comp σ c

theorem finprod_le_prod_of_le_one {ι : Type*} (f : ι → ℝ) (hf : Function.HasFiniteMulSupport f)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (T : Finset ι) : ∏ᶠ i, f i ≤ ∏ i ∈ T, f i := by
  classical
  have hsub : Function.mulSupport f ⊆ ↑(T ∪ Set.Finite.toFinset hf) := fun i hi =>
    Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hi))
  rw [finprod_eq_prod_of_mulSupport_subset f hsub,
    ← prod_sdiff (subset_union_left : T ⊆ T ∪ Set.Finite.toFinset hf)]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i)
    (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

private theorem finitePlace_le_one_of_isIntegral (v : FinitePlace K) {α : K}
    (hα : IsIntegral ℤ α) : v α ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨α, hα⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem one_lt_finitePlaceNorm (v : FinitePlace K) : 1 < finitePlaceNorm v := by
  unfold finitePlaceNorm
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

omit [NumberField K] in
theorem isIntegral_det (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin n) (Fin n) (𝓞 K) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hMEqMapMatrix : M = (algebraMap (𝓞 K) K).mapMatrix M' := by ext i j; rfl
  rw [hMEqMapMatrix, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _

private theorem one_le_infinite_place_prod {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    1 ≤ ∏ w : InfinitePlace K, w α ^ w.mult := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα)
  have hNormNeZero : Algebra.norm ℚ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr h0
  rw [InfinitePlace.prod_eq_abs_norm, ← hz]
  rw [← hz] at hNormNeZero
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    exact hNormNeZero (map_zero _)
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hZNeZero
  simp only [eq_intCast]
  exact_mod_cast h1

private theorem one_le_height_mul_infinite_place_pow {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0)
    {H : ℝ} (hH : 1 ≤ H) (hw : ∀ w : InfinitePlace K, w α ≤ H) (w₀ : InfinitePlace K) :
    1 ≤ H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := by
  classical
  have h1 := one_le_infinite_place_prod hα h0
  rw [← Finset.mul_prod_erase univ (fun w : InfinitePlace K => w α ^ w.mult) (mem_univ w₀)] at h1
  have h2 : ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ ∏ w ∈ univ.erase w₀, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ ∑ w ∈ univ.erase w₀, w.mult := prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ ∑ w : InfinitePlace K, w.mult :=
          pow_le_pow_right₀ hH (sum_le_sum_of_subset (erase_subset _ _))
      _ = H ^ Module.finrank ℚ K := by rw [InfinitePlace.sum_mult_eq]
  calc (1 : ℝ) ≤ w₀ α ^ w₀.mult * ∏ w ∈ univ.erase w₀, w α ^ w.mult := h1
    _ ≤ w₀ α ^ w₀.mult * H ^ Module.finrank ℚ K :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (w₀.1.nonneg _) _)
    _ = H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := mul_comm _ _

private theorem finprod_finitePlace_eq_inv_prod {α : K} (h0 : α ≠ 0) :
    ∏ᶠ v : FinitePlace K, v α = (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ := by
  rw [FinitePlace.prod_eq_inv_abs_norm h0, InfinitePlace.prod_eq_abs_norm]
  push_cast
  rfl

private theorem one_le_height_mul_finite_place_prod {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0)
    {H : ℝ} (hH : 1 ≤ H) (hw : ∀ w : InfinitePlace K, w α ≤ H) (S : Finset (FinitePlace K)) :
    1 ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α := by
  have hF := finprod_le_prod_of_le_one (fun v : FinitePlace K => v α)
    (FinitePlace.hasFiniteMulSupport h0) (fun v => v.val.nonneg _)
    (fun v => finitePlace_le_one_of_isIntegral v hα) S
  rw [finprod_finitePlace_eq_inv_prod h0] at hF
  have hP : ∏ w : InfinitePlace K, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, w α ^ w.mult ≤ ∏ w : InfinitePlace K, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ Module.finrank ℚ K := by rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hpos : 0 < ∏ w : InfinitePlace K, w α ^ w.mult :=
    lt_of_lt_of_le one_pos (one_le_infinite_place_prod hα h0)
  calc (1 : ℝ) = (∏ w : InfinitePlace K, w α ^ w.mult) * (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ :=
        (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α :=
        mul_le_mul hP hF (inv_nonneg.2 hpos.le) (pow_nonneg (by linarith) _)

theorem weightedSupNorm_nonneg (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (z : Fin n → K) : 0 ≤ weightedSupNorm A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun _i =>
    mul_nonneg (Real.exp_pos _).le (w.1.nonneg _)

private theorem infinite_place_le_exp_mul_gauge (A : AdelicFrame K n)
    (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) (w : InfinitePlace K) (i : Fin n) :
    w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * weightedSupNorm A b z := by
  have h := mul_le_mul_of_nonneg_left (weighted_coord_le_weightedSupNorm A b z w i)
    (Real.exp_pos (b w i)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

theorem det_prod_le_successive_minima_bound (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : SuccessiveMinimaBasis A a b x lam) :
    (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (∏ v ∈ A.T, v (A.fin v).det) *
        ∏ v ∈ A.T, ∏ i, finitePlaceNorm v ^ a v i ≤
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
  classical
  obtain ⟨hli, hk⟩ := hS
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hX
  have hXIsUnit : IsUnit X := (linearIndependent_cols_iff_isUnit (A := X)).mp hli
  have hδ : X.det ≠ 0 := ((isUnit_iff_isUnit_det X).mp hXIsUnit).ne_zero
  have hDetIntegral : IsIntegral ℤ X.det := isIntegral_det X fun i j => (hk j).1.1 i
  have hLamNonneg : ∀ j, 0 ≤ lam j := fun j => by
    rw [(hk j).2.1]
    exact weightedSupNorm_nonneg _ _ _
  have hmul : ∀ (M : Matrix (Fin n) (Fin n) K) i j, (M * X) i j = (M *ᵥ x j) i := by
    intro M i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hX]
  have hinf : ∀ w : InfinitePlace K, w (A.inf w).det * w X.det ≤
      n.factorial * (Real.exp (∑ i, b w i) * ∏ j, lam j) := by
    intro w
    rw [← map_mul, ← det_mul]
    have h := abv_det_le_factorial_mul_products w.1 (A.inf w * X) (fun i => Real.exp (b w i)) lam
      (fun i => (Real.exp_pos _).le) hLamNonneg fun i j => by
        rw [hmul, (hk j).2.1]
        exact infinite_place_le_exp_mul_gauge A b (x j) w i
    rwa [← Real.exp_sum] at h
  have hfin : ∀ v ∈ A.T, v (A.fin v).det * v X.det ≤ ∏ i, (finitePlaceNorm v ^ a v i)⁻¹ := by
    intro v hv
    rw [← map_mul, ← det_mul]
    refine finite_place_det_le_prod v _ _ (fun i => inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
      fun i j => ?_
    rw [hmul]
    have h := (hk j).1.2 v hv i
    rwa [_root_.zpow_neg, zpow_natCast] at h
  set detInfProd := ∏ w : InfinitePlace K, w X.det ^ w.mult with hPDelta
  set detFinProd := ∏ v ∈ A.T, v X.det with hDetFinProd
  set PT := ∏ v ∈ A.T, v (A.fin v).det with hPLe
  set NT := ∏ v ∈ A.T, ∏ i, finitePlaceNorm v ^ a v i with hTBound
  have hDetInfProdPos : 0 < detInfProd :=
    lt_of_lt_of_le one_pos (one_le_infinite_place_prod hDetIntegral hδ)
  have hF : detInfProd⁻¹ ≤ detFinProd := by
    have h := finprod_le_prod_of_le_one (fun v : FinitePlace K => v X.det)
      (FinitePlace.hasFiniteMulSupport hδ) (fun v => v.val.nonneg _)
      (fun v => finitePlace_le_one_of_isIntegral v hDetIntegral) A.T
    rwa [finprod_finitePlace_eq_inv_prod hδ] at h
  have hNTPos : 0 < NT := prod_pos fun v _ => prod_pos fun i _ =>
    pow_pos (lt_trans one_pos (one_lt_finitePlaceNorm v)) _
  have hPTNonneg : 0 ≤ PT := prod_nonneg fun v _ => v.val.nonneg _
  have hPTMulDetFinLeInv : PT * detFinProd ≤ NT⁻¹ := by
    rw [hPLe, hDetFinProd, ← prod_mul_distrib, hTBound, ← prod_inv_distrib]
    refine prod_le_prod₀ (fun v _ => mul_nonneg (v.val.nonneg _) (v.val.nonneg _)) fun v hv => ?_
    rw [← prod_inv_distrib]
    exact hfin v hv
  have hPTMulNTLeDetInf : PT * NT ≤ detInfProd := by
    have h1 : PT * NT * detInfProd⁻¹ ≤ 1 := by
      calc PT * NT * detInfProd⁻¹ ≤ PT * NT * detFinProd :=
            mul_le_mul_of_nonneg_left hF (mul_nonneg hPTNonneg hNTPos.le)
        _ = (PT * detFinProd) * NT := by ring
        _ ≤ NT⁻¹ * NT := mul_le_mul_of_nonneg_right hPTMulDetFinLeInv hNTPos.le
        _ = 1 := inv_mul_cancel₀ hNTPos.ne'
    have h2 := mul_le_mul_of_nonneg_right h1 hDetInfProdPos.le
    rwa [mul_assoc, inv_mul_cancel₀ hDetInfProdPos.ne', mul_one, one_mul] at h2
  have hInfDetProductBound : (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * detInfProd ≤
      ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult := by
    rw [hPDelta, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun w _ => mul_nonneg (pow_nonneg (w.1.nonneg _) _)
      (pow_nonneg (w.1.nonneg _) _)) fun w _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (w.1.nonneg _) (w.1.nonneg _)) (hinf w) _
  have hWeightedProductEq : ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult =
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← Real.exp_nat_mul, ← Real.exp_sum]
    ring
  calc (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * PT * NT
      = (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (PT * NT) := by ring
    _ ≤ (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * detInfProd :=
        mul_le_mul_of_nonneg_left hPTMulNTLeDetInf (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
    _ ≤ _ := hInfDetProductBound
    _ = _ := hWeightedProductEq

private theorem infinite_place_frame_det_le {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ}
    (hL : IntegralBoundedForms L h₁) (J : Fin n → Fin R) (w : InfinitePlace K) :
    w (Matrix.of fun i j => L (J i) j).det ≤ n.factorial * Real.exp (n * h₁) := by
  have h := det_le (A := Matrix.of fun i j => L (J i) j) (abv := w.1) (x := Real.exp h₁)
    fun i j => by
      calc w.1 (L (J i) j) = ‖w.embedding (L (J i) j)‖ :=
            (InfinitePlace.norm_embedding_eq w _).symm
        _ ≤ house (L (J i) j) := norm_embedding_le_house _ _
        _ ≤ Real.exp h₁ := (hL (J i) j).2
  rw [Fintype.card_fin, nsmul_eq_mul, ← Real.exp_nat_mul] at h
  exact h

theorem one_le_scaled_frame_det_prod {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ)
    (hL : IntegralBoundedForms L h₁) (hh : 0 ≤ h₁) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R)
    (hF : Frames L T fI fF) :
    1 ≤ ((n.factorial : ℝ) * Real.exp (n * h₁)) ^
        (Module.finrank ℚ K * Module.finrank ℚ K + Module.finrank ℚ K * R ^ n) *
      ((∏ w : InfinitePlace K, w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult) *
        ∏ v ∈ T, v ((AdelicFrame.ofLinearForms L T fI fF).fin v).det) := by
  classical
  set d := Module.finrank ℚ K with hd
  set H : ℝ := n.factorial * Real.exp (n * h₁) with hH
  have hOneLeH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
    (Real.one_le_exp (by positivity))
  have hIndexInImageSpec : ∀ J : Fin n → Fin R,
      ((∃ w : InfinitePlace K, fI w = J) ∨ ∃ v ∈ T, fF v = J) →
      (Matrix.of fun i j => L (J i) j).det ≠ 0 := by
    rintro J (⟨w, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (fI w i) j)).mp (hF.1 w))).ne_zero
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (fF v i) j)).mp (hF.2 v hv))).ne_zero
  have hint : ∀ J : Fin n → Fin R, IsIntegral ℤ (Matrix.of fun i j => L (J i) j).det :=
    fun J => isIntegral_det _ fun i j => (hL (J i) j).1
  have hcard : Fintype.card (InfinitePlace K) ≤ d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
    exact sum_le_sum fun w _ => Nat.succ_le_of_lt InfinitePlace.mult_pos
  have hI : 1 ≤ H ^ (d * d) *
      ∏ w : InfinitePlace K, w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult := by
    have h1 : ∀ w : InfinitePlace K,
        1 ≤ H ^ d * w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult :=
      fun w => one_le_height_mul_infinite_place_pow (hint (fI w))
        (hIndexInImageSpec _ (Or.inl ⟨w, rfl⟩)) hOneLeH
        (fun w' => infinite_place_frame_det_le hL (fI w) w') w
    have h2 : (1 : ℝ) ≤ ∏ w : InfinitePlace K,
        H ^ d * w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult :=
      one_le_prod₀ fun w _ => h1 w
    calc (1 : ℝ) ≤ ∏ w : InfinitePlace K,
          H ^ d * w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult := h2
      _ = (H ^ d) ^ Fintype.card (InfinitePlace K) *
          ∏ w : InfinitePlace K, w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult := by
          rw [prod_mul_distrib, prod_const, card_univ]
      _ ≤ H ^ (d * d) *
          ∏ w : InfinitePlace K, w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ hOneLeH (Nat.mul_le_mul_left _ hcard)
  have hT : 1 ≤ H ^ (d * R ^ n) *
      ∏ v ∈ T, v ((AdelicFrame.ofLinearForms L T fI fF).fin v).det := by
    set α : (Fin n → Fin R) → K := fun J => (Matrix.of fun i j => L (J i) j).det with hα
    have hFinDetProductEq : ∏ v ∈ T, v ((AdelicFrame.ofLinearForms L T fI fF).fin v).det =
        ∏ J ∈ T.image fF, ∏ v ∈ T with fF v = J, v (α J) := by
      rw [← prod_fiberwise_of_maps_to (g := fF) (t := T.image fF)
        (fun v hv => mem_image_of_mem fF hv)]
      refine prod_congr rfl fun J _ => prod_congr rfl fun v hv => ?_
      show v (Matrix.of fun i j => L (fF v i) j).det = v (α J)
      rw [(mem_filter.1 hv).2]
    have hIndexJ : ∀ J ∈ T.image fF, 1 ≤ H ^ d * ∏ v ∈ T with fF v = J, v (α J) := by
      intro J hIndexJ
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hIndexJ
      exact one_le_height_mul_finite_place_prod (hint (fF v))
        (hIndexInImageSpec _ (Or.inr ⟨v, hv, rfl⟩)) hOneLeH
        (fun w => infinite_place_frame_det_le hL (fF v) w) _
    have h2 : (1 : ℝ) ≤ ∏ J ∈ T.image fF, H ^ d * ∏ v ∈ T with fF v = J, v (α J) :=
      one_le_prod₀ hIndexJ
    have hImageCardLe : (T.image fF).card ≤ R ^ n := by
      calc (T.image fF).card ≤ Fintype.card (Fin n → Fin R) := card_le_univ _
        _ = R ^ n := by simp [Fintype.card_fin]
    rw [hFinDetProductEq]
    calc (1 : ℝ) ≤ ∏ J ∈ T.image fF, H ^ d * ∏ v ∈ T with fF v = J, v (α J) := h2
      _ = (H ^ d) ^ (T.image fF).card *
          ∏ J ∈ T.image fF, ∏ v ∈ T with fF v = J, v (α J) := by
          rw [prod_mul_distrib, prod_const]
      _ ≤ H ^ (d * R ^ n) * ∏ J ∈ T.image fF, ∏ v ∈ T with fF v = J, v (α J) := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun J _ => prod_nonneg fun v _ => v.val.nonneg _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ hOneLeH (Nat.mul_le_mul_left _ hImageCardLe)
  calc (1 : ℝ) ≤ (H ^ (d * d) *
        ∏ w : InfinitePlace K, w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult) *
        (H ^ (d * R ^ n) * ∏ v ∈ T, v ((AdelicFrame.ofLinearForms L T fI fF).fin v).det) :=
        one_le_mul_of_one_le_of_one_le hI hT
    _ = _ := by rw [pow_add]; ring

end LocalDeterminantsAndSuccessiveMinima

/-! ## Lattice Box Covolume Bound (`P.M18701`) -/

section LatticeBoxCovolumeBound

open Matrix MeasureTheory Finset

-- Project 11 · P.M18701 · lines 11–76
private theorem volume_preimage_box {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p) :
    volume (Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)) =
      ENNReal.ofReal (|G.det|⁻¹ * ∏ p, (2 * ρ p)) := by
  have hDetEq : LinearMap.det (Matrix.toLin' G) = G.det := LinearMap.det_toLin' G
  rw [Measure.addHaar_preimage_linearMap _ (by rwa [hDetEq]), Real.volume_pi_Ioo, hDetEq]
  have h2 : ∀ p, ρ p - -ρ p = 2 * ρ p := fun p => by ring
  simp only [h2]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => by linarith [hρ p]),
    ← ENNReal.ofReal_mul (by positivity), abs_inv]

theorem prod_le_det_mul_covolume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p)
    (h : ∀ y ∈ L, (∀ p, |(G *ᵥ y) p| < ρ p) → y = 0) :
    ∏ p, ρ p ≤ |G.det| * ZLattice.covolume L := by
  classical
  by_contra hlt
  push Not at hlt
  set s : Set (ι → ℝ) := Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  have hDetPos : 0 < |G.det| := abs_pos.mpr hG
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b volume
  have hF' : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := hF
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain L volume hF
  have hVolNeTop : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hFundamentalVolumeEq : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume L) := by
    rw [hcov, measureReal_def, ENNReal.ofReal_toReal hVolNeTop]
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      map_neg, Pi.neg_apply] at hx ⊢
    intro i
    have := hx i
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-ρ i) (ρ i))).linear_preimage (Matrix.toLin' G)
  have hCovolumePos := ZLattice.covolume_pos L volume
  have hFundamentalVolumeMul : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (ι → ℝ) < volume s := by
    rw [hs, volume_preimage_box G hG ρ hρ, hFundamentalVolumeEq, Module.finrank_fintype_fun_eq_card,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul hCovolumePos.le,
      ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (inv_pos.2 hDetPos) (prod_pos fun p _ => by linarith [hρ p])),
      prod_mul_distrib, prod_const, card_univ]
    have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
    have h3 : ZLattice.covolume L < |G.det|⁻¹ * ∏ p, ρ p := by
      rw [lt_inv_mul_iff₀ hDetPos]
      exact hlt
    calc ZLattice.covolume L * 2 ^ Fintype.card ι < (|G.det|⁻¹ * ∏ p, ρ p) * 2 ^ Fintype.card ι :=
          mul_lt_mul_of_pos_right h3 h2
      _ = |G.det|⁻¹ * (2 ^ Fintype.card ι * ∏ p, ρ p) := by ring
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF' hsymm hconv hFundamentalVolumeMul
  apply hx0
  have hMulVecAbsLtRho : ∀ p, |(G *ᵥ (x : ι → ℝ)) p| < ρ p := by
    intro p
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Matrix.toLin'_apply] at hxs
    exact abs_lt.mpr (hxs p)
  exact Subtype.ext (h (x : ι → ℝ) x.2 hMulVecAbsLtRho)

end LatticeBoxCovolumeBound

/-! ## Congruence Lattice Covolume (`P.M43837`) -/

section CongruenceLatticeCovolume

open NumberField.mixedEmbedding Matrix Finset MeasureTheory
open scoped Kronecker

-- Project 11 · P.M43837 · lines 12–280
section CongruenceAux

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

def mixedEmbeddingCoords : (Fin n → K) →+ (index K × Fin n → ℝ) where
  toFun z p := (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp

theorem mixedCoords_apply (z : Fin n → K) (p : index K × Fin n) :
    mixedEmbeddingCoords K n z p =
      (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1 := rfl

private def integralBasisIndexEquiv : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ index K :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := K),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K)])

private def latticeBasisMatrix : Matrix (index K) (index K) ℝ :=
  (mixedEmbedding.stdBasis K).toMatrix ((latticeBasis K).reindex (integralBasisIndexEquiv K))

private theorem abs_det_eq :
    |(latticeBasisMatrix K).det| =
      (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis K).reindex (integralBasisIndexEquiv K))
    volume (mixedEmbedding.stdBasis K)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [latticeBasisMatrix, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

private theorem det_lattice_basis_matrix_ne_zero : (latticeBasisMatrix K).det ≠ 0 := by
  intro h
  have h1 := abs_det_eq K
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr K : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := K))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

private def integralBasisEmbeddingRow (p : index K × Fin n) : index K × Fin n → ℝ :=
  mixedEmbeddingCoords K n (Pi.single p.2 (integralBasis K ((integralBasisIndexEquiv K).symm p.1)))

private theorem embedding_matrix_eq_kronecker :
    Matrix.of (integralBasisEmbeddingRow K n) =
      (latticeBasisMatrix K)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, integralBasisEmbeddingRow, mixedCoords_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, latticeBasisMatrix, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

private theorem det_embedding_matrix_eq_pow :
    (Matrix.of (integralBasisEmbeddingRow K n)).det = (latticeBasisMatrix K).det ^ n := by
  rw [embedding_matrix_eq_kronecker, det_kronecker, det_transpose, det_one, one_pow, mul_one,
    Fintype.card_fin]

private def twistedBasis : Module.Basis (index K × Fin n) ℝ (index K × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (integralBasisEmbeddingRow K n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, det_embedding_matrix_eq_pow]
      exact (pow_ne_zero _ (det_lattice_basis_matrix_ne_zero K)).isUnit)))

private theorem lattice_basis_apply_eq_embedding_row (p : index K × Fin n) :
    twistedBasis K n p = integralBasisEmbeddingRow K n p := by
  rw [twistedBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (integralBasisEmbeddingRow K n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

private theorem covolume_span_eq :
    ZLattice.covolume (Submodule.span ℤ (Set.range (twistedBasis K n))) =
      |(latticeBasisMatrix K).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (twistedBasis K n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(twistedBasis K n) = Matrix.of (integralBasisEmbeddingRow K n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, lattice_basis_apply_eq_embedding_row]
  rw [h, det_embedding_matrix_eq_pow, abs_pow]

private def embeddingMap : (Fin n → 𝓞 K) →ₗ[ℤ] (index K × Fin n → ℝ) :=
  ((mixedEmbeddingCoords K n).comp
    ((algebraMap (𝓞 K) K).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

private theorem integral_embedding_eq_mixed_embedding (y : Fin n → 𝓞 K) :
    embeddingMap K n y = mixedEmbeddingCoords K n fun k => algebraMap (𝓞 K) K (y k) := rfl

private theorem integral_vector_embedding_injective : Function.Injective (embeddingMap K n) := by
  refine (injective_iff_map_eq_zero (embeddingMap K n)).2 fun y hy => ?_
  funext k
  have hEmbeddingZero : mixedEmbedding K (algebraMap (𝓞 K) K (y k)) = 0 := by
    apply (mixedEmbedding.stdBasis K).repr.injective
    ext τ
    have := congrFun hy (τ, k)
    simpa [integral_embedding_eq_mixed_embedding, mixedCoords_apply] using this
  have h0 : algebraMap (𝓞 K) K (y k) = 0 := by
    rwa [map_eq_zero_iff _ (mixedEmbedding K).injective] at hEmbeddingZero
  exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).1 h0

omit [NumberField K] in
private theorem algebra_map_pi_single (k : Fin n) (x : 𝓞 K) :
    (fun j => algebraMap (𝓞 K) K ((Pi.single k x : Fin n → 𝓞 K) j)) =
      Pi.single k (algebraMap (𝓞 K) K x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

private theorem range_embeddingMap :
    LinearMap.range (embeddingMap K n) = Submodule.span ℤ (Set.range (twistedBasis K n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let integerBasis := Pi.basis fun _ : Fin n => RingOfIntegers.basis K
    rw [← integerBasis.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(integralBasisIndexEquiv K q.2, q.1), ?_⟩)
    rw [lattice_basis_apply_eq_embedding_row, integralBasisEmbeddingRow,
      integral_embedding_eq_mixed_embedding, Pi.basis_apply, algebra_map_pi_single,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis K ((integralBasisIndexEquiv K).symm p.1)), ?_⟩
    rw [lattice_basis_apply_eq_embedding_row, integralBasisEmbeddingRow,
      integral_embedding_eq_mixed_embedding, algebra_map_pi_single, integralBasis_apply]

end CongruenceAux

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private def matrixOfIntegralEntries (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, IsIntegral ℤ (M i j)) : Matrix (Fin n) (Fin n) (𝓞 K) :=
  Matrix.of fun i j => ⟨M i j, hM i j⟩

omit [NumberField K] in
private theorem map_matrix_of_integral_entries (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    (matrixOfIntegralEntries M hM).map (algebraMap (𝓞 K) K) = M := by
  ext i j
  rfl

private def localCongruenceMap (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (Fin n → 𝓞 K) →+ ((p : A.T × Fin n) → 𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) where
  toFun z p := Ideal.Quotient.mk _ ((matrixOfIntegralEntries (A.fin p.1.1) (hA p.1.1 p.1.2) *ᵥ z) p.2)
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp [Matrix.mulVec_add]

private theorem finite_place_le_of_mem_ideal_pow (v : FinitePlace K) (y : 𝓞 K) (a : ℕ)
    (hy : y ∈ v.maximalIdeal.asIdeal ^ a) :
    v (algebraMap (𝓞 K) K y) ≤ finitePlaceNorm v ^ (-(a : ℤ)) := by
  have he : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_int]
  have h1 : v.maximalIdeal.intValuation y ≤ WithZero.exp (-(a : ℤ)) :=
    (v.maximalIdeal.intValuation_le_pow_iff_mem y a).2 hy
  have h2 := (WithZeroMulInt.toNNReal_strictMono he).monotone h1
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.toAdd_unzero_eq_log,
    WithZero.log_exp] at h2
  unfold finitePlaceNorm
  exact_mod_cast h2

private theorem mem_adelicLattice_of_mem_ker (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) (z : Fin n → 𝓞 K)
    (hz : z ∈ (localCongruenceMap A a hA).ker) :
    (fun k => algebraMap (𝓞 K) K (z k)) ∈ adelicLattice A a := by
  refine ⟨fun j => RingOfIntegers.isIntegral_coe (z j), fun v hv i => ?_⟩
  have h := congrFun ((localCongruenceMap A a hA).mem_ker.1 hz) ⟨⟨v, hv⟩, i⟩
  simp only [localCongruenceMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h
  have hmem : (matrixOfIntegralEntries (A.fin v) (hA v hv) *ᵥ z) i ∈ v.maximalIdeal.asIdeal ^ a v i :=
    Ideal.Quotient.eq_zero_iff_mem.1 h
  have hMulVecEq : (A.fin v *ᵥ fun k => algebraMap (𝓞 K) K (z k)) i =
      algebraMap (𝓞 K) K ((matrixOfIntegralEntries (A.fin v) (hA v hv) *ᵥ z) i) := by
    rw [RingHom.map_mulVec, map_matrix_of_integral_entries]
    rfl
  rw [hMulVecEq]
  exact finite_place_le_of_mem_ideal_pow v _ _ hmem

private theorem card_quotient_maximal_ideal_pow (v : FinitePlace K) (e : ℕ) :
    Nat.card (𝓞 K ⧸ v.maximalIdeal.asIdeal ^ e) = Ideal.absNorm v.maximalIdeal.asIdeal ^ e := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow]

private theorem finite_quotient_maximal_ideal_pow (v : FinitePlace K) (e : ℕ) :
    Finite (𝓞 K ⧸ v.maximalIdeal.asIdeal ^ e) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_quotient_maximal_ideal_pow]
    exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp v.maximalIdeal.ne_bot))

private theorem local_congruence_ker_index_le (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (localCongruenceMap A a hA).ker.index ≤
      ∏ v ∈ A.T, ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i := by
  have hfin : ∀ p : A.T × Fin n, Finite (𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
    fun p => finite_quotient_maximal_ideal_pow _ _
  rw [AddSubgroup.index_ker]
  calc Nat.card (localCongruenceMap A a hA).range ≤
        Nat.card ((p : A.T × Fin n) → 𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = ∏ p : A.T × Fin n, Ideal.absNorm p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2 := by
        rw [Nat.card_pi]
        exact prod_congr rfl fun p _ => card_quotient_maximal_ideal_pow _ _
    _ = ∏ v ∈ A.T, ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i := by
        rw [Fintype.prod_prod_type]
        exact prod_coe_sort A.T fun v => ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i

private theorem local_congruence_ker_index_ne_zero (A : AdelicFrame K n)
    (a : FinitePlace K → Fin n → ℕ) (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (localCongruenceMap A a hA).ker.index ≠ 0 := by
  have hfin : ∀ p : A.T × Fin n, Finite (𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
    fun p => finite_quotient_maximal_ideal_pow _ _
  rw [AddSubgroup.index_ker]
  have : Finite (localCongruenceMap A a hA).range := Finite.of_injective _ Subtype.val_injective
  exact Nat.card_pos.ne'

theorem exists_local_lattice_covolume_le (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    ∃ L : Submodule ℤ (index K × Fin n → ℝ), ∃ _ : DiscreteTopology L, ∃ _ : IsZLattice ℝ L,
      (∀ y ∈ L, ∃ z ∈ adelicLattice A a, y = mixedEmbeddingCoords K n z) ∧
      ZLattice.covolume L ≤
        (∏ v ∈ A.T, ∏ i, finitePlaceNorm v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n := by
  set L₂ := Submodule.span ℤ (Set.range (twistedBasis K n)) with hL₂
  set Λ₀ := (localCongruenceMap A a hA).ker with hLambdaLe
  set L₁ := Λ₀.toIntSubmodule.map (embeddingMap K n) with hL₁
  have hle : L₁ ≤ L₂ := by
    rw [hL₁, hL₂, ← range_embeddingMap]
    exact LinearMap.map_le_range
  have hd : DiscreteTopology L₁ := DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hle) (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective hle)
  have hidx := local_congruence_ker_index_ne_zero A a hA
  have hz : IsZLattice ℝ L₁ := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₂ : Set (index K × Fin n → ℝ)) = ⊤)]
    refine Submodule.span_le.2 fun x hx => ?_
    have hx' : x ∈ LinearMap.range (embeddingMap K n) := by rw [range_embeddingMap]; exact hx
    obtain ⟨y, rfl⟩ := hx'
    have hmem : (Λ₀.index : ℝ) • embeddingMap K n y ∈
        Submodule.span ℝ (L₁ : Set (index K × Fin n → ℝ)) := by
      apply Submodule.subset_span
      refine Submodule.mem_map.2 ⟨Λ₀.index • y, Λ₀.nsmul_index_mem y, ?_⟩
      rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    have h2 := Submodule.smul_mem _ ((Λ₀.index : ℝ)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hidx), one_smul] at h2⟩
  refine ⟨L₁, hd, hz, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨_, mem_adelicLattice_of_mem_ker A a hA x hx, integral_embedding_eq_mixed_embedding K n x⟩
  · have hrel : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = Λ₀.index := by
      have h2 : L₂.toAddSubgroup = (⊤ : AddSubgroup (Fin n → 𝓞 K)).map
          (embeddingMap K n).toAddMonoidHom := by
        rw [hL₂, ← range_embeddingMap]
        ext x
        simp [LinearMap.mem_range]
      rw [h2]
      show (Λ₀.map (embeddingMap K n).toAddMonoidHom).relIndex _ = _
      rw [AddSubgroup.relIndex_map_map_of_injective _ _ (integral_vector_embedding_injective K n),
        AddSubgroup.relIndex_top_right]
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₁ L₂ hle
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L₂ volume).ne'] at hcov
    rw [hcov, hL₂, covolume_span_eq, abs_det_eq]
    have hIndexLeProd : (Λ₀.index : ℝ) ≤ ∏ v ∈ A.T, ∏ i, finitePlaceNorm v ^ a v i := by
      have := local_congruence_ker_index_le A a hA
      unfold finitePlaceNorm
      exact_mod_cast this
    have hD : ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|) ^ n ≤
        Real.sqrt |(discr K : ℝ)| ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_mul hIndexLeProd hD (by positivity)
      (prod_nonneg fun v _ => prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)

end CongruenceLatticeCovolume

/-! ## Mixed Embedding Successive Minima Bound (`P.M89326`) -/

section MixedEmbeddingSuccessiveMinimaBound

open NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Finset

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M89326 · lines 14–402
private def indexPlace : index K → InfinitePlace K
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

private def indexComponent : index K → ℂ →ₗ[ℝ] ℝ
  | Sum.inl _ => Complex.reLm
  | Sum.inr w => if w.2 = 0 then Complex.reLm else Complex.imLm

private def recoverComplexCoordinate (w : InfinitePlace K) (k : Fin n) :
    (index K × Fin n → ℝ) →ₗ[ℝ] ℂ :=
  if hw : w.IsReal then
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ LinearMap.proj (Sum.inl ⟨w, hw⟩, k)
  else
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k) +
      LinearMap.mulRight ℝ Complex.I ∘ₗ (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)

private theorem recoverComplexCoordinate_embedding (w : InfinitePlace K) (k : Fin n)
    (z : Fin n → K) :
    recoverComplexCoordinate w k (mixedEmbeddingCoords K n z) = w.embedding (z k) := by
  unfold recoverComplexCoordinate
  split_ifs with hw
  · simp [mixedCoords_apply, mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, mixedCoords_apply,
      stdBasis_apply_isComplex_fst, stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex,
      LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
    exact Complex.re_add_im _

private def mixedMatrixMap (A : AdelicFrame K n) :
    (index K × Fin n → ℝ) →ₗ[ℝ] (index K × Fin n → ℝ) :=
  LinearMap.pi fun p => indexComponent p.1 ∘ₗ ∑ k,
    LinearMap.mulLeft ℝ ((indexPlace p.1).embedding (A.inf (indexPlace p.1) p.2 k)) ∘ₗ
      recoverComplexCoordinate (indexPlace p.1) k

private theorem mixedMatrixMap_apply (A : AdelicFrame K n) (y : index K × Fin n → ℝ)
    (p : index K × Fin n) :
    mixedMatrixMap A y p = indexComponent p.1 (∑ k, (indexPlace p.1).embedding (A.inf (indexPlace p.1) p.2 k) *
      recoverComplexCoordinate (indexPlace p.1) k y) := by
  simp [mixedMatrixMap]

private theorem mixedMatrixMap_embedding (A : AdelicFrame K n) (z : Fin n → K)
    (p : index K × Fin n) :
    mixedMatrixMap A (mixedEmbeddingCoords K n z) p =
      indexComponent p.1 ((indexPlace p.1).embedding ((A.inf (indexPlace p.1) *ᵥ z) p.2)) := by
  rw [mixedMatrixMap_apply]
  congr 1
  simp only [recoverComplexCoordinate_embedding, Matrix.mulVec, dotProduct, map_sum, map_mul]

private theorem mixedMatrixMap_injective (A : AdelicFrame K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    Function.Injective (mixedMatrixMap A) := by
  refine (injective_iff_map_eq_zero (mixedMatrixMap A)).2 fun y hy => ?_
  have hζ : ∀ w : InfinitePlace K, ∀ k, recoverComplexCoordinate w k y = 0 := by
    intro w
    set c : Matrix (Fin n) (Fin n) ℂ := (A.inf w).map w.embedding with hc
    have hDetNeZero : c.det ≠ 0 := by
      rw [hc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero _).2 (hA w)
    have hcz : c *ᵥ (fun k => recoverComplexCoordinate w k y) = 0 := by
      funext j
      by_cases hw : w.IsReal
      · have h1 := congrFun hy (Sum.inl ⟨w, hw⟩, j)
        rw [mixedMatrixMap_apply] at h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, indexPlace, indexComponent] using h1
        · simp only [c, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
            Pi.zero_apply, Complex.zero_im]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [recoverComplexCoordinate, dite_eq_left hw]
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
            Complex.ofRealCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add]
          rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, zero_mul]
      · have hc' := not_isReal_iff_isComplex.1 hw
        have h0 := congrFun hy (Sum.inr (⟨w, hc'⟩, 0), j)
        have h1 := congrFun hy (Sum.inr (⟨w, hc'⟩, 1), j)
        rw [mixedMatrixMap_apply] at h0 h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, indexPlace, indexComponent] using h0
        · simpa [c, Matrix.mulVec, dotProduct, indexPlace, indexComponent] using h1
    have h := Matrix.eq_zero_of_mulVec_eq_zero hDetNeZero hcz
    exact fun k => congrFun h k
  funext ⟨τ, k⟩
  rcases τ with w | ⟨w, i⟩
  · have h := hζ w.1 k
    rw [recoverComplexCoordinate, dite_eq_left w.2] at h
    simpa using h
  · have h := hζ w.1 k
    rw [recoverComplexCoordinate, dite_eq_right (not_isReal_iff_isComplex.2 w.2)] at h
    have hRe := congrArg Complex.re h
    have hIm := congrArg Complex.im h
    simp at hRe hIm
    fin_cases i <;> simp_all

private theorem mixedMatrixMap_entry_bound (A : AdelicFrame K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (p q : index K × Fin n) :
    |LinearMap.toMatrix' (mixedMatrixMap A) p q| ≤ 2 * n * Real.exp h₁ := by
  rw [LinearMap.toMatrix'_apply, mixedMatrixMap_apply]
  set e : index K × Fin n → ℝ := Pi.single q 1 with he
  have hAbsLeNorm : ∀ (τ : index K) (c : ℂ), |indexComponent τ c| ≤ ‖c‖ := by
    intro τ c
    rcases τ with w | ⟨w, i⟩
    · exact Complex.abs_re_le_norm c
    · simp only [indexComponent]
      split_ifs
      · exact Complex.abs_re_le_norm c
      · exact Complex.abs_im_le_norm c
  have hy : ∀ r, |e r| ≤ 1 := by
    intro r
    rw [he, Pi.single_apply]
    split_ifs <;> simp
  have hζ : ∀ (w : InfinitePlace K) (k : Fin n), ‖recoverComplexCoordinate w k e‖ ≤ 2 := by
    intro w k
    unfold recoverComplexCoordinate
    split_ifs with hw
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
        Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
      linarith [hy (Sum.inl ⟨w, hw⟩, k)]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k),
        hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)]
  refine (hAbsLeNorm _ _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ k, ‖(indexPlace p.1).embedding (A.inf (indexPlace p.1) p.2 k) *
          recoverComplexCoordinate (indexPlace p.1) k e‖
      ≤ ∑ _k : Fin n, Real.exp h₁ * 2 := sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_embedding_le_house _ _).trans (hh _ _ _)) (hζ _ _)
          (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 * n * Real.exp h₁ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem mixedMatrixMap_det_ne_zero (A : AdelicFrame K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    (LinearMap.toMatrix' (mixedMatrixMap A)).det ≠ 0 := by
  have hinj : Function.Injective (LinearMap.toMatrix' (mixedMatrixMap A)).mulVec := by
    intro y y' h
    apply mixedMatrixMap_injective A hA
    simpa [LinearMap.toMatrix'_mulVec] using h
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj)).ne_zero

private theorem mixedMatrixMap_abs_det_le (A : AdelicFrame K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) :
    |(LinearMap.toMatrix' (mixedMatrixMap A)).det| ≤
      (Fintype.card (index K × Fin n)).factorial *
        (2 * n * Real.exp h₁) ^ Fintype.card (index K × Fin n) := by
  have h := det_le (A := LinearMap.toMatrix' (mixedMatrixMap A)) (abv := AbsoluteValue.abs)
    (fun p q => mixedMatrixMap_entry_bound A hh p q)
  simpa [nsmul_eq_mul] using h

private theorem sum_index_eq_sum_mult (f : InfinitePlace K → ℝ) :
    ∑ τ : index K, f (indexPlace τ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  rw [InfinitePlace.sum_eq_sum_add_sum (fun w => (w.mult : ℝ) * f w)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, indexPlace, mult_isReal,
    mult_isComplex, two_mul]

private theorem card_index_eq_finrank : Fintype.card (index K) = Module.finrank ℚ K := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K),
    NumberField.mixedEmbedding.finrank (K := K)]

private def scaledPlaceMatrix (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (Real.exp (-b w i) : ℂ) * w.embedding (A.inf w i j)

private theorem scaledPlaceMatrix_mulVec_norm (A : AdelicFrame K n)
    (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) (z : Fin n → K) (j : Fin n) :
    ‖(scaledPlaceMatrix A b w *ᵥ fun l => w.embedding (z l)) j‖ =
      Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) := by
  have h : (scaledPlaceMatrix A b w *ᵥ fun l => w.embedding (z l)) j =
      (Real.exp (-b w j) : ℂ) * w.embedding ((A.inf w *ᵥ z) j) := by
    simp only [scaledPlaceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul,
      Finset.mul_sum, mul_assoc]
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    InfinitePlace.norm_embedding_eq]

private def successiveMinimaPermutation (hP : TriangularPermBound) (A : AdelicFrame K n)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (w : InfinitePlace K) :
    Equiv.Perm (Fin n) :=
  Classical.choose (hP n (scaledPlaceMatrix A b w) fun i j => w.embedding (x i j))

private theorem no_nonzero_point_in_permuted_box (hP : TriangularPermBound) (A : AdelicFrame K n)
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K)
    (lam : Fin n → ℝ) (hS : SuccessiveMinimaBasis A a b x lam) (z : Fin n → K)
    (hz : z ∈ adelicLattice A a) (hZNeZero4 : z ≠ 0)
    (hEq21 : ∀ w i, Real.exp (-b w (successiveMinimaPermutation hP A b x w i)) *
      w ((A.inf w *ᵥ z) (successiveMinimaPermutation hP A b x w i)) < lam i / (n * 2 ^ n)) :
    False := by
  obtain ⟨hli, hk⟩ := hS
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hZNeZero4 (funext fun i => i.elim0)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let basisOfIndep : Module.Basis (Fin n) K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbx : ⇑basisOfIndep = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set t := basisOfIndep.repr z with ht
  have hTNeZero : t ≠ 0 := fun h => hZNeZero4 (by
    have := basisOfIndep.sum_repr z
    rw [← ht, h] at this
    simpa using this.symm)
  have hsupp : t.support.Nonempty := Finsupp.support_nonempty_iff.2 hTNeZero
  set m := t.support.max' hsupp with hm
  have htm : t m ≠ 0 := Finsupp.mem_support_iff.1 (t.support.max'_mem hsupp)
  have hTVanishAbove : ∀ i, m < i → t i = 0 := fun i hi => by
    by_contra h
    exact absurd (t.support.le_max' i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have hMemIff : ∀ (y : Fin n → K) (k : ℕ),
      y ∈ prefixSpan x k ↔ ↑(basisOfIndep.repr y).support ⊆ {j : Fin n | j.val < k} := by
    intro y k
    rw [prefixSpan, ← hbx, Module.Basis.mem_span_image]
  have hZNotMem : z ∉ prefixSpan x m.val := by
    rw [hMemIff]
    intro h
    have h' : m.val < m.val := h (Finsupp.mem_support_iff.2 htm)
    exact lt_irrefl _ h'
  have hmono : ∀ i j : Fin n, i ≤ j → lam i ≤ lam j := by
    intro i j hij
    have hxj : x j ∉ prefixSpan x i.val := by
      rw [hMemIff, ← hbx, basisOfIndep.repr_self, Finsupp.support_single _ one_ne_zero]
      simpa using not_lt.2 hij
    calc lam i ≤ weightedSupNorm A b (x j) := (hk i).2.2 (x j) (hk j).1 hxj
      _ = lam j := ((hk j).2.1).symm
  have hLamNonneg : 0 ≤ lam m := by rw [(hk m).2.1]; exact weightedSupNorm_nonneg _ _ _
  have hc : (0 : ℝ) < n * 2 ^ n := by positivity
  have hc1 : (1 : ℝ) ≤ n * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
  set r := lam m / (n * 2 ^ n) with hr
  have hnr : (n : ℝ) * 2 ^ n * r = lam m := by rw [hr]; field_simp
  have hZEqSum : ∀ l, z l = ∑ i, t i * x i l := by
    intro l
    have := congrFun (basisOfIndep.sum_repr z) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbx] at this
    rw [← ht] at this
    exact this.symm
  have hExpBound : ∀ w j, Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < lam m := by
    intro w j
    set π := successiveMinimaPermutation hP A b x w with hπ
    have hspec := Classical.choose_spec (hP n (scaledPlaceMatrix A b w) fun i j => w.embedding (x i j))
    set U := scaledPlaceMatrix A b w *ᵥ fun l => w.embedding (z l) with hU
    have hsum : (∑ i, w.embedding (t i) • fun l => w.embedding (x i l)) =
        fun l => w.embedding (z l) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hZEqSum, map_sum, map_mul]
    have hP' := hspec (m.val + 1) (fun i => w.embedding (t i)) (fun i hi => by
      rw [hTVanishAbove i (Fin.lt_def.2 (by omega)), map_zero])
    rw [hsum] at hP'
    have hUle : ∀ i : Fin n, i ≤ m → ‖U (π i)‖ < r := by
      intro i hi
      rw [hU, scaledPlaceMatrix_mulVec_norm]
      calc _ < lam i / (n * 2 ^ n) := hEq21 w i
        _ ≤ r := div_le_div_of_nonneg_right (hmono i m hi) hc.le
    have hSumLtNR : (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < n * r := by
      calc (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < ∑ _i : Fin n, r := by
            apply Finset.sum_lt_sum
            · intro i _
              split_ifs with h
              · exact (hUle i (Fin.le_iff_val_le_val.2 (by omega))).le
              · exact (lt_of_le_of_lt (norm_nonneg _) (hUle m le_rfl)).le
            · exact ⟨m, mem_univ _, by simp; exact hUle m le_rfl⟩
        _ = n * r := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : ∀ j' : Fin n, ‖U (π j')‖ < lam m := by
      intro j'
      have hJLt := j'.isLt
      by_cases hj : m.val + 1 ≤ j'.val
      · calc ‖U (π j')‖ ≤ 2 ^ (j'.val - (m.val + 1)) *
              ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := hP' j' hj
          _ ≤ 2 ^ n * ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (sum_nonneg fun i _ => by split_ifs <;> simp)
          _ < 2 ^ n * (n * r) := mul_lt_mul_of_pos_left hSumLtNR (by positivity)
          _ = lam m := by rw [← hnr]; ring
      · push Not at hj
        calc ‖U (π j')‖ < r := hUle j' (Fin.le_iff_val_le_val.2 (by omega))
          _ ≤ lam m := by rw [hr]; exact div_le_self hLamNonneg hc1
    have h := hlt (π.symm j)
    rwa [Equiv.apply_symm_apply, hU, scaledPlaceMatrix_mulVec_norm] at h
  have hBoundLtLam : weightedSupNorm A b z < lam m := by
    unfold weightedSupNorm
    obtain ⟨w₀, hw₀⟩ := exists_eq_ciSup_of_finite (f := fun w : InfinitePlace K =>
      ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    rw [← hw₀]
    obtain ⟨j₀, hJMax⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n =>
      Real.exp (-b w₀ i) * w₀ ((A.inf w₀ *ᵥ z) i))
    rw [← hJMax]
    exact hExpBound w₀ j₀
  exact absurd ((hk m).2.2 z hz hZNotMem) (not_le.2 hBoundLtLam)

private def scaledMixedMatrix (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ) :
    Matrix (index K × Fin n) (index K × Fin n) ℝ :=
  diagonal (fun p => Real.exp (-b (indexPlace p.1) p.2)) * LinearMap.toMatrix' (mixedMatrixMap A)

private theorem scaledMixedMatrix_mulVec (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    (scaledMixedMatrix A b *ᵥ y) p = Real.exp (-b (indexPlace p.1) p.2) * mixedMatrixMap A y p := by
  rw [scaledMixedMatrix, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, LinearMap.toMatrix'_mulVec]

private theorem scaledMixedMatrix_abs_det (A : AdelicFrame K n)
    (b : InfinitePlace K → Fin n → ℝ) :
    |(scaledMixedMatrix A b).det| = Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
      |(LinearMap.toMatrix' (mixedMatrixMap A)).det| := by
  rw [scaledMixedMatrix, det_mul, det_diagonal, abs_mul, ← Real.exp_sum,
    abs_of_pos (Real.exp_pos _), Fintype.sum_prod_type]
  congr 2
  rw [← sum_index_eq_sum_mult (fun w => ∑ j, b w j)]
  simp only [sum_neg_distrib]

private theorem place_bound_of_mixed_box (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (z : Fin n → K) (ρ : index K × Fin n → ℝ)
    (hEq21 : ∀ p, |(scaledMixedMatrix A b *ᵥ mixedEmbeddingCoords K n z) p| < ρ p)
    (w : InfinitePlace K) (j : Fin n) (c : ℝ) (hc : ∀ τ, indexPlace τ = w → ρ (τ, j) ≤ c) :
    Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < 2 * c := by
  set s := w.embedding ((A.inf w *ᵥ z) j) with hs
  have hwn : w ((A.inf w *ᵥ z) j) = ‖s‖ := (InfinitePlace.norm_embedding_eq w _).symm
  have he := Real.exp_pos (-b w j)
  rw [hwn]
  by_cases hw : w.IsReal
  · have h := hEq21 (Sum.inl ⟨w, hw⟩, j)
    rw [scaledMixedMatrix_mulVec, mixedMatrixMap_embedding] at h
    have hsre : ‖s‖ = |s.re| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs,
        Complex.ofReal_re]
    have hInl := hc (Sum.inl ⟨w, hw⟩) rfl
    simp only [indexPlace, indexComponent, Complex.reLm_coe] at h
    rw [abs_mul, abs_of_pos he, ← hs] at h
    rw [hsre]
    have h0 : 0 ≤ Real.exp (-b w j) * |s.re| := mul_nonneg he.le (abs_nonneg _)
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hEq21 (Sum.inr (⟨w, hcx⟩, 0), j)
    have h1 := hEq21 (Sum.inr (⟨w, hcx⟩, 1), j)
    rw [scaledMixedMatrix_mulVec, mixedMatrixMap_embedding] at h0 h1
    simp only [indexPlace, indexComponent] at h0 h1
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, Complex.reLm_coe,
      Complex.imLm_coe] at h0 h1
    rw [abs_mul, abs_of_pos he, ← hs] at h0 h1
    have hInrZero := hc (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have hInrOne := hc (Sum.inr (⟨w, hcx⟩, 1)) rfl
    have hn := Complex.norm_le_abs_re_add_abs_im s
    have := mul_le_mul_of_nonneg_left hn he.le
    linarith

theorem successive_minimum_pos (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : SuccessiveMinimaBasis A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0) (i : Fin n) :
    0 < lam i := by
  obtain ⟨hli, hk⟩ := hS
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hx0 : x i ≠ 0 := hli.ne_zero i
  have hMulVecNeZero : A.inf w *ᵥ x i ≠ 0 :=
    fun h => hx0 (Matrix.eq_zero_of_mulVec_eq_zero (hA w) h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hMulVecNeZero
  have hpos : 0 < w ((A.inf w *ᵥ x i) j) := InfinitePlace.pos_iff.2 (by simpa using hj)
  rw [(hk i).2.1]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos)
    (weighted_coord_le_weightedSupNorm A b (x i) w j)

theorem successive_minima_product_bound_aux (hP : TriangularPermBound) (A : AdelicFrame K n)
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K)
    (lam : Fin n → ℝ) (hS : SuccessiveMinimaBasis A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0)
    (hT : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (hn : 0 < n) :
    (∏ i, lam i / (2 * n * 2 ^ n)) ^ Module.finrank ℚ K ≤
      Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
        (((Module.finrank ℚ K * n).factorial : ℝ) *
          (2 * n * Real.exp h₁) ^ (Module.finrank ℚ K * n)) *
        ((∏ v ∈ A.T, ∏ i, finitePlaceNorm v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n) := by
  obtain ⟨L, hd, hz, hLMem, hLSpec⟩ := exists_local_lattice_covolume_le A a hT
  have hLamBound := successive_minimum_pos A a b x lam hS hA
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set π := successiveMinimaPermutation hP A b x with hπ
  set c0 : ℝ := 2 * n * 2 ^ n with hc0
  have hC0Pos : 0 < c0 := by positivity
  set ρ : index K × Fin n → ℝ := fun p => lam ((π (indexPlace p.1)).symm p.2) / c0 with hρ
  have hRhoPos3 : ∀ p, 0 < ρ p := fun p => div_pos (hLamBound _) hC0Pos
  have hG : (scaledMixedMatrix A b).det ≠ 0 := by
    rw [scaledMixedMatrix, det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun p _ => (Real.exp_pos _).ne')
      (mixedMatrixMap_det_ne_zero A hA)
  have hApply := prod_le_det_mul_covolume L (scaledMixedMatrix A b) hG ρ hRhoPos3 (fun y hy hEq21 => by
    obtain ⟨z, hZMem, rfl⟩ := hLMem y hy
    by_contra hy0
    have hZNeZero4 : z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    refine no_nonzero_point_in_permuted_box hP A a b x lam hS z hZMem hZNeZero4 fun w i => ?_
    have h := place_bound_of_mixed_box A b z ρ hEq21 w (π w i) (lam i / c0) (fun τ hτ => by
      simp only [hρ, hτ, Equiv.symm_apply_apply, le_refl])
    calc _ < 2 * (lam i / c0) := h
      _ = lam i / (n * 2 ^ n) := by rw [hc0]; field_simp)
  have hL : ∏ p, ρ p = (∏ i, lam i / c0) ^ Module.finrank ℚ K := by
    rw [Fintype.prod_prod_type]
    have h1 : ∀ τ : index K, ∏ j, ρ (τ, j) = ∏ i, lam i / c0 := fun τ =>
      Equiv.prod_comp (π (indexPlace τ)).symm (fun i => lam i / c0)
    rw [prod_congr rfl fun τ _ => h1 τ, prod_const, card_univ, card_index_eq_finrank]
  have hCard := mixedMatrixMap_abs_det_le A hh
  rw [Fintype.card_prod, card_index_eq_finrank, Fintype.card_fin] at hCard
  rw [hL, scaledMixedMatrix_abs_det] at hApply
  refine hApply.trans (mul_le_mul (mul_le_mul_of_nonneg_left hCard (Real.exp_pos _).le) hLSpec
    (ZLattice.covolume_pos L _).le (by positivity))

end MixedEmbeddingSuccessiveMinimaBound

/-! ## Cauchy–Binet and Compound Matrix Action (`P.M80769`) -/

section CauchyBinetAndCompoundMatrixAction

open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

-- Project 11 · P.M80769 · lines 13–162
theorem subset_enumeration_strict_mono (I : Fin (n.choose s)) : StrictMono (subsetEmb n s I) := by
  unfold subsetEmb
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem range_subset_enumeration (I : Fin (n.choose s)) :
    Set.range (subsetEmb n s I) = (((subsetCardEquiv n s).symm I).1 : Set (Fin n)) := by
  unfold subsetEmb
  exact Finset.range_orderEmbOfFin _ _

theorem det_mul_eq_sum_row_selections (A : Matrix (Fin s) (Fin n) R)
    (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem det_submatrix_zero_of_not_injective (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hIndicesNe⟩ := h
  exact det_zero_of_row_eq hIndicesNe (by funext k; simp [hij])

theorem sum_permutations_eq_mul_minors (A : Matrix (Fin s) (Fin n) R)
    (B : Matrix (Fin n) (Fin s) R) (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem subset_perm_composition_injective :
    Function.Injective
      (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => subsetEmb n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (subsetEmb n s I) = Set.range (subsetEmb n s J) := by
    rw [← σ.surjective.range_comp (subsetEmb n s I), ← τ.surjective.range_comp (subsetEmb n s J), h]
  have hIJ : I = J := by
    apply (subsetCardEquiv n s).symm.injective
    rw [range_subset_enumeration, range_subset_enumeration] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((subset_enumeration_strict_mono I).injective hi)
  subst hst
  rfl

theorem exists_subset_perm_of_injective {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), subsetEmb n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (subsetCardEquiv n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, subsetEmb n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (subsetEmb n s I) := by
      rw [range_subset_enumeration, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem cauchy_binet (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (subsetEmb n s I)).det * (B.submatrix (subsetEmb n s I) id).det := by
  rw [det_mul_eq_sum_row_selections]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (subsetEmb n s I)).det * (B.submatrix (subsetEmb n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((subsetEmb n s I ∘ σ) i)) * (B.submatrix (subsetEmb n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← sum_permutations_eq_mul_minors A B (subsetEmb n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((subsetEmb n s p.1 ∘ p.2) i)) *
            (B.submatrix (subsetEmb n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ subset_perm_composition_injective _ _
          (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := exists_subset_perm_of_injective hi
          exact absurd ⟨p, hp⟩ hr
        · rw [det_submatrix_zero_of_not_injective B hi, mul_zero]

theorem compound_matrix_mul (M N : Matrix (Fin n) (Fin n) R) :
    compoundMatrix s (M * N) = compoundMatrix s M * compoundMatrix s N := by
  ext I J
  simp only [compoundMatrix, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, cauchy_binet]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem compound_matrix_one : compoundMatrix s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [compoundMatrix]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (subsetEmb n s I) (subsetEmb n s I) = 1 := by
      ext a b
      simp [one_apply, (subset_enumeration_strict_mono I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (subsetEmb n s I) ⊆ Set.range (subsetEmb n s J) := by
      intro hs
      rw [range_subset_enumeration, range_subset_enumeration, Finset.coe_subset] at hs
      apply h
      apply (subsetCardEquiv n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((subsetCardEquiv n s).symm J).2.trans ((subsetCardEquiv n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem pluckerCoords_mulVec_eq_compound_mulVec (M : Matrix (Fin n) (Fin n) R)
    (u : Fin s → Fin n → R) :
    pluckerCoords (fun b => M *ᵥ u b) = compoundMatrix s M *ᵥ pluckerCoords u := by
  funext I
  have key : pluckerCoords (fun b => M *ᵥ u b) I =
      (M.submatrix (subsetEmb n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [pluckerCoords]
    congr 1
  rw [key, cauchy_binet]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [compoundMatrix, pluckerCoords, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem compound_matrix_action_laws : CompoundMatrixCauchyBinet := fun _ _ _ _ M N =>
  ⟨compound_matrix_mul M N, compound_matrix_one, fun u => pluckerCoords_mulVec_eq_compound_mulVec M u⟩

end CauchyBinetAndCompoundMatrixAction

/-! ## Compound Matrices and Bounded Annihilators (`P.M46662`) -/

section CompoundMatricesAndBoundedAnnihilators

open Matrix

variable {A : Type} [Field A] {n : ℕ}

-- Project 11 · P.M46662 · lines 13–355
def HasFiniteSumBound (v : AbsoluteValue A ℝ) (κ : ℕ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → A) (c : ℝ), 0 ≤ c → (∀ i, v (f i) ≤ c) →
    v (∑ i, f i) ≤ κ (Fintype.card ι) * c

theorem sum_bound_card (v : AbsoluteValue A ℝ) : HasFiniteSumBound v (fun m => (m : ℝ)) := by
  intro ι _ f c _ hf
  calc v (∑ i, f i) ≤ ∑ i, v (f i) := AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_bound_one_of_ultrametric (v : AbsoluteValue A ℝ)
    (hWitness : ∀ p q : A, v (p + q) ≤ max (v p) (v q)) :
    HasFiniteSumBound v (fun _ => 1) := by
  intro ι _ f c hc hf
  rw [one_mul]
  exact Finset.sum_induction f (fun x => v x ≤ c)
    (fun p q hp hq => (hWitness p q).trans (max_le hp hq)) (by simp [hc]) fun i _ => hf i

theorem abs_perm_sign_mul (v : AbsoluteValue A ℝ) {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : A) :
    v (((Equiv.Perm.sign σ : ℤ) : A) * x) = v x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem abs_det_le_factorial_bound_mul_prod {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ}
    (hWitness : HasFiniteSumBound v κ) {s : ℕ} (P : Matrix (Fin s) (Fin s) A) (α β : Fin s → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hP : ∀ i j, v (P i j) ≤ α i * β j) :
    v P.det ≤ κ s.factorial * ((∏ i, α i) * ∏ j, β j) := by
  rw [Matrix.det_apply']
  have h := hWitness (Equiv.Perm (Fin s))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) ((∏ i, α i) * ∏ j, β j)
    (mul_nonneg (Finset.prod_nonneg fun i _ => hα i) (Finset.prod_nonneg fun j _ => hβ j))
    (fun σ => by
      rw [abs_perm_sign_mul, map_prod]
      calc ∏ i, v (P (σ i) i) ≤ ∏ i, (α (σ i) * β i) :=
            Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP (σ i) i
        _ = (∏ i, α i) * ∏ j, β j := by
            rw [Finset.prod_mul_distrib, Equiv.prod_comp σ α])
  simpa [Fintype.card_perm, Fintype.card_fin] using h

theorem abs_adjugate_entry_le {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ}
    (hWitness : HasFiniteSumBound v κ) {s : ℕ} (G : Matrix (Fin s) (Fin s) A) (α β : Fin s → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hG : ∀ i j, v (G i j) ≤ α i * β j) (i j : Fin s) :
    v (adjugate G i j) ≤ (κ s.factorial * ((∏ r, α r) * ∏ c, β c)) * ((β i)⁻¹ * (α j)⁻¹) := by
  classical
  rw [adjugate_apply]
  have h := abs_det_le_factorial_bound_mul_prod hWitness (G.updateRow j (Pi.single i 1))
    (Function.update α j (β i)⁻¹) β
    (fun r => by
      rcases eq_or_ne r j with rfl | hr
      · simp [(hβ i).le]
      · simp [hr, (hα r).le])
    (fun c => (hβ c).le) (fun r c => by
      rcases eq_or_ne r j with rfl | hr
      · rcases eq_or_ne c i with rfl | hc
        · simp [(hβ c).ne']
        · simp [hc]
          exact mul_nonneg (inv_nonneg.mpr (hβ i).le) (hβ c).le
      · simpa [hr] using hG r c)
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    ← Finset.prod_erase_mul Finset.univ α (Finset.mem_univ j)]
  have hAlphaNeZero := (hα j).ne'
  field_simp

theorem abs_compound_adjugate_entry_le {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ}
    (hWitness : HasFiniteSumBound v κ) (hκ : ∀ m, 0 ≤ κ m) (G : Matrix (Fin n) (Fin n) A)
    (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (G i j) ≤ α i * β j) (k : ℕ) (I J : Fin (n.choose k)) :
    v (compoundMatrix k (adjugate G) I J) ≤
      κ k.factorial * (κ n.factorial * ((∏ r, α r) * ∏ c, β c)) ^ k *
        ((∏ a, β (subsetEmb n k I a))⁻¹ * (∏ b, α (subsetEmb n k J b))⁻¹) := by
  have hFactorialProdNonneg : 0 ≤ κ n.factorial * ((∏ r, α r) * ∏ c, β c) :=
    mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
      (Finset.prod_nonneg fun c _ => (hβ c).le))
  have h := abs_det_le_factorial_bound_mul_prod hWitness
    ((adjugate G).submatrix (subsetEmb n k I) (subsetEmb n k J))
    (fun a => (κ n.factorial * ((∏ r, α r) * ∏ c, β c)) * (β (subsetEmb n k I a))⁻¹)
    (fun b => (α (subsetEmb n k J b))⁻¹)
    (fun a => mul_nonneg hFactorialProdNonneg (inv_nonneg.mpr (hβ _).le))
    (fun b => inv_nonneg.mpr (hα _).le)
    (fun a b => by
      have := abs_adjugate_entry_le hWitness G α β hα hβ hG
        (subsetEmb n k I a) (subsetEmb n k J b)
      simp only [submatrix_apply]
      exact this.trans (le_of_eq (by ring)))
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  ring

theorem compound_smul {R : Type} [CommRing R] (k : ℕ) (c : R) (M : Matrix (Fin n) (Fin n) R) :
    compoundMatrix k (c • M) = c ^ k • compoundMatrix k M := by
  ext I J
  simp [compoundMatrix, Matrix.submatrix_smul, Fintype.card_fin]

theorem det_pow_smul_compound_adjugate (k : ℕ) (B X : Matrix (Fin n) (Fin n) A) :
    B.det ^ k • compoundMatrix k (adjugate X) =
      compoundMatrix k (adjugate (B * X)) * compoundMatrix k B := by
  rw [← (compound_matrix_action_laws A n k (adjugate (B * X)) B).1, adjugate_mul_distrib,
    Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, compound_smul]

theorem compound_mul_compound_adjugate (k : ℕ) (X : Matrix (Fin n) (Fin n) A) :
    compoundMatrix k X * compoundMatrix k (adjugate X) = X.det ^ k • (1 : Matrix _ _ A) := by
  rw [← (compound_matrix_action_laws A n k X (adjugate X)).1, mul_adjugate, compound_smul,
    (compound_matrix_action_laws A n k X X).2.1]

theorem compound_adjugate_mul_compound (k : ℕ) (X : Matrix (Fin n) (Fin n) A) :
    compoundMatrix k (adjugate X) * compoundMatrix k X = X.det ^ k • (1 : Matrix _ _ A) := by
  rw [← (compound_matrix_action_laws A n k (adjugate X) X).1, adjugate_mul, compound_smul,
    (compound_matrix_action_laws A n k X X).2.1]

theorem eq_zero_of_compound_mulVec_eq_zero {k : ℕ} {X : Matrix (Fin n) (Fin n) A}
    (hX : X.det ≠ 0) {y : Fin (n.choose k) → A} (hy : compoundMatrix k X *ᵥ y = 0) : y = 0 := by
  have h := congrArg (fun z => compoundMatrix k (adjugate X) *ᵥ z) hy
  simp only [Matrix.mulVec_mulVec, compound_adjugate_mul_compound, Matrix.mulVec_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hX)

theorem compound_mulVec_eq_frameMinorVector_dotProduct {R : ℕ} (L : Fin R → Fin n → A)
    (f : Fin n → Fin R) (k : ℕ) (ω : Fin (n.choose k) → A) (J : Fin (n.choose k)) :
    (compoundMatrix k (Matrix.of fun i j => L (f i) j) *ᵥ ω) J =
      (pluckerCoords fun a => L (f (subsetEmb n k J a))) ⬝ᵥ ω := by
  simp only [mulVec, dotProduct, compoundMatrix, pluckerCoords]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [← Matrix.det_transpose]
  rfl

def initialSubset (n k : ℕ) (hk : k ≤ n) : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hk)

theorem mem_initialSubset_iff {k : ℕ} {hk : k ≤ n} {i : Fin n} :
    i ∈ initialSubset n k hk ↔ i.val < k := by
  simp only [initialSubset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    exact ⟨⟨i.val, h⟩, Fin.ext (by simp)⟩

theorem card_initialSubset {k : ℕ} (hk : k ≤ n) : (initialSubset n k hk).card = k := by
  simp [initialSubset]

def initialSubsetIndex (n k : ℕ) (hk : k ≤ n) : Fin (n.choose k) :=
  subsetCardEquiv n k ⟨initialSubset n k hk, card_initialSubset hk⟩

theorem enumeration_subset_index {k : ℕ} (s : SubsetCard n k) :
    subsetEmb n k (subsetCardEquiv n k s) = s.1.orderEmbOfFin s.2 := by
  simp [subsetEmb]

theorem subset_enumeration_strictMono {k : ℕ} (I : Fin (n.choose k)) :
    StrictMono (subsetEmb n k I) :=
  (Finset.orderEmbOfFin _ _).strictMono

theorem enumeration_initialSubsetIndex {k : ℕ} (hk : k ≤ n) :
    subsetEmb n k (initialSubsetIndex n k hk) = Fin.castLE hk := by
  rw [initialSubsetIndex, enumeration_subset_index]
  exact (Finset.orderEmbOfFin_unique _ (fun a => mem_initialSubset_iff.mpr (by simp))
    (Fin.strictMono_castLE hk)).symm

theorem constant_family_injective {k : ℕ} {I J : Fin (n.choose k)}
    (h : subsetEmb n k I = subsetEmb n k J) : I = J := by
  have h1 : ((subsetCardEquiv n k).symm I).1 = ((subsetCardEquiv n k).symm J).1 := by
    have := congrArg Set.range h
    simp only [subsetEmb, Finset.range_orderEmbOfFin] at this
    exact_mod_cast this
  exact (subsetCardEquiv n k).symm.injective (Subtype.ext h1)

theorem val_le_val_of_strictMono {k m : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) (b : Fin k) :
    b.val ≤ (f b).val := by
  obtain ⟨b, hb⟩ := b
  induction b with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨j, by omega⟩ < f ⟨j + 1, hb⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    rw [Fin.lt_def] at h2
    simp only at h1 ⊢
    omega

theorem last_val_ge_of_ne_initialSubsetIndex {k : ℕ} (hk : k ≤ n) (hOneLeK7 : 1 ≤ k)
    {I : Fin (n.choose k)} (hI : I ≠ initialSubsetIndex n k hk) :
    k ≤ (subsetEmb n k I ⟨k - 1, by omega⟩).val := by
  by_contra hlt
  push Not at hlt
  apply hI
  apply constant_family_injective
  have hConstantFamilyMem : ∀ a, subsetEmb n k I a ∈ initialSubset n k hk := by
    intro a
    have hmono := (subset_enumeration_strictMono I).monotone (show a ≤ ⟨k - 1, by omega⟩ from
      Fin.le_def.mpr (by simp only; omega))
    rw [Fin.le_def] at hmono
    exact mem_initialSubset_iff.mpr (by omega)
  rw [Finset.orderEmbOfFin_unique (card_initialSubset hk) hConstantFamilyMem
    (subset_enumeration_strictMono I), initialSubsetIndex, enumeration_subset_index]

theorem pluckerCoords_initial_basis {k : ℕ} (hk : k ≤ n) :
    pluckerCoords (fun b : Fin k => (Pi.single (Fin.castLE hk b) (1 : A) : Fin n → A)) =
      Pi.single (initialSubsetIndex n k hk) 1 := by
  funext I
  by_cases hI : I = initialSubsetIndex n k hk
  · subst hI
    simp only [pluckerCoords, enumeration_initialSubsetIndex, Pi.single_eq_same]
    have : (Matrix.of fun a b : Fin k => (Pi.single (Fin.castLE hk b) (1 : A) : Fin n → A)
        (Fin.castLE hk a)) = 1 := by
      ext a b
      simp [Matrix.one_apply, Pi.single_apply, (Fin.castLE_injective hk).eq_iff]
    rw [this, Matrix.det_one]
  · rw [Pi.single_eq_of_ne hI]
    rcases Nat.eq_zero_or_pos k with rfl | hOneLeK7
    · exfalso
      apply hI
      apply Fin.ext
      have h1 := I.isLt
      have h2 := (initialSubsetIndex n 0 hk).isLt
      simp only [Nat.choose_zero_right] at h1 h2
      omega
    · refine Matrix.det_eq_zero_of_row_eq_zero ⟨k - 1, by omega⟩ fun b => ?_
      have hle := last_val_ge_of_ne_initialSubsetIndex hk hOneLeK7 hI
      have hLastNeCast : subsetEmb n k I ⟨k - 1, by omega⟩ ≠ Fin.castLE hk b := by
        intro h
        rw [h] at hle
        simp at hle
        omega
      simp [Pi.single_apply, hLastNeCast]

def signedMaximalMinors {M : ℕ} (u : Fin M → Fin (M + 1) → A) : Fin (M + 1) → A :=
  fun c => (-1) ^ (c : ℕ) * (Matrix.of fun i j => u i (c.succAbove j)).det

theorem dot_signed_minors_eq_cons_det {M : ℕ} (u : Fin M → Fin (M + 1) → A) (y : Fin (M + 1) → A) :
    y ⬝ᵥ signedMaximalMinors u = (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).det := by
  rw [Matrix.det_succ_row_zero, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).submatrix Fin.succ
      c.succAbove = Matrix.of fun i j => u i (c.succAbove j) := by
    ext i j
    simp
  simp only [signedMaximalMinors, Matrix.of_apply, Fin.cons_zero, this]
  ring

theorem row_dot_signed_minors_eq_zero {M : ℕ} (u : Fin M → Fin (M + 1) → A) (i : Fin M) :
    u i ⬝ᵥ signedMaximalMinors u = 0 := by
  rw [dot_signed_minors_eq_cons_det]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by ext j; simp)

theorem signed_maximal_minors_ne_zero {M : ℕ} {u : Fin M → Fin (M + 1) → A}
    (hu : LinearIndependent A u) : signedMaximalMinors u ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_finrank hu (by simp)
  intro h0
  have hDetNeZero : (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).det ≠ 0 := by
    have := (Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A))).mp hy
    exact ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero
  exact hDetNeZero (by rw [← dot_signed_minors_eq_cons_det, h0, dotProduct_zero])

theorem det_mem_subring_of_entries_mem (S : Subring A) {s : ℕ} (P : Matrix (Fin s) (Fin s) A)
    (hP : ∀ i j, P i j ∈ S) : P.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => hP _ _)

theorem exists_independent_hyperplane_rows {M : ℕ} {ι : Type} [Fintype ι]
    (φ : ι → Fin (M + 1) → A) (hG : Submodule.span A (Set.range φ) ≠ ⊤) :
    ∃ u : Fin M → Fin (M + 1) → A, (∀ i, (∃ j, u i = φ j) ∨ ∃ c, u i = Pi.single c 1) ∧
      LinearIndependent A u ∧ ∀ j, φ j ∈ Submodule.span A (Set.range u) := by
  classical
  obtain ⟨κ, a, ha, hSpanEq, hli⟩ := exists_linearIndependent' A φ
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let u0 : Fin (Fintype.card κ) → Fin (M + 1) → A := (φ ∘ a) ∘ e.symm
  have huIndependent : LinearIndependent A u0 := hli.comp _ e.symm.injective
  have huRange : Set.range u0 = Set.range (φ ∘ a) := e.symm.surjective.range_comp _
  have hm0 : Fintype.card κ ≤ M := by
    have h1 : Module.finrank A (Submodule.span A (Set.range u0)) = Fintype.card κ := by
      simpa using finrank_span_eq_card huIndependent
    have h2 : Module.finrank A (Submodule.span A (Set.range u0)) < M + 1 := by
      rw [huRange, hSpanEq]
      simpa using Submodule.finrank_lt hG
    omega
  have step : ∀ m, Fintype.card κ ≤ m → m ≤ M → ∃ u : Fin m → Fin (M + 1) → A,
      (∀ i, (∃ j, u i = φ j) ∨ ∃ c, u i = Pi.single c 1) ∧ LinearIndependent A u ∧
      ∀ j, φ j ∈ Submodule.span A (Set.range u) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      refine ⟨u0, fun i => Or.inl ⟨a (e.symm i), rfl⟩, huIndependent, fun j => ?_⟩
      rw [huRange, hSpanEq]
      exact Submodule.subset_span ⟨j, rfl⟩
    | succ m _ ih =>
      intro hmM
      obtain ⟨u, hu1, hu2, hu3⟩ := ih (by omega)
      obtain ⟨y, hy⟩ : ∃ c : Fin (M + 1), Pi.single c (1 : A) ∉ Submodule.span A (Set.range u) := by
        by_contra! h
        have htop : Submodule.span A (Set.range u) = ⊤ := by
          rw [eq_top_iff, ← (Pi.basisFun A (Fin (M + 1))).span_eq, Submodule.span_le]
          rintro _ ⟨c, rfl⟩
          simpa using h c
        have h1 := finrank_span_eq_card hu2
        rw [htop, finrank_top] at h1
        simp at h1
        omega
      refine ⟨Fin.cons (Pi.single y 1) u, fun i => ?_, linearIndependent_finCons.mpr ⟨hu2, hy⟩,
        fun j => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact Or.inr ⟨y, rfl⟩
        · simpa using hu1 i
      · rw [Fin.range_cons]
        exact Submodule.span_mono (Set.subset_insert _ _) (hu3 j)
  exact step M hm0 le_rfl

theorem exists_bounded_nonzero_annihilator {N : ℕ} (hN : 1 ≤ N) {ι : Type} [Fintype ι]
    (φ : ι → Fin N → A) (hG : Submodule.span A (Set.range φ) ≠ ⊤) :
    ∃ y : Fin N → A, y ≠ 0 ∧ (∀ j, φ j ⬝ᵥ y = 0) ∧
      (∀ S : Subring A, (∀ j l, φ j l ∈ S) → ∀ l, y l ∈ S) ∧
      (∀ (v : AbsoluteValue A ℝ) (κ : ℕ → ℝ), HasFiniteSumBound v κ → ∀ c : ℝ, 1 ≤ c →
        (∀ j l, v (φ j l) ≤ c) → ∀ l, v (y l) ≤ κ (N - 1).factorial * c ^ (N - 1)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_independent_hyperplane_rows φ hG
  refine ⟨signedMaximalMinors u, signed_maximal_minors_ne_zero hu2, fun j => ?_, fun S hS l => ?_,
    fun v κ hWitness c hc hφ l => ?_⟩
  · refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ signedMaximalMinors u = 0)
      ?_ ?_ ?_ ?_ (hu3 j)
    · rintro _ ⟨i, rfl⟩
      exact row_dot_signed_minors_eq_zero u i
    · simp
    · intro a b _ _ ha hb
      rw [add_dotProduct, ha, hb, add_zero]
    · intro t a _ ha
      rw [smul_dotProduct, ha, smul_zero]
  · have hTermBound3 : ∀ i m, u i m ∈ S := by
      intro i m
      rcases hu1 i with ⟨j, hj⟩ | ⟨c, hc⟩
      · rw [hj]
        exact hS j m
      · rw [hc]
        by_cases h : m = c
        · subst h
          simp [S.one_mem]
        · simp [h, S.zero_mem]
    exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
      (det_mem_subring_of_entries_mem S _ fun i j => hTermBound3 i _)
  · have hTermBound3 : ∀ i m, v (u i m) ≤ c * 1 := by
      intro i m
      rw [mul_one]
      rcases hu1 i with ⟨j, hj⟩ | ⟨c', hc'⟩
      · rw [hj]
        exact hφ j m
      · rw [hc']
        by_cases h : m = c'
        · subst h
          simp [hc]
        · simp only [Pi.single_apply, h, ite_false, map_zero]
          linarith
    have h := abs_det_le_factorial_bound_mul_prod hWitness
      (Matrix.of fun i j => u i (l.succAbove j)) (fun _ => c) (fun _ => 1)
      (fun _ => by linarith) (fun _ => zero_le_one) (fun i j => hTermBound3 i _)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at h
    simp only [signedMaximalMinors, map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow,
      one_mul, Nat.add_sub_cancel]
    exact h

end CompoundMatricesAndBoundedAnnihilators

/-! ## Local Norms and Height Product Bounds (`P.M76405`) -/

section LocalNormsAndHeightProductBounds

open Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M76405 · lines 13–270
omit [NumberField K] in
theorem infinite_norm_nonneg (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

theorem finite_norm_nonneg (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
theorem infinite_place_apply_le_infiniteNorm (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) :
    w (x i) ≤ infiniteNorm w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

theorem finite_place_apply_le_finiteNorm (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

theorem finite_mul_support_finiteNorm {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => finiteNorm v x).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v hWitness
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply hWitness
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (finite_place_apply_le_finiteNorm v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

theorem finite_place_le_one_of_is_integral4 (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) :
    v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha

theorem infinite_place_le_house2 (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)

theorem finiteNorm_le_one_of_integral (v : FinitePlace K) {x : Fin n → K}
    (hx : ∀ i, IsIntegral ℤ (x i)) : finiteNorm v x ≤ 1 :=
  Real.iSup_le (fun i => finite_place_le_one_of_is_integral4 v (hx i)) zero_le_one

theorem prod_pow_mult_le_pow_finrank {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem exists_common_finprod_support {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, finiteNorm v x) = ∏ v ∈ F, finiteNorm v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := finite_mul_support_finiteNorm hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v hWitness => by simp [hWitness], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v hWitness => by simp [hWitness]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v hWitness => by simp [hWitness]

open Classical in
theorem partial_norm_prod_le_scalar_height {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K}
    (hy : y ≠ 0) {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * infiniteNorm w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ finiteNorm v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * relativeLogHeight x) := by
  classical
  obtain ⟨F, hSubset18, hFProp, hProdEq11⟩ := exists_common_finprod_support hx hy B
  have hP := prod_abs_eq_one hy
  rw [hFProp, ← Finset.prod_sdiff hSubset18, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : relativeLogHeight x =
      ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) * ∏ w ∈ A, infiniteNorm w x ^ w.mult) *
        ((∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, finiteNorm v x) := by
    rw [relativeLogHeight, hProdEq11, Finset.prod_sdiff hSubset18,
      Finset.prod_sdiff (Finset.subset_univ A)]
  have hComplProdLe : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, finiteNorm v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
      (Finset.prod_nonneg fun v _ => finite_norm_nonneg v x)
  have hProdANonneg : 0 ≤ ∏ w ∈ A, w y ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have hProdCNonneg : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
        ∏ v ∈ F \ B, finiteNorm v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hComplProdLe hProdANonneg)
            (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg hProdCNonneg hX2) hProdANonneg)
      _ = _ := by ring
  calc (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x
      = ((∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
            ∏ v ∈ F \ B, finiteNorm v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring

omit [NumberField K] in
theorem infiniteNorm_singleton_one (w : InfinitePlace K) :
    infiniteNorm w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [infiniteNorm]

theorem finiteNorm_singleton_one (v : FinitePlace K) :
    finiteNorm v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [finiteNorm]

theorem height_singleton_one : relativeLogHeight (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [relativeLogHeight, infiniteNorm_singleton_one, finiteNorm_singleton_one]

open Classical in
theorem one_le_partial_prod_of_integral {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := partial_norm_prod_le_scalar_height (x := fun _ : Fin 1 => (1 : K))
    (fun h => one_ne_zero (congrFun h 0)) hz hc
    (fun w => by rw [infiniteNorm_singleton_one, mul_one]; exact hinf w)
    (fun v => by rw [finiteNorm_singleton_one]; exact finite_place_le_one_of_is_integral4 v hzi) A B
  simpa [infiniteNorm_singleton_one, finiteNorm_singleton_one, height_singleton_one] using h

theorem height_le_partial_prod_of_integral {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    relativeLogHeight x ≤ (∏ w, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x := by
  classical
  obtain ⟨F, hSubset18, -, hProdEq11⟩ := exists_common_finprod_support hx one_ne_zero B
  rw [relativeLogHeight, hProdEq11, ← Finset.prod_sdiff hSubset18]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
  calc (∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, finiteNorm v x ≤ 1 * ∏ v ∈ B, finiteNorm v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => finite_norm_nonneg v x)
          fun v _ => finiteNorm_le_one_of_integral v hxi)
          (Finset.prod_nonneg fun v _ => finite_norm_nonneg v x)
    _ = _ := one_mul _

omit [NumberField K] in
theorem weighted_wedge_coordinate_bound {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ}
    (hWitness : HasFiniteSumBound v κ) (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K)
    (f : Fin n → Fin R) (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K)
    (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j) {c : ℝ}
    (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : pluckerCoords (prefixVectors x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R,
      frameMinorVector L J ⬝ᵥ pluckerCoords (prefixVectors x k hk) = 0 →
      frameMinorVector L J ⬝ᵥ y = 0)
    (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      frameMinorVector L (fun a => f (subsetEmb n k J a)) ⬝ᵥ
          pluckerCoords (prefixVectors x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((compoundMatrix k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (frameMinorVector L (fun a => f (subsetEmb n k J a)) ⬝ᵥ
            pluckerCoords (prefixVectors x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (subsetEmb n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with hBDef
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hLiftEq
  set ω := pluckerCoords (prefixVectors x k hk) with hExpDef
  set Y := ⨆ l, v (y l) with hYDef
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have hYBound : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [hBDef, hLiftEq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, frameMinorVector L (fun a => f (subsetEmb n k J a)) ⬝ᵥ ω =
      (compoundMatrix k B *ᵥ ω) J :=
    fun J => (compound_mulVec_eq_frameMinorVector_dotProduct L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (subsetEmb n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have hProdPos : ∀ J : Fin (n.choose k), 0 < ∏ b, β (subsetEmb n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have hFilterEq :
      (Finset.univ.filter fun J : Fin (n.choose k) => (compoundMatrix k B *ᵥ ω) J ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (eq_zero_of_compound_mulVec_eq_zero hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, hJMin⟩ :=
    Finset.exists_min_image _ (fun J => ∏ b, α (subsetEmb n k J b)) hFilterEq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ hJMin
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((compoundMatrix k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [compound_mulVec_eq_frameMinorVector_dotProduct, dotProduct]
    have h := hWitness (Fin (n.choose k))
      (fun I' => frameMinorVector L (fun a => f (subsetEmb n k J a)) I' * y I')
      ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (hYBound I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := abs_det_le_factorial_bound_mul_prod hWitness
          (Matrix.of fun a b => L (f (subsetEmb n k J b)) (subsetEmb n k I' a))
          (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => zero_le_one)
          (fun a b => by simpa using hL _ _)
        simpa [frameMinorVector, pluckerCoords] using this)
    simpa [frameMinorVector, Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have hENonneg : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set boundConst := (κ k.factorial * E ^ k *
    ((∏ a, β (subsetEmb n k I a))⁻¹ * (∏ b, α (subsetEmb n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with hT0
  have hBoundNonneg : 0 ≤ boundConst :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hENonneg _))
      (mul_nonneg (inv_nonneg.mpr (hProdPos I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have hTermLe : ∀ J, v (compoundMatrix k (adjugate (B * X)) I J * (compoundMatrix k B *ᵥ y) J) ≤
      boundConst := by
    intro J
    by_cases hIndexJ : (compoundMatrix k B *ᵥ ω) J = 0
    · have h0 : (compoundMatrix k B *ᵥ y) J = 0 := by
        rw [compound_mulVec_eq_frameMinorVector_dotProduct]
        exact hy _ (by rw [hθ]; exact hIndexJ)
      rw [h0, mul_zero, map_zero]
      exact hBoundNonneg
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hENonneg _))
          (mul_nonneg (inv_nonneg.mpr (hProdPos I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (abs_compound_adjugate_entry_le hWitness hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (hProdPos I).le)) (mul_nonneg (hκ _) (pow_nonneg hENonneg _))
      exact inv_anti₀ (hPα J₀) (hJMin J hIndexJ)
  have hδ : B.det ^ k * (compoundMatrix k (adjugate X) *ᵥ y) I =
      ∑ J, compoundMatrix k (adjugate (B * X)) I J * (compoundMatrix k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (det_pow_smul_compound_adjugate k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (compoundMatrix k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * boundConst := by
    rw [hδ]
    simpa [Fintype.card_fin] using hWitness (Fin (n.choose k)) _ boundConst hBoundNonneg hTermLe
  have hMinorLe : v ((compoundMatrix k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (subsetEmb n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [hExpDef, ← (compound_matrix_action_laws K n k B B).2.2 (prefixVectors x k hk)]
    exact abs_det_le_factorial_bound_mul_prod hWitness _ (fun a => α (subsetEmb n k J₀ a))
      (fun b => β (Fin.castLE hk b)) (fun _ => (hα _).le) (fun _ => (hβ _).le)
      (fun a b => by simpa [prefixVectors] using hG _ _)
  have hAlphaNe := (hPα J₀).ne'
  have hBetaNe := (hProdPos I).ne'
  calc v B.det ^ k * v ((compoundMatrix k (adjugate X) *ᵥ y) I) *
        v (frameMinorVector L (fun a => f (subsetEmb n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (compoundMatrix k (adjugate X) *ᵥ y) I) * v ((compoundMatrix k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * boundConst) *
        (κ k.factorial * ((∏ a, α (subsetEmb n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum hMinorLe (v.nonneg _) (mul_nonneg (hκ _) hBoundNonneg)
    _ = _ := by
        rw [hT0, hE]
        field_simp
        ring

end LocalNormsAndHeightProductBounds

/-! ## Filtration Product and Logarithmic Bounds (`P.M23981`) -/

section FiltrationProductAndLogarithmicBounds

open Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M23981 · lines 13–256
omit [NumberField K] in
theorem mem_iff_dot_product_vanishing {R k : ℕ} {L : Fin R → Fin n → K}
    {om omega2 : Fin (n.choose k) → K} :
    omega2 ∈ orthFrameMinorSubmodule L om ↔
      ∀ J : Fin k → Fin R, frameMinorVector L J ⬝ᵥ om = 0 → frameMinorVector L J ⬝ᵥ omega2 = 0 :=
  Iff.rfl

theorem place_product_le_of_fiber_bounds {G : Type} [Fintype G] [DecidableEq G]
    (infIndex : InfinitePlace K → G) (T : Finset (FinitePlace K)) (finIndex : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (qFactor v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => infIndex w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => finIndex v = γ), qFactor v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => infIndex w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => finIndex v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ qFactor v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, qFactor v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, qFactor v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => infIndex w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => finIndex v = γ), qFactor v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => infIndex w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => finIndex v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]

theorem initial_prod_gap_le_of_noninitial {k : ℕ} {lam : Fin n → ℝ} (hLamPos6 : ∀ j, 0 < lam j)
    (hmono : Monotone lam) (hk : k < n) (hOneLeK7 : 1 ≤ k) {I : Fin (n.choose k)}
    (hI : I ≠ initialSubsetIndex n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (subsetEmb n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (subsetEmb n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (subsetEmb n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (hLamPos6 _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using val_le_val_of_strictMono (subset_enumeration_strictMono I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (subsetEmb n k I last) :=
    hmono (Fin.le_def.mpr (last_val_ge_of_ne_initialSubsetIndex hk.le hOneLeK7 hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (subsetEmb n k I b)) *
            lam (subsetEmb n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hLamPos6 _).le
          (Finset.prod_nonneg fun b _ => (hLamPos6 _).le)) (hLamPos6 _).le
    _ = _ := by ring

theorem log_choose_le_self (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _

theorem log_factorial_le_mul_log (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)

theorem log_factorial_le_square (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (log_factorial_le_mul_log m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))

theorem place_product_le_of_local_bounds {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (hq3Nonneg : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have hNonneg : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (hq3Nonneg v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => hNonneg v) hQ) (Finset.prod_nonneg fun v _ => hNonneg v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)

theorem log_bound_of_product_estimates {k d R₁ R₂ : ℕ}
    {relHeight auxHeight Θ Δ D scaleA scaleB ρ baseVal M c₂ scaleC betaBase : ℝ}
    (hHeightPos5 : 0 < relHeight) (hBetaPos4 : 0 < betaBase) (hDeltaPos6 : 0 < scaleA)
    (hLamPos5 : 0 < scaleB) (hRhoNonneg4 : 0 ≤ ρ) (hBaseNonneg : 0 ≤ baseVal)
    (hMPos8 : 0 < M) (hc₂ : 0 < c₂) (hDenPos5 : 0 < scaleC) (hThetaNonneg5 : 0 ≤ Θ) (_hD0 : 0 ≤ D)
    (hrel : relHeight ≤ auxHeight) (hΘ : auxHeight ≤ Θ * (c₂ ^ d * relHeight) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (scaleC ^ d) ^ R₂)
    (hProdLe7 : D ^ k * Δ * Θ ≤ scaleA ^ d * scaleB ^ d * ρ ^ d * baseVal ^ k)
    (hM : baseVal ≤ M) (hρ : ρ * betaBase ≤ 1) :
    Real.log relHeight + d * Real.log betaBase ≤
      d * Real.log scaleA + d * Real.log scaleB + k * Real.log M +
        R₁ * (d * Real.log c₂ + Real.log relHeight) + k * (R₂ * (d * Real.log scaleC)) := by
  have hq₁ : 0 < (c₂ ^ d * relHeight) ^ R₁ := by positivity
  have hq₂ : 0 < (scaleC ^ d) ^ R₂ := by positivity
  have h1 : relHeight ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * relHeight) ^ R₁ * ((scaleC ^ d) ^ R₂) ^ k := by
    have hOneLe : (1 : ℝ) ≤ Δ * (D * (scaleC ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc relHeight ≤ Θ * (c₂ ^ d * relHeight) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * relHeight) ^ R₁ * (Δ * (D * (scaleC ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg hThetaNonneg5 hq₁.le) hOneLe
      _ = _ := by ring
  have h2 : relHeight ≤ (scaleA ^ d * scaleB ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relHeight) ^ R₁ *
      ((scaleC ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hProdLe7.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBaseNonneg hM k) (by positivity)
  have h3 : relHeight * betaBase ^ d ≤
      scaleA ^ d * scaleB ^ d * M ^ k * (c₂ ^ d * relHeight) ^ R₁ * ((scaleC ^ d) ^ R₂) ^ k := by
    calc relHeight * betaBase ^ d ≤ (scaleA ^ d * scaleB ^ d * ρ ^ d * M ^ k) *
          (c₂ ^ d * relHeight) ^ R₁ * ((scaleC ^ d) ^ R₂) ^ k * betaBase ^ d :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (scaleA ^ d * scaleB ^ d * M ^ k * (c₂ ^ d * relHeight) ^ R₁ * ((scaleC ^ d) ^ R₂) ^ k) *
          (ρ * betaBase) ^ d := by ring
      _ ≤ (scaleA ^ d * scaleB ^ d * M ^ k * (c₂ ^ d * relHeight) ^ R₁ * ((scaleC ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg hRhoNonneg4 hBetaPos4.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : relHeight ≠ 0) (by positivity : betaBase ^ d ≠ 0),
    Real.log_mul (by positivity : scaleA ^ d * scaleB ^ d * M ^ k * (c₂ ^ d * relHeight) ^ R₁ ≠ 0)
      (by positivity : ((scaleC ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : scaleA ^ d * scaleB ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * relHeight) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : scaleA ^ d * scaleB ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : scaleA ^ d ≠ 0) (by positivity : scaleB ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : relHeight ≠ 0), Real.log_pow] at h4
  linarith

theorem filtration_log_terms_le {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hFactPos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hFactSubPos : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hLogChoose : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have hLogFact : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, hLogChoose, hLogFact]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := log_choose_le_self n k
  have hLogChooseNonneg : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have hLogFactLe : Real.log n.factorial ≤ (n : ℝ) ^ 2 := log_factorial_le_square n
  have hLogFactNonneg : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans hLogFactLe
  have hLogKFactNonneg : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have hChooseLe : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have hLogChooseLe : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have hLogFactChooseLe : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (log_factorial_le_mul_log _).trans
      (mul_le_mul hChooseLe hLogChooseLe (Real.log_natCast_nonneg _) (by linarith))
  have hKLeN : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hRPowLe : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hKLogFactLe : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 :=
    mul_le_mul hKLeN hLogFactLe hLogFactNonneg ha0
  have hKH1Le : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right hKLeN hh₁
  have hTerm : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul hChooseLe (add_le_add f2 hKH1Le)
      (add_nonneg hLogKFactNonneg (mul_nonneg hKNonneg hh₁)) (by linarith)
  have hRTerm : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul hRPowLe (add_le_add (add_le_add f1 f2) hKH1Le)
      (add_nonneg (add_nonneg hLogChooseNonneg hLogKFactNonneg) (mul_nonneg hKNonneg hh₁)) (by linarith)
  have hKRTerm : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul hKLeN (mul_le_mul_of_nonneg_left (add_le_add hLogFactLe le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg hLogFactNonneg (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy hyLe hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr hyLe hy (by linarith)) hza hz (by positivity)
  have hNLeCube : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have hNSqLeCube : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have hNCubeLe : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one hOneLeTwoPow ha0 hNLeCube
  have hKeySq := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one hOneLeTwoPow
    (by positivity) hNSqLeCube
  have hKeyCube := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one hOneLeTwoPow
    (by positivity) hNCubeLe
  have hKeyLin := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 hNLeCube
  have hKeyTwoSq := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) hNSqLeCube
  have hKeyRLin := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one hOneLeTwoPow ha0
    hNLeCube
  have hKeyRSq := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one
    hOneLeTwoPow (by positivity) hNSqLeCube
  have hKeyRCube := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one
    hOneLeTwoPow (by positivity) hNCubeLe
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have hMulH1 := mul_le_mul_of_nonneg_right hKeyLin hh₁
  have hKeyMul := mul_le_mul_of_nonneg_right hKeyRLin hh₁
  have hPowMul := mul_le_mul_of_nonneg_right hKeyRSq hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hPH1Nonneg : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, hPH1Nonneg, hm1, hMulH1, hKeyMul, hPowMul, m1, hKeySq, hKeyCube, hKeyLin, hKeyTwoSq,
    hKeyRLin, hKeyRSq, hKeyRCube, hKLogFactLe, hKH1Le, hTerm, hRTerm, hKRTerm, hLogFactChooseLe]

end FiltrationProductAndLogarithmicBounds

/-! ## Filtration Exponential Product Formula (`P.M66031`) -/

section FiltrationExponentialProductFormula

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M66031 · lines 12–34
private theorem finite_place_norm_pos (v : FinitePlace K) : 0 < finitePlaceNorm v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  unfold finitePlaceNorm
  exact_mod_cast Nat.pos_of_ne_zero h0

theorem exp_filtration_eq_place_product {n R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
    (fF : FinitePlace K → Fin n → Fin R) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) :
    Real.exp (adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b) =
      (∏ w, (∏ i, Real.exp (b w i)) ^ w.mult) *
        ∏ v ∈ T, ∏ i, finitePlaceNorm v ^ (-(a v i : ℤ)) := by
  show Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finitePlaceNorm v)) = _
  rw [Real.exp_sub, Real.exp_sum, Real.exp_sum, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sum]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (finite_place_norm_pos v), zpow_neg, zpow_natCast]

end FiltrationExponentialProductFormula

/-! ## Integral Spans and Local Elimination (`P.M18636`) -/

section IntegralSpansAndLocalElimination

open Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M18636 · lines 13–288
def integralPrefixSpan (x : Fin n → Fin n → K) (k : ℕ) : Set (Fin n → K) :=
  {z | ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧
    (∀ i : Fin n, k ≤ i.val → t i = 0) ∧ z = ∑ i, t i • x i}

omit [NumberField K] in
theorem zero_mem_integralPrefixSpan (x : Fin n → Fin n → K) (k : ℕ) :
    (0 : Fin n → K) ∈ integralPrefixSpan x k :=
  ⟨0, fun _ => isIntegral_zero, fun _ _ => rfl, by simp⟩

omit [NumberField K] in
theorem add_mem_integralPrefixSpan {x : Fin n → Fin n → K} {k : ℕ} {y z : Fin n → K}
    (hy : y ∈ integralPrefixSpan x k) (hz : z ∈ integralPrefixSpan x k) :
    y + z ∈ integralPrefixSpan x k := by
  obtain ⟨t, ht, htZeroOn, rfl⟩ := hy
  obtain ⟨u, hu, hu0, rfl⟩ := hz
  refine ⟨t + u, fun i => (ht i).add (hu i), fun i hi => by simp [htZeroOn i hi, hu0 i hi], ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

omit [NumberField K] in
theorem smul_mem_integralPrefixSpan {x : Fin n → Fin n → K} {k : ℕ} {c : K} (hc : IsIntegral ℤ c)
    {z : Fin n → K} (hz : z ∈ integralPrefixSpan x k) : c • z ∈ integralPrefixSpan x k := by
  obtain ⟨t, ht, htZeroOn, rfl⟩ := hz
  refine ⟨c • t, fun i => hc.mul (ht i), fun i hi => by simp [htZeroOn i hi], ?_⟩
  simp [Finset.smul_sum, smul_smul]

omit [NumberField K] in
theorem sum_mem_integralPrefixSpan {x : Fin n → Fin n → K} {k : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ integralPrefixSpan x k) :
    ∑ i ∈ s, f i ∈ integralPrefixSpan x k :=
  Finset.sum_induction f (· ∈ integralPrefixSpan x k) (fun _ _ => add_mem_integralPrefixSpan)
    (zero_mem_integralPrefixSpan x k) h

omit [NumberField K] in
theorem integralPrefixSpan_mono {x : Fin n → Fin n → K} {k k' : ℕ} (h : k ≤ k') :
    integralPrefixSpan x k ⊆ integralPrefixSpan x k' := by
  rintro z ⟨t, ht, htZeroOn, rfl⟩
  exact ⟨t, ht, fun i hi => htZeroOn i (h.trans hi), rfl⟩

omit [NumberField K] in
theorem self_mem_integralPrefixSpan_succ (x : Fin n → Fin n → K) (l : Fin n) :
    x l ∈ integralPrefixSpan x (l.val + 1) := by
  refine ⟨Pi.single l 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = l
    · subst h; simpa using isIntegral_one
    · simpa [Pi.single_apply, h] using isIntegral_zero
  · have : i ≠ l := by rintro rfl; omega
    simp [this]
  · simp [Pi.single_apply, ite_smul]

theorem finite_place_nonneg (v : FinitePlace K) (c : K) : 0 ≤ v c := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]; exact norm_nonneg _

theorem finite_place_le_one_of_is_integral (v : FinitePlace K) {c : K} (hc : IsIntegral ℤ c) :
    v c ≤ 1 := by
  obtain ⟨r, rfl⟩ : ∃ r : 𝓞 K, (r : K) = c := ⟨⟨c, hc⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K v.maximalIdeal r

theorem zero_mem_adelicLattice (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ) :
    (0 : Fin n → K) ∈ adelicLattice A a := by
  refine ⟨fun _ => isIntegral_zero, fun v _ i => ?_⟩
  simp only [mulVec_zero, Pi.zero_apply, map_zero]
  exact zpow_nonneg (Nat.cast_nonneg _) _

theorem add_mem_adelicLattice {A : AdelicFrame K n} {a : FinitePlace K → Fin n → ℕ}
    {y z : Fin n → K} (hy : y ∈ adelicLattice A a) (hz : z ∈ adelicLattice A a) :
    y + z ∈ adelicLattice A a := by
  refine ⟨fun j => (hy.1 j).add (hz.1 j), fun v hv i => ?_⟩
  rw [mulVec_add, Pi.add_apply]
  exact (FinitePlace.add_le v _ _).trans (max_le (hy.2 v hv i) (hz.2 v hv i))

theorem smul_mem_adelicLattice {A : AdelicFrame K n} {a : FinitePlace K → Fin n → ℕ} {c : K}
    (hc : IsIntegral ℤ c) {z : Fin n → K} (hz : z ∈ adelicLattice A a) :
    c • z ∈ adelicLattice A a := by
  refine ⟨fun j => hc.mul (hz.1 j), fun v hv i => ?_⟩
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  calc v c * v ((A.fin v *ᵥ z) i) ≤ 1 * v ((A.fin v *ᵥ z) i) :=
        mul_le_mul_of_nonneg_right (finite_place_le_one_of_is_integral v hc)
          (finite_place_nonneg v _)
    _ ≤ _ := by rw [one_mul]; exact hz.2 v hv i

theorem sum_mem_adelicLattice {A : AdelicFrame K n} {a : FinitePlace K → Fin n → ℕ} {ι : Type}
    (s : Finset ι) (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ adelicLattice A a) :
    ∑ i ∈ s, f i ∈ adelicLattice A a :=
  Finset.sum_induction f (· ∈ adelicLattice A a) (fun _ _ => add_mem_adelicLattice)
    (zero_mem_adelicLattice A a) h

def complexPrefixSpan (X : Fin n → Fin n → ℂ) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (X '' {i | i.val < k})

theorem complexPrefixSpan_mono (X : Fin n → Fin n → ℂ) {k k' : ℕ} (h : k ≤ k') :
    complexPrefixSpan X k ≤ complexPrefixSpan X k' :=
  Submodule.span_mono (Set.image_mono fun i (hi : i.val < k) => lt_of_lt_of_le hi h)

theorem self_mem_complexPrefixSpan_succ (X : Fin n → Fin n → ℂ) (l : Fin n) :
    X l ∈ complexPrefixSpan X (l.val + 1) :=
  Submodule.subset_span ⟨l, Nat.lt_succ_self _, rfl⟩

theorem sum_smul_mem_complexPrefixSpan (X : Fin n → Fin n → ℂ) {k : ℕ} (c : Fin n → ℂ)
    (hc : ∀ i : Fin n, k ≤ i.val → c i = 0) : ∑ i, c i • X i ∈ complexPrefixSpan X k := by
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : i.val < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
  · rw [hc i (not_lt.mp h), zero_smul]; exact Submodule.zero_mem _

theorem exists_coeffs_of_mem_complexPrefixSpan {X : Fin n → Fin n → ℂ} {k : ℕ} {u : Fin n → ℂ}
    (hu : u ∈ complexPrefixSpan X k) :
    ∃ c : Fin n → ℂ, (∀ i : Fin n, k ≤ i.val → c i = 0) ∧ u = ∑ i, c i • X i := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hu
  refine ⟨l, fun i hi => (Finsupp.mem_supported' ℂ l).mp hl i (by simp; omega), ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]

theorem prefixSpan_le_of_triangular_change (X Y : Fin n → Fin n → ℂ)
    (h : ∀ l : Fin n, Y l - X l ∈ complexPrefixSpan X l.val) (k : ℕ) :
    complexPrefixSpan X k ≤ complexPrefixSpan Y k := by
  have key : ∀ m, ∀ l : Fin n, l.val = m → X l ∈ complexPrefixSpan Y (l.val + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro l hl
      have hsub : complexPrefixSpan X l.val ≤ complexPrefixSpan Y (l.val + 1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        have hi' : i.val < l.val := hi
        exact complexPrefixSpan_mono Y (by omega) (ih i.val (by omega) i rfl)
      have hXY : X l = Y l - (Y l - X l) := by abel
      rw [hXY]
      exact Submodule.sub_mem _ (self_mem_complexPrefixSpan_succ Y l) (hsub (h l))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i.val < k := hi
  exact complexPrefixSpan_mono Y (by omega) (key _ i rfl)

def weightedEmbeddingMatrix (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => (Real.exp (-b w i) : ℂ)) * (A.inf w).map w.embedding

def embedVector (w : InfinitePlace K) (z : Fin n → K) : Fin n → ℂ := fun k => w.embedding (z k)

theorem norm_weighted_mulVec_apply (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ‖(weightedEmbeddingMatrix A b w *ᵥ embedVector w z) i‖ = Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) := by
  have hz : embedVector w z = w.embedding ∘ z := rfl
  rw [weightedEmbeddingMatrix, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, hz, ← RingHom.map_mulVec,
    InfinitePlace.norm_embedding_eq]

theorem embedVector_add (w : InfinitePlace K) (y z : Fin n → K) :
    embedVector w (y + z) = embedVector w y + embedVector w z := by
  funext k; simp [embedVector]

theorem embedVector_sub (w : InfinitePlace K) (y z : Fin n → K) :
    embedVector w (y - z) = embedVector w y - embedVector w z := by
  funext k; simp [embedVector]

theorem embedVector_sum_smul (w : InfinitePlace K) (t : Fin n → K) (x : Fin n → Fin n → K) :
    embedVector w (∑ i, t i • x i) = ∑ i, w.embedding (t i) • embedVector w (x i) := by
  funext k; simp [embedVector, Finset.sum_apply, map_sum]

omit [NumberField K] in
theorem embedding_im_zero_of_isReal {w : InfinitePlace K} (hw : w.IsReal) (c : K) :
    (w.embedding c).im = 0 := by
  rw [← InfinitePlace.embedding_of_isReal_apply hw]; exact Complex.ofReal_im _

theorem scaled_matrix_im_zero_of_isReal (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    {w : InfinitePlace K} (hw : w.IsReal) (r k : Fin n) :
    (weightedEmbeddingMatrix A b w r k).im = 0 := by
  rw [weightedEmbeddingMatrix, diagonal_mul, Matrix.map_apply, Complex.mul_im, Complex.ofReal_im,
    embedding_im_zero_of_isReal hw]
  simp

theorem scaled_matrix_isUnit (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (hA : IsUnit (A.inf w)) : IsUnit (weightedEmbeddingMatrix A b w) := by
  refine IsUnit.mul ?_ (hA.map w.embedding.mapMatrix)
  rw [isUnit_diagonal]
  exact isUnit_iff_exists_inv.mpr
    ⟨fun i => (Real.exp (-b w i) : ℂ)⁻¹, funext fun i =>
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')⟩

omit [NumberField K] in
theorem linearIndependent_embedVector {x : Fin n → Fin n → K} (hx : LinearIndependent K x)
    (w : InfinitePlace K) : LinearIndependent ℂ fun l => embedVector w (x l) := by
  have h1 : IsUnit (Matrix.of x) := Matrix.linearIndependent_rows_iff_isUnit.mp hx
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr (h1.map w.embedding.mapMatrix)

def PermutedCoordinateBound (M : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → Fin n → ℂ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
    ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • X i) (π j)‖ ≤
      2 ^ (j.val - k) *
        ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • X l) (π i)‖ else 0

theorem PermutedCoordinateBound.bound_of_mem_prefixSpan {M : Matrix (Fin n) (Fin n) ℂ}
    {X : Fin n → Fin n → ℂ} {π : Equiv.Perm (Fin n)} (h : PermutedCoordinateBound M X π)
    {k : ℕ} {u : Fin n → ℂ} (hu : u ∈ complexPrefixSpan X k) (j : Fin n) (hj : k ≤ j.val) :
    ‖(M *ᵥ u) (π j)‖ ≤
      2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ u) (π i)‖ else 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_coeffs_of_mem_complexPrefixSpan hu
  exact h k c hc j hj

theorem exists_bounded_triangular_correction {M : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (hM : IsUnit M) (hX : LinearIndependent ℂ X)
    (hπ : PermutedCoordinateBound M X π) (J : Fin n) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ r, ‖(M *ᵥ X J) r‖ ≤ μ) :
    ∃ u ∈ complexPrefixSpan X J.val, (∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0) ∧
      ∀ i : Fin n, ‖(M *ᵥ (X J + u)) (π i)‖ ≤ (1 + 2 ^ n * n) * μ := by
  have hj : J.val ≤ n := J.isLt.le
  let e : Fin J.val → Fin n := Fin.castLE hj
  let Q : Matrix (Fin J.val) (Fin J.val) ℂ := fun i l => (M *ᵥ X (e l)) (π (e i))
  have hQ : ∀ (c : Fin J.val → ℂ) (i : Fin J.val),
      (Q *ᵥ c) i = (M *ᵥ ∑ l, c l • X (e l)) (π (e i)) := by
    intro c i
    show ∑ l, Q i l * c l = _
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hmem : ∀ c : Fin J.val → ℂ, ∑ l, c l • X (e l) ∈ complexPrefixSpan X J.val := fun c =>
    Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e l, l.isLt, rfl⟩)
  have hz : ∀ c : Fin J.val → ℂ, Q *ᵥ c = 0 → c = 0 := by
    intro c hc
    set u := ∑ l, c l • X (e l)
    have h0 : ∀ i : Fin n, i.val < J.val → (M *ᵥ u) (π i) = 0 := by
      intro i hi
      have hIndexEq11 : e ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hIndexEq11, ← hQ, hc, Pi.zero_apply]
    have h1 : ∀ i : Fin n, (M *ᵥ u) (π i) = 0 := by
      intro i
      by_cases hi : i.val < J.val
      · exact h0 i hi
      · have hle := hπ.bound_of_mem_prefixSpan (hmem c) i (not_lt.mp hi)
        have hs : (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) = 0 :=
          Finset.sum_eq_zero fun i' _ => by by_cases h : i'.val < J.val <;> simp [h, h0]
        rw [hs, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
    have h2 : M *ᵥ u = 0 := by
      funext r
      rw [← π.apply_symm_apply r]
      exact h1 _
    have h3 : u = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hM) (by rw [h2, mulVec_zero])
    funext i
    exact Fintype.linearIndependent_iff.mp (hX.comp e (Fin.castLE_injective hj)) c h3 i
  have hinj : Function.Injective Q.mulVec := fun c c' h =>
    sub_eq_zero.mp (hz _ (by rw [mulVec_sub, h, sub_self]))
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)) (fun i => -(M *ᵥ X J) (π (e i)))
  set u := ∑ l, c l • X (e l)
  have hEntryZero : ∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0 := by
    intro i hi
    have hIndexEq11 : e ⟨i.val, hi⟩ = i := Fin.ext rfl
    have h := congr_fun hc ⟨i.val, hi⟩
    rw [hQ, hIndexEq11] at h
    rw [mulVec_add, Pi.add_apply, h, add_neg_cancel]
  refine ⟨u, hmem c, hEntryZero, fun i => ?_⟩
  have hC : 0 ≤ (1 + 2 ^ n * n : ℝ) * μ := by positivity
  by_cases hi : i.val < J.val
  · rw [hEntryZero i hi, norm_zero]; exact hC
  have hs :
      (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) ≤ n * μ := by
    calc (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0)
        ≤ ∑ _i' : Fin n, μ := by
          refine Finset.sum_le_sum fun i' _ => ?_
          split_ifs with h
          · have h' := hEntryZero i' h
            rw [mulVec_add, Pi.add_apply, add_eq_zero_iff_neg_eq] at h'
            rw [← h', norm_neg]; exact hμ _
          · exact hμ0
      _ = n * μ := by simp
  have hp : (2 : ℝ) ^ (i.val - J.val) ≤ 2 ^ n :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hu' := hπ.bound_of_mem_prefixSpan (hmem c) i (not_lt.mp hi)
  rw [mulVec_add, Pi.add_apply]
  calc ‖(M *ᵥ X J) (π i) + (M *ᵥ u) (π i)‖ ≤ μ + 2 ^ n * (n * μ) := by
        refine (norm_add_le _ _).trans (add_le_add (hμ _) (hu'.trans ?_))
        exact mul_le_mul hp hs (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp)
          (by positivity)
    _ = (1 + 2 ^ n * n) * μ := by ring

theorem mulVec_sum_real_parts {M : Matrix (Fin n) (Fin n) ℂ} {Y : Fin n → ℂ}
    {V : Fin n → Fin n → ℂ} (τ : Fin n → ℂ) (hM : ∀ r k, (M r k).im = 0)
    (hY : ∀ k, (Y k).im = 0) (hV : ∀ l k, (V l k).im = 0) (r : Fin n) :
    (M *ᵥ (Y + ∑ l, ((τ l).re : ℂ) • V l)) r =
      (((M *ᵥ (Y + ∑ l, τ l • V l)) r).re : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Complex.mul_re, Complex.mul_im, hM, hY,
      hV, Complex.re_sum, Complex.im_sum]

end IntegralSpansAndLocalElimination

end EffectiveSubspaceReading.BranchB1
