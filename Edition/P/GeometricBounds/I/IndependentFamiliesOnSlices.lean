/- Reading edition
Filters linear combinations by divisibility along a slice and groups vanishing orders to
produce independent restricted families with weighted norm bounds and a total dimension
estimate.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Normalization2.Slices.IndependentWeightedSectionsOnCover.Bounded3
open Hyperbolic2 (ComplexVec normSq2)

private theorem holomorphic_add {n : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n} {f g : X → ℂ} (hf : U.IsRegularAlong f)
    (hg : U.IsRegularAlong g) : U.IsRegularAlong (fun x => f x + g x) :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private theorem holomorphic_mul {n : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n} {f g : X → ℂ} (hf : U.IsRegularAlong f)
    (hg : U.IsRegularAlong g) : U.IsRegularAlong (fun x => f x * g x) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private theorem holomorphic_const {n : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n} (t : ℂ) :
    U.IsRegularAlong (fun _ => t) :=
  fun _ _ _ => differentiableOn_const t

private theorem holomorphic_finset_sum2 {n : ℕ} {X ι : Type} [TopologicalSpace X] {U : BranchedDomain X n} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, U.IsRegularAlong (f i)) : U.IsRegularAlong (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holomorphic_const (U := U) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact holomorphic_add (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem holomorphic_triple_form {n : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X (n + 1)} (a : ComplexVec (n + 1)) :
    U.IsRegularAlong (U.linearForm9 a) := by
  intro O σ hσ
  have hd : Differentiable ℂ (fun ξ : ComplexVec (n + 1) => ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) := by
    fun_prop
  refine hd.differentiableOn.congr fun ξ hξ => ?_
  simp only [Function.comp, BranchedDomain.linearForm9, (hσ.2.2 ξ hξ).2]

private def linearCombination4 {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) : ℂ := ∑ i, c i * W i x

private theorem holomorphic_linear_combination {n r : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.IsRegularAlong (W i)) (c : Fin r → ℂ) : U.IsRegularAlong (linearCombination4 W c) :=
  holomorphic_finset_sum2 Finset.univ fun i _ => holomorphic_mul (holomorphic_const (c i)) (hW i)

private theorem linear_combination_sum_smul {X ι : Type} {r : ℕ} (W : Fin r → X → ℂ) (s : Finset ι) (t : ι → ℂ)
    (v : ι → Fin r → ℂ) (x : X) : linearCombination4 W (∑ j ∈ s, t j • v j) x = ∑ j ∈ s, t j * linearCombination4 W (v j) x := by
  simp only [linearCombination4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem linear_combination_norm_sq_le {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) :
    ‖linearCombination4 W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * exists_lattice_matrix_factorization W x := by
  have h1 : ‖linearCombination4 W c x‖ ≤ ∑ i, ‖c i‖ * ‖W i x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun i => ‖W i x‖)
  calc ‖linearCombination4 W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ * ‖W i x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private def divisibleCoefficients {n r : ℕ} {X : Type} [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (W : Fin r → X → ℂ)
    (a : ComplexVec (n + 1)) (u : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {y | ∃ g, U.IsRegularAlong g ∧ ∀ x ∈ U.Ω, linearCombination4 W y x = U.linearForm9 a x ^ u * g x}
  add_mem' := by
    rintro y y' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    refine ⟨fun x => g x + g' x, holomorphic_add hg hg', fun x hx => ?_⟩
    have e : linearCombination4 W (y + y') x = linearCombination4 W y x + linearCombination4 W y' x := by
      simp [linearCombination4, add_mul, Finset.sum_add_distrib]
    rw [e, h x hx, h' x hx]
    ring
  zero_mem' := ⟨fun _ => 0, holomorphic_const 0, fun x _ => by simp [linearCombination4]⟩
  smul_mem' := by
    rintro t y ⟨g, hg, h⟩
    refine ⟨fun x => t * g x, holomorphic_mul (holomorphic_const t) hg, fun x hx => ?_⟩
    have e : linearCombination4 W (t • y) x = t * linearCombination4 W y x := by simp [linearCombination4, Finset.mul_sum, mul_assoc]
    rw [e, h x hx]
    ring

private theorem mem_divisible_coefficients {n r : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X (n + 1)}
    {W : Fin r → X → ℂ} {a : ComplexVec (n + 1)} {u : ℕ} {y : Fin r → ℂ} :
    y ∈ divisibleCoefficients U W a u ↔ ∃ g, U.IsRegularAlong g ∧ ∀ x ∈ U.Ω, linearCombination4 W y x = U.linearForm9 a x ^ u * g x :=
  Iff.rfl

private theorem ceil_div_mul_bounds {k : ℕ} (hk : 0 < k) (u : ℕ) :
    u ≤ k * ((u + k - 1) / k) ∧ k * ((u + k - 1) / k) < u + k := by
  have h1 := Nat.div_add_mod (u + k - 1) k
  have h2 := Nat.mod_lt (u + k - 1) hk
  generalize k * ((u + k - 1) / k) = t at *
  generalize (u + k - 1) % k = q at *
  omega

private theorem eq_of_mod_eq_and_ceil_div_eq {k u u' : ℕ} (hk : 0 < k) (hModEq2 : u % k = u' % k)
    (hw : (u + k - 1) / k = (u' + k - 1) / k) : u = u' := by
  have hle : ∀ {x y : ℕ}, x % k = y % k → x < y + k → x / k ≤ y / k := by
    intro x y hxy h
    have ex := Nat.div_add_mod x k
    have hDivMod := Nat.div_add_mod y k
    have hlt : k * (x / k) < k * (y / k + 1) := by
      rw [mul_add, mul_one]
      generalize k * (x / k) = s at *
      generalize k * (y / k) = s' at *
      omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left hlt)
  obtain ⟨h1, h2⟩ := ceil_div_mul_bounds hk u
  obtain ⟨hFirstVal, h2'⟩ := ceil_div_mul_bounds hk u'
  rw [hw] at h1 h2
  have hq : u / k = u' / k := le_antisymm (hle hModEq2 (by omega)) (hle hModEq2.symm (by omega))
  rw [← Nat.div_add_mod u k, ← Nat.div_add_mod u' k, hq, hModEq2]

theorem exists_independent_slice_families (c : GeometricInputs2) {n k r : ℕ} {X : Type} [TopologicalSpace X]
    {U : BranchedDomain X (n + 1)} {W : Fin r → X → ℂ} {a : ComplexVec (n + 1)} (hU : U.IsFiniteCover) (ha : (U.slice a).Δ ≠ 0)
    (hk : 0 < k) (hW : ∀ i, U.IsRegularAlong (W i)) (hind : LinearIndependent ℂ (fun i => U.Ω.indicator (W i))) :
    ∃ (N : ℕ) (w u m : Fin N → ℕ) (g : ∀ i, Fin (m i) → X → ℂ) (C : ℝ), Function.Injective w ∧
      (∀ i, u i ≤ k * w i ∧ k * w i < u i + k) ∧ (∀ i j, U.IsRegularAlong (g i j)) ∧
      (∀ i, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (g i j))) ∧
      (∀ i, ∀ x ∈ U.Ω, ‖U.linearForm9 a x‖ ^ (2 * u i) * exists_lattice_matrix_factorization (g i) x ≤ C * exists_lattice_matrix_factorization W x) ∧ r ≤ k * ∑ i, m i := by
  classical
  set A := divisibleCoefficients U W a
  have hmono : ∀ u, A (u + 1) ≤ A u := by
    rintro u y ⟨g, hg, h⟩
    exact ⟨fun x => U.linearForm9 a x * g x, holomorphic_mul (holomorphic_triple_form a) hg, fun x hx => by rw [h x hx]; ring⟩
  have hanti : Antitone A := antitone_nat_of_succ_le hmono
  have hInjective : ∀ y : Fin r → ℂ, (∀ x ∈ U.Ω, linearCombination4 W y x = 0) → y = 0 := by
    intro y hy
    refine funext ((Fintype.linearIndependent_iff.1 hind) y ?_)
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hx : x ∈ U.Ω
    · simpa [Set.indicator_of_mem hx, linearCombination4] using hy x hx
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨N, hN⟩ : ∃ N, ∀ u, Module.finrank ℂ (A N) ≤ Module.finrank ℂ (A u) := by
    have hex : ∃ m, ∃ u, Module.finrank ℂ (A u) = m := ⟨_, 0, rfl⟩
    obtain ⟨N, hNMin⟩ := Nat.find_spec hex
    exact ⟨N, fun u => hNMin ▸ Nat.find_min' hex ⟨u, rfl⟩⟩
  have hbot : A N = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hyMemAll : ∀ u, y ∈ A u := by
      intro u
      rcases le_total u N with h | h
      · exact hanti h hy
      · rw [Submodule.eq_of_le_of_finrank_le (hanti h) (hN u)]
        exact hy
    rw [Submodule.mem_bot]
    exact hInjective y ((c.step8 n X U a (linearCombination4 W y) hU (holomorphic_linear_combination hW y)).2.2 ha fun u => hyMemAll u)
  have hQ : ∀ u, ∃ Q : Submodule ℂ (Fin r → ℂ), Q ≤ A u ∧ Disjoint Q (A (u + 1)) ∧
      Module.finrank ℂ Q + Module.finrank ℂ (A (u + 1)) = Module.finrank ℂ (A u) := by
    intro u
    obtain ⟨Q₀, hCompl⟩ := Submodule.exists_isCompl (A (u + 1))
    have hdis : Disjoint (Q₀ ⊓ A u) (A (u + 1)) := Disjoint.mono_left inf_le_left hCompl.disjoint.symm
    refine ⟨Q₀ ⊓ A u, inf_le_right, hdis, ?_⟩
    have hsup : Q₀ ⊓ A u ⊔ A (u + 1) = A u := by
      rw [sup_comm, ← sup_inf_assoc_of_le Q₀ (hmono u), hCompl.sup_eq_top, top_inf_eq]
    have := Submodule.finrank_sup_add_finrank_inf_eq (Q₀ ⊓ A u) (A (u + 1))
    rw [hsup, hdis.eq_bot, finrank_bot, add_zero] at this
    exact this.symm
  choose Q hFinite53 hDisjoint15 hFinrankStep using hQ
  have hg : ∀ u (j : Fin (Module.finrank ℂ (Q u))), ∃ g, U.IsRegularAlong g ∧
      ∀ x ∈ U.Ω, linearCombination4 W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x = U.linearForm9 a x ^ u * g x :=
    fun u j => mem_divisible_coefficients.1 (hFinite53 u (Module.finBasis ℂ (Q u) j).2)
  choose sections3 hgf hEvalMul using hg
  have hLinIndep : ∀ u, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (sections3 u j)) := by
    intro u
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have hh : ∀ x ∈ (U.slice a).Ω, (fun x => ∑ j, t j * sections3 u j x) x = 0 := by
      intro x hx
      have := congr_fun ht x
      simpa [Finset.sum_apply, Set.indicator_of_mem hx] using this
    obtain ⟨g', hg', hgEq⟩ := (c.step8 n X U a _ hU
      (holomorphic_finset_sum2 Finset.univ fun j _ => holomorphic_mul (holomorphic_const (t j)) (hgf u j))).2.1 hh
    set y : Fin r → ℂ := ∑ j, t j • (Module.finBasis ℂ (Q u) j : Fin r → ℂ) with hy
    have hyA : y ∈ A (u + 1) := by
      refine ⟨g', hg', fun x hx => ?_⟩
      have e := hgEq x hx
      rw [hy, linear_combination_sum_smul]
      simp_rw [hEvalMul u _ x hx]
      rw [show ∑ j, t j * (U.linearForm9 a x ^ u * sections3 u j x) = U.linearForm9 a x ^ u * ∑ j, t j * sections3 u j x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, e]
      ring
    have hyMemQ : y ∈ Q u := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Module.finBasis ℂ (Q u) j).2
    have hy0 : y = 0 := Submodule.disjoint_def.1 (hDisjoint15 u) y hyMemQ hyA
    have hsum : ∑ j, t j • Module.finBasis ℂ (Q u) j = 0 := by
      apply Subtype.ext
      simpa [hy] using hy0
    exact Fintype.linearIndependent_iff.1 (Module.finBasis ℂ (Q u)).linearIndependent t hsum
  have hbound : ∀ u, ∀ x ∈ U.Ω, ‖U.linearForm9 a x‖ ^ (2 * u) * MilnorWood2.exists_lattice_matrix_factorization (sections3 u) x ≤
      (∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2) * MilnorWood2.exists_lattice_matrix_factorization W x := by
    intro u x hx
    have e : ‖U.linearForm9 a x‖ ^ (2 * u) * MilnorWood2.exists_lattice_matrix_factorization (sections3 u) x =
        ∑ j, ‖linearCombination4 W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x‖ ^ 2 := by
      simp only [MilnorWood2.exists_lattice_matrix_factorization, normSq2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hEvalMul u j x hx, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring
    rw [e, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => linear_combination_norm_sq_le W _ x
  have hRankSum : ∀ M, ∑ u ∈ Finset.range M, Module.finrank ℂ (Q u) + Module.finrank ℂ (A M) = r := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have htop : A 0 = ⊤ := by
        rw [eq_top_iff]
        intro y _
        exact ⟨linearCombination4 W y, holomorphic_linear_combination hW y, fun x _ => by simp⟩
      rw [htop, finrank_top, Module.finrank_fin_fun]
    | succ M ih => rw [Finset.sum_range_succ, add_assoc, hFinrankStep M, ih]
  have hRankTotal : ∑ u ∈ Finset.range N, Module.finrank ℂ (Q u) = r := by
    have := hRankSum N
    rw [hbot, finrank_bot, add_zero] at this
    exact this
  set mm : ℕ → ℕ := fun u => Module.finrank ℂ (Q u)
  have hResidueSum : ∑ ρ ∈ Finset.range k, ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u = r := by
    rw [Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_range.2 (Nat.mod_lt u hk))]
    exact hRankTotal
  obtain ⟨ρ, -, hρr⟩ : ∃ ρ ∈ Finset.range k,
      r ≤ k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u := by
    refine Finset.exists_le_of_sum_le (f := fun _ => r)
      (g := fun ρ => k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u)
      (Finset.nonempty_range_iff.2 hk.ne') ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hResidueSum]
  set T := (Finset.range N).filter (fun u => u % k = ρ)
  set basisNormSq : ℕ → ℝ := fun u => ∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2
  have hModEq : ∀ i : Fin T.card, (T.equivFin.symm i : ℕ) % k = ρ := fun i =>
    (Finset.mem_filter.1 (T.equivFin.symm i).2).2
  refine ⟨T.card, fun i => ((T.equivFin.symm i : ℕ) + k - 1) / k, fun i => T.equivFin.symm i,
    fun i => mm (T.equivFin.symm i), fun i => sections3 (T.equivFin.symm i), ∑ u ∈ T, basisNormSq u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    have := eq_of_mod_eq_and_ceil_div_eq hk ((hModEq i).trans (hModEq i').symm) h
    exact T.equivFin.symm.injective (Subtype.ext this)
  · exact fun i => ceil_div_mul_bounds hk _
  · exact fun i j => hgf _ j
  · exact fun i => hLinIndep _
  · intro i x hx
    refine (hbound _ x hx).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact Finset.single_le_sum (f := basisNormSq) (fun u _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun i _ => sq_nonneg _) (T.equivFin.symm i).2
    · simp only [MilnorWood2.exists_lattice_matrix_factorization, normSq2]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · calc r ≤ k * ∑ u ∈ T, mm u := hρr
      _ = k * ∑ i : Fin T.card, mm (T.equivFin.symm i) := by
        rw [Equiv.sum_comp T.equivFin.symm (fun x : T => mm x), Finset.sum_coe_sort T mm]

end ArithmeticCore.MilnorWood2.Normalization2.Slices.IndependentWeightedSectionsOnCover.Bounded3
