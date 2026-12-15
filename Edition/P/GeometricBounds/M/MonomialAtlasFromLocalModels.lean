/- Reading edition
Extends local monomial chart data to principal open neighborhoods by clearing finitely
many denominators and combines these charts into an atlas.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel ArithmeticCore.V.SchemeSetting2
open Hyperbolic2 (Dominates2)

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem dominates_div {κ : Type} {g : κ → K} {f : K} (h : Dominates2 k g f) (c : K) :
    Dominates2 k (fun j => g j / c) (f / c) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  refine ⟨j, ?_⟩
  simp only [div_eq_inv_mul, map_mul]
  exact IsOrderedMonoid.mul_le_mul_right _ _ hj _

private theorem dominates_of_mem_span {κ : Type} [Finite κ] [Nonempty κ] {m : ℕ} {g : κ → K}
    {v : Fin m → K} (hWitness : ∀ i, Dominates2 k g (v i)) {f : K}
    (hf : f ∈ Submodule.span k (Set.range v)) : Dominates2 k g f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (g j)
  refine ⟨j, Valuation.map_sum_le _ fun i _ => ?_⟩
  obtain ⟨j', hj'⟩ := hWitness i O hO
  rw [Algebra.smul_def, map_mul]
  have hc : O.valuation (algebraMap k K (c i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  calc O.valuation (algebraMap k K (c i)) * O.valuation (v i) ≤ O.valuation (v i) :=
        mul_le_of_le_one_left' hc
    _ ≤ O.valuation (g j') := hj'
    _ ≤ O.valuation (g j) := hj j'

private theorem ratio_algebra_append_of_mem_span {m l : ℕ} (w : Fin m → K) (ζ : Fin l → K)
    (hζ : ∀ i, ζ i ∈ Submodule.span k (Set.range w)) (t : K) :
    ratioAlgebra2 k (Fin.append ζ w) t = ratioAlgebra2 k w t := by
  unfold ratioAlgebra2
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hζ j)
      simp only [Fin.append_left, SetLike.mem_coe, ← hc, Finset.sum_div, smul_div_assoc]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) i)) _
    · simp only [Fin.append_right, SetLike.mem_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) j)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨Fin.natAdd l i, by simp⟩

private theorem le_adjoin_inv (A : Subalgebra k K) (s : K) : A ≤ adjoinInv A s :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private theorem inv_mem_localization2 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ adjoinInv A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private theorem adjoin_inv_le_adjoin_inv_mul {A : Subalgebra k K} {s t : K} (ht : t ∈ A) (htNe13 : t ≠ 0) :
    adjoinInv A s ≤ adjoinInv A (s * t) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | hx)
  · have hinv : s⁻¹ = t * (s * t)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ htNe13, mul_one]
    rw [SetLike.mem_coe, hinv]
    exact Subalgebra.mul_mem _ (le_adjoin_inv A _ ht) (inv_mem_localization2 A _)
  · exact le_adjoin_inv A _ hx

private theorem adjoin_inv_adjoin_inv_eq_mul {A : Subalgebra k K} {s t : K} (hs : s ∈ A) (ht : t ∈ A) (hs0 : s ≠ 0)
    (htNe13 : t ≠ 0) : adjoinInv (adjoinInv A s) t = adjoinInv A (s * t) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [mul_comm]
      exact adjoin_inv_le_adjoin_inv_mul hs hs0 (inv_mem_localization2 A t)
    · exact adjoin_inv_le_adjoin_inv_mul ht htNe13 hx
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe, mul_inv]
      exact Subalgebra.mul_mem _ (le_adjoin_inv _ _ (inv_mem_localization2 A s)) (inv_mem_localization2 _ t)
    · exact le_adjoin_inv _ _ (le_adjoin_inv A s hx)

private theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} (q : PrimeSpectrum A) {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 := fun h =>
  ht (by rw [show t = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private theorem exists_common_principal_open {A : Subalgebra k K} (q : PrimeSpectrum A) {ι : Type}
    [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ localizationSet A q) :
    ∃ t : A, t ∉ q.asIdeal ∧ ∀ i, f i ∈ adjoinInv A t := by
  classical
  choose s hs hMulEvalBound using hf
  have hProdNotMem : ∏ i, s i ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hs i hi
  refine ⟨∏ i, s i, hProdNotMem, fun i => ?_⟩
  have hA : ((∏ j, s j : A) : K) * f i ∈ A := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), MulMemClass.coe_mul,
      mul_comm ((s i : A) : K), mul_assoc]
    exact Subalgebra.mul_mem _ (Subtype.mem _) (hMulEvalBound i)
  have hLocalized := coe_ne_zero_of_not_mem q hProdNotMem
  have hfi : f i = ((∏ j, s j : A) : K) * f i * ((∏ j, s j : A) : K)⁻¹ := by
    field_simp
  rw [hfi]
  exact Subalgebra.mul_mem _ (le_adjoin_inv A _ hA) (inv_mem_localization2 A _)

private theorem RepresentsUpperLevels.HasMonomialChart.mono {P : RepresentsUpperLevels K} {S T : Set K} (hST : S ⊆ T) {n : ℕ}
    {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len} (h : P.HasMonomialChart S z a l) :
    P.HasMonomialChart T z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i => ⟨(h1 i).1, fun j => hST ((h1 i).2 j)⟩, h2.imp (fun h => hST h) (fun h => hST h),
    hST h3, hST h4⟩

private theorem RepresentsUpperLevels.HasMonomialChart.exists_away_of_localization {A : Subalgebra k K} (q : PrimeSpectrum A)
    {P : RepresentsUpperLevels K} {n : ℕ} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len}
    (h : P.HasMonomialChart (localizationSet A q) z a l) : ∃ t : A, t ∉ q.asIdeal ∧ P.HasMonomialChart (adjoinInv A t) z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨v, hWitness, hvMem⟩ : ∃ v, (v = P.w 4 (l 4) ∨ v = (P.w 4 (l 4))⁻¹) ∧ v ∈ localizationSet A q := by
    rcases h2 with h2 | h2
    · exact ⟨_, Or.inl rfl, h2⟩
    · exact ⟨_, Or.inr rfl, h2⟩
  obtain ⟨t, ht, hmem⟩ := exists_common_principal_open q
    (Sum.elim (fun p : Fin 5 × Fin P.len => P.w p.1 p.2 / P.w p.1 (l p.1))
      ![v, P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i, (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2))])
    (by
      rintro (⟨i, j⟩ | m)
      · exact (h1 i).2 j
      · fin_cases m
        · exact hvMem
        · exact h3
        · exact h4)
  refine ⟨t, ht, fun i => ⟨(h1 i).1, fun j => hmem (Sum.inl (i, j))⟩, ?_, hmem (Sum.inr 1),
    hmem (Sum.inr 2)⟩
  rcases hWitness with rfl | rfl
  · exact Or.inl (hmem (Sum.inr 0))
  · exact Or.inr (hmem (Sum.inr 0))

end

theorem atlas_from_local_monomial_model : AtlasFromLocalMonomialModel := by
  intro h hloc k K _ _ _ _ n P hY hn hP hdom
  obtain ⟨Y, hYSpec21⟩ := hloc k K n P hY hn hP hdom
  obtain ⟨M, N, w, s, hw0, htop, hScaleBound38, hch⟩ := h.ScaleData k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len),
      SmoothMonomialChart (![0, 1] : Fin (0 + 2) → K) R z 0 ∧ P.HasMonomialChart R z a l) fun b q hq => by
      obtain ⟨hGlobal, hlocal⟩ := hYSpec21 b
      obtain ⟨z, a, l, hz, hzRel⟩ := hlocal q hq
      obtain ⟨u, hu, hzu⟩ := h.patchState k K n (0 + 2) ![0, 1] (Y.chart2 b) q z 0
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      obtain ⟨t, ht, hft⟩ := hzRel.exists_away_of_localization q
      have hu0 := coe_ne_zero_of_not_mem q hu
      have htNe13 := coe_ne_zero_of_not_mem q ht
      have hut : ((u * t : Y.chart2 b) : K) = u * t := rfl
      refine ⟨u * t, fun hmul => (q.isPrime.mem_or_mem hmul).elim hu ht, z, a, l, ⟨?_, ?_⟩, ?_⟩
      · exact (h.away k K (Y.chart2 b) _ (u * t).2 (hut ▸ mul_ne_zero hu0 htNe13)).2.1 hGlobal
      · rw [hut, ← adjoin_inv_adjoin_inv_eq_mul u.2 t.2 hu0 htNe13]
        exact (h.away k K (adjoinInv (Y.chart2 b) u) t (le_adjoin_inv _ _ t.2) htNe13).2.2 n (0 + 2) ![0, 1] z 0 hzu
      · rw [hut, mul_comm]
        exact hft.mono fun x hx => adjoin_inv_le_adjoin_inv_mul u.2 hu0 hx
  obtain ⟨ζ, hZetaBase, hZeta, hZetaAux, hZetaSpec⟩ := h.regularity5 k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h.shiftDerivation k K n).1 _ hZetaAux
  choose z a l hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := hScaleBound38 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have hDomZeta : ∀ i, Dominates2 k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using hZetaSpec j
  have hDomW : ∀ i, Dominates2 k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine dominates_of_mem_span hScaleBound38 ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hZetaBase j
    · rw [Fin.append_right]
      exact Submodule.subset_span (Set.mem_range_self (f := w) j)
  have hr : ∀ b, ratioAlgebra2 k (fun i => Fin.append ζ w i / ζ 0)
      (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) = ratioAlgebra2 k w (w (s b)) := by
    intro b
    rw [← ratio_algebra_append_of_mem_span w ζ hZetaBase (w (s b))]
    unfold ratioAlgebra2
    congr 2
    funext i
    simp only [Fin.append_right, div_div_div_cancel_right₀ hZeta]
  refine ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := fun _ => 0
    D := D
    one := by simp only [Fin.append_left]; exact div_self hZeta
    basis := by simpa only [Fin.append_left] using hZetaAux
    dual := fun i j => by simpa only [Fin.append_left] using hD i j
    ne := fun b => div_ne_zero (by simpa only [Fin.append_right] using (hch b).1) hZeta
    top := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h1 : w i / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) i, by simp⟩
      have h2 : 1 / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) 0, by simp [hw0]⟩
      have h3 := IntermediateField.div_mem _ h1 h2
      rwa [div_div_div_cancel_right₀ hZeta, div_one] at h3
    dom := fun i => ⟨by
        convert dominates_div (hDomZeta i) (ζ 0) using 1
        funext j
        simp,
      by
        convert dominates_div (hDomW i) (ζ 0) using 1
        funext j
        simp⟩
    chart2 := fun b => by
      obtain ⟨hc, -⟩ := hza b
      rw [hr b]
      exact hc }, a, l, fun b => ?_⟩
  change P.HasMonomialChart (ratioAlgebra2 k (fun i => Fin.append ζ w i / ζ 0)
    (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) : Set K) (z b) (a b) (l b)
  rw [hr b]
  exact (hza b).2

end ArithmeticCore.MilnorWood2.Cone
