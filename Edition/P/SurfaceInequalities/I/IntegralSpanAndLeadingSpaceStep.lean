/- Reading edition
Shows that an element lies in the valuation-integral span of a generating family exactly
when it is a combination with coefficients of absolute value at most one. It then
establishes the leading-space step.
-/

import P.SurfaceInequalities.R.ResidueValueAtPlace

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem mem_integral_span_iff_bounded_coeffs {k K J : Type} [Field k] [Field K] [Algebra k K] [Fintype J] {v : AbsoluteValue k ℝ}
    (hWitness : IsNonarchimedean v) {A : Set K} {g : J → K} (h : ∀ a ∈ A, ∃ t, g t = a) (h' : ∀ t, g t ∈ A ∨ g t = 0)
    (φ : K) : φ ∈ linearCombinations v A ↔ ∃ c : J → k, (∀ t, v (c t) ≤ 1) ∧ φ = ∑ t, c t • g t := by
  constructor
  · rintro ⟨n, c, q, h1, rfl⟩
    refine Finset.sum_induction _ (fun φ => ∃ c : J → k, (∀ t, v (c t) ≤ 1) ∧ φ = ∑ t, c t • g t) ?_
      ⟨0, by simp, by simp⟩ fun i _ => ?_
    · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      exact ⟨c + c', fun t => (hWitness _ _).trans (max_le (hc t) (hc' t)), by simp [add_smul, Finset.sum_add_distrib]⟩
    · obtain ⟨t, ht⟩ := h _ (h1 i).1
      refine ⟨fun t' => if t' = t then c i else 0, fun t' => ?_, by simp [ite_smul, ht]⟩
      beta_reduce
      split_ifs
      exacts [(h1 i).2, by simp]
  · rintro ⟨c, hc, rfl⟩
    let e := (Fintype.equivFin {t // g t ∈ A}).symm
    refine ⟨_, fun i => c (e i), fun i => g (e i), fun i => ⟨(e i).2, hc _⟩, ?_⟩
    rw [e.sum_comp fun t => c t • g t, ← Finset.sum_subtype (Finset.univ.filter fun t => g t ∈ A) (by simp)
      fun t => c t • g t]
    exact (Finset.sum_filter_of_ne fun t _ h => (h' t).resolve_right fun e => h (by rw [e, smul_zero])).symm

theorem local_bound_of_point_bounds : LocalEstimateOfPointBounds := by
  intro cl hCl re _ S k K _ _ _ _ D hD v hWitness ν
  obtain ⟨m1, hRhoInvMul, hHeightExists, hMul, hStep⟩ := mem_three_point_weights S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := IsSectionBasis.mem_of_inputs (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ progressionPlaces D.X D.b S.L := hD.progressionPlaces.1.le ⟨j, rfl⟩
  have hHasVal {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : HasWitness (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have hHasValD {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : HasWitness (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  let g : GeneratorData S → K := Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) *
    D.G ν _ t.2.2) (Sum.elim (fun t => if ν ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)
  have g1 (t) : g t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, HasWitness (D.Q (S.σ j)) (g t) ((D.branchCoordinates ν).coneGenerators ν j t) := by
    rcases t with t | t | t
    · exact ⟨mul ((re _ _ (mem _ hRhoInvMul _)).2.1 _ (mem _ hRhoInvMul _)) (mem _ hHeightExists _) (by omega), fun j =>
        (((hHasVal (mem _ hRhoInvMul _) _).mul cl (hHasValD (mem _ hRhoInvMul _) _)).sub2 cl
          ((hHasVal (mem _ hRhoInvMul _) _).mul cl (hHasValD (mem _ hRhoInvMul _) _))).mul cl (hHasVal (mem _ hHeightExists _) _)⟩
    · simp only [g, LaurentFiltrations.coneGenerators, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact ⟨mul (mem _ m1 _) (mem _ hMul _) e2, fun j => (hHasVal (mem _ m1 _) _).mul cl (hHasVal (mem _ hMul _) _)⟩
      · exact ⟨zero_mem _, fun j => by simpa using HasWitness.const cl (y := D.Q (S.σ j)) 0⟩
    · exact ⟨Submodule.smul_mem _ _ (mem _ hStep _), fun j => (hHasVal (mem _ hStep _) _).smul cl _⟩
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ hStep).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (HasWitness.sum2 cl Finset.univ fun i _ => (hHasVal (mem _ hStep i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((hHasVal h _).sub2 cl (hHasVal h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < weightedMaxMinor v ((D.branchCoordinates ν).coneGenerators ν) 1 := by
    refine lt_of_lt_of_le ?_ (((hCl.augmentedJacobian4 k _ _ ((D.branchCoordinates ν).coneGenerators ν)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.branchCoordinates ν).coneGenerators ν).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.branchCoordinates ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : GeneratorData S) : ∃ c, (1 : GeneratorData S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.branchCoordinates ν).diagramColumnWeight v ν t = v c := by
    obtain ⟨c, hc⟩ := (hCl.approximation4 k _ _ v ((D.branchCoordinates ν).coneGenerators ν) 1 hWitness one).1
    rcases t with t | t
    exacts [⟨1, by simp [LaurentFiltrations.diagramColumnWeight]⟩, ⟨c⁻¹, by simp [LaurentFiltrations.diagramColumnWeight, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((hCl.augmentedJacobian4 k _ _ ((D.branchCoordinates ν).augmentedMinorMatrix2 ν)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.branchCoordinates ν).augmentedMinorMatrix2 ν).submatrix id Sum.inl = 1 := by
      ext i j
      simp [LaurentFiltrations.augmentedMinorMatrix2, Matrix.one_apply]
    simp [this, LaurentFiltrations.diagramColumnWeight]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : GeneratorData S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.branchCoordinates ν).augmentedMinorMatrix2 ν l (.inr (j, σ, i))) * (D.branchCoordinates ν).diagramColumnWeight v ν (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((HasWitness.sum2 cl Finset.univ fun i _ => (hHasVal (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (hHasVal (mem _ hMul j) _)).2
    have h2 (c : GeneratorData S → k) (l) := (HasWitness.sum2 cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : GeneratorData S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.branchCoordinates ν).A i (S.σ l) * (D.branchCoordinates ν).D j (S.σ l)) =
          ((D.branchCoordinates ν).coneGenerators ν).mulVec c := by
      rw [funext_iff]
      refine forall_congr' fun l => ?_
      rw [h1, h2, Finset.sum_mul, Finset.sum_apply]
      exact Eq.congr (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    refine Iff.trans (exists_congr fun c => and_congr_right fun _ => Iff.trans ⟨fun h l => by rw [h], inj
      (mul (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem _ m1 i)) (mem _ hMul j) e2)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (g1 t).1)⟩ (h3 c))
      ((hCl.span k _ _ v _ 1 hWitness one pos _).trans (forall₂_congr fun σ i => ?_))
    rw [← Matrix.cramer_apply, map_sum, Finset.sum_apply, LaurentFiltrations.diagramColumnWeight, Sum.elim_inr, mul_inv_le_iff₀ pos, one_mul]
    simp only [Matrix.cramer_apply, Matrix.det_updateCol_smul]
    rfl
  have hNormIff (a : Fin (dim S.g 2) → k) : norm2 v ((D.branchCoordinates ν).augmentedMinorMatrix2 ν) ((D.branchCoordinates ν).diagramColumnWeight v ν) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.branchCoordinates ν).augmentedMinorMatrix2 ν l (.inr (j, σ, i))) * (D.branchCoordinates ν).diagramColumnWeight v ν (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [LaurentFiltrations.augmentedMinorMatrix2, LaurentFiltrations.diagramColumnWeight]
    · simp only [Prod.forall]
  have hPhi (φ) := mem_integral_span_iff_bounded_coeffs hWitness (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), (ν : ℕ) ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : ν ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have hGTwo := mem_integral_span_iff_bounded_coeffs hWitness (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (hGTwo η).mp h1
    exact ⟨a, (hNormIff a).mpr ⟨ha, fun j => (key a j).mp ((hPhi _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(hGTwo _).mpr ⟨a, ((hNormIff a).mp ha).1, rfl⟩, fun j => (hPhi _).mpr ((key a j).mpr (((hNormIff a).mp ha).2 j))⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
