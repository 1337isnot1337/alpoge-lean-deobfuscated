/- Reading edition
Proves monotonicity of a bounded transformed-coefficient predicate and combines
determinant, Jacobian, and form-size hypotheses to produce complex chart data and height
bounds for forms over extensions.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.S.SizeAndHeightComparison

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta

namespace ProjectiveVarieties2.E.TransferLemmas3

variable {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : MultiForm s N K}

theorem hasBoundedFieldModel_mono {c c' : ℕ} {H H' : ℝ} (l : c ≤ c') (l' : H ≤ H') : HasBoundedFieldModel c H F → HasBoundedFieldModel c' H' F :=
  fun ⟨L, hOneLeITwo, hAlphaBound, hOneLeSecond, g, h1, h2⟩ => ⟨L, hOneLeITwo, hAlphaBound, hOneLeSecond, g, h1.trans l, fun α => size_mono30 l' (h2 α)⟩

omit [NumberField K] in
theorem exists_complex_good_system_of_map [CharZero K] (o : DirectionsIncluded) (goodTransfer : GoodDataTransferAndReduction) (gi : EffectiveDataCriterion) (g : IsNiceForm n d a b F) (φ : K →+* ℂ) {T e' : ℕ} (y : Fin T → K) (h : HasIntegralGoodData (rangeWithZero y) (N - (n + 1)) e' F) :
    ∃ G : Fin (s + 1) → Poly2 N ℂ, determinantForm G = map φ F ∧ (∀ j, (G j).totalDegree ≤ d) ∧ (∀ k, GoodHomogeneousSystem n d a b k G) ∧ HasIntegralGoodData (rangeWithZero (φ ∘ y)) (N - (n + 1)) e' (determinantForm G) := by
  have g' := ((o.combineInputs s N n d a b K F).2 ℂ φ).2 g
  obtain ⟨G, hSpanEq38, hG⟩ := o.tangentInput s N n d a b ℂ _ g'
  have hom : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  refine ⟨G, hSpanEq38.symm, fun j => (hom j).totalDegree_le, (gi s N n d a b G hom).1 (hSpanEq38 ▸ g'), ?_⟩
  have := (goodTransfer s N _ d e' K ℂ φ F g.isMultihomogeneous_action).1 _ h
  rwa [rangeWithZero, Set.image_insert_eq, map_zero, ← Set.range_comp, hSpanEq38] at this

theorem uniform_bound_of_effective_data (o : DirectionsIncluded) (e : ArithmeticToolkit) (goodTransfer : GoodDataTransferAndReduction) : EffectiveDataCriterion → IntegralJacobianEncoding → FieldModelFromSymmetry → JacobianParameterHeightBound → UniformlyBounded2 BoundedJacobianCase → FormSizeBoundOverExtension := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, hMonotone6⟩ ⟨E, pE, degBound8, h3, hHeightBound52⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.addClosure _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.addClosure _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have hComputable18 : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have hComputable19 : Computable fun u => cm u * (1 + 1) + ((degBound8 u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.addClosure _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, hComputable19.comp hComputable18, fun σ s N n d a b K _ _ F sz a0 g hBase67 M M0 hDegPos12 => ?_⟩
  obtain ⟨H, H0, hH⟩ := hundred_le_lam o.sizeHeightComparison F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH hDegPos12
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, hSpanEq38, hDegBound36, ap, gc'⟩ := exists_complex_good_system_of_map o goodTransfer gi g φ y gc
  obtain ⟨k, hkLe14, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (hDegBound36 j).trans (by omega)⟩
  obtain ⟨p, hpPos3, τ', hTransfer58, mv⟩ := P ⟨a0, hBase67⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, hTauSpec⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 hTransfer58
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := hHeightBound52 u k p _ _ K y τ (by omega) hpPos3 (Nat.mul_pos M0 d.factorial_pos) hTauSpec fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hOneLe58 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact hasBoundedFieldModel_mono (Nat.mul_le_mul_right _ (by omega)) ((e.heightBound19 (cm u) _ _ _ 1 _ 1 r1 hOneLe58).2.2.2.2.2.2.1 (one_mul _).ge).1
    (hMonotone6 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (hOneLe58.trans (e.heightBound19 _ 0 _ 0 0 _ 1 r1 hOneLe58).1) (hSpanEq38 ▸ mv) fun i =>
      size_mono30 ((Real.exp_le_exp.2 (ht i)).trans (up e.heightBound19 (degBound8 u) r1 M0 D1 (u := u) (by omega))) (o.sizeHeightComparison K _).1)

theorem genericPointModels_of_tools (o : DirectionsIncluded) (e : ArithmeticToolkit) (goodTransfer : GoodDataTransferAndReduction) : ComputableMonotoneMajorant → EffectiveDataCriterion → IntegralJacobianEncoding → FieldModelFromSymmetry → FrameDataEmbeddingInvariant → FrameHeightBound2 → UniformlyBounded2 BoundedFrameCase → PositiveShiftFieldModel := by
  rintro weightedMonomial gi ⟨c1, h1, H1⟩ ⟨cm, hm, hMonotone6⟩ tt ⟨E, pE, degBound8, h3, hHeightBound52⟩ fd J hJBound
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.addClosure _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.addClosure _ _).2 a b).2.1
  have hPowComputable : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ := fun a b => ((e.addClosure _ _).2 a b).2.2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have hPolyComputable : Computable fun u => u * (3 * (u * (2 * u) ^ u)) := mu i0 (mu (cs 3) (mu i0 (hPowComputable (mu (cs 2) i0) i0)))
  obtain ⟨s2, hs2Computable, e2⟩ : ∃ s2 : ℕ → ℕ, Computable s2 ∧ ∀ u, s2 u = u + u * (3 * (u * (2 * u) ^ u)) * J (cm u + u) * (2 * u) ^ cm u + u * (3 * (u * (2 * u) ^ u)) :=
    ⟨_, ad (ad i0 (mu (mu hPolyComputable (hJBound.comp (ad hm i0))) (hPowComputable (mu (cs 2) i0) hm))) hPolyComputable, fun _ => rfl⟩
  obtain ⟨c2, h2, H2⟩ := fd (fun s k => E (s2 (s + k))) ((pE.comp hs2Computable).comp Primrec.nat_add.to_comp).to₂
  obtain ⟨W, hComputable19, hWProp, hWBound⟩ := weightedMonomial (fun u => cm u * (1 + 1) + ((degBound8 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 + u)
    (ad (ad (ad (mu hm (cs _)) (ad (ad (mu (ad (ad (h3.comp hs2Computable) (cs 1)) (cs 1)) (cs _)) (ad (ad ((e.addClosure _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)) i0)
  have abs_entry_le_of_diag_le : Computable fun σ => σ + c1 σ + c1 σ := ad (ad i0 h1) h1
  refine ⟨fun σ => W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)), hComputable19.comp (ad abs_entry_le_of_diag_le (h2.comp abs_entry_le_of_diag_le)), fun σ s N n d a b K _ _ F sz a0 g hBase67 hInput M H M0 H0 hDegPos12 hH => ?_⟩
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH hDegPos12
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, hSpanEq38, hDegBound36, ap, gc'⟩ := exists_complex_good_system_of_map o goodTransfer gi g φ y gc
  obtain ⟨k, hkLe14, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (hDegBound36 j).trans (by omega)⟩
  obtain ⟨p, hpPos3, τ', hTransfer58, mv⟩ := P ⟨a0, hBase67⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, hTauSpec⟩ := (tt _ K ℂ φ _ k p y τ').1 hTransfer58
  have lc := (hWBound _).trans (hWProp (Nat.add_le_add_left hkLe14 (σ + c1 σ + c1 σ)))
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c1 σ + c1 σ + k := ⟨_, rfl⟩
  beta_reduce at hTauSpec lc ⊢
  rw [← hu] at hTauSpec lc
  generalize W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)) = c at lc ⊢
  have ht := hHeightBound52 (s2 u) k _ p _ K y τ (by rw [e2]; omega) (Nat.mul_pos M0 d.factorial_pos) hTauSpec fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hOneLe58 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  refine ⟨cm u + u, by omega, by omega, fun H' hHPrime hJ' => ?_⟩
  have hRankLe : finrank ℚ K ≤ u := by omega
  have hComputable18 : c1 σ ≤ u := by omega
  have hYBound := fun i => hAtomCount2 o.sizeHeightComparison (hy i).1
  have U := up e.heightBound19 (degBound8 (s2 u) + 1) r1 M0 D1 (d := d) (u := u) (by omega)
  have hScaleLe := hOneLe58.trans (e.heightBound19 ((degBound8 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) 0 _ 0 0 _ 1 r1 hOneLe58).1
  have hChainLe := ((e.heightBound19 (cm u) ((degBound8 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) _ _ 1 _ 1 r1 hOneLe58).2.2.2.2.2.2.1 (one_mul _).ge).1.trans
    ((e.heightBound19 _ c _ _ 0 _ _ r1 hOneLe58).2.2.1 (by omega) le_rfl le_rfl)
  refine hasBoundedFieldModel_mono (Nat.mul_le_mul_right _ (by omega)) ((rowSchedule_exp_log_scaling r1 hHPrime).1.trans_le (mul_le_mul_of_nonneg_right hChainLe (by positivity)))
    (hMonotone6 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (one_le_mul_of_one_le_of_one_le hScaleLe (rowSchedule_exp_log_scaling (B := 1) r1 hHPrime).2) (hSpanEq38 ▸ mv) fun i =>
      size_mono30 (fin r1 hRankLe hComputable18 H0 hHPrime D1 hJ' hYBound U ((ht i).trans_eq (by rw [← e2]))) (o.sizeHeightComparison K _).1)

end ProjectiveVarieties2.E.TransferLemmas3
