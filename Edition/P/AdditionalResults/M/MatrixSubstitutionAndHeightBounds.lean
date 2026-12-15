/- Reading edition
Shows that matrix substitution commutes with coefficient maps and combines auxiliary
estimates to derive bounds depending on the number field degree and parameter heights.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Hypersurfaces.F.FiniteExtensionForAlgebraicMatrices

set_option autoImplicit false

open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta

theorem ProjectiveVarieties2.E.MatrixMap.matrix_substitution_map {s N : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A)
    (F : ProjectiveVarieties2.MultiForm s N A) : ProjectiveVarieties2.linearSubst4 (g.map ψ) (map ψ F) = map ψ (ProjectiveVarieties2.linearSubst4 g F) := by
  unfold ProjectiveVarieties2.linearSubst4
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    simp only [map_mul, map_X, aeval_X, map_sum, map_C, Matrix.map_apply]

theorem ProjectiveVarieties2.E.polynomial_bound_of_parameter_heights : ProjectiveVarieties2.DirectionsIncluded → ProjectiveVarieties2.E.ArithmeticToolkit → ProjectiveVarieties2.E.FieldModelFromSymmetry := by
  intro _ e
  obtain ⟨hBase, h4, hLast⟩ := e.latticeBound2
  have hAddClosure := e.addClosure
  have hAux := e.heightBound19
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((hAddClosure _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((hAddClosure _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have hPowComp : Computable fun σ => (σ + 1) ^ (σ * σ) := ((hAddClosure _ _).2 (ad i0 (cs 1)) (mu i0 i0)).2.2.1
  have mono : ∀ {L : Type} [Field L] {x : L} {H H' : ℝ}, H ≤ H' → Size2 H x → Size2 H' x := fun l h =>
    ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩
  refine ⟨fun σ => hBase σ * ((σ + 1) ^ (σ * σ) + 1) + 0 + 1 + (σ + 1) ^ (σ * σ),
    ad (ad (ad (mu h4 (ad hPowComp (cs 1))) (cs 0)) (cs 1)) hPowComp, ?_⟩
  intro σ s N n d a b K _ _ F hσ _ _ k T p φ y τ H hH hHBound H0 ⟨g, g', gg, hGG, ac⟩ sz
  beta_reduce
  obtain ⟨L, _, _, ψ, u, fd, dl, rfl, rfl⟩ := exists_finite_ext_of_algebraic_entries φ gg fun i j => by
    obtain ⟨a, a0, v, z⟩ := hGG i j
    choose P _ hP using v
    have q : ∀ k, φ (aeval y (P k)) = a k := fun k => (comp_aeval_apply y φ.toIntAlgHom (P k)).trans (hP k)
    exact ⟨fun k => aeval y (P k), fun o => a0 (_root_.funext fun k =>
      (q k).symm.trans ((congrArg φ (congrFun o k)).trans (map_zero φ))), by simpa only [q] using z⟩
  have := NumberField.of_module_finite K L
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have hNLeSigma : N ≤ σ := by omega
  have hFinrankLe : finrank ℚ L ≤ (σ + 1) ^ (σ * σ) * finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ (dl.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ hH) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul hNLeSigma hNLeSigma))))
  generalize (σ + 1) ^ (σ * σ) = m at hFinrankLe ⊢
  have hBound0 := (hAux 0 0 _ 0 0 H H r1 H0).1
  have s2 : ∀ i, Size2 (rowSchedule 0 (finrank ℚ K) H) ((algebraMap K L ∘ τ) i) := fun i => mono hBound0
    ⟨(sz i).1.imp fun c q => ⟨q.1, q.2.1, by
      have := q.2.2.algebraMap (B := L)
      rwa [map_mul, map_natCast] at this⟩, fun j => (sz i).2 (j.comp (algebraMap K L))⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, u, hFinrankLe.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun α => ?_⟩
  refine mono (((hAux (hBase σ) _ _ _ m H H r1 H0).2.2.2.2.2.2.1 hFinrankLe).1.trans
      ((hAux _ _ _ _ 0 H H r1 H0).2.2.1 (Nat.le_add_right _ _) le_rfl le_rfl))
    (hLast σ k hH p hHBound L _ _ _ (H0.trans hBound0) s2 (((e.transfer _ L ℂ ψ 0 k 0 (algebraMap K L ∘ τ)).1 _).1 ?_))
  have q := ac α
  rw [← map_map, ProjectiveVarieties2.E.MatrixMap.matrix_substitution_map, coeff_map] at q
  exact q
