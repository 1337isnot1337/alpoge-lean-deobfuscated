/- Reading edition
Combines size bounds for sums, products, powers and determinants to show the entries,
pivot determinant, kernel entries, minor polynomials, numerators and denominators are
bounded by iterates of a growth function.
-/

module
public import P.AbelianHeights.P.PivotMinorPolynomialCoordinates
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction

open MvPolynomial Matrix ArithmeticCore.V.Vojta Fintype

section Laws
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem bounded_mul56 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow (hP : Bounded2 g P) (n : ℕ) : Bounded2 (n * g) (P ^ n) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP n

theorem bounded_pderiv [DecidableEq σ] (hP : Bounded2 g P) (i : σ) : Bounded2 (2 * g) (pderiv i P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename50 {τ : Type} (hP : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_neg2 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.1 hP

theorem bounded_one : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

theorem bounded_zero : Bounded2 g (0 : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ g g 0 0).2.1

theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 i

theorem bounded_sum24 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem bounded_prod22 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

theorem bounded_det {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (card τ * (g + card τ)) M.det :=
  (polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Laws

variable {G : ℕ → ℕ} (hG : Good G) {𝒞 : Cone} {g s : ℕ} {𝓗 : ConePolynomialData 𝒞 g} (hS : 𝓗.Sized2 s) {τ : Type}
  [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (minPoly2 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

omit [DecidableEq τ] in
theorem card_le_of_sized (hS : 𝓗.Sized2 s) : card 𝒞.θ ≤ s ∧ card 𝒞.η ≤ s ∧ card 𝒞.Φ ≤ s ∧ card 𝓗.E ≤ s ∧ g ≤ s ∧ 𝒞.k₁ ≤ s := by
  have h := hS.baseLe3
  rw [Fintype.card_sum] at h
  omega

include hG hS

theorem bounded_pairEntry (j : Fin g) (q : τ × 𝓗.E) : Bounded2 (G^[2] s) (baseRowEntry 𝓗 a₀ E₀ j q) := by
  have hTermMem : ∀ c ∈ (Finset.univ : Finset 𝒞.θ),
      Bounded2 (s + 1) (rename Sum.inl (𝓗.R a₀ (E₀ j) q.2 c) * (X (.inr (q.1, .inl c)) : MvPolynomial (Base 𝒞 τ) ℤ)) :=
    fun c _ => bounded_mul56 (bounded_rename50 (hS.forms2.2.2.1 _ _ _ _) _) (bounded_X _)
  refine bounded_mono202 (bounded_sum24 _ _ hTermMem) ?_
  rw [Finset.card_univ]
  exact hG.val_add_le (i := 1) (by simpa using hG.lowerTail s) ((card_le_of_sized hS).1.trans (hG.le_growth_iterate 1 s))


theorem bounded_pivotMinorDet (hk : k ≤ g) : Bounded2 (G^[4] s) (pivotMinorDet 𝓗 a₀ E₀ col σ) := by
  have hkLe10 : k ≤ G^[2] s := hk.trans ((card_le_of_sized hS).2.2.2.2.1.trans (hG.le_growth_iterate 2 s))
  refine bounded_mono202 (bounded_det _ fun i j => bounded_pairEntry hG hS a₀ E₀ _ _) ?_
  rw [Fintype.card_fin]
  exact hG.val_prod_le_add (i := 3) (hG.up hkLe10 (by norm_num)) (hG.val_add_le le_rfl hkLe10)

theorem bounded_adjugate2 (hk : k ≤ g) (i j : Fin k) :
    Bounded2 (G^[4] s) ((pivotMinor (baseRowEntry 𝓗 a₀ E₀) col σ).adjugate i j) := by
  have hkLe10 : k ≤ G^[2] s := hk.trans ((card_le_of_sized hS).2.2.2.2.1.trans (hG.le_growth_iterate 2 s))
  rw [adjugate_apply]
  refine bounded_mono202 (bounded_det (g := G^[2] s) _ fun a b => ?_) ?_
  · rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact bounded_one
      · exact bounded_zero
    · exact bounded_pairEntry hG hS a₀ E₀ _ _
  · rw [Fintype.card_fin]
    exact hG.val_prod_le_add (i := 3) (hG.up hkLe10 (by norm_num)) (hG.val_add_le le_rfl hkLe10)

theorem bounded_kernelRowEntry (hk : k ≤ g) (i : Fin (g - k)) (j : Fin g) :
    Bounded2 (G^[6] s) (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i j) := by
  have hkLe10 : k ≤ G^[4] s := hk.trans ((card_le_of_sized hS).2.2.2.2.1.trans (hG.le_growth_iterate 4 s))
  unfold kernelRowEntry
  rcases σ.symm j with i' | t
  · simp only [Sum.elim_inl]
    split_ifs
    · exact bounded_mono202 (bounded_pivotMinorDet hG hS a₀ E₀ col σ hk) (hG.iterate_growth_le_tower (by norm_num) le_rfl)
    · exact bounded_zero
  · simp only [Sum.elim_inr, vecMul, dotProduct]
    refine bounded_neg2 (bounded_mono202 (bounded_sum24 _ _ fun c _ => bounded_mul56
      (bounded_pairEntry hG hS a₀ E₀ _ _) (bounded_adjugate2 hG hS a₀ E₀ col σ hk c t)) ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.val_add_le (i := 5) (hG.val_add_le (hG.up le_rfl (by norm_num)) le_rfl) (hG.up hkLe10 (by norm_num))

theorem bounded_minorPolynomial (hk : k ≤ g) (I : Fin k → 𝓗.E) : Bounded2 (G^[8] s) (augmentedDeterminant 𝓗 a₀ E₀ col σ I) := by
  have hgs : g ≤ G^[6] s := (card_le_of_sized hS).2.2.2.2.1.trans (hG.le_growth_iterate 6 s)
  refine bounded_mono202 (bounded_det (g := G^[6] s) _ fun a b => ?_) ?_
  · rcases a with i | i
    · exact bounded_kernelRowEntry hG hS a₀ E₀ col σ hk i _
    · exact bounded_mono202 (bounded_rename50 (hS.forms2.2.1 _) _) (hG.le_growth_iterate 6 s)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hk]
    exact hG.val_prod_le_add (i := 7) (hG.up hgs (by norm_num)) (hG.val_add_le le_rfl hgs)

theorem bounded_matrixEntry2 (hk : k ≤ g) (j : BoxIndex 𝓗 k) : Bounded2 (G^[9] s) (clearedNumerators 𝓗 a₀ E₀ col σ j) := by
  have hIterGe : s ≤ G^[8] s := hG.le_growth_iterate 8 s
  rcases j with ⟨i, j⟩ | I | q | c
  · exact bounded_mono202 (bounded_kernelRowEntry hG hS a₀ E₀ col σ hk i j) (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  · exact bounded_mono202 (bounded_mul56 (bounded_rename50 (hS.forms2.2.1 _) _) (bounded_minorPolynomial hG hS a₀ E₀ col σ hk I))
      (hG.val_add_le hIterGe le_rfl)
  · have hr : g - k ≤ s := (Nat.sub_le g k).trans (card_le_of_sized hS).2.2.2.2.1
    refine bounded_mono202 (bounded_rename50 (bounded_mul56 (hS.forms2.2.1 _) (bounded_pow (hS.forms2.1 _) _)) _) ?_
    have h1 : (g - k) * s ≤ G^[1] s := hG.val_prod_le_add (i := 0) hr le_rfl
    exact hG.up (hG.val_add_le (i := 1) (hG.le_growth_iterate 1 s) h1) (by norm_num)
  · exact bounded_one

theorem bounded_derivedEntry (hk : k ≤ g) (hPc : ∀ c, Bounded2 (G s) (minPoly2 c)) (j : BoxIndex 𝓗 k) :
    Bounded2 (G^[9] s) (commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f j) := by
  have hr : g - k ≤ s := (Nat.sub_le g k).trans (card_le_of_sized hS).2.2.2.2.1
  have hkLe10 : k ≤ s := hk.trans (card_le_of_sized hS).2.2.2.2.1
  rcases j with ⟨i, j⟩ | I | q | c | u
  · exact bounded_mono202 (bounded_pivotMinorDet hG hS a₀ E₀ col σ hk) (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  · refine bounded_mono202 (bounded_mul56 (bounded_pow (bounded_pivotMinorDet hG hS a₀ E₀ col σ hk) _)
      (bounded_pow (bounded_rename50 (hS.forms2.2.1 _) _) _)) ?_
    have h1 : (g - k) * G^[4] s ≤ G^[5] s := hG.val_prod_le_add (hr.trans (hG.le_growth_iterate 4 s)) le_rfl
    have h2 : k * s ≤ G^[5] s := hG.up (hG.val_prod_le_add (i := 0) hkLe10 le_rfl) (by norm_num)
    exact hG.up (hG.val_add_le h1 h2) (by norm_num)
  · exact bounded_one
  · refine bounded_mono202 (bounded_rename50 (bounded_pderiv (hPc c) _) _) ?_
    have h2 : 2 ≤ G^[1] s := by have := hG.add_two_le_growth s; simp only [Function.iterate_one]; omega
    exact hG.up (hG.val_prod_le_add (i := 1) h2 le_rfl) (by norm_num)
  · refine bounded_mono202 (bounded_rename50 (bounded_mul56 (bounded_mul56 (hS.forms2.2.2.2 _) (hS.forms2.1 _))
      (hS.forms2.2.1 _)) _) ?_
    have h1 : s + s ≤ G^[1] s := hG.val_add_le (i := 0) le_rfl le_rfl
    exact hG.up (hG.val_add_le (i := 1) h1 (hG.le_growth_iterate 1 s)) (by norm_num)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction
