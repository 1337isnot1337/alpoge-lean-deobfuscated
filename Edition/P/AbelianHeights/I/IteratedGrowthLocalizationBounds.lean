/- Reading edition
Proves size bounds for constants, products and determinants, iterate-of-growth
inequalities and minor spanning criteria, then assembles bounded localization data with
controlled presentations.
-/

module
public import P.AbelianHeights.C.CechVanishingForLocalizedGradedRings
public import P.AbelianHeights.C.CechVanishingBaseChange
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.AbelianHeights2 Fintype
open scoped Nat

variable {g : ℕ}

section Laws

private theorem bounded_mono194 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem bounded_natCast2 {σ : Type} {g : ℕ} (m : ℕ) (hm : m ≤ 2 ^ g) :
    Bounded2 g (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 m (by simpa using hm)

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using bounded_natCast2 (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem bounded_mul7 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow4 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_finset_sum8 {σ τ : Type} {g : ℕ} (S : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ j ∈ S, Bounded2 g (f j)) : Bounded2 (g + S.card) (∑ j ∈ S, f j) :=
  ((polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S f hf).1

private theorem bounded_det6 {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ a b, Bounded2 g (M a b)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize2 g y x)
    (hle : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, bounded_mono194 hle hb, he⟩

private theorem map_aeval_int {R S Λ : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : Λ → R)
    (P : MvPolynomial Λ ℤ) : f (aeval w P) = aeval (fun l => f (w l)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

end Laws

section OrderedLevels

variable {G : ℕ → ℕ} (hG : Good G) (s : ℕ)
include hG

private theorem le_iterate_succ_of_le_add_two_pow {i x : ℕ} (h : x ≤ (G^[i] s + 2) ^ (G^[i] s + 2)) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact h.trans (hG.2 _)

private theorem iterate_le_iterate_of_le35 {i j : ℕ} (hij : i ≤ j) : G^[i] s ≤ G^[j] s := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (le_iterate_succ_of_le_add_two_pow hG s ?_)
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

private theorem le_iterate_of_le_iterate_of_le4 {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) : x ≤ G^[j] s :=
  hx.trans (iterate_le_iterate_of_le35 hG s hij)

private theorem pow_le_iterate_succ7 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x ^ y ≤ G^[i + 1] s :=
  le_iterate_succ_of_le_add_two_pow hG s ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem le_next_iterate_of_le_sq {i x : ℕ} (hx : x ≤ (G^[i] s + 2) ^ 2) : x ≤ G^[i + 1] s :=
  le_iterate_succ_of_le_add_two_pow hG s (hx.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem add_le_iterate_succ10 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x + y ≤ G^[i + 1] s :=
  le_next_iterate_of_le_sq hG s (by nlinarith)

private theorem mul_le_iterate_succ10 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x * y ≤ G^[i + 1] s :=
  le_next_iterate_of_le_sq hG s (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))

private theorem factorial_le_next_iterate {i x : ℕ} (hx : x ≤ G^[i] s) : x ! ≤ G^[i + 1] s :=
  (Nat.factorial_le_pow x).trans (pow_le_iterate_succ7 hG s hx hx)

private theorem two_le_iterate_of_one_le {i : ℕ} (hi : 1 ≤ i) : 2 ≤ G^[i] s := by
  refine le_iterate_of_le_iterate_of_le4 hG s (i := 1) ?_ hi
  rw [Function.iterate_one]
  exact (Nat.le_add_left 2 s).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))

end OrderedLevels

section Helpers11

private theorem span_minors_eq_top {B B' J C : Type} [CommRing B] [CommRing B'] [Algebra ℚ B'] [Algebra B B']
    [Finite C] (v : J → C → B) {r N₀ : ℕ} (hN₀ : 0 < N₀)
    (h : ∀ (A : Type) [Field A] (x : B →+* A), (N₀ : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b j => x (v (β b) j)) :
    Ideal.span (Set.range fun p : (Fin r → J) × (Fin r → C) =>
      algebraMap B B' (Matrix.of fun a b => v (p.1 b) (p.2 a)).det) = ⊤ := by
  classical
  by_contra hNonzero
  obtain ⟨𝔪, hMax, hle⟩ := Ideal.exists_le_maximal _ hNonzero
  let x : B →+* 𝔪.ResidueField := (algebraMap B' 𝔪.ResidueField).comp (algebraMap B B')
  have hN : (N₀ : 𝔪.ResidueField) ≠ 0 := by
    rw [← map_natCast ((algebraMap B' 𝔪.ResidueField).comp (algebraMap ℚ B')) N₀]
    exact (map_ne_zero _).mpr (by exact_mod_cast hN₀.ne')
  obtain ⟨β, hβ⟩ := h _ x hN
  obtain ⟨γ, hγ⟩ := exists_eval_det_ne_zero_of_linear_independent (fun b j => x (v (β b) j)) hβ
  apply hγ
  have hmem : algebraMap B B' (Matrix.of fun a b => v (β b) (γ a)).det ∈ 𝔪 :=
    hle (Ideal.subset_span ⟨(β, γ), rfl⟩)
  have h0 := (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mpr hmem
  rw [← RingHom.comp_apply, RingHom.map_det] at h0
  exact h0

private theorem linearIndependent_of_det_ne_zero {B A J C : Type} [CommRing B] [Field A] (x : B →+* A)
    (v : J → C → B) {r : ℕ} (β : Fin r → J) (γ : Fin r → C)
    (h : x (Matrix.of fun a b => v (β b) (γ a)).det ≠ 0) :
    LinearIndependent A fun b j => x (v (β b) j) := by
  rw [RingHom.map_det] at h
  have hcols := Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  refine LinearIndependent.of_comp (LinearMap.funLeft A A γ) ?_
  have e : (LinearMap.funLeft A A γ) ∘ (fun b j => x (v (β b) j)) =
      fun b => Matrix.transpose (x.mapMatrix (Matrix.of fun a b => v (β b) (γ a))) b := by
    funext b a
    rfl
  rw [e]
  exact hcols

end Helpers11

section Hull

variable {R K Λ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] (w : Λ → R) (h : R)

private abbrev invGensWithDenom : Option Λ → K := fun o => o.elim (algebraMap R K h)⁻¹ fun l => algebraMap R K (w l)

private theorem algebraMap_mem_adjoin_gens (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    (a : R) :
    algebraMap R K a ∈ rationalAdjoin (invGensWithDenom (K := K) w h) := by
  obtain ⟨P, rfl⟩ := hw a
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp =>
    simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (f := invGensWithDenom (K := K) w h) (some l)))

private theorem inv_mem_adjoin_gens {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) :
    (algebraMap R K d)⁻¹ ∈ rationalAdjoin (invGensWithDenom (K := K) w h) := by
  rw [hd, mul_inv, ← map_natCast (algebraMap ℚ K), ← map_inv₀]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_range_self (f := invGensWithDenom (K := K) w h) none))

private theorem localized_mem_adjoin_gens (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) (z : rationalization (adjoinInverse K d) K) :
    (z : K) ∈ rationalAdjoin (invGensWithDenom (K := K) w h) := by
  have hB : ∀ b : adjoinInverse K d, (b : K) ∈ rationalAdjoin (invGensWithDenom (K := K) w h) := by
    rintro ⟨b, hb⟩
    change b ∈ _
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact inv_mem_adjoin_gens w h hd
    | algebraMap a => exact algebraMap_mem_adjoin_gens w h hw a
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨z, hz⟩ := z
  change z ∈ _
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    change ((m : K))⁻¹ ∈ _
    rw [← map_natCast (algebraMap ℚ K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  | algebraMap b => exact hB b
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end Hull

theorem exists_bounded_localization_data {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : Good G) (hA : IsAdmissibleGrowth G) {s : ℕ}
    (hBoundedGen : IsSizedOverIndependent s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded2 s (H i)) (hEvalNe38 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (hNormNe9 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hN' : N ∣ (G^[25] s)!) (i : κ) {ν : Type} [Fintype ν] (hgs : g ≤ s) (hν : Fintype.card ν ≤ s)
    (P : ChartDerivationData (adjoinInverse K (D i)) ν g y)
    (P' : ChartDerivationData (rationalization (adjoinInverse K (D i)) K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f)
    (hc : P'.coordinates2 = P.coordinates2) (hWitness : P'.volume = P.volume) (c₀ : ι) (hf : P'.DerivationsDetectDifferentials c₀)
    [LinearOrder ι] (hStep3 : isChartwiseSmooth (rationalization (adjoinInverse K (D i)) K) y)
    (hg' : HasHomogeneousRelations (rationalization (adjoinInverse K (D i)) K) y)
    (hStepBound25 : ∀ 𝔪 : Ideal (rationalization (adjoinInverse K (D i)) K), 𝔪.IsMaximal →
      ∃ s' : Algebra.adjoin (rationalization (adjoinInverse K (D i)) K) (Set.range y) →ₐ[rationalization (adjoinInverse K (D i)) K]
        rationalization (adjoinInverse K (D i)) K, s' ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hAllAlgebras : ∀ (B' : Type) [CommRing B'] [Algebra (adjoinInverse K (D i)) B'] (q m : ℕ), G^[20] s ≤ m →
      AlgebraicTools.CechCocycleIsCoboundary (AlgebraicTools.mulVarTensor (RingHom.ker (aeval (R := adjoinInverse K (D i)) y)) (Unit →₀ B'))
      (AlgebraicTools.gradedImageTensor (RingHom.ker (aeval (R := adjoinInverse K (D i)) y)) (Unit →₀ B')) q m)
    (hp : Module.Projective (adjoinInverse K (D i)) (gradedPiece (adjoinInverse K (D i)) y (G^[20] s))) {r L : ℕ}
    (hr : Module.finrank (adjoinInverse K (D i)) (gradedPiece (adjoinInverse K (D i)) y (G^[20] s)) = r + 1)
    (l : Fin L → gradedPiece (adjoinInverse K (D i)) y ((G^[20] s) + 2) →ₗ[adjoinInverse K (D i)] adjoinInverse K (D i))
    (V : Fin L → (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ) (hLLe10 : L ≤ G^[40] s)
    (hVs : ∀ j γ, Bounded2 (G^[40] s) (V j γ))
    (hLEval : ∀ j γ, l j ⟨indexedProduct y γ, monomialProduct_mem_gradedPiece _ _ _⟩ = algebraMap R (adjoinInverse K (D i)) (aeval w (V j γ)))
    (hsplit : ∃ t : Fin L → gradedPiece (adjoinInverse K (D i)) y ((G^[20] s) + 2), ∀ u, u = ∑ j, l j u • t j)
    (hExistsCoeff5 : ∀ (E : Fin g → ν) (j : Fin g) (β : Fin (G^[20] s) → ι), ∃ (C : (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ)
      (e m' : ℕ), (∀ γ, Bounded2 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m' ∧ m' ∣ (G^[10] s)! ∧
      algebraMap R K ((m' : R) * aeval w (H i)) ^ e *
        (y c₀ ^ ((G^[20] s) + 2) * P.field E j (indexedProduct y β / y c₀ ^ (G^[20] s))) =
        ∑ γ, algebraMap R K (aeval w (C γ)) * indexedProduct y γ) :
    ∃ badLocus : ℕ, 0 < badLocus ∧ badLocus ∣ (G^[60] s)! ∧ ∀ (A : Type) [Field A] (x : adjoinInverse K (D i) →+* A), (badLocus : A) ≠ 0 →
      ∃ β : Fin r → Fin (G^[20] s) → ι, LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l j.2.2
        ⟨_, P.scaled_field_div_mem_graded_piece hy j.1 j.2.1 c₀ (monomialProduct_mem_gradedPiece _ y (β b))⟩) := by
  classical
  obtain ⟨τ, _, yb, hind, hτ, hcard, hsize⟩ := hBoundedGen
  rw [Fintype.card_sum] at hcard
  have hRDomain : IsDomain R := hinj.isDomain _
  have hHK : algebraMap R K (aeval w (H i)) ≠ 0 := fun h0 => hEvalNe38 i (hinj (by rw [h0, map_zero]))
  have hNNe : (N : K) ≠ 0 := by exact_mod_cast hNormNe9.ne'
  have hDImage : algebraMap R K (D i) = N * algebraMap R K (aeval w (H i)) := by rw [hD, map_mul, map_natCast]
  have hD0 : D i ≠ 0 := fun h0 => mul_ne_zero hNNe hHK (by rw [← hDImage, h0, map_zero])
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ (aeval w).toRingHom hw
  have : IsLocalization.Away (D i) (adjoinInverse K (D i)) := isLocalization_away hinj hD0
  have : IsNoetherianRing (adjoinInverse K (D i)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (D i)) _ inferInstance
  obtain ⟨N₀, hN₀, hN0Spec⟩ := gradedPiece_bound_of_rationalization hy P P' hd hc hWitness c₀ hf hStep3 hg' hStepBound25 (n₀ := G^[20] s)
    (fun B' _ _ q m hm => cech_vanishing_of_base_change y (fun B'' _ _ => hAllAlgebras B'' q m hm) B') le_rfl hp hr l hsplit
  set val : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → adjoinInverse K (D i) := fun β j => l j.2.2
    ⟨_, P.scaled_field_div_mem_graded_piece hy j.1 j.2.1 c₀ (monomialProduct_mem_gradedPiece _ y β)⟩ with hValEq14
  have htop := span_minors_eq_top (B' := rationalization (adjoinInverse K (D i)) K) val hN₀ hN0Spec
  obtain ⟨c, hc1⟩ := Ideal.mem_span_range_iff_exists_fun.mp (htop ▸ Submodule.mem_top :
    (1 : rationalization (adjoinInverse K (D i)) K) ∈ _)
  choose coeffPoly4 e m' hC he hmPrime hm' heq using hExistsCoeff5
  have hentry : ∀ β (j : (Fin g → ν) × Fin g × Fin L),
      algebraMap R (adjoinInverse K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β * val β j =
        ∑ γ, algebraMap R (adjoinInverse K (D i)) (aeval w (coeffPoly4 j.1 j.2.1 β γ)) *
          algebraMap R (adjoinInverse K (D i)) (aeval w (V j.2.2 γ)) := by
    intro β j
    have hpc : algebraMap R (adjoinInverse K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β •
        (⟨_, P.scaled_field_div_mem_graded_piece hy j.1 j.2.1 c₀ (monomialProduct_mem_gradedPiece _ y β)⟩ :
          gradedPiece (adjoinInverse K (D i)) y (G^[20] s + 2)) =
        ∑ γ, algebraMap R (adjoinInverse K (D i)) (aeval w (coeffPoly4 j.1 j.2.1 β γ)) •
          (⟨indexedProduct y γ, monomialProduct_mem_gradedPiece _ _ _⟩ : gradedPiece (adjoinInverse K (D i)) y (G^[20] s + 2)) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      simp only [Submodule.coe_smul, Algebra.smul_def, map_pow]
      exact heq j.1 j.2.1 β
    have := congrArg (l j.2.2) hpc
    simp only [map_smul, map_sum, hLEval, smul_eq_mul] at this
    exact this
  let scaledPoly : MvPolynomial Λ ℤ := MvPolynomial.C (((G^[10] s)! : ℕ) : ℤ) * H i
  let Q : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → MvPolynomial Λ ℤ := fun β j =>
    scaledPoly ^ (G^[30] s - e j.1 j.2.1 β) * MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) *
      ∑ γ, coeffPoly4 j.1 j.2.1 β γ * V j.2.2 γ
  have hQ : ∀ β j, algebraMap R (adjoinInverse K (D i)) (aeval w scaledPoly) ^ G^[30] s * val β j =
      algebraMap R (adjoinInverse K (D i)) (aeval w (Q β j)) := by
    intro β j
    obtain ⟨q, hq⟩ := hm' j.1 j.2.1 β
    obtain ⟨k, hk⟩ : ∃ k, G^[30] s = k + e j.1 j.2.1 β := ⟨_, (Nat.sub_add_cancel (he _ _ _)).symm⟩
    have hFactDiv : (G^[10] s)! / m' j.1 j.2.1 β = q := by rw [hq, Nat.mul_div_cancel_left _ (hmPrime _ _ _)]
    have h1 := hentry β j
    simp only [Q, scaledPoly]
    rw [hFactDiv, hk, Nat.add_sub_cancel, hq]
    simp only [map_mul, map_pow, map_sum, Nat.cast_mul, map_natCast] at h1 ⊢
    linear_combination ((((m' j.1 j.2.1 β : ℕ) : adjoinInverse K (D i)) * (q : adjoinInverse K (D i)) *
      algebraMap R (adjoinInverse K (D i)) (aeval w (H i))) ^ k * (q : adjoinInverse K (D i)) ^ e j.1 j.2.1 β) * h1
  let IndexSet2 := (Fin r → Fin (G^[20] s) → ι) × (Fin r → (Fin g → ν) × Fin g × Fin L)
  let minor : IndexSet2 → adjoinInverse K (D i) := fun p => (Matrix.of fun a b => val (p.1 b) (p.2 a)).det
  let detPoly : IndexSet2 → MvPolynomial Λ ℤ := fun p => (Matrix.of fun a b => Q (p.1 b) (p.2 a)).det
  have hMinorEq : ∀ p, algebraMap R (adjoinInverse K (D i)) (aeval w scaledPoly) ^ (G^[30] s * r) * minor p =
      algebraMap R (adjoinInverse K (D i)) (aeval w (detPoly p)) := by
    intro p
    have e1 : ((algebraMap R (adjoinInverse K (D i))).comp (aeval w).toRingHom).mapMatrix
        (Matrix.of fun a b => Q (p.1 b) (p.2 a)) =
        (algebraMap R (adjoinInverse K (D i)) (aeval w scaledPoly) ^ G^[30] s) • Matrix.of fun a b => val (p.1 b) (p.2 a) := by
      refine Matrix.ext fun a b => ?_
      exact (hQ (p.1 b) (p.2 a)).symm
    have e2 := congrArg Matrix.det e1
    rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin, ← pow_mul] at e2
    exact e2.symm
  have hΛ : Fintype.card Λ ≤ s := by omega
  have hι : Fintype.card ι ≤ s := by omega
  have hSizeW : ∀ l', AlgOfSize2 s yb (algebraMap R K (w l')) := fun l' => hsize (Sum.inl l')
  have hA1_2 := hA.1.1.2.1
  have hA4_2 := hA.2.2.2.1
  have hRLeCard : r + 1 ≤ Fintype.card ι ^ G^[20] s := by
    have hpc : gradedPiece (adjoinInverse K (D i)) y (G^[20] s) =
        Submodule.span (adjoinInverse K (D i)) (Set.range fun β : Fin (G^[20] s) → ι => indexedProduct y β) :=
      le_antisymm (gradedPiece_le_span_monomials y _)
        (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact monomialProduct_mem_gradedPiece _ y β))
    rw [← hr, hpc]
    exact (finrank_range_le_card (R := adjoinInverse K (D i)) fun β : Fin (G^[20] s) → ι => indexedProduct y β).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  set sizeBound := G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s +
    (G^[30] s + G^[40] s + Fintype.card (Fin (G^[20] s + 2) → ι)) with hUnitEval
  have hBoundedProd : Bounded2 ((G^[10] s)! + s) scaledPoly :=
    bounded_mul7 (bounded_natCast2 _ Nat.lt_two_pow_self.le) (hH i)
  have hQb : ∀ β j, Bounded2 sizeBound (Q β j) := by
    intro β j
    have h1 := bounded_mono194 (Nat.mul_le_mul_right _ (Nat.sub_le (G^[30] s) (e j.1 j.2.1 β)))
      (bounded_pow4 hBoundedProd (G^[30] s - e j.1 j.2.1 β))
    have h2 : Bounded2 ((G^[10] s)! ^ G^[30] s)
        (MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) : MvPolynomial Λ ℤ) := by
      have hle : ((G^[10] s)! / m' j.1 j.2.1 β) ^ e j.1 j.2.1 β ≤ 2 ^ ((G^[10] s)! ^ G^[30] s) :=
        ((Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans
          (Nat.pow_le_pow_right (Nat.factorial_pos _) (he _ _ _))).trans Nat.lt_two_pow_self.le
      have := bounded_natCast2 (σ := Λ) _ hle
      rwa [Nat.cast_pow] at this
    have h3 := bounded_finset_sum8 Finset.univ (fun γ => coeffPoly4 j.1 j.2.1 β γ * V j.2.2 γ)
      (fun γ _ => bounded_mul7 (hC j.1 j.2.1 β γ) (hVs j.2.2 γ))
    rw [Finset.card_univ] at h3
    exact bounded_mul7 (bounded_mul7 h1 h2) h3
  set detBound := r * (sizeBound + r) + s with hgEq
  have hBoundedDet : ∀ p, Bounded2 detBound (detPoly p) := fun p => by
    have := bounded_det6 (Matrix.of fun a b => Q (p.1 b) (p.2 a)) fun a b => hQb _ _
    rw [Fintype.card_fin] at this
    exact bounded_mono194 (Nat.le_add_right _ _) this
  let E : IndependentParameterField := IndependentParameterField.mk K τ yb hind
  have hSLeWeighted : s ≤ detBound := Nat.le_add_left _ _
  have hDetSize : ∀ p, AlgOfSize2 (G detBound) yb (aeval (fun l' => algebraMap R K (w l')) (detPoly p)) := fun p =>
    (hA1_2 E detBound Λ).1 (fun l' => algebraMap R K (w l')) _ (fun l' => alg_of_size_mono2 (hSizeW l') hSLeWeighted)
      ⟨detPoly p, 1, hBoundedDet p, bounded_one detBound, by simp, by simp⟩
  have hAevalComm : aeval (fun l' => algebraMap R K (w l')) (H i) = algebraMap R K (aeval w (H i)) :=
    (map_aeval_int _ _ _).symm
  have hInvSize : AlgOfSize2 (G s) yb (algebraMap R K (aeval w (H i)))⁻¹ :=
    (hA1_2 E s Λ).1 (fun l' => algebraMap R K (w l')) _ hSizeW
      ⟨1, H i, bounded_one s, hH i, by rw [hAevalComm]; exact hHK, by rw [hAevalComm, mul_inv_cancel₀ hHK, map_one]⟩
  have hOneBound3 : AlgOfSize2 (G s) yb (1 : K) :=
    (hA1_2 E s Λ).1 (fun l' => algebraMap R K (w l')) _ hSizeW
      ⟨1, 1, bounded_one s, bounded_one s, by simp, by simp⟩
  set g' := G detBound + G s + Fintype.card IndexSet2 + s + 1 with hg'
  have hSLeG : s ≤ G s := (Nat.le_add_right s 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))
  have hEvalEq22 : algebraMap R K (aeval w scaledPoly) = ((G^[10] s)! : ℕ) * algebraMap R K (aeval w (H i)) := by
    simp [scaledPoly]
  have hEvalNe9 : algebraMap R K (aeval w scaledPoly) ≠ 0 := by
    rw [hEvalEq22]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') hHK
  have hAevalDet : ∀ p, aeval (fun l' => algebraMap R K (w l')) (detPoly p) =
      algebraMap R K (aeval w scaledPoly) ^ (G^[30] s * r) * (minor p : K) := by
    intro p
    rw [← map_aeval_int, show algebraMap R K (aeval w (detPoly p)) =
      ((algebraMap R (adjoinInverse K (D i)) (aeval w (detPoly p)) : adjoinInverse K (D i)) : K) from rfl, ← hMinorEq p]
    rfl
  have hSumEqOne : ∑ p, (c p : K) * (minor p : K) = 1 := by
    have := congrArg (fun z : rationalization (adjoinInverse K (D i)) K => (z : K)) hc1
    simpa using this
  obtain ⟨badLocus, a, hLocusProp, hAProp, -, hUnit8⟩ := hA4_2 E g' (Option Λ) IndexSet2 Unit
    (invGensWithDenom (K := K) w (aeval w (H i))) (fun q => aeval (fun l' => algebraMap R K (w l')) (detPoly q.1))
    (fun _ => (1 : K))
    ⟨hτ.trans (by omega), by simp [Fintype.card_option]; omega, fun o => by
      cases o with
      | none => exact alg_of_size_mono2 hInvSize (by omega)
      | some l' => exact alg_of_size_mono2 (hSizeW l') (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun q => alg_of_size_mono2 (hDetSize q.1) (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun _ => alg_of_size_mono2 hOneBound3 (by omega)⟩ (by omega)
    ⟨fun p => ⟨(c p : K) * (algebraMap R K (aeval w scaledPoly) ^ (G^[30] s * r))⁻¹,
      mul_mem (localized_mem_adjoin_gens w _ hw hDImage (c p))
        (by rw [← inv_pow]; exact pow_mem (inv_mem_adjoin_gens w _ hEvalEq22) _)⟩, fun _ => by
      simp only [hAevalDet]
      rw [← hSumEqOne]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp⟩
  have hGLeIter : g' ≤ G^[51] s := by
    have L' := fun {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) => le_iterate_of_le_iterate_of_le4 hG s hx hij
    have hs0 : s ≤ G^[0] s := le_rfl
    have hFactLe : (G^[10] s)! ≤ G^[11] s := factorial_le_next_iterate hG s le_rfl
    have hFactAddLe : (G^[10] s)! + s ≤ G^[12] s := add_le_iterate_succ10 hG s hFactLe (L' hs0 (by norm_num))
    have hA1 : G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s ≤ G^[32] s :=
      add_le_iterate_succ10 hG s (mul_le_iterate_succ10 hG s le_rfl (L' hFactAddLe (by norm_num)))
        (pow_le_iterate_succ7 hG s (L' hFactLe (by norm_num)) le_rfl)
    have hn2 : G^[20] s + 2 ≤ G^[21] s := add_le_iterate_succ10 hG s le_rfl (two_le_iterate_of_one_le hG s (by norm_num))
    have hγ : Fintype.card (Fin (G^[20] s + 2) → ι) ≤ G^[22] s := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact pow_le_iterate_succ7 hG s (L' (hι.trans hs0) (by norm_num)) hn2
    have hScaleLe : sizeBound ≤ G^[43] s :=
      add_le_iterate_succ10 hG s (L' hA1 (by norm_num))
        (add_le_iterate_succ10 hG s (add_le_iterate_succ10 hG s (L' le_rfl (by norm_num)) le_rfl) (L' hγ (by norm_num)))
    have hβ : Fintype.card ι ^ G^[20] s ≤ G^[21] s := pow_le_iterate_succ7 hG s (L' (hι.trans hs0) (by norm_num)) le_rfl
    have hr' : r ≤ G^[21] s := by omega
    have hWeightedLe : detBound ≤ G^[46] s :=
      add_le_iterate_succ10 hG s (mul_le_iterate_succ10 hG s (L' hr' (by norm_num))
        (add_le_iterate_succ10 hG s hScaleLe (L' hr' (by norm_num)))) (L' hs0 (by norm_num))
    have hLe47 : G detBound ≤ G^[47] s := by
      rw [Function.iterate_succ_apply']
      exact hG.1 hWeightedLe
    have hGsLe : G s ≤ G^[47] s := L' (by rw [Function.iterate_one]) (by norm_num)
    have hMI : Fintype.card IndexSet2 ≤ G^[44] s := by
      simp only [IndexSet2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have hCardPowLe : Fintype.card ν ^ g ≤ G^[1] s := pow_le_iterate_succ7 hG s (hν.trans hs0) (hgs.trans hs0)
      have hGLLe : g * L ≤ G^[41] s := mul_le_iterate_succ10 hG s (L' (hgs.trans hs0) (by norm_num)) hLLe10
      have hcol : Fintype.card ν ^ g * (g * L) ≤ G^[42] s := mul_le_iterate_succ10 hG s (L' hCardPowLe (by norm_num)) hGLLe
      exact mul_le_iterate_succ10 hG s (pow_le_iterate_succ7 hG s (L' hβ (by norm_num)) (L' hr' (by norm_num)))
        (pow_le_iterate_succ7 hG s hcol (L' hr' (by norm_num)))
    exact add_le_iterate_succ10 hG s (add_le_iterate_succ10 hG s (add_le_iterate_succ10 hG s (add_le_iterate_succ10 hG s hLe47 hGsLe)
      (L' hMI (by norm_num))) (L' hs0 (by norm_num)))
      (L' (i := 1) (one_le_two.trans (two_le_iterate_of_one_le hG s le_rfl)) (by norm_num))
  refine ⟨badLocus, hLocusProp, Nat.dvd_factorial hLocusProp (hAProp.trans ?_), fun A _ x hx => ?_⟩
  · calc G g' ≤ G (G^[51] s) := hG.1 hGLeIter
      _ = G^[52] s := (Function.iterate_succ_apply' G 51 s).symm
      _ ≤ G^[60] s := iterate_le_iterate_of_le35 hG s (by norm_num)
  by_contra imported_bound_spec
  have hMinorZero : ∀ p : IndexSet2, x (minor p) = 0 := fun p => by
    by_contra hp
    exact imported_bound_spec ⟨p.1, linearIndependent_of_det_ne_zero x val p.1 p.2 hp⟩
  let scaledInv : adjoinInverse K (D i) := (N : adjoinInverse K (D i)) *
    ⟨(algebraMap R K (D i))⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let pointVals : Option Λ → adjoinInverse K (D i) := fun o => o.elim scaledInv fun l' => algebraMap R (adjoinInverse K (D i)) (w l')
  have hwB : (fun o => algebraMap (adjoinInverse K (D i)) K (pointVals o)) = invGensWithDenom (K := K) w (aeval w (H i)) := by
    funext o
    cases o with
    | none =>
      change (N : K) * (algebraMap R K (D i))⁻¹ = (algebraMap R K (aeval w (H i)))⁻¹
      rw [hDImage]
      field_simp
    | some l' => rfl
  have hLocusSum : (badLocus : adjoinInverse K (D i)) = ∑ p : IndexSet2, aeval pointVals (a p) *
      (algebraMap R (adjoinInverse K (D i)) (aeval w scaledPoly) ^ (G^[30] s * r) * minor p) := by
    apply FaithfulSMul.algebraMap_injective (adjoinInverse K (D i)) K
    have := hUnit8 ()
    rw [mul_one] at this
    rw [map_natCast, map_sum, this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, map_aeval_int, hwB, hAevalDet p]
    rfl
  apply hx
  rw [← map_natCast x, hLocusSum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_mul, map_mul, hMinorZero p, mul_zero, mul_zero]

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
