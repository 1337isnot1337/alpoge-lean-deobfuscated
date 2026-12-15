/- Reading edition
Relates homogenized and dehomogenized evaluations up to units after inverting chart
denominators, showing that the encoded chart equations vanish exactly when the reduced
cone equations do, establishing encoding validity.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly

section Lemmas7

private theorem aeval_homogenize_eq {ι W : Type} [CommRing W] (T : ι → Prop)
    [DecidablePred T] (n : ι) (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (homogenize14 T n E) = f n ^ (E.support.sup (markedDegree T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (markedDegree T)
  conv_rhs => rw [E.as_sum]
  simp only [homogenize14, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : markedDegree T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have hProdEq : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ markedDegree T m := by
    simp only [Finsupp.prod, markedDegree, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [hProdEq]
  have hD : f n ^ D = f n ^ (D - markedDegree T m) * f n ^ markedDegree T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ markedDegree T m * u ^ markedDegree T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - markedDegree T m)) * hu'

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def normalizeByDen {R : Type} [CommRing R] (f : AtlasAssembly 𝒞 d₀ d' → R)
    (t : AtlasAssembly 𝒞 d₀ d') : R :=
  if isCopyCoord true t then f t * Ring.inverse (f (den true))
  else if isCopyCoord false t then f t * Ring.inverse (f (den false))
  else if isTransitionCoord t then f t * Ring.inverse (f sharedDen) else f t

private theorem aeval_dehomogenize_unit {R : Type} [CommRing R] (f : AtlasAssembly 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f sharedDen))
    (E : CoordPoly 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval f (homogenizeAll E) = U * aeval (normalizeByDen f) E := by
  classical
  unfold homogenizeAll
  rw [aeval_homogenize_eq _ _ f _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aeval_homogenize_eq _ _ _ (Ring.inverse (f (den false))) (by
    simpa [isCopyCoord, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aeval_homogenize_eq _ _ _ (Ring.inverse (f sharedDen)) (by
    simpa [isCopyCoord, sharedDen] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [isCopyCoord, den]
  have e₂ : ¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true sharedDen := by
    simp [isCopyCoord, sharedDen]
  have e₃ : ¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false sharedDen := by
    simp [isCopyCoord, sharedDen]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg₂ (· * ·) rfl ?_⟩
  congr 2
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [normalizeByDen, isCopyCoord, isTransitionCoord, den, sharedDen]

end Lemmas7

section Relations

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem generic_poly_monic_degree (c : Bool) :
    (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (extMinpolyCoeffCoord c k) : CoordPoly 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [extMinpoly, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem map_aeval_side_coordinates {R : Type} [CommRing R] (ψ : CoordPoly 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G).map ψ =
      aeval (fun v => (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG]

private theorem reduced_vanishing_iff {R : Type} [CommRing R] (ψ : CoordPoly 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (∀ k, ψ (reducedCoords2 c (aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      G ∈ Ideal.comap (aeval fun v => (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
        (Ideal.span {(extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := by
  have hc := generic_poly_monic_degree (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← Polynomial.modByMonic_eq_zero_iff_dvd
    (hc.1.map ψ), ← map_aeval_side_coordinates, ← Polynomial.map_modByMonic ψ hc.1]
  set r := aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G %ₘ extMinpoly c
  have hr : ∀ n, d' ≤ n → r.coeff n = 0 := fun n hn => by
    refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    refine (Polynomial.degree_modByMonic_lt _ hc.1).trans_le ?_
    rw [Polynomial.degree_eq_natDegree hc.1.ne_zero, hc.2]
    exact_mod_cast hn
  change (∀ k : Fin d', ψ (r.coeff k) = 0) ↔ r.map ψ = 0
  constructor
  · intro h
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact h ⟨n, hn⟩
    · rw [hr n (not_lt.1 hn), map_zero]
  · intro h k
    simpa [Polynomial.coeff_map] using congrArg (fun q => q.coeff (k : ℕ)) h

private theorem reduced_vanishing_span_iff {R : Type} [CommRing R] (ψ : CoordPoly 𝒞 d₀ d' →+* R)
    (c : Bool) (s t : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (hst : Ideal.span (s : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = Ideal.span (t : Set _)) :
    (∀ G ∈ s, ∀ k, ψ (reducedCoords2 c (aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      ∀ G ∈ t, ∀ k,
        ψ (reducedCoords2 c (aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0 := by
  have key : ∀ u : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ),
      (∀ G ∈ u, ∀ k,
        ψ (reducedCoords2 c (aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      Ideal.span (u : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
        Ideal.comap (aeval fun v => (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
          (Ideal.span {(extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := fun u => by
    rw [Ideal.span_le]
    constructor
    · intro h G hG
      exact (reduced_vanishing_iff ψ c G).1 (h G (Finset.mem_coe.1 hG))
    · intro h G hG
      exact (reduced_vanishing_iff ψ c G).2 (h (Finset.mem_coe.2 hG))
  rw [key, key, hst]

private theorem equations_vanish_iff2 {R : Type} [CommRing R] (f : AtlasAssembly 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f sharedDen))
    (polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (hSpanEq37 : Ideal.span (polys4 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I) (g e a a' : ℕ) :
    (∀ i, aeval f (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
      ∀ i, aeval f (generatorEquations (d₀ := d₀) (d' := d') polys4 g e a a' i) = 0 := by
  have hz : ∀ E : CoordPoly 𝒞 d₀ d',
      aeval f (homogenizeAll E) = 0 ↔ (aeval (normalizeByDen f)).toRingHom E = 0 := fun E => by
    obtain ⟨U, hU, hE⟩ := aeval_dehomogenize_unit f h₁ h₂ h₃ E
    rw [hE, hU.mul_right_eq_zero]
    rfl
  have hrel : Ideal.span (𝒞.idealGenerators : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have key : ∀ c, (∀ G ∈ 𝒞.idealGenerators, ∀ k, aeval f (homogenizeAll
        (reducedCoords2 c (aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0) ↔
      ∀ G ∈ polys4, ∀ k, aeval f (homogenizeAll
        (reducedCoords2 c (aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0 := fun c => by
    simp only [hz]
    exact reduced_vanishing_span_iff _ c _ _ (hrel.trans hSpanEq37.symm)
  constructor
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).1 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).2 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))

private theorem aeval_int_cast_rat_eq_cast_eval (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ) (E : CoordPoly 𝒞 d₀ d') :
    aeval (fun t => (ζ t : ℚ)) E = ((eval ζ E : ℤ) : ℚ) := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add E F hE hF => simp [hE, hF]
  | mul_X E v hE => simp [hE]

end Relations

theorem ratio_bezout_encoding_valid : GeneratorEquationsEquivalent := by
  intro 𝒞 d₀ d' g e a a' a₀ α polys4 hSpanEq37
  refine ⟨fun ζ h₁ h₂ h₃ => ?_, fun p _ S _ _ x hunit => ?_⟩
  · have hcast : ∀ E : CoordPoly 𝒞 d₀ d',
        eval ζ E = 0 ↔ aeval (fun t => (ζ t : ℚ)) E = 0 := fun E => by
      rw [aeval_int_cast_rat_eq_cast_eval, Int.cast_eq_zero]
    simp only [hcast]
    exact equations_vanish_iff2 _ (isUnit_iff_ne_zero.2 (by exact_mod_cast h₁))
      (isUnit_iff_ne_zero.2 (by exact_mod_cast h₂)) (isUnit_iff_ne_zero.2 (by exact_mod_cast h₃))
      polys4 hSpanEq37 g e a a'
  · have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    have hu := isUnit_iff_ne_zero.mp hunit
    simp only [nondegeneracyPoly, map_mul, aeval_X, WittVector.mul_coeff_zero, mul_ne_zero_iff] at hu
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩, -⟩, -⟩, -⟩ := hu
    exact equations_vanish_iff2 x (WittVector.isUnit_of_coeff_zero_ne_zero _ h₁)
      (WittVector.isUnit_of_coeff_zero_ne_zero _ h₂) (WittVector.isUnit_of_coeff_zero_ne_zero _ h₃)
      polys4 hSpanEq37 g e a a'

end ArithmeticCore.AbelianHeights2
