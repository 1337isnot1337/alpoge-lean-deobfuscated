/- Reading edition
Shows that polynomial evaluation and the affine line grading commute with embedding into
ℚ̄, transfers rectangle representations from a finite place to a compatible absolute
value, and derives the split rectangle bound.
-/

import P.SurfaceInequalities.T.TangentCoordinateStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4 MvPolynomial

namespace SplitRectangleBound

variable {E : Type} [Field E] [NumberField E] [Algebra E Qbar]

omit [NumberField E] in
lemma aeval_up {ι : Type} (x : ι → E) (p : MvPolynomial ι ℤ) :
    aeval (fun i => up (x i)) p = up (aeval x p) :=
  MvPolynomial.aeval_algebraMap_apply Qbar x p

lemma affineLineGrading_up {s : ℕ} (b w : Fin s → E) (π : Fin s × Fin s) :
    dividedDifference4 (fun i => up (b i)) (fun i => up (w i)) π = up (dividedDifference4 b w π) := by
  simp [dividedDifference4]

lemma apply_up_le_and_lt_iff {v : AbsoluteValue Qbar ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (hWitness : ∀ a : E, v (up a) = l a ^ t) (x y : E) :
    (v (up x) ≤ v (up y) ↔ l x ≤ l y) ∧ (v (up x) < v (up y) ↔ l x < l y) := by
  rw [hWitness, hWitness]
  exact ⟨Real.rpow_le_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht,
    Real.rpow_lt_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht⟩

lemma rectangleRepresentation_up {v : AbsoluteValue Qbar ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (hWitness : ∀ a : E, v (up a) = l a ^ t) {s r : ℕ} (b : Fin s → E) (u : Fin r → Fin s → E) (p : ℕ)
    (h : AuxiliaryParameters2 l b u p) : AuxiliaryParameters2 v (fun i => up (b i)) (fun a i => up (u a i)) p := by
  have le := fun x y => (apply_up_le_and_lt_iff ht hWitness x y).1
  have lt := fun x y => (apply_up_le_and_lt_iff ht hWitness x y).2
  have eq : ∀ x y : E, v (up x) = v (up y) → l x = l y := fun x y h =>
    le_antisymm ((le x y).1 h.le) ((le y x).1 h.ge)
  have e1 : v (up (1 : E)) = 1 := by simp
  have l1 : l (1 : E) = 1 := map_one l
  obtain ⟨⟨ρ, c0, h1, h2, h3⟩, hc, hu, hr⟩ := h
  refine ⟨⟨fun a => up (ρ a), fun π => up (c0 π), fun a => ?_, fun π => ?_, fun a π => ?_⟩,
    fun a i => ?_, fun a i hi => ?_, fun a i j l' hj hl heq => ?_⟩
  · have hx : (p : Qbar) * up (ρ a) = up ((p : E) * ρ a) := by simp
    show v ((p : Qbar) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h1 a).trans_eq l1.symm)).trans_eq e1
  · exact ((le _ 1).2 ((h2 π).trans_eq l1.symm)).trans_eq e1
  · have hx : dividedDifference4 (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a) =
        up (dividedDifference4 b (u a) π - c0 π * ρ a) := by simp [dividedDifference4]
    show v (dividedDifference4 (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h3 a π).trans_eq l1.symm)).trans_eq e1
  · have hx : (p : Qbar) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : Qbar) * up (u a i)) ≤ v (up (b i))
    rw [hx]; exact (le _ _).2 (hc a i)
  · have hLB : l (b i) = 1 := (eq (b i) 1 (hi.trans e1.symm)).trans l1
    have hx : (p : Qbar) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : Qbar) * up (u a i)) < 1
    rw [hx]; exact ((lt _ 1).2 ((hu a i hLB).trans_eq l1.symm)).trans_eq e1
  · have hb1 : up (b i) - up (b j) = up (b i - b j) := by simp
    have hb2 : up (b i) - up (b l') = up (b i - b l') := by simp
    have heq' : l (b i - b j) = l (b i - b l') := eq _ _ (by rw [← hb1, ← hb2]; exact heq)
    have hx : (p : Qbar) * (dividedDifference4 (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        dividedDifference4 (fun i => up (b i)) (fun i => up (u a i)) (i, l')) =
        up ((p : E) * (dividedDifference4 b (u a) (i, j) - dividedDifference4 b (u a) (i, l'))) := by simp [dividedDifference4]
    show v ((p : Qbar) * (dividedDifference4 (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        dividedDifference4 (fun i => up (b i)) (fun i => up (u a i)) (i, l'))) < 1
    rw [hx]; exact ((lt _ 1).2 ((hr a i j l' hj hl heq').trans_eq l1.symm)).trans_eq e1

end SplitRectangleBound

open SplitRectangleBound in
theorem split_rectangle_bound_holds : SplitRectangleBound := by
  intro hPart hDegreeExists hE d s A ε hε
  obtain ⟨D, hD⟩ := hDegreeExists d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, hZSpec, hInterp⟩ := hE D s A (ε / (s * D + 1)) hε'
  refine ⟨Z, hZSpec, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, hConditions, hFE, hFESub, hγ⟩ := hD F hF b hb
  choose b' hb' using hFESub
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have hbNeZero : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨hAux, hMulLe⟩, hExpandEq, hQuadLower, hCardBounds⟩ := hInterp E b' hConditions hinj hbNeZero
  have hHeightNonneg : 0 ≤ ht (fun i => up (b' i)) :=
    (hPart.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (hPart.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hConditions) hHeightNonneg
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v hWitness p hp hvp => ?_⟩⟩
  · have hAevalZero : aeval b' p = 0 := (algebraMap E Qbar).injective (by rw [map_zero, ← h0]; exact (aeval_up b' p).symm)
    have := hAux a p hp hAevalZero
    have hg : ∀ i, evalPartialDeriv2 (fun i => up (b' i)) p i = up (evalPartialDeriv2 b' p i) := fun i => aeval_up b' (pderiv i p)
    calc ∑ i, up (u a i) * evalPartialDeriv2 (fun i => up (b' i)) p i = ∑ i, up (u a i * evalPartialDeriv2 b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * evalPartialDeriv2 b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E Qbar)
  · rcases hMulLe n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := aeval_up (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E Qbar))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := Qbar)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E Qbar).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← hExpandEq φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := hQuadLower (InfinitePlace.mk (σ.comp (algebraMap E Qbar))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E Qbar)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (dividedDifference4 (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E Qbar)) (dividedDifference4 b' (u a) π)‖ := by rw [affineLineGrading_up]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := hPart.restrict E v hWitness ⟨p, hp.ne_zero, hvp⟩
    have hNormLt : l (p : E) < 1 := by
      have := (apply_up_le_and_lt_iff ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact rectangleRepresentation_up ht htv b' u p (hCardBounds l p hp hNormLt)

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
