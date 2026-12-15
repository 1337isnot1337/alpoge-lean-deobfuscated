import RationalAbc.LocalEstimate.FrameRegularity

/-!
# The rational frame of a pair of interpolation columns

Divide both columns by Q, the product of the node factors to half
the prescribed orders. The determinant Q² then becomes 1. At a node
each column may have a pole of order n. In target coordinates its
second entry vanishes to order at least n after division. A diagonal
rescaling removes the possible pole without introducing a new one.

At the query the initial rational matrix can have a pole. Replacing
its first column by a primitive pair and completing it by Bézout
produces a polynomial matrix. The change of basis is upper triangular,
so this last operation preserves the line of the first column.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M19157.
-/

open Polynomial Matrix
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open ProjectiveScore

variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

-- Project 11 · P.M19157 · lines 14–31
section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem mul_entry (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem inverse_entries : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem scale_rows (j : Fin 2) :
    ((torus t)⁻¹ * g) 0 j = t * g 0 j ∧ ((torus t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := inverse_entries (torus t)
  rw [mul_entry, mul_entry, h₀, h₁, h₂, h₃]
  simp [torus]
theorem scale_columns (i : Fin 2) :
    (g * (torus t)⁻¹) i 0 = t * g i 0 ∧ (g * (torus t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := inverse_entries (torus t)
  rw [mul_entry, mul_entry, h₀, h₁, h₂, h₃]
  simp [torus, mul_comm]
end Entries

-- Project 11 · P.M19157 · lines 33–35
theorem modulus_square : finiteModulus n Finset.univ (fun v => (b v : OnePoint K)) = halfModulus b n * halfModulus b n := by
  rw [finiteModulus, halfModulus, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

-- Project 11 · P.M19157 · lines 37–52
/-- The second row of the inverse target frame measures the
interpolation error up to sign, including for target infinity. -/
theorem second_row_dvd {D : ℕ} {x y : K[X]} (h : MeetsOrders n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((targetFrame (l v))⁻¹ 1 0) * x + C ((targetFrame (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ targetEquation (l v) x y := by
    rcases eq_or_ne (targetEquation (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(inverse_entries _).2.2.1, (inverse_entries _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [targetEquation] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [targetEquation, sub_eq_neg_add]

-- Project 11 · P.M19157 · lines 54–74
theorem regular_after_correction (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, MeetsOrders n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = embedPolynomial (x j) / embedPolynomial (halfModulus b n)) (h₁ : ∀ j, g 1 j = embedPolynomial (y j) / embedPolynomial (halfModulus b n)) (v : Fin k) :
    regularMatrix (b v : OnePoint K) ((extendMatrix (targetFrame (l v)) * torus (localPower (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := factor_at n hb v
  have hu := pow_ne_zero (n v) (parameter_ne_zero (b v))
  have hq₀ : embedPolynomial q ≠ 0 := embed_ne_zero (by rintro rfl; simp at hq)
  have row (i j) : ((extendMatrix (targetFrame (l v)))⁻¹ * g) i j =
      embedPolynomial (C ((targetFrame (l v))⁻¹ i 0) * x j + C ((targetFrame (l v))⁻¹ i 1) * y j) / (parameter (b v) ^ n v * embedPolynomial q) := by
    rw [← map_inv, mul_entry, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, embed_parameter, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(scale_rows _ _ j).1, row, localPower, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact regular_quotient _ hq
  · obtain ⟨p, hp⟩ := second_row_dvd (h j) v
    rw [(scale_rows _ _ j).2, row, hp, localPower, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, embed_parameter]
    convert regular_quotient p hq using 1
    field_simp
    ring

-- Project 11 · P.M19157 · lines 76–107
/-- The respective degree bounds deg Q − G and deg Q + G govern
regularity at infinity after multiplying the first column by X^G
and the second by its inverse. -/
theorem rational_frame (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : MeetsOrders n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : MeetsOrders n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = finiteModulus n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, PrescribedFrame b (fun v => targetFrame (l v)) n G g ∧ g 0 0 = embedPolynomial x / embedPolynomial (halfModulus b n) ∧ g 1 0 = embedPolynomial y / embedPolynomial (halfModulus b n) := by
  have hQ := embed_ne_zero (halfModulus_ne_zero b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![embedPolynomial x / embedPolynomial (halfModulus b n), embedPolynomial x' / embedPolynomial (halfModulus b n); embedPolynomial y / embedPolynomial (halfModulus b n), embedPolynomial y' / embedPolynomial (halfModulus b n)], by
      have := congrArg embedPolynomial hd
      rw [modulus_square, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, regular_after_correction (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (torus (powerAtInfinity K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact regular_quotient _ (nonzero_away n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := regular_at_infty (G : ℤ) (p := p) (halfModulus_ne_zero b n)
      (by rw [degree_halfModulus]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := regular_at_infty (-G : ℤ) (p := p) (halfModulus_ne_zero b n)
      (by rw [degree_halfModulus]; omega)
    have hX : ((powerAtInfinity K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [powerAtInfinity]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (scale_columns g _ 0).1 ▸ up h.1
    · rw [(scale_columns g _ 0).2, hX]; exact down h'.1
    · exact (scale_columns g _ 1).1 ▸ up h.2.1
    · rw [(scale_columns g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

-- Project 11 · P.M19157 · lines 109–117
-- OrderCost proves this for every pair, including the zero pair.
theorem primitive_from_nonzero {x y : K[X]} (_h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x :=
  primitive_pair x y

-- Project 11 · P.M19157 · lines 119–132
/-- The twisting factors are independent of the query in this proof.
The displayed specialization is meaningful even at a node. -/
theorem specialize_frame {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : embedPolynomial f * g 1 0 = embedPolynomial f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, regularAt (s : OnePoint K) ((g * (torus t * upper β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (torus t * upper β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := upper_factor (g⁻¹ * SpecialLinearGroup.map embedPolynomial κ) <| by
    rw [mul_entry, (inverse_entries g).2.2.1, (inverse_entries g).2.2.2]
    change _ * embedPolynomial f + _ * embedPolynomial f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨regular_polynomial s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
