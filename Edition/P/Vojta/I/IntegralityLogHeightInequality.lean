/- Reading edition
Combines integrality bound axioms, an elementary averaging inequality and maximal absolute
value selection to prove a logarithmic height inequality between odd and even coordinates,
sharpened at nonarchimedean places.
-/

import P.Vojta.C.CoordinateRatioHeightEstimates

noncomputable section

namespace ArithmeticCore.Vojta

open Module Coordinates4 BogomolovMiyaokaYauTheory SearchHeights2 CoordinateRatioHeights
open scoped Classical

namespace IntegralityHeightBound

theorem exists_preimage_of_integral_over_adjoin (σ : Qbar →+* ℂ) (z : ℕ → Qbar) (w : ℂ) (h : IsIntegral (Algebra.adjoin ℚ (Set.range (σ ∘ z))) w) :
    ∃ c, σ c = w := by
  have : Algebra.IsIntegral ℚ (Algebra.adjoin ℚ (Set.range (σ ∘ z))) := Algebra.IsIntegral.adjoin (by
    rintro _ ⟨u, rfl⟩
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic (z u)).isIntegral.map σ.toRatAlgHom)
  have h1 : IsIntegral ℚ w := isIntegral_trans w h
  let : Algebra Qbar ℂ := σ.toAlgebra
  have : IsScalarTower ℚ Qbar ℂ := IsScalarTower.of_algebraMap_eq fun c => (σ.toRatAlgHom.commutes c).symm
  have h2 : IsIntegral Qbar w := h1.tower_top
  exact minpoly.mem_range_of_degree_eq_one Qbar w
    (IsAlgClosed.degree_eq_one_of_irreducible Qbar (minpoly.irreducible h2))

theorem le_add_div_add_of_scaled_le {m n : ℕ} {x y h c : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hScaledLe18 : (((m + 1) * n + 1 : ℕ) : ℝ) * x ≤ (((m + 1) * n : ℕ) : ℝ) * y + n * h + c) : x ≤ y + h / (m + 1) + c := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨e, rfl⟩ : ∃ e, h = (m + 1) * e := ⟨h / (m + 1), by field_simp⟩
  have he : 0 ≤ e := nonneg_of_mul_nonneg_right hh hm
  rw [mul_div_cancel_left₀ _ hm.ne']
  push_cast at hScaledLe18
  have hN : (0 : ℝ) ≤ (m + 1) * n := by positivity
  have := mul_nonneg hN hc
  exact le_of_mul_le_mul_left (a := ((m : ℝ) + 1) * n + 1) (by linarith) (by linarith)

theorem top {k ι : Type} [Field k] [Finite ι] (v : AbsoluteValue k ℝ) (a : ι → k) {i₀ : ι} (h : a i₀ ≠ 0) :
    ∃ i, v (a i) = ⨆ i, v (a i) ∧ 0 < v (a i) ∧ ∀ j, v (a j) ≤ v (a i) := by
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => v (a i))
  have le (j) : v (a j) ≤ v (a i) := hi ▸ le_ciSup (Finite.bddAbove_range fun i => v (a i)) j
  exact ⟨i, hi, (v.pos h).trans_le (le i₀), le⟩

theorem local_log_bound_of_coordinate_ratio_witness (hC : IntegralityBoundAxioms) {k : Type} [Field k] [CharZero k] {r m n N : ℕ} {y : ℕ → k} {f : k} (hl : HasNonzeroEvenAndOddCoordinates r y)
    (hf : f ≠ 0) (h : CoordinateRatioWitness r y m n N f) (v : AbsoluteValue k ℝ) :
    Real.log (v ((N + 1).factorial * f)) + (m * n + 1 : ℕ) * Real.log (⨆ i : Fin r, v (y (2 * i + 1))) ≤
      (m * n : ℕ) * Real.log (⨆ i : Fin r, v (y (2 * i))) + n * Real.log (max 1 (⨆ i : Fin (2 * r), v (y i))) +
        (N + 2).factorial ∧ (IsNonarchimedean v →
    Real.log (v ((N + 1).factorial * f)) + (m * n + 1 : ℕ) * Real.log (⨆ i : Fin r, v (y (2 * i + 1))) ≤
      (m * n : ℕ) * Real.log (⨆ i : Fin r, v (y (2 * i))) + n * Real.log (max 1 (⨆ i : Fin (2 * r), v (y i)))) := by
  obtain ⟨⟨i₀, hi₀, hs₀⟩, l₀, hl₀, ht₀⟩ := hl
  obtain ⟨i, hiMem, pi, li⟩ := top v (fun i : Fin r => y (2 * i)) (i₀ := ⟨i₀, hi₀⟩) hs₀
  obtain ⟨l, el, pl, -⟩ := top v (fun i : Fin r => y (2 * i + 1)) (i₀ := ⟨l₀, hl₀⟩) ht₀
  obtain ⟨j, -, pj, hjBound⟩ := top v (fun j : Fin (2 * r + 1) => prepend 1 y j) (i₀ := 0) one_ne_zero
  have hLogLe : Real.log (v (prepend 1 y j)) ≤ Real.log (max 1 (⨆ i : Fin (2 * r), v (y i))) := by
    refine Real.log_le_log pj ?_
    obtain ⟨_ | j, hj⟩ := j
    · exact le_max_of_le_left (map_one v).le
    · exact le_max_of_le_right (le_ciSup (Finite.bddAbove_range fun i : Fin (2 * r) => v (y i)) ⟨j, by omega⟩)
  have c := (h i i.2 j (by omega) l l.2).resolve_left (mul_ne_zero (v.pos_iff.1 pi) (v.pos_iff.1 pj))
  obtain ⟨c1, c2⟩ := hC.le v c fun u => by
    unfold coneGenerators
    split_ifs with hu
    · rw [map_div₀, div_le_one pi, truncateCoordinates]
      split_ifs with hu'
      · have := li ⟨u / 2, by omega⟩
        rwa [show 2 * ((⟨u / 2, _⟩ : Fin r) : ℕ) = u by dsimp only; omega] at this
      · rw [map_zero]; exact pi.le
    · rw [map_div₀, div_le_one pj]
      by_cases hu' : u / 2 ≤ 2 * r
      · rw [prepend_truncate_eq_of_le y hu']
        exact hjBound ⟨u / 2, by omega⟩
      · rw [prepend_truncate_eq_zero_of_lt y (by omega), map_zero]; exact pj.le
  have pf := v.pos hf
  have hFactorialPos : 0 < v ((N + 1).factorial : k) := v.pos (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow] at c1 c2
  have e : Real.log (v ((N + 1).factorial : k) * (v f * v (y (2 * l + 1)) ^ (m * n + 1) /
      (v (y (2 * i)) ^ (m * n) * v (prepend 1 y j) ^ n))) = Real.log (v ((N + 1).factorial * f)) +
        (m * n + 1 : ℕ) * Real.log (v (y (2 * l + 1))) - ((m * n : ℕ) * Real.log (v (y (2 * i))) +
          n * Real.log (v (prepend 1 y j))) := by
    rw [← mul_div_assoc, ← mul_assoc, map_mul, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (x := _ ^ _) (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
  have hMulCastLe2 := mul_le_mul_of_nonneg_left hLogLe (Nat.cast_nonneg n)
  rw [← hiMem, ← el]
  refine ⟨?_, fun hPremise => ?_⟩
  · have := (Real.log_le_self (by positivity)).trans c1
    linarith
  · have := Real.log_nonpos (by positivity) (c2 hPremise)
    linarith

end IntegralityHeightBound

open IntegralityHeightBound in
theorem integrality_height_bound_of_inputs : PairedHeightImplication := by
  intro hP hAux hC σ r m n N y hl hpos
  obtain ⟨f', hf', h⟩ := slot_index_iff_exists_nonzero_witness.1 hpos
  have hy : ∀ u < 2 * r, (σ ∘ y) u = σ (y u) := fun _ _ => rfl
  obtain ⟨⟨i₀, hi₀, hs₀⟩, l₀, hl₀, ht₀⟩ := id hl
  obtain ⟨f, rfl⟩ : ∃ f, σ f = f' := by
    have h1 := (map_ne_zero σ).2 hs₀
    have h2 := (map_ne_zero σ).2 ht₀
    have c := (h i₀ hi₀ 0 (by omega) l₀ hl₀).resolve_left (mul_ne_zero h1 one_ne_zero)
    rw [map_coordinate_ratios σ hy hi₀ (by omega)] at c
    obtain ⟨w, hw⟩ := exists_preimage_of_integral_over_adjoin σ _ _ ((hC.ex _ _).2 ⟨N, c⟩)
    refine ⟨w * y (2 * i₀) ^ ((m + 1) * n) / y (2 * l₀ + 1) ^ ((m + 1) * n + 1), ?_⟩
    rw [map_div₀, map_mul, hw, map_pow, map_pow, show prepend 1 (σ ∘ y) 0 = 1 from rfl]
    simp only [Function.comp]
    field_simp
    simp
  rw [map_ratio_witness_iff σ hC hy] at h
  obtain ⟨E, _, _, _, T, hE⟩ := exists_number_field_supporting_family hP (Option (Fin (2 * r)))
    fun o => o.elim ((N + 1).factorial * f) fun i => y i
  have hA := (hP.sum E T (Fin r) (fun i => y (2 * i + 1)) fun i => hE (some ⟨2 * i + 1, by omega⟩)).1
    fun e => ht₀ (congrFun e ⟨l₀, hl₀⟩)
  have hB := (hP.sum E T (Fin r) (fun i => y (2 * i)) fun i => hE (some ⟨2 * i, by omega⟩)).1
    fun e => hs₀ (congrFun e ⟨i₀, hi₀⟩)
  have hH := (hP.sum E T (Fin (2 * r)) (fun i => y i) fun i => hE (some i)).2
  exact le_add_div_add_of_scaled_le (height_nonneg24 _) (height_nonneg24 _) (Nat.cast_nonneg _)
    (height_le_of_local_log_bounds hAux T (hE none) hA.symm hB.symm hH.symm (local_log_bound_of_coordinate_ratio_witness hC hl ((map_ne_zero σ).1 hf') h))

end ArithmeticCore.Vojta
