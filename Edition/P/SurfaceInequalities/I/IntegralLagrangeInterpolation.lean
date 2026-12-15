/- Reading edition
Shows nonarchimedean sums stay bounded, integral polynomials are closed under products,
and Lagrange interpolation through unit-separated nodes with small values has small
coefficients, assembling a unit coordinate bound.
-/

import P.SurfaceInequalities.P.PointCoordinatePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4 MvPolynomial
open scoped Classical

namespace unit_coordinate_bound_holds

variable {v : AbsoluteValue Qbar ℝ}

theorem abs_sum_le_of_forall_le4 (hWitness : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → Qbar) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWitness _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem abs_sum_lt_one2 (hWitness : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → Qbar)
    (h : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWitness _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def Good (v : AbsoluteValue Qbar ℝ) (f : Polynomial Qbar) : Prop := ∀ n, v (f.coeff n) ≤ 1

theorem coeff_bound_mul (hWitness : IsNonarchimedean v) {f g : Polynomial Qbar} (hf : Good v f)
    (hg : Good v g) : Good v (f * g) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact abs_sum_le_of_forall_le4 hWitness _ _ zero_le_one fun x _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (hg _)).trans (hf _)

theorem coeff_bound_one : Good v 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

theorem basisDivisor_integral (hWitness : IsNonarchimedean v) {x y : Qbar} (hy : v y = 1)
    (hxy : v (x - y) = 1) : Good v (Lagrange.basisDivisor x y) := by
  intro n
  rw [Lagrange.basisDivisor, Polynomial.coeff_C_mul, map_mul, map_inv₀, hxy, inv_one, one_mul,
    Polynomial.coeff_sub, sub_eq_add_neg]
  refine (hWitness _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.coeff_X]
    split_ifs <;> simp
  · rw [map_neg_eq_map, Polynomial.coeff_C]
    split_ifs <;> simp [hy]

theorem interpolate_coeff_lt_one (hWitness : IsNonarchimedean v) {s : ℕ} {b : Fin s → Qbar} (hb : UnitSeparated v b)
    (w : Fin s → Qbar) (hw : ∀ i, v (w i) < 1) (n : ℕ) :
    v ((Lagrange.interpolate Finset.univ b w).coeff n) < 1 := by
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine abs_sum_lt_one2 hWitness _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  have hBasisMem : Good v (Lagrange.basis Finset.univ b i) := by
    unfold Lagrange.basis
    refine Finset.prod_induction _ (Good v) (fun _ _ => coeff_bound_mul hWitness) coeff_bound_one fun j hj => ?_
    exact basisDivisor_integral hWitness (hb.1 j) (hb.2 i j (Finset.ne_of_mem_erase hj).symm)
  exact (mul_le_of_le_one_right (v.nonneg _) (hBasisMem n)).trans_lt (hw i)

end unit_coordinate_bound_holds

open unit_coordinate_bound_holds in
theorem unit_coordinate_bound_holds : UnitCoordinateReduction := by
  intro L F _ _ _ P s r b u η v l hb hu hab hunit a i
  obtain ⟨hWitness, t, ht, htSpec⟩ := hab
  have hLNonneg : ∀ x : F, 0 ≤ l x := fun x => by
    exact l.1.nonneg x
  have hp0 : ((P.p l : ℕ) : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (P.prime l).ne_zero
  have hvp : v ((P.p l : ℕ) : Qbar) < 1 := by
    have h := htSpec ((P.p l : ℕ) : F)
    rw [up, map_natCast] at h
    rw [h]
    exact Real.rpow_lt_one (hLNonneg _) (P.lt l) ht
  have hS := hu.fin v hWitness (P.p l) (P.prime l) hvp
  have hinj : Set.InjOn b (Finset.univ : Finset (Fin s)) := hb.inj.injOn
  have hw : ∀ k, v (((P.p l : ℕ) : Qbar) * u a k) < 1 := fun k => hS.unit a k (hunit.1 k)
  have hinv : ∀ (γ : Qbar ≃ₐ[F] Qbar) (n : ℕ),
      γ ((Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : Qbar) * u a k).coeff n) =
        (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : Qbar) * u a k).coeff n := by
    intro γ n
    have hInterpMap : (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : Qbar) * u a k).map
        (γ : Qbar →+* Qbar) =
        Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : Qbar) * u a k := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ ?_
      · rw [Polynomial.degree_map]
        exact Lagrange.degree_interpolate_lt _ hinj
      · intro j _
        obtain ⟨k, hk⟩ := hb.stability_of_bounds γ.symm j
        have hk' : γ (b k) = b j := by rw [← hk]; simp
        have hk'' : (γ : Qbar →+* Qbar) (b k) = b j := hk'
        rw [← hk'', Polynomial.eval_map, Polynomial.eval₂_at_apply,
          Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k)]
        simp [hu.hEquivariant γ k j hk' a]
    have h := congrArg (fun f => f.coeff n) hInterpMap
    simpa [Polynomial.coeff_map] using h
  have hcoeff : ∀ n, v ((Lagrange.interpolate Finset.univ b
      fun k => ((P.p l : ℕ) : Qbar) * u a k).coeff n) ≤ v (up (P.π l)) := by
    intro n
    obtain ⟨c, hc⟩ := (L.plain F).2.2.1 _ fun γ => hinv γ n
    have hlt := interpolate_coeff_lt_one hWitness hunit _ hw n
    rw [← hc, htSpec] at hlt ⊢
    have hc1 : l c < 1 := lt_of_not_ge fun h1 => (Real.one_le_rpow h1 ht.le).not_gt hlt
    rw [htSpec]
    exact Real.rpow_le_rpow (hLNonneg _) (P.top l c hc1) ht.le
  have hValLe : v (((P.p l : ℕ) : Qbar) * u a i) ≤ v (up (P.π l)) := by
    rw [← Lagrange.eval_interpolate_at_node (fun k => ((P.p l : ℕ) : Qbar) * u a k) hinj
      (Finset.mem_univ i), Polynomial.eval_eq_sum_range]
    refine abs_sum_le_of_forall_le4 hWitness _ _ (v.nonneg _) fun n _ => ?_
    rw [map_mul, map_pow, hunit.1 i, one_pow, mul_one]
    exact hcoeff n
  have hpos : 0 < v ((P.p l : ℕ) : Qbar) := v.pos hp0
  rw [up, map_div₀, map_natCast, map_div₀, le_div_iff₀ hpos, mul_comm, ← map_mul]
  exact hValLe

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
