/- Reading edition
Develops pole order bounds and monic pole predicates for Laurent series, with closure
lemmas, coefficient maps, triangular elimination over distinct orders, and monic complex
polynomials from coefficient vectors.
-/

import P.GeometricBounds.L.LaurentPlaneModelInterface

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {R R' : Type} [CommRing R] [CommRing R']

theorem algebraMap_eq_C5 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

theorem algebraMap_mul_eq_smul2 (c : R) (y : R⸨X⸩) : algebraMap R R⸨X⸩ c * y = c • y := by
  rw [algebraMap_eq_C5, HahnSeries.C_mul_eq_smul]

theorem smul_mul_assoc2 (c : R) (y z : R⸨X⸩) : (c • y) * z = c • (y * z) := by
  rw [← algebraMap_mul_eq_smul2, ← algebraMap_mul_eq_smul2, mul_assoc]

theorem mul_smul_comm2 (c : R) (y z : R⸨X⸩) : y * (c • z) = c • (y * z) := by
  rw [← algebraMap_mul_eq_smul2, ← algebraMap_mul_eq_smul2, mul_left_comm]

theorem coe_smul4 {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : ((c • y : A) : R⸨X⸩) = c • (y : R⸨X⸩) := by
  rw [Algebra.smul_def, Subalgebra.coe_mul, ← algebraMap_mul_eq_smul2]
  rfl

theorem smul_mem4 {A : Subalgebra R R⸨X⸩} (c : R) {y : R⸨X⸩} (hy : y ∈ A) : c • y ∈ A :=
  algebraMap_mul_eq_smul2 c y ▸ A.mul_mem (A.algebraMap_mem c) hy

theorem coe_aeval2 {A : Subalgebra R R⸨X⸩} (φ : A) (q : R[X]) : ((aeval φ q : A) : R⸨X⸩) = aeval φ.1 q :=
  (aeval_algHom_apply A.val φ q).symm

def subalgebraCoeLinear (A : Subalgebra R R⸨X⸩) : A →ₗ[R] R⸨X⸩ where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' := coe_smul4

theorem aeval_eq_sum_range2 (φ : R⸨X⸩) {q : R[X]} {n : ℕ} (hn : q.natDegree < n) :
    aeval φ q = ∑ e ∈ Finset.range n, q.coeff e • φ ^ e := by
  rw [aeval_def, eval₂_eq_sum_range' _ hn]
  exact Finset.sum_congr rfl fun e _ => algebraMap_mul_eq_smul2 _ _

theorem coe_curveRelation {A : Subalgebra R R⸨X⸩} {k : ℕ} (c : BelowDiagonalPairs k → R) (φ f : A) : ((residualTerm c φ f : A) : R⸨X⸩) =
    f.1 ^ k - φ.1 ^ (k + 1) + ∑ p : BelowDiagonalPairs k, c p • (φ.1 ^ (p.1.1 : ℕ) * f.1 ^ (p.1.2 : ℕ)) := by
  simp only [residualTerm, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum,
    coe_smul4, Subalgebra.coe_mul]

def PoleOrderLe (m : ℤ) (y : R⸨X⸩) : Prop := ∀ n < -m, y.coeff n = 0

namespace PoleOrderLe
variable {m m' : ℤ} {y z : R⸨X⸩}

theorem zero22 : PoleOrderLe m (0 : R⸨X⸩) := fun _ _ => rfl

theorem mono (h : PoleOrderLe m y) (hm : m ≤ m') : PoleOrderLe m' y := fun n hn => h n (by omega)

theorem add (hy : PoleOrderLe m y) (hz : PoleOrderLe m z) : PoleOrderLe m (y + z) := fun n hn => by
  rw [HahnSeries.coeff_add, hy n hn, hz n hn, add_zero]

theorem sub2 (hy : PoleOrderLe m y) (hz : PoleOrderLe m z) : PoleOrderLe m (y - z) := fun n hn => by
  rw [HahnSeries.coeff_sub, hy n hn, hz n hn, sub_zero]

theorem smul (c : R) (hy : PoleOrderLe m y) : PoleOrderLe m (c • y) := fun n hn => by
  rw [HahnSeries.coeff_smul, hy n hn, smul_zero]

theorem finset_sum15 {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} (h : ∀ i ∈ s, PoleOrderLe m (v i)) : PoleOrderLe m (∑ i ∈ s, v i) :=
  Finset.sum_induction v (PoleOrderLe m) (fun _ _ => add) zero22 h

theorem mul (hy : PoleOrderLe m y) (hz : PoleOrderLe m' z) : PoleOrderLe (m + m') (y * z) := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
  by_cases h : p.1 < -m
  · exact absurd (hy _ h) h1
  · exact absurd (hz _ (by omega)) h2

theorem coeff_mul_neg_add (hy : PoleOrderLe m y) (hz : PoleOrderLe m' z) :
    (y * z).coeff (-(m + m')) = y.coeff (-m) * z.coeff (-m') := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (-m, -m') (fun p hp hNonzero => ?_) fun h => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    by_cases h : p.1 < -m
    · exact absurd (hy _ h) h1
    · by_cases h' : p.2 < -m'
      · exact absurd (hz _ h') h2
      · exact absurd (Prod.ext (by omega) (by omega)) hNonzero
  · by_contra hNonzero
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul hNonzero, right_ne_zero_of_mul hNonzero, by simp only; omega⟩)

theorem lower_of_coeff_eq_zero (hy : PoleOrderLe m y) (h : y.coeff (-m) = 0) : PoleOrderLe (m - 1) y := fun n hn => by
  rcases eq_or_ne n (-m) with rfl | hNonzero
  · exact h
  · exact hy n (by omega)

theorem map (ρ : R →+* R') (hy : PoleOrderLe m y) : PoleOrderLe m (y.map ρ) := fun n hn => by
  rw [HahnSeries.map_coeff, hy n hn, map_zero]

end PoleOrderLe

theorem of_neg_order (y : R⸨X⸩) : PoleOrderLe (-y.order) y := fun _ hn =>
  HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hn)

theorem exists_nat2 (y : R⸨X⸩) : ∃ m : ℕ, PoleOrderLe m y :=
  ⟨(-y.order).toNat, (of_neg_order y).mono (Int.self_le_toNat _)⟩

theorem poleOrderLe_iff_le_order {m : ℤ} {y : R⸨X⸩} (hy : y ≠ 0) : PoleOrderLe m y ↔ -m ≤ y.order :=
  (HahnSeries.le_order_iff_forall hy).symm

theorem order_eq_of_coeff_ne_zero {m : ℤ} {y : R⸨X⸩} (hy : PoleOrderLe m y) (h : y.coeff (-m) ≠ 0) : y.order = -m :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
    ((poleOrderLe_iff_le_order (HahnSeries.ne_zero_of_coeff_ne_zero h)).1 hy)

end ArithmeticCore.MilnorWood2.LaurentBasics

namespace ArithmeticCore.MilnorWood2.Genus2.IsMonicPole
open LaurentBasics

variable {R R' : Type} [CommRing R] [CommRing R'] {k l : ℕ} {y z : R⸨X⸩}

theorem toPoleOrderLe2 (h : IsMonicPole k y) : PoleOrderLe k y := h.2

theorem one2 : IsMonicPole 0 (1 : R⸨X⸩) :=
  ⟨by simp, fun n hn => by rw [HahnSeries.coeff_one, ite_eq_right (by simpa using hn.ne)]⟩

theorem mul (hy : IsMonicPole k y) (hz : IsMonicPole l z) : IsMonicPole (k + l) (y * z) :=
  ⟨by rw [Nat.cast_add, hy.toPoleOrderLe2.coeff_mul_neg_add hz.toPoleOrderLe2, hy.1, hz.1, mul_one],
    by rw [Nat.cast_add]; exact hy.toPoleOrderLe2.mul hz.toPoleOrderLe2⟩

theorem pow (hy : IsMonicPole k y) (n : ℕ) : IsMonicPole (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using one2
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hy

theorem map (ρ : R →+* R') (hy : IsMonicPole k y) : IsMonicPole k (y.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hy.1, map_one], hy.toPoleOrderLe2.map ρ⟩

theorem add_lower_order (hy : IsMonicPole k y) (hz : PoleOrderLe (k - 1) z) : IsMonicPole k (y + z) :=
  ⟨by rw [HahnSeries.coeff_add, hy.1, hz _ (by omega), add_zero], hy.toPoleOrderLe2.add (hz.mono (by omega))⟩

theorem ne_zero7 [Nontrivial R] (hy : IsMonicPole k y) : y ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)

theorem order_eq_neg [Nontrivial R] (hy : IsMonicPole k y) : y.order = -k :=
  order_eq_of_coeff_ne_zero hy.toPoleOrderLe2 (by rw [hy.1]; exact one_ne_zero)

theorem reduce_leading_term (hy : IsMonicPole k y) (hz : PoleOrderLe k z) : PoleOrderLe (k - 1) (z - z.coeff (-k) • y) :=
  (hz.sub2 (hy.toPoleOrderLe2.smul _)).lower_of_coeff_eq_zero (by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, hy.1, smul_eq_mul, mul_one, sub_self])

end ArithmeticCore.MilnorWood2.Genus2.IsMonicPole

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {R R' : Type} [CommRing R] [CommRing R']

def laurentMap4 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite ρ]
  map_add' y z := by ext; simp
  map_mul' y z := HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem laurentMap_apply (ρ : R →+* R') (y : R⸨X⸩) : laurentMap4 ρ y = y.map ρ := rfl

theorem mapLattice_smul (ρ : R →+* R') (c : R) (y : R⸨X⸩) : laurentMap4 ρ (c • y) = ρ c • laurentMap4 ρ y := by
  ext; simp [laurentMap_apply]

theorem mapLattice_algebraMap (ρ : R →+* R') (c : R) :
    laurentMap4 ρ (algebraMap R R⸨X⸩ c) = algebraMap R' R'⸨X⸩ (ρ c) := by
  rw [← mul_one (algebraMap R _ c), algebraMap_mul_eq_smul2, mapLattice_smul, map_one, ← algebraMap_mul_eq_smul2, mul_one]

theorem laurentMap_aeval3 (ρ : R →+* R') (φ : R⸨X⸩) (q : R[X]) :
    laurentMap4 ρ (aeval φ q) = aeval (laurentMap4 ρ φ) (q.map ρ) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext1 c
  exact mapLattice_algebraMap ρ c

section Echelon
variable {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} {w : ι → ℕ} {c : ι → R} {m : ℤ}

theorem poleOrderLe_sum_of_coeff_vanish (hWitness : ∀ i ∈ s, IsMonicPole (w i) (v i)) (hc : ∀ i ∈ s, m < w i → c i = 0) :
    PoleOrderLe m (∑ i ∈ s, c i • v i) := PoleOrderLe.finset_sum15 fun i hi => by
  by_cases h : m < w i
  · rw [hc i hi h, zero_smul]; exact PoleOrderLe.zero22
  · exact ((hWitness i hi).toPoleOrderLe2.mono (not_lt.1 h)).smul _

theorem coeff_sum_smul_of_max_weight (hw : InjOn w s) (hWitness : ∀ i ∈ s, IsMonicPole (w i) (v i)) {i : ι} (hi : i ∈ s)
    (hc : ∀ j ∈ s, w i < w j → c j = 0) : (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = c i := by
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [HahnSeries.coeff_smul, (hWitness i hi).1, smul_eq_mul, mul_one]
  · intro j hj hNonzero
    rw [HahnSeries.coeff_smul]
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · rw [hc j hj h, zero_smul]
    · exact absurd (hw hi hj h).symm hNonzero
    · rw [(hWitness j hj).2 _ (by omega), smul_zero]

theorem coeff_zero_of_sum_coeff_zero (hw : InjOn w s) (hWitness : ∀ i ∈ s, IsMonicPole (w i) (v i))
    (h : ∀ i ∈ s, m < w i → (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0) : ∀ i ∈ s, m < w i → c i = 0 := by
  classical
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨i, hi, hmax⟩ := (s.filter fun i => m < w i ∧ c i ≠ 0).exists_max_image w
    (let ⟨i, h1, h2⟩ := hNonzero; ⟨i, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hi, hm, hc⟩ := Finset.mem_filter.1 hi
  refine hc ((coeff_sum_smul_of_max_weight hw hWitness hi fun j hj hlt => ?_).symm.trans (h i hi hm))
  by_contra hj'
  exact absurd (hmax j (Finset.mem_filter.2 ⟨hj, by omega, hj'⟩)) (not_le.2 hlt)

theorem coeff_zero_of_sum_poleOrderLe (hw : InjOn w s) (hWitness : ∀ i ∈ s, IsMonicPole (w i) (v i))
    (h : PoleOrderLe m (∑ j ∈ s, c j • v j)) : ∀ i ∈ s, m < w i → c i = 0 :=
  coeff_zero_of_sum_coeff_zero hw hWitness fun _ _ hm => h _ (by omega)

theorem eq_zero_of_sum_smul_eq_zero (hw : InjOn w s) (hWitness : ∀ i ∈ s, IsMonicPole (w i) (v i))
    (h : ∑ j ∈ s, c j • v j = 0) : ∀ i ∈ s, c i = 0 := fun i hi =>
  coeff_zero_of_sum_poleOrderLe (m := -1) hw hWitness (h ▸ PoleOrderLe.zero22) i hi (by omega)

theorem exists_coeffs_cancel (hw : InjOn w s) (hWitness : ∀ i ∈ s, IsMonicPole (w i) (v i)) (z : R⸨X⸩) :
    ∃ c : ι → R, ∀ i ∈ s, (z + ∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0 := by
  classical
  induction s using Finset.induction_on_max_value w generalizing z with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha hmax ih =>
    have hva := hWitness a (Finset.mem_insert_self a s)
    have hvs : ∀ i ∈ s, IsMonicPole (w i) (v i) := fun i hi => hWitness i (Finset.mem_insert_of_mem hi)
    obtain ⟨c, hc⟩ := ih (hw.mono (by simp)) hvs (z + (-z.coeff (-(w a : ℤ))) • v a)
    refine ⟨Function.update c a (-z.coeff (-(w a : ℤ))), fun i hi => ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, ← add_assoc,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hlt : ∀ j ∈ s, (w i : ℤ) - 1 < w j → c j = 0 := fun j hj h => absurd
        (hw (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) (by have := hmax j hj; omega))
        (ne_of_mem_of_not_mem hj ha)
      rw [HahnSeries.coeff_add, poleOrderLe_sum_of_coeff_vanish hvs hlt _ (by omega), HahnSeries.coeff_add, HahnSeries.coeff_smul,
        hva.1, smul_eq_mul, mul_one, add_neg_cancel, add_zero]
    · exact hc i hi

end Echelon

theorem monicPolynomial_monic {d : ℕ} (b : Fin d → ℂ) : (monicPolyOfCoeffs b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt b)

theorem natDegree_monicPolynomial {d : ℕ} (b : Fin d → ℂ) : (monicPolyOfCoeffs b).natDegree = d := by
  rw [monicPolyOfCoeffs, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt b

theorem coeff_monicPolynomial {d : ℕ} (b : Fin d → ℂ) (i : Fin d) : (monicPolyOfCoeffs b).coeff i = b i := by
  rw [monicPolyOfCoeffs, coeff_add, coeff_X_pow, ite_eq_right i.2.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right fun h => hj (Fin.ext h).symm]
  · simp

theorem monicPolynomial_of_coeffs {d : ℕ} {D : ℂ[X]} (hD : D.Monic) (hd : D.natDegree = d) :
    monicPolyOfCoeffs (fun i : Fin d => D.coeff i) = D := by
  subst hd
  conv_rhs => rw [hD.as_sum]
  rw [monicPolyOfCoeffs, Finset.sum_range fun i => C (D.coeff i) * X ^ i]

theorem monicPolynomial_injective {d : ℕ} : Function.Injective (monicPolyOfCoeffs : (Fin d → ℂ) → ℂ[X]) := fun b b' h =>
  funext fun i => by rw [← coeff_monicPolynomial b, h, coeff_monicPolynomial]

section Gaps
variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ γ' : ℕ}

theorem HasGapCount.unique2 (h : HasGapCount A γ) (h' : HasGapCount A γ') : γ = γ' :=
  Nat.cast_injective (h.2.symm.trans h'.2)

theorem HasGapCount.projector_eq_zero_of_radius_lt (h : HasGapCount A γ) {y : ℂ⸨X⸩} (hy : y ∈ A) (h0 : PoleOrderLe (-1) y) : y = 0 := by
  by_contra hNonzero
  have h1 := (poleOrderLe_iff_le_order hNonzero).1 h0
  have h2 := h.1 y hy
  omega

theorem no_order_iff_no_monic_pole {j : ℕ} : (∀ y ∈ A, y.order ≠ -j) ↔ ¬∃ y ∈ A, IsMonicPole j y := by
  refine ⟨fun h ⟨y, hy, hm⟩ => h y hy hm.order_eq_neg, fun h y hy e => h ?_⟩
  rcases eq_or_ne y 0 with rfl | hNonzero
  · obtain rfl : j = 0 := by simpa using e.symm
    exact ⟨1, A.one_mem, IsMonicPole.one2⟩
  · have hc : y.coeff (-j) ≠ 0 := fun e' => hNonzero (HahnSeries.coeff_order_eq_zero.1 (e ▸ e'))
    refine ⟨(y.coeff (-j))⁻¹ • y, smul_mem4 _ hy, ?_, PoleOrderLe.smul _ ((poleOrderLe_iff_le_order hNonzero).2 e.ge)⟩
    rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc]

theorem algHom_aeval_eq_eval (x : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) : x (aeval φ q) = q.eval (x φ) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]

end Gaps

end ArithmeticCore.MilnorWood2.LaurentBasics
