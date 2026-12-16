/- Reading edition
Proves facts about algebraic integers and Galois-stable finite sets of complex numbers,
including interpolation by rational polynomials, the monoid of numbers congruent to one
modulo three, and bounded multiplicative characters.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.H
open Polynomial Finset

def IsTrivialOn : Prop := ∀ z : ℂ, (∀ σ : ℂ ≃+* ℂ, σ z = z) → ∃ q : ℚ, (q : ℂ) = z
def HasLocalProductExpansion (S : Finset ℂ) : Prop := ∀ (σ : ℂ ≃+* ℂ) b, b ∈ S ↔ σ b ∈ S
abbrev IsAlgInt (z : ℂ) : Prop := IsIntegral ℤ z
variable {S : Finset ℂ} {z : ℂ}
theorem HasLocalProductExpansion.of_dist_le2 (h : ∀ σ : ℂ ≃+* ℂ, ∀ b ∈ S, σ b ∈ S) : HasLocalProductExpansion S := fun σ b => ⟨h σ b, fun m => by simpa using h σ.symm _ m⟩
theorem int_of_integral_rat {x : ℚ} (h : IsAlgInt x) : ∃ z : ℤ, (z : ℚ) = x :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff (algebraMap ℚ ℂ).toIntAlgHom (RingHom.injective _)).1 h)
theorem integral_intCast (k : ℤ) : IsAlgInt k := isIntegral_algebraMap (R := ℤ) (x := k)
theorem integral_natCast (k : ℕ) : IsAlgInt k := by simpa using integral_intCast k
theorem HasLocalProductExpansion.map_prod2 (h : HasLocalProductExpansion S) {f g : ℂ → ℂ} (σ : ℂ ≃+* ℂ) (e : ∀ b ∈ S, σ (f b) = g (σ b)) : σ (∏ b ∈ S, f b) = ∏ b ∈ S, g b := by
  rw [map_prod]; exact prod_bijective σ σ.bijective (h σ) e
theorem nat_norm_of_fixed_integral (fx : IsTrivialOn) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) (i : IsAlgInt z) (z0 : z ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) = ‖z‖ ∧ ∀ y, IsAlgInt (z * y) → IsAlgInt (d * y) := by
  obtain ⟨q, rfl⟩ := fx z h
  obtain ⟨k, rfl⟩ := int_of_integral_rat i
  refine ⟨k.natAbs, Int.natAbs_pos.2 fun e => z0 (by simp [e]), by simp [Nat.cast_natAbs], fun y m => ?_⟩
  have := (integral_intCast k.sign).mul m
  rwa [← mul_assoc, Rat.cast_intCast, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast] at this
theorem eq_one_of_root_of_unity (fx : IsTrivialOn) {m : ℕ} (m0 : 0 < m) (h : z ^ m = 1) (i : IsAlgInt ((z - 1) / 3)) : z = 1 := by
  classical
  by_contra ne
  let T := (nthRootsFinset m (1 : ℂ)).filter fun x => x ≠ 1 ∧ IsAlgInt ((x - 1) / 3)
  have hMemT : ∀ x, x ∈ T ↔ x ^ m = 1 ∧ x ≠ 1 ∧ IsAlgInt ((x - 1) / 3) := fun x => by simp only [T, mem_filter, mem_nthRootsFinset m0]
  have e : ∀ (σ : ℂ ≃+* ℂ) x, σ ((x - 1) / 3) = (σ x - 1) / 3 := fun σ x => by rw [map_div₀, map_sub, map_one, map_ofNat]
  have n0 : ∀ x ∈ T, (x - 1) / 3 ≠ 0 := fun x m => div_ne_zero (sub_ne_zero.2 ((hMemT x).1 m).2.1) three_ne_zero
  have st : HasLocalProductExpansion T := .of_dist_le2 fun σ b m => (hMemT _).2 ⟨by rw [← map_pow, ((hMemT b).1 m).1, map_one], by simpa using ((hMemT b).1 m).2.1,
    e σ b ▸ map_isIntegral_int σ ((hMemT b).1 m).2.2⟩
  obtain ⟨d, d0, hd, -⟩ := nat_norm_of_fixed_integral fx (fun σ => st.map_prod2 σ fun b _ => e σ b) (IsIntegral.prod _ fun x m => ((hMemT x).1 m).2.2)
    (prod_ne_zero_iff.2 n0)
  have := prod_lt_prod_of_nonempty₀ (g := fun _ => (1 : ℝ)) (fun x m => norm_pos_iff.2 (n0 x m)) (fun x m => by
    have := norm_sub_le x 1
    rw [Complex.norm_eq_one_of_pow_eq_one ((hMemT x).1 m).1 m0.ne', norm_one] at this
    rw [norm_div, Complex.norm_ofNat]; linarith) ⟨z, (hMemT z).2 ⟨h, ne, i⟩⟩
  rw [← norm_prod, ← hd, prod_const_one] at this
  exact this.not_ge (Nat.one_le_cast.2 d0)
theorem lagrangeInterpolant (fx : IsTrivialOn) (st : HasLocalProductExpansion S) {v F : ℂ → ℂ} (inj : Set.InjOn v S) (hWitness : ∀ σ : ℂ ≃+* ℂ, ∀ b ∈ S, σ (v b) = v (σ b))
    (hF : ∀ σ : ℂ ≃+* ℂ, ∀ b ∈ S, σ (F b) = F (σ b)) : ∃ P : ℚ[X], ∀ b ∈ S, aeval (v b) P = F b := by
  classical
  have ev : ∀ a ∈ S, _ := fun a m => Lagrange.eval_interpolate_at_node F inj m
  have d := Lagrange.degree_interpolate_lt F inj
  generalize Lagrange.interpolate S v F = P at ev d
  obtain ⟨P, rfl⟩ := (mem_lifts (f := algebraMap ℚ ℂ) P).1 ((lifts_iff_coeff_lifts P).2 fun i => fx _ fun σ => by
    have : P.map (σ : ℂ →+* ℂ) = P := eq_of_degrees_lt_of_eval_index_eq S inj (degree_map_le.trans_lt d) d fun b m => by
      obtain ⟨b, rfl⟩ := σ.surjective b
      have m' := (st σ b).2 m
      rw [ev _ m, ← hWitness σ b m', ← hF σ b m', ← ev b m', eval_map]
      exact eval₂_hom (σ : ℂ →+* ℂ) _
    exact (coeff_map (σ : ℂ →+* ℂ) i).symm.trans (congrArg (coeff · i) this))
  exact ⟨P, fun b m => (eval_map_algebraMap P _).symm.trans (ev b m)⟩

def PreservesSums {ι : Type} (x : ι → ℂ) (v : ι → ℤ) : Prop := ∀ a b c, x a + x b = x c → v a + v b = v c
theorem exists_small_separating_additive_map (k : ℕ) : ∃ K : ℕ, ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ k → ∀ (x : ι → ℂ) i j, x i ≠ x j →
    ∃ v : ι → ℤ, (∀ a, |v a| ≤ K) ∧ PreservesSums x v ∧ v i ≠ v j := by
  have H : ∀ s : Set (Fin k × Fin k × Fin k) × Fin k × Fin k, ∃ v : Fin k → ℤ,
      (∃ v : Fin k → ℤ, (∀ t ∈ s.1, v t.1 + v t.2.1 = v t.2.2) ∧ v s.2.1 ≠ v s.2.2) →
      (∀ t ∈ s.1, v t.1 + v t.2.1 = v t.2.2) ∧ v s.2.1 ≠ v s.2.2 := fun s => by
    by_cases h : ∃ v : Fin k → ℤ, (∀ t ∈ s.1, v t.1 + v t.2.1 = v t.2.2) ∧ v s.2.1 ≠ v s.2.2
    exacts [h.imp fun _ a _ => a, ⟨0, fun a => absurd a h⟩]
  choose V hV using H
  obtain ⟨K, hK⟩ := (Set.finite_range fun a : _ × Fin k => (V a.1 a.2).natAbs).bddAbove
  refine ⟨K, fun ι _ c x i j ne => ?_⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (c.trans_eq (Fintype.card_fin k).symm)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ (sub_ne_zero.2 ne)
  obtain ⟨y, hy⟩ : ∃ y : Fin k → ℂ, ∀ a, y (e a) = x a := ⟨_, e.injective.extend_apply x 0⟩
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun a => φ (y a)
  choose w hw using hd
  have := hV ⟨{t | y t.1 + y t.2.1 = y t.2.2}, e i, e j⟩ ⟨w, fun t m => (algebraMap ℤ ℚ).injective_int (by
    rw [map_add, hw, hw, hw, ← smul_add, ← map_add, m]), fun q => hφ (by
      have := congrArg (algebraMap ℤ ℚ) q
      rw [hw, hw, hy, hy, ← sub_eq_zero, ← smul_sub, ← map_sub] at this
      exact (smul_eq_zero.1 this).resolve_left (nonZeroDivisors.coe_ne_zero d))⟩
  refine ⟨fun a => V _ (e a), fun a => ?_, fun a b c h => this.1 (e a, e b, e c) (by simpa [hy] using h), this.2⟩
  rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 (hK ⟨(_, _), rfl⟩)
theorem exists_bounded_additive_pairing (k : ℕ) : ∃ E : ℕ, ∀ S : Finset ℂ, S.card ≤ k → HasLocalProductExpansion S → 0 ∈ S → ∃ e : ℂ → ℂ → ℤ, (∀ a b, |e a b| ≤ E) ∧
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → ∀ c, e (a + b) c = e a c + e b c) ∧ (∀ (σ : ℂ ≃+* ℂ) a b, e (σ a) (σ b) = e a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ 0 ∧ e a c ≠ e b c := by
  classical
  obtain ⟨K, hK⟩ := exists_small_separating_additive_map k
  refine ⟨(2 * K + 1) ^ k * (K * K), fun S c st z => ?_⟩
  let V := (Fintype.piFinset fun _ : S => Icc (-K : ℤ) K).filter (PreservesSums Subtype.val)
  have hVMem : ∀ v, v ∈ V ↔ (∀ a, |v a| ≤ K) ∧ PreservesSums Subtype.val v := fun v => by
    simp only [V, mem_filter, Fintype.mem_piFinset, mem_Icc, abs_le]
  let u : (S → ℤ) → ℂ → ℤ := fun v a => if h : a ∈ S then v ⟨a, h⟩ else 0
  have hu : ∀ v a (h : a ∈ S), u v a = v ⟨a, h⟩ := fun v a h => dite_eq_left h
  have ub : ∀ v ∈ V, ∀ a, |u v a| ≤ K := fun v m a => by
    by_cases h : a ∈ S
    · rw [hu v a h]; exact ((hVMem v).1 m).1 _
    · simp [u, h]
  refine ⟨fun a b => ∑ v ∈ V, u v a * u v b, fun a b => ?_, fun a hAMem13 b hMem57 m c => ?_, fun σ a b => ?_, fun a hAMem13 b hMem57 ne => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((K : ℤ) * K) fun v m => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (ub v m a) (ub v m b) (abs_nonneg _) K.cast_nonneg
    · have : V.card ≤ (2 * K + 1) ^ k := (card_filter_le _ _).trans (by
        rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c))
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul K]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 this) (mul_self_nonneg _)
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun v mv => by rw [← add_mul, hu v a hAMem13, hu v b hMem57, hu v _ m, ((hVMem v).1 mv).2 _ _ ⟨_, m⟩ rfl]
  · let g : S ≃ S := σ.toEquiv.subtypeEquiv (st σ)
    have e : ∀ v a, u v (σ a) = u (v ∘ g) a := fun v a => by
      by_cases h : a ∈ S
      · rw [hu _ _ h, hu _ _ ((st σ a).1 h)]; rfl
      · simp only [u, dite_eq_right h, dite_eq_right (mt (st σ a).2 h)]
    refine sum_bijective (· ∘ g) g.bijective.comp_right (fun v => ?_) fun v _ => by rw [e, e]
    rw [hVMem, hVMem, g.surjective.forall, PreservesSums, g.surjective.forall₃]
    exact and_congr_right fun _ => forall₃_congr fun a b c => imp_congr_left
      (show σ a + σ b = σ c ↔ _ by rw [← map_add, σ.injective.eq_iff])
  · by_contra! h
    have h0 : ∀ c ∈ S, ∑ v ∈ V, u v a * u v c = ∑ v ∈ V, u v b * u v c := fun c m => by
      by_cases c0 : c = 0
      · refine sum_congr rfl fun v mv => ?_
        have := ((hVMem v).1 mv).2 ⟨c, m⟩ ⟨c, m⟩ ⟨c, m⟩ (by simp [c0])
        rw [hu v c m, show v ⟨c, m⟩ = 0 by omega, mul_zero, mul_zero]
      · exact h c m c0
    obtain ⟨v, h1, h2, h3⟩ := hK S (by simpa using c) Subtype.val ⟨a, hAMem13⟩ ⟨b, hMem57⟩ ne
    have : ∑ v ∈ V, (u v a - u v b) * (u v a - u v b) = 0 := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, h0 a hAMem13, h0 b hMem57, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 this v ((hVMem v).2 ⟨h1, h2⟩)
    rw [mul_self_eq_zero, sub_eq_zero, hu _ _ hAMem13, hu _ _ hMem57] at this
    exact h3 this

def up (S : Finset ℂ) (d : ℂ → ℤ) : ℂ[X] := ∏ c ∈ S, (1 + C c * X) ^ (d c).toNat
theorem up_ne_of_exponent_sign {d d' : ℂ → ℤ} {c : ℂ} (m : c ∈ S) (c0 : c ≠ 0) (h : 0 < d c) (h' : d' c ≤ 0) : up S d ≠ up S d' := fun e => by
  have := congrArg (eval (-c⁻¹)) e
  simp only [up, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X] at this
  rw [prod_eq_zero m (by rw [mul_neg, mul_inv_cancel₀ c0, add_neg_cancel, zero_pow (by omega)])] at this
  obtain ⟨b, -, hb⟩ := prod_eq_zero_iff.1 this.symm
  obtain ⟨h1, h2⟩ := pow_eq_zero_iff'.1 hb
  obtain rfl : b = c := by field_simp at h1; linear_combination -h1
  omega
theorem natDegree_up_le {d : ℂ → ℤ} {E : ℕ} (h : ∀ c, d c ≤ E) : (up S d).natDegree ≤ S.card * E :=
  (natDegree_prod_le _ _).trans (sum_le_card_nsmul _ _ E fun c _ => natDegree_pow_le.trans
    ((Nat.mul_le_mul (Int.toNat_le.2 (h c)) (show _ ≤ 1 by compute_degree)).trans_eq (mul_one _)))
def congruentOneMod3 : Submonoid ℂ where
  carrier := {z | IsAlgInt ((z - 1) / 3)}
  one_mem' := by simpa using isIntegral_zero
  mul_mem' := fun {a b} h h' => by
    have := (h.add h').add ((integral_natCast 3).mul (h.mul h'))
    change IsAlgInt _; convert this using 1; push_cast; ring
theorem ne_zero_of_mem_oneModThree (h : z ∈ congruentOneMod3) : z ≠ 0 := fun e => by
  obtain ⟨k, hk⟩ := int_of_integral_rat (x := -1 / 3) (by have : IsAlgInt _ := h; convert this using 1; simp [e])
  have : (3 * k : ℤ) = -1 := by exact_mod_cast show (3 * k : ℚ) = -1 by rw [hk]; norm_num
  omega
theorem integral_of_mem_oneModThree (h : z ∈ congruentOneMod3) : IsAlgInt z := by
  have := ((integral_natCast 3).mul h).add isIntegral_one
  convert this using 1; push_cast; ring
theorem eq_of_root_of_unity_mul (fx : IsTrivialOn) {a b : ℂ} (ha : a ∈ congruentOneMod3) (hb : b ∈ congruentOneMod3) {m : ℕ} (m0 : 0 < m) (h : z ^ m = 1) (e : a = z * b) : a = b := by
  have := IsIntegral.sub ha ((IsIntegral.of_pow m0 (h ▸ isIntegral_one)).mul hb)
  rw [e, eq_one_of_root_of_unity fx m0 h (by convert this using 1; rw [e]; ring), one_mul]
theorem le_pow_self (C R : ℕ) : C ≤ (R + 2) ^ C := C.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
theorem exists_equivariant_add_to_mul_map (fx : IsTrivialOn) (k : ℕ) : ∃ c : ℕ, ∀ (S : Finset ℂ) (R : ℕ), S.card ≤ k → HasLocalProductExpansion S → 0 ∈ S → (∀ b ∈ S, IsAlgInt b ∧ ‖b‖ ≤ R) →
    ∃ (F : ℂ → ℂ) (W : ℕ), 0 < W ∧ W ≤ (R + 2) ^ c ∧ (∀ (σ : ℂ ≃+* ℂ) b, σ (F b) = F (σ b)) ∧
      (∀ b, F b ≠ 0 ∧ IsAlgInt (W * F b) ∧ IsAlgInt (W * (F b)⁻¹)) ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → F (a + b) = F a * F b) ∧
      ∀ m, 0 < m → Set.InjOn (F · ^ m) S := by
  classical
  obtain ⟨E, hE⟩ := exists_bounded_additive_pairing k
  refine ⟨(3 * (k * k * (k * (E + E))) + 1 + 1) * E * k, fun S R c st z hS => ?_⟩
  generalize hM : k * k * (k * (E + E)) = M
  obtain ⟨e, e1, e2, hDualPairing, hESpec⟩ := hE S c st z
  let Q : ℂ[X] := ∏ x ∈ S.offDiag, (up S (e x.1 - e x.2) - up S (e x.2 - e x.1))
  have dg : ∀ a b, (up S (e a - e b)).natDegree ≤ k * (E + E) := fun a b => (natDegree_up_le (E := E + E) fun c => by
    have := abs_le.1 (e1 a c); have := abs_le.1 (e1 b c); simp only [Pi.sub_apply]; omega).trans (Nat.mul_le_mul_right _ c)
  have hQNe : Q ≠ 0 := prod_ne_zero_iff.2 fun x m => sub_ne_zero.2 (by
    obtain ⟨c, m, c0, ne⟩ := hESpec _ (mem_offDiag.1 m).1 _ (mem_offDiag.1 m).2.1 (mem_offDiag.1 m).2.2
    rcases ne.lt_or_gt with l | l
    · exact (up_ne_of_exponent_sign m c0 (sub_pos.2 l) (sub_nonpos.2 l.le)).symm
    · exact up_ne_of_exponent_sign m c0 (sub_pos.2 l) (sub_nonpos.2 l.le))
  have hQDeg : Q.natDegree ≤ M := (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ =>
    (natDegree_sub_le _ _).trans (max_le (dg _ _) (dg _ _))).trans (hM ▸ Nat.mul_le_mul_right _
      (by rw [offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul c c))))
  obtain ⟨s, sl, hs⟩ : ∃ s ≤ M, Q.eval ↑(3 * s) ≠ 0 := by
    by_contra! h
    refine hQNe (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range (M + 1)).image fun s => (3 * s : ℕ))
      (forall_mem_image.2 fun s m => h s (Nat.lt_succ_iff.1 (mem_range.1 m))) ?_)
    rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]; omega
  let u : ℂ → ℂ := fun c => 1 + c * (3 * s : ℕ)
  have hUMem : ∀ c ∈ S, u c ∈ congruentOneMod3 := fun c m => by
    have := (hS c m).1.mul (integral_natCast s)
    change IsAlgInt _; convert this using 1; simp only [u]; push_cast; ring
  have u0 := fun c m => ne_zero_of_mem_oneModThree (hUMem c m)
  have us : ∀ (σ : ℂ ≃+* ℂ) c, σ (u c) = u (σ c) := fun σ c => by simp only [u, map_add, map_one, map_mul, map_natCast]
  have ev : ∀ d, (up S d).eval ↑(3 * s) = ∏ c ∈ S, u c ^ (d c).toNat := fun d => by
    simp only [u, up, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  have hProdMem : ∀ d : ℂ → ℕ, ∏ c ∈ S, u c ^ d c ∈ congruentOneMod3 := fun d => prod_mem fun c m => pow_mem (hUMem c m) _
  obtain ⟨W, hWMem, hW, hWProp⟩ := nat_norm_of_fixed_integral fx (fun σ => st.map_prod2 σ fun b _ => by rw [map_pow, us]) (integral_of_mem_oneModThree (hProdMem fun _ => E)) (ne_zero_of_mem_oneModThree (hProdMem _))
  have it : ∀ d : ℂ → ℤ, (∀ c, |d c| ≤ E) → IsAlgInt (W * ∏ c ∈ S, u c ^ d c) := fun d h => hWProp _ (by
    convert integral_of_mem_oneModThree (hProdMem fun c => (E + d c).toNat) using 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c m => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (u0 c m), Int.toNat_of_nonneg (by have := abs_le.1 (h c); omega)])
  have hProdNe : ∀ a, ∏ c ∈ S, u c ^ e a c ≠ 0 := fun a => prod_ne_zero_iff.2 fun c m => zpow_ne_zero _ (u0 c m)
  refine ⟨fun a => ∏ c ∈ S, u c ^ e a c, W, hWMem, ?_, fun σ b => st.map_prod2 σ fun c _ => by rw [map_zpow₀, us, hDualPairing],
    fun b => ⟨hProdNe b, it _ (e1 b), ?_⟩, fun a hAMem13 b hMem57 m => ?_, fun m m0 a hAMem13 b hMem57 h => by_contra fun ne => ?_⟩
  · have b : 1 + R * (3 * s) ≤ (R + 2) ^ (3 * M + 1 + 1) := by
      rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (le_pow_self _ R))
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ c))
    rw [← Nat.cast_le (α := ℝ), hW, norm_prod, pow_mul, ← prod_const, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c m => ?_
    rw [norm_pow, pow_mul, Nat.cast_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_trans ?_ (Nat.cast_le.2 b))) _
    rw [norm_one, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul R]
    gcongr; exact (hS c m).2
  · simpa only [zpow_neg, prod_inv_distrib] using it (fun c => -e b c) fun c => (abs_neg _).trans_le (e1 b c)
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun c hMem8 => by rw [e2 a hAMem13 b hMem57 m, zpow_add₀ (u0 c hMem8)]
  · refine hs ((eval_prod _ _ _).trans (prod_eq_zero (i := (a, b)) (mem_offDiag.2 ⟨hAMem13, hMem57, ne⟩) ?_))
    rw [eval_sub, ev, ev, sub_eq_zero]
    refine eq_of_root_of_unity_mul fx (hProdMem _) (hProdMem _) m0 ((div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (hProdNe b))).2 h)) ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c hMem8 => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (u0 c hMem8), ← zpow_add₀ (u0 c hMem8)]
    congr 1; simp only [Pi.sub_apply]; omega

end PureShimura2.LatticeModel.H
