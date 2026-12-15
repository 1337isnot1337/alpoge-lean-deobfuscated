/- Reading edition
For paired fields K × K′, uses monic normalization and division within bounded closure
levels to show a zero-compatible finite set extends to new compatible evaluation points,
giving the core statement for equality.
-/

import P.SpecialPoints.P.PolynomialControlOfFieldClosures

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FieldClosureComparison
open Polynomial Set
variable {K K' : Type} [Field K] [Field K'] {S : Set (K × K')} {d : ℕ}
abbrev hKPow (b : K) : (K × K')[X] →+* K := eval₂RingHom (.fst K K') b
abbrev evalSnd (b : K') : (K × K')[X] →+* K' := eval₂RingHom (.snd K K') b
theorem ev (f : (K × K')[X]) (b : K) (b' : K') : f.eval (b, b') = (hKPow b f, evalSnd b' f) :=
  Prod.ext (eval₂_hom (p := f) (.fst K K') (b, b')).symm (eval₂_hom (p := f) (.snd K K') (b, b')).symm
theorem Z.up {j k : ℕ} (z : Z (valClosure k S)) (l : j ≤ k := by omega) : Z (valClosure j S) := fun u a => z u (FieldClosureComparison.up a l)
theorem Z.norm2 {k : ℕ} (z : Z (valClosure k S)) {f} (p : f ∈ Poly2 d (valClosure k S)) (o : f ≠ 0) : ∃ g ∈ Poly2 d (valClosure (k + 2) S), g.Monic ∧ g.degree ≤ f.degree ∧
    ∀ {L : Type} [Field L] (φ : (K × K')[X] →+* L), φ g = 0 ↔ φ f = 0 :=
  ⟨_, Poly2.genericFiberMap (Poly2.up p) (FieldClosureComparison.inv2 (p.2 f.natDegree)), z.monic_inv_leading_coeff_mul p o, C_mul' _ f ▸ degree_smul_le _ f, fun φ => by
    rw [map_mul]
    exact (((IsUnit.of_mul_eq_one _ (z.inv2 (p.2 _) (leadingCoeff_ne_zero.2 o))).map C).map φ).mul_right_eq_zero⟩
theorem degree_pos_of_monic_map_eq_zero {L : Type} [Field L] {φ : (K × K')[X] →+* L} {g} (m : g.Monic) (e : φ g = 0) : 0 < g.degree :=
  m.degree_pos.2 fun o => by simp [o] at e
theorem Poly2.indexWeight {f : (K × K')[X]} (p : f ∈ Poly2 d S) : f.degree < (d + 1 : ℕ) :=
  (degree_le_of_natDegree_le p.1).trans_lt (by exact_mod_cast d.lt_succ_self)
variable [IsAlgClosed K']
theorem exists_root_of_pow_eq (b : K) (e : ℕ) : ∀ k, ∀ h ∈ Poly2 d (valClosure k S), h ≠ 0 → h.degree < e → hKPow b h = 0 → Z (valClosure (k + (4 * d + 6) * (d + 1) * e) S) →
    ∃ b' : K', Z (eval (b, b') '' Poly2 d (valClosure 0 S)) := by
  induction e with
  | zero => exact fun k h _ o l => absurd l (zero_le_degree_iff.2 o).not_gt
  | succ e t =>
    intro k h p o l r z
    rw [mul_add_one, add_comm (_ * e), ← add_assoc] at z
    by_cases c : ∃ h' ∈ Poly2 d (valClosure (k + (4 * d + 6) * (d + 1)) S), h' ≠ 0 ∧ h'.degree < h.degree ∧ hKPow b h' = 0
    · obtain ⟨h', p, o, l', r⟩ := c
      exact t _ h' p o (l'.trans_le (Order.le_of_lt_succ (by exact_mod_cast l))) r z
    obtain ⟨g, p, m, l, a⟩ := z.up.norm2 p o
    replace r := (a _).2 r
    replace c : ∀ j, j ≤ k + (4 * d + 6) * (d + 1) → ∀ f ∈ Poly2 d (valClosure j S), f.degree < g.degree → hKPow b f = 0 → f = 0 :=
      fun j u f p v r => by_contra fun o => c ⟨f, Poly2.up p, o, v.trans_le l, r⟩
    obtain ⟨b', r' : evalSnd b' g = 0⟩ := (IsAlgClosed.exists_root _ ((m.degree_map (.snd K K')).trans_ne (degree_pos_of_monic_map_eq_zero m r).ne')).imp
      fun _ a => (eval_map _ _).symm.trans a
    have hDegreeStep : ∀ (n : ℕ) j, k ≤ j → j + (4 * d + 6) * n ≤ k + (4 * d + 6) * (d + 1) → ∀ u ∈ Poly2 d (valClosure j S), u.degree < n →
        u.degree < g.degree → evalSnd b' u = 0 → hKPow b u = 0 := fun n => by
      induction n with
      | zero => exact fun j _ _ u _ l _ _ => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 l), map_zero]
      | succ n t =>
        intro j hKLeJ hBudget u p' l1 hUDeg s
        rw [mul_add_one] at hBudget
        by_contra s'
        obtain ⟨v, p', m', l', a⟩ := z.up.norm2 p' fun o => s' (by rw [o, map_zero])
        obtain ⟨q, hQSpec, x, x1, f, exists_singleton_norm_lower_bound⟩ := Poly2.isBetweenAt_of_affine m' _ _ g p' (Poly2.up p) (Poly2.indexWeight p)
        have x0 := t _ (by omega) (by omega) x x1 ((exists_singleton_norm_lower_bound.trans_le l').trans_le (Order.le_of_lt_succ (by exact_mod_cast l1)))
          ((exists_singleton_norm_lower_bound.trans_le l').trans hUDeg) (by rwa [f, map_add, map_mul, (a _).2 s, zero_mul, zero_add] at r')
        have := c _ (by omega) q hQSpec ((div_modByMonic_unique q x m' ⟨(add_comm _ _).trans f.symm, exists_singleton_norm_lower_bound⟩).1 ▸
          degree_divByMonic_lt g v m.ne_zero (degree_pos_of_monic_map_eq_zero m' ((a _).2 s))) (by
            rw [f, map_add, map_mul, x0, add_zero] at r; exact (mul_eq_zero.1 r).resolve_left (mt (a _).1 s'))
        rw [this, mul_zero, zero_add] at f
        exact ((exists_singleton_norm_lower_bound.trans_le l').trans hUDeg).ne (congrArg _ f.symm)
    refine ⟨b', ?_⟩
    rintro _ ⟨f, p', rfl⟩
    obtain ⟨q, -, x, x1, rfl, exists_singleton_norm_lower_bound⟩ := Poly2.isBetweenAt_of_affine m _ _ f p (Poly2.up p') (Poly2.indexWeight p')
    simp only [ev, map_add, map_mul, r, r', zero_mul, zero_add]
    rw [mul_add_one] at c hDegreeStep
    exact ⟨fun s => by rw [c _ (by omega) x x1 exists_singleton_norm_lower_bound s, map_zero], hDegreeStep d _ (by omega) (by omega) x x1
      (exists_singleton_norm_lower_bound.trans_le (degree_le_of_natDegree_le p.1)) exists_singleton_norm_lower_bound⟩
theorem exists_compatible_extension_of_finite (f : S.Finite) (z : Z (valClosure (6 * (d + 1) ^ 3) S)) (b : K) : ∃ b' : K', Z (eval (b, b') '' Poly2 d (valClosure 0 S)) := by
  by_cases c : ∃ h ∈ Poly2 d (valClosure 0 S), h ≠ 0 ∧ hKPow b h = 0
  · obtain ⟨h, p, o, r⟩ := c
    exact exists_root_of_pow_eq b _ 0 h p o (Poly2.indexWeight p) r (z.up (by nlinarith [Nat.zero_le (d * (d + 1) ^ 2)]))
  obtain ⟨b', n⟩ := ((Poly2.fin (d := d) (closure_finite_of_finite (k := 2) f)).biUnion fun g _ => (g.map (.snd K K')).rootSet_finite K').exists_notMem
  refine ⟨b', ?_⟩
  rintro _ ⟨h, p, rfl⟩
  obtain rfl | o := eq_or_ne h 0
  · simp
  obtain ⟨g, p', m, -, a⟩ := z.up.norm2 p o
  rw [ev]
  exact iff_of_false (fun r => c ⟨h, p, o, r⟩) fun r => n (mem_biUnion p' (mem_rootSet.2 ⟨(m.map _).ne_zero,
    (eval_map _ _).trans ((a _).2 r)⟩))
omit [IsAlgClosed K'] in
theorem comparison_unique2 : UniformPowerComparison fun x y : K => x = y := ⟨fun _ => by simp [eq_comm], fun _ _ _ o => mul_left_inj' (pow_ne_zero 2 o)⟩
theorem equality_core_holds : Core (fun x y : K => x = y) fun x y : K' => x = y := fun d S f h b => by
  have l : 2 + 6 * (d + 1) ^ 3 ≤ ack 4 (ack 4 d) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self d)) 3
    have := Nat.two_pow_pos (d * 3)
    have := (pow_add 2 (d * 3) 3).ge.trans ((hStep16 _).trans ((ack_mono_right 3 (show d * 3 + 3 ≤ ack 3 (2 * d) by
      rw [ack_three, pow_add]; have := @Nat.lt_two_pow_self (2 * d); omega)).trans ((ack_succ_add_eq_iterate 3 2 _).trans
        (ack_mono_right 4 (le_trans (by omega) (leading_block_matrix_bound (le_refl d)))))))
    simp only [← pow_mul, Nat.succ_eq_add_one] at *
    omega
  refine (exists_compatible_extension_of_finite (d := d) (closure_finite_of_finite (k := 2) f) (fun u a => h u (up (val_closure_subset_add subset_rfl a) l) 0 coe_coeff_ne_zero) b).imp fun b' z => ?_
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, a', rfl⟩
  simpa [sub_eq_zero] using z _ ⟨_, Poly2.mono (Poly2.sub2 a a') (fun _ => base_proof) le_rfl, rfl⟩
end PureShimuraBounds2.FieldClosureComparison
