/- Reading edition
Uses homogeneous scaling and an injective affine coordinate with a point at infinity to
turn an affine preperiodic point bound into a projective bound larger by one.
-/

module

public import P.Arithmetic.B.BasicPreperiodicProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_smul_of_isHomogeneous {p : MvPolynomial (Fin 2) F} {m : ℕ} (hp : p.IsHomogeneous m)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ m * eval x p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← hdeg, hw]
  ring

private theorem wedge_smul_smul2 (a b : F) (x y : Fin 2 → F) : wedge3 (a • x) (b • y) = a * b * wedge3 x y := by
  simp only [wedge3, Pi.smul_apply, smul_eq_mul]
  ring

private theorem eq_smul_affine_of_snd_ne_zero {v : Fin 2 → F} (h : v 1 ≠ 0) : v = v 1 • ![v 0 / v 1, 1] := by
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h]

private theorem eq_smul_infinity_of_snd_eq_zero {v : Fin 2 → F} (h : v 1 = 0) : v = v 0 • ![1, 0] := by
  funext i
  fin_cases i <;> simp [h]

namespace HomogeneousMap2

private theorem lift_smul (f : HomogeneousMap2 F δ) (a : F) (x : Fin 2 → F) : f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [lift, Pi.smul_apply, smul_eq_mul]
  exact eval_smul_of_isHomogeneous (f.homogeneous e) a x

private theorem iterate_lift_smul (f : HomogeneousMap2 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ δ ^ n • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, lift_smul, ← pow_mul, pow_succ]

private theorem preperiodic_of_smul_preperiodic (f : HomogeneousMap2 F δ) {a : F} {x : Fin 2 → F} (h : f.isPreperiodic (a • x)) :
    f.isPreperiodic x := by
  obtain ⟨hx, i, j, hij, hb⟩ := h
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (zero_smul _ _)
  refine ⟨fun h0 => hx (by simp [h0]), i, j, hij, ?_⟩
  rw [iterate_lift_smul, iterate_lift_smul, wedge_smul_smul2] at hb
  simpa [ha] using hb

end HomogeneousMap2

open Classical in
private def affineCoordinate2 (P : Projectivization F (Fin 2 → F)) : Option F :=
  if P.rep 1 = 0 then none else some (P.rep 0 / P.rep 1)

private theorem projective_affine_coord_injective : Function.Injective (affineCoordinate2 (F := F)) := by
  intro P Q h
  unfold affineCoordinate2 at h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  split_ifs at h with hP hQ hQ
  · have hQNonneg : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by rw [eq_smul_infinity_of_snd_eq_zero hQ, h0, zero_smul])
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    calc (P.rep 0 / Q.rep 0) • Q.rep = (P.rep 0 / Q.rep 0) • Q.rep 0 • ![1, 0] := by
          rw [← eq_smul_infinity_of_snd_eq_zero hQ]
      _ = P.rep 0 • ![1, 0] := by rw [smul_smul, div_mul_cancel₀ _ hQNonneg]
      _ = P.rep := (eq_smul_infinity_of_snd_eq_zero hP).symm
  · refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    calc (P.rep 1 / Q.rep 1) • Q.rep = (P.rep 1 / Q.rep 1) • Q.rep 1 • ![Q.rep 0 / Q.rep 1, 1] := by
          rw [← eq_smul_affine_of_snd_ne_zero hQ]
      _ = P.rep 1 • ![P.rep 0 / P.rep 1, 1] := by rw [smul_smul, div_mul_cancel₀ _ hQ, Option.some.inj h]
      _ = P.rep := (eq_smul_affine_of_snd_ne_zero hP).symm

theorem projective_bound_of_affine_bound : BoundFromAffineCount := by
  intro F _ δ f S B hS hB
  have hCompat : affineCoordinate2 '' {P : Projectivization F (Fin 2 → F) | f.isPreperiodic P.rep} ⊆
      insert none (Option.some '' S) := by
    rintro _ ⟨P, hP, rfl⟩
    unfold affineCoordinate2
    split_ifs with h
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨_, hS ?_, rfl⟩
      rw [Set.mem_ofPred_eq, eq_smul_affine_of_snd_ne_zero h] at hP
      exact f.preperiodic_of_smul_preperiodic hP
  unfold HomogeneousMap2.preperiodicCountAtMost
  calc _ = (affineCoordinate2 '' {P : Projectivization F (Fin 2 → F) | f.isPreperiodic P.rep}).encard :=
        (projective_affine_coord_injective.encard_image _).symm
    _ ≤ (insert none (Option.some '' S)).encard := Set.encard_le_encard hCompat
    _ ≤ (Option.some '' S).encard + 1 := Set.encard_insert_le _ _
    _ = S.encard + 1 := by rw [(Option.some_injective F).encard_image]
    _ ≤ B + 1 := by gcongr
    _ = ((B + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end ArithmeticCore.UniformDegreeBound2
