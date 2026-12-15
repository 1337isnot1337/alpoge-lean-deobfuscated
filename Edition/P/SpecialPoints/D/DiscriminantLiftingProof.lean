/- Reading edition
Proves chain rules for partial derivatives under renaming, tower versus Ackermann
comparisons, and a real inequality chain, then combines these estimates to establish the
discriminant lifting criterion.
-/

import P.SpecialPoints.D.DiscriminantLiftingCriterionStatement
import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.MixedShimura.L.LocalToGlobalJacobianEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z.ProjectiveJacobian
open PureShimura2 PureShimura2.Z PureShimura2.H Matrix MvPolynomial
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion Indep)
open MixedShimura2.Special2 (logRootDiscriminant2)
open Module (finrank)
open Height (logHeight logHeight₁)

theorem hStab2 {ι F : Type} [Fintype ι] [CommRing F] (x u : ι → F) (j : ι) :
    ∑ l, u l * aeval x (pderiv l (X j : MvPolynomial ι ℤ)) = u j := by
  rw [Finset.sum_eq_single j (fun l _ n => by rw [pderiv_X_of_ne n.symm, map_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
theorem chain_of_normal {τ ι F : Type} [Fintype τ] [Fintype ι] [CommRing F] (f : τ → ι) (x v : ι → F) (P : MvPolynomial τ ℤ) :
    ∑ l, v l * aeval x (pderiv l (rename f P)) = ∑ o, v (f o) * aeval (x ∘ f) (pderiv o P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [rename_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add P Q h k => simp only [map_add, mul_add, Finset.sum_add_distrib, h, k]
  | mul_X P o h =>
    simp only [map_mul, rename_X, pderiv_mul, map_add, mul_add, Finset.sum_add_distrib, aeval_X, ← mul_assoc, ← Finset.sum_mul, h,
      aeval_rename, hStab2, Function.comp_apply]
theorem has_permutation_expansion_rename {σ τ : Type} {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : HasPermutationExpansion f D B) (e : σ → τ) : HasPermutationExpansion (rename e f) D B := fun t ρ r u => by
  rw [aeval_rename]; exact h _ ρ r fun i => u _
theorem slot_degree_le_ack_four2 (k x : ℕ) : GrowthBounds.slotDegree k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    show 2 ^ GrowthBounds.slotDegree k x ≤ _
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, pow_add]
    have h1 : 2 ^ GrowthBounds.slotDegree k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem slot_degree_le_A_one {k b : ℕ} (h : k ≤ b) : GrowthBounds.slotDegree k b ≤ A 1 b :=
  (slot_degree_le_ack_four2 _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 b by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem discriminant_estimates_le_bound {S φ T H D l a s m c b Z G E : ℝ} (g : S ≤ a * φ + (a * s + m) * D) (q : φ ≤ T / Z + D * (G * (l + D)))
    (t : T ≤ H + c * (b * (H + D))) (n1 : a * (1 + c * b) ≤ Z) (neg_one_zpow_mul_self3 : 1 + a * G + a * s + m ≤ E) (hZPos6 : 0 < Z) (a0 : 0 ≤ a) (H0 : 0 ≤ H)
    (D1 : 1 ≤ D) (relativeMass : 0 ≤ l) (s0 : 0 ≤ a * s + m) : S ≤ H + E * D * (l + D) := by
  have h1 : a * (T / Z) ≤ H + D := by
    rw [← mul_div_assoc, div_le_iff₀ hZPos6]
    have := mul_le_mul_of_nonneg_left t a0
    have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ H + D by linarith)
    have := mul_nonneg a0 (zero_le_one.trans D1)
    linarith
  generalize T / Z = u at h1 q
  have h2 := mul_le_mul_of_nonneg_left q a0
  have h3 : D ≤ D * (l + D) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 s0
  have h5 := mul_le_mul_of_nonneg_right neg_one_zpow_mul_self3 ((zero_le_one.trans D1).trans h3)
  linarith
theorem mul_one_add_mul_le_A_one {a c b : ℕ} (h : a ≤ b) (k : c ≤ b) : a * (1 + c * b) ≤ A 1 b :=
  ad_cube_zero_real_cast ((Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_right _ k) 1)).trans (by nlinarith [Nat.zero_le (b ^ 2)]))
theorem one_add_sum_le_A_one {a g s m b : ℕ} (h : a ≤ b) (k : g ≤ b) (l : s ≤ b) (n : m ≤ b) : 1 + a * g + a * s + m ≤ A 1 b :=
  ad_cube_zero_real_cast (by nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (b ^ 3), Nat.mul_le_mul h k, Nat.mul_le_mul h l])

theorem hGlb : DiscLiftingFromInputs := by
  intro hJ ht k _ s R a m ν β _ _ κ _ w y d Q X e hHundredLeLam sz hQ ind hLocInput loc
  classical
  let x : (Fin s ⊕ Fin 0) ⊕ ν → k := Sum.elim (Sum.elim w Fin.elim0) y
  let V : Fin s ⊕ Fin 0 → (Fin s ⊕ Fin 0) ⊕ ν → k := fun c => Sum.elim (fun t => if c = t then 1 else 0) (Sum.elim d Fin.elim0 c)
  let f : ν → Option (Fin s) → (Fin s ⊕ Fin 0) ⊕ ν := fun q o => o.elim (.inr q) fun c => .inl (.inl c)
  have hComposeEq : ∀ q, x ∘ f q = fun o : Option _ => o.elim (y q) w := fun q => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A', B, A1, hBBound, g⟩ := MixedShimura2.Special2.K.local_spec_transfer x V (fun _ _ => rfl) d 1 (fun i j => by simp [V, Matrix.one_apply]) X e a m
    (isGood := fun _ => False) (t := 0)
    (fun T hT => by rw [Finset.eq_empty_of_forall_notMem fun v hWitness => (hT v hWitness).elim fun _ c => c.1]; simp) hLocInput fun v t t0 hWitness =>
      (loc v t t0 hWitness).imp fun I h => ⟨fun _ => false, h.1, fun _ c => (Bool.false_ne_true c).elim, h.2⟩
  have l1 := le_ack_iterate2 1 R
  have hAckTwo := le_ack_iterate2 2 R
  have hAckThree := le_ack_iterate2 3 R
  have hLargeR : 65536 ≤ R := hHundredLeLam
  have hAckCompare : GrowthBounds.slotDegree 20 (A 2 R) ≤ A 3 R := (slot_degree_le_A_one (by omega)).trans_eq (A_succ 2 R).symm
  have i0 : Indep (x ∘ .inl) (GrowthBounds.slotDegree 20 (A 2 R)) := fun P p z => rename_injective (Sum.elim id Fin.elim0 : Fin s ⊕ Fin 0 → Fin s)
    (by rintro (c | c) (c' | c') h; exacts [congrArg _ h, c'.elim0, c.elim0, c.elim0])
    ((indep_anti ind (hAckCompare.trans (A_mono_left (by omega) R)) _ (has_permutation_expansion_rename p _) (by
      rwa [aeval_rename, show w ∘ Sum.elim id Fin.elim0 = x ∘ .inl from funext (Sum.rec (fun _ => rfl) fun c => c.elim0)])).trans
        (map_zero _).symm)
  have hAuxProp : MixedShimura2.Special2.K.IsImplicitTangentFrame (fun j => rename (f j) (Q j)) x V := by
    refine ⟨fun j => by rw [aeval_rename, hComposeEq]; exact (hQ j).2.1, ?_, fun _ _ => rfl, ?_⟩
    · rw [show (of fun i j => aeval x (pderiv (.inr j) (rename (f i) (Q i)))) =
        diagonal fun j => aeval (fun o : Option _ => o.elim (y j) w) (pderiv none (Q j)) from Matrix.ext fun i j => by
          have := chain_of_normal (f i) x (fun l => if l = .inr j then 1 else 0) (Q i)
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hComposeEq] at this
          rw [of_apply, this, Fintype.sum_option]
          simp [f, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => (hQ j).2.2.1
    · rintro (c | c) j
      · rw [chain_of_normal, hComposeEq, Fintype.sum_option]
        simpa [V, f] using (hQ j).2.2.2 c
      · exact c.elim0
  have q := hJ _ _ _ (A 2 R) (linear_log_le_sq hHundredLeLam hAckTwo) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (fun j => has_permutation_expansion_rename (hasPermutationExpansion_mono (hQ j).1 hAckTwo) _) k x V hAuxProp i0 A' B A1 hBBound
  have hy := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => ht k s R w (y j) hHundredLeLam (by omega) ⟨Q j, (hQ j).1, (hQ j).2.1, (hQ j).2.2.1⟩
  rw [Finset.card_univ, nsmul_eq_mul] at hy
  have n1 : a * (1 + Fintype.card ν * A 1 R) ≤ A 2 R := (mul_one_add_mul_le_A_one (by omega) (by omega)).trans_eq (A_succ 1 R).symm
  have neg_one_zpow_mul_self3 : 1 + a * GrowthBounds.slotDegree 20 (A 2 R) + a * s + m ≤ A 4 R := (one_add_sum_le_A_one (by omega) hAckCompare (by omega) (by omega)).trans_eq (A_succ 3 R).symm
  refine discriminant_estimates_le_bound (a := a) (s := s) (m := m) (c := Fintype.card ν) (b := A 1 R) (by simpa using g) q ?_ (by exact_mod_cast n1)
    (by exact_mod_cast neg_one_zpow_mul_self3) (Nat.cast_pos.2 (by omega)) a.cast_nonneg (Finset.sum_nonneg fun c _ => by
      rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)) (by positivity)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero]
  exact add_le_add le_rfl hy

end PureShimuraBounds2.Z.ProjectiveJacobian
