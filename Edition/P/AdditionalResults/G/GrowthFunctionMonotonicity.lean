/- Reading edition
Proves monotonicity and domination facts for the master growth function and its iterates,
a real arithmetic inequality, and assembles the main implication from component bounds.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.A.AssemblyOfChainWindowContradiction
set_option autoImplicit false

namespace ValuationHeights3.Z
open SupplementaryConsequences SupplementaryConsequences.C Function
attribute [local irreducible] slotDegree
variable {i c c' x y : ℕ} {f g : ℕ → ℕ}

theorem HasLocalSubmoduleApproximation (c : ℕ) (h : x ≤ y := by omega) (hc : c ≤ 999 := by omega) : T c x ≤ W y :=
  tower_le_slotDegree ((show c + x + 4 ≤ y + 65536 by omega).trans (exponent_le_slotDegree 9 _))
theorem self_le_W (x : ℕ) : x ≤ W x := (self_le_T 0 x).trans (HasLocalSubmoduleApproximation 0)
theorem monotone_W : Monotone W := fun _ _ h => slotDegree_mono2 (T_mono le_rfl h) 1
theorem iterate_W_mono {a b : ℕ} (h : a ≤ b) (h' : x ≤ y) : W^[a] x ≤ W^[b] y :=
  (monotone_W.iterate a h').trans (monotone_W.monotone_iterate_of_le_map (self_le_W y) h)
theorem iterate_le_iterate_mul (m : Monotone g) (h : ∀ x, f x ≤ g^[c] x) (n x : ℕ) : f^[n] x ≤ g^[c * n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply', Nat.mul_succ, add_comm, iterate_add_apply]; exact (h _).trans (m.iterate c ih)
attribute [local irreducible] W T

theorem cellsFromWires {a b c d m w U : ℝ} (t0 : 0 ≤ a * (b * c)) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (w0 : 0 ≤ w) (c1 : 4 * (a * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ U) : a * (b * (c * ((d * (2 * U) + w) / m + 1))) ≤ U := by
  rw [← mul_assoc b, ← mul_assoc a, div_add_one (by linarith), ← mul_div_assoc, div_le_iff₀ (by linarith)]
  generalize a * (b * c) = t at t0 c1
  have u1 : w + m ≤ U := by linarith [mul_nonneg w0 (sub_nonneg.2 m1)]
  have t1 : 4 * t ≤ m := by linarith [mul_nonneg t0 (sub_nonneg.2 d1)]
  have topColumn : 0 ≤ U := by linarith
  linarith [mul_le_mul_of_nonneg_right c1 topColumn, mul_le_mul t1 u1 (by linarith) (by linarith), mul_nonneg topColumn (show 0 ≤ m by linarith)]
theorem eventual_irred_of_residue_irred : DescentStepsImplyNoLargeLevel := fun normFromZero hSegreClosed hPowBoundLe hModelBound dyadic_theta_dependence_of_components cr en M κ δ D k ok => by
  obtain ⟨k₁, h₁⟩ : ∃ x, x = T 60 k := ⟨_, rfl⟩
  obtain ⟨J, hJEq⟩ : ∃ x, x = W^[3 * T 42 k₁] k₁ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a1 : k ≤ k₁ := h₁ ▸ self_le_T _ _
  have a2 : k₁ ≤ J := hJEq ▸ iterate_W_mono (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := hu ▸ iterate_W_mono (a := 0) (b := 4) (by omega) le_rfl
  have hWu := self_le_W u
  obtain ⟨M', D₁, o₁, x₁⟩ := normFromZero M κ δ D k _ ok (W u) (((LiftConsistency 62 (boostedConfig 1 0 ((Le.pairSub (le_tower3 (x := W u) 0)).add (Le.pairSub (self_le_T 0 _)))
    le_rfl)).trans (HasLocalSubmoduleApproximation 62 le_rfl)).trans (by
      rw [hu, hJEq]
      refine (iterate_add_apply W 6 _ _).ge.trans ((iterate_W_mono le_rfl (h₁.trans_le (HasLocalSubmoduleApproximation 60 le_rfl))).trans ((iterate_succ_apply W _ k).ge.trans
        (iterate_W_mono (boostedConfig 3 103 ((Le.add Le.discriminant_estimates_le_bound (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (LiftConsistency 103 h₁.le)))).add (Le.of_nat2 (a := 1) (by omega)))) le_rfl)))))
  rw [← h₁] at o₁
  have u1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (le_trans (le_trans (by norm_num) (large_T 60 k)) (by omega))
  have key : ∀ (n : ℕ) (D : depth4 M' κ δ), D.withinBounds k₁ (W u) → D.SubmodulesInCoordinateSpan → ¬ D.ActiveKeysBounded 1 (2 ^ n * u) := fun n => by
    induction n with
    | zero =>
      intro D o _
      rw [pow_zero, one_mul]
      exact (hPowBoundLe _ _ _ D _ _ o).2 u ((LiftConsistency 8 (boostedConfig 1 0 ((Le.pairSub (le_tower3 (x := u) 0)).add (Le.pairSub (self_le_T 0 _))) le_rfl)).trans (HasLocalSubmoduleApproximation 8 le_rfl))
    | succ n ih =>
      intro D o huPos lo
      have n1 : u ≤ 2 ^ n * (u : ℝ) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
      rw [pow_succ', mul_assoc] at lo
      generalize 2 ^ n * (u : ℝ) = U at ih lo n1
      have topColumn : 0 ≤ U := by linarith
      obtain ⟨j, aevalAlgClosure, hjBound, ⟨hZeroAddShift⟩⟩ := hModelBound _ _ _ D _ _ o (HasLocalSubmoduleApproximation 40) _ (fun x => W (W (T 95 x))) (by linarith) lo
        (fun _ _ h => monotone_W (monotone_W (T_mono le_rfl h))) fun x => (T_mono (by omega) le_rfl).trans ((self_le_W _).trans (self_le_W _))
      replace hjBound := (hjBound.trans (iterate_le_iterate_mul (c := 3) monotone_W (fun x => monotone_W (monotone_W (HasLocalSubmoduleApproximation 95 le_rfl))) _ _)).trans hJEq.ge
      have hTripleLe : W (W (W (T 95 j))) ≤ u := hu ▸ monotone_W (monotone_W (monotone_W (HasLocalSubmoduleApproximation 95 hjBound)))
      have hGrowthTrans := (self_le_W _).trans (self_le_W (W (T 95 j)))
      have hGrowthThree := self_le_W (W (W (T 95 j)))
      have hTLe : T 50 j ≤ T 95 j := T_mono (by omega) le_rfl
      have hFirstSizeLe := self_le_T 40 k₁
      have hTj50 := self_le_T 50 j
      have hTLarge : 65536 ≤ T 95 j := large_T _ _
      obtain ⟨hAckBound⟩ := dyadic_theta_dependence_of_components _ _ _ D _ _ o _ j _ _ _ hFirstSizeLe aevalAlgClosure hTLe le_rfl (by omega) (by linarith) lo hZeroAddShift
      have c1 : 4 * (T 4 k₁ * (T 40 (T 50 j) * T 20 (T 50 j)) * T 4 (T 40 k₁)) ≤ T 95 j := boostedConfig 4 91 (Le.mul Le.discriminant_estimates_le_bound
        (((Le.pairSub (T_mono (by omega) (by omega))).mul ((Le.pairSub (LiftConsistency 91 le_rfl)).mul (Le.pairSub (LiftConsistency 91 le_rfl)))).mul
          (Le.pairSub (T_mono (by omega) aevalAlgClosure))))
      have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ u :=
        ((boostedConfig 2 0 ((Le.pairSub (le_tower3 0 hGrowthTrans)).mul ((Le.pairSub (self_le_T 0 _)).add Le.discriminant_estimates_le_bound)) le_rfl).trans (HasLocalSubmoduleApproximation _ le_rfl)).trans hTripleLe
      have hCr := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((LiftConsistency 33 (boostedConfig 2 0 (((Le.pairSub (le_tower3 (x := u) 0)).add (Le.pairSub (le_tower3 0))).add
        (Le.pairSub (le_tower3 0 hTripleLe))) le_rfl)).trans (HasLocalSubmoduleApproximation 33 le_rfl)) (by positivity) hAckBound
      have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (large_T a x))
      have p1 := p 4 k₁
      have p2 := p 40 (T 50 j)
      have dyadic_theta_dependence_of_components := p 20 (T 50 j)
      have hPAtK := p 4 (T 40 k₁)
      have hPAtJ := p 95 j
      replace en := fun ε => en _ _ _ D _ _ o (T 50 j) ε (by omega)
      replace hSegreClosed := fun g U => hSegreClosed _ _ _ D _ _ o g U huPos (by omega)
      replace c1 := (Nat.cast_le (α := ℝ)).2 c1
      replace c2 := ((Nat.cast_le (α := ℝ)).2 c2).trans n1
      have hCastNonneg := (W (W (T 95 j))).cast_nonneg (α := ℝ)
      push_cast at c1 c2
      generalize ((T 4 k₁ : ℕ) : ℝ) = a, ((T 40 (T 50 j) : ℕ) : ℝ) = b, ((T 20 (T 50 j) : ℕ) : ℝ) = c, ((T 4 (T 40 k₁) : ℕ) : ℝ) = d,
        ((W (W (T 95 j)) : ℕ) : ℝ) = w, ((T 95 j : ℕ) : ℝ) = m at c1 c2 hCr p1 p2 dyadic_theta_dependence_of_components hPAtK hPAtJ hCastNonneg en hSegreClosed
      have e1 : 1 ≤ c * ((d * (2 * U) + w) / m + 1) := one_le_mul_of_one_le_of_one_le dyadic_theta_dependence_of_components (le_add_of_nonneg_left (by positivity))
      obtain ⟨g, g1, g2⟩ := en _ e1 huPos hCr
      obtain ⟨D', o', hGrowthNew, lo'⟩ := hSegreClosed g _ g1 (one_le_mul_of_one_le_of_one_le p2 e1) g2
      exact ih D' o' hGrowthNew fun z hz => (lo' z hz).trans (cellsFromWires (by positivity) hPAtK hPAtJ hCastNonneg c1 c2)
  obtain ⟨U, hU⟩ := (hPowBoundLe _ _ _ D₁ _ _ o₁).1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U one_lt_two
  exact key n D₁ o₁ x₁ fun z hz => (hU z hz).trans (hn.le.trans (le_mul_of_one_le_right (by positivity) u1))

end ValuationHeights3.Z
