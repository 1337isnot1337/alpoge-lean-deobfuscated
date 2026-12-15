/- Reading edition
Uses that growth functions dominate 2x and combine additively under a lift to transfer
model degree and height bounds from one growth function to its lifted version.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V.Vojta

private lemma two_mul_le_growth {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 2 * x ≤ G x :=
  calc 2 * x ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private lemma id_le_of_growth {G : ℕ → ℕ} (hG : Good G) : id ≤ G := fun x =>
  (Nat.le_mul_of_pos_left x two_pos).trans (two_mul_le_growth hG x)

private lemma growth_add_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {n d g : ℕ} (hg : g ≤ G n) :
    G (g + d) + G n ≤ G' (n + d) := by
  obtain ⟨hG, hG'⟩ := hL
  have auxiliaryBlockCompatibility := id_le_of_growth hG
  set b := n + d
  have hn : G n ≤ G b := hG.1 (by omega)
  have hb : b ≤ G b := auxiliaryBlockCompatibility b
  have h1 : g + d ≤ G (G b) :=
    calc g + d ≤ 2 * G b := by omega
      _ ≤ G (G b) := two_mul_le_growth    hG _
  have h2 : G (g + d) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 h1
  have h3 : G n ≤ G^[3] b := hn.trans (by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (hb.trans (auxiliaryBlockCompatibility _)))
  calc G (g + d) + G n ≤ 2 * G^[3] b := by omega
    _ ≤ G^[4] b := by rw [Function.iterate_succ_apply']; exact two_mul_le_growth hG _
    _ ≤ G^[99] b := Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (by norm_num) b
    _ ≤ G' b := hG' b

theorem model_bounds_of_lift : UniformCountAssembly := by
  intro G G' hL hP hU n F _ _ K _ _ P t y hC hg hM hD hPBound
  obtain ⟨hSolution, hgen⟩ := hP F K P t y n hC hM hD
  calc {p : F × F | P.evalEval p.1 p.2 = 0}.encard
      ≤ (points2 F K).encard + G n := hSolution hPBound
    _ ≤ (G (genus2 F K + finrank ℚ F) : ℕ∞) + G n := add_le_add (hU F K hC hg) le_rfl
    _ = ((G (genus2 F K + finrank ℚ F) + G n : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (G' (n + finrank ℚ F) : ℕ∞) := by exact_mod_cast growth_add_le_lift hL hgen

end ArithmeticResults.Curves2
