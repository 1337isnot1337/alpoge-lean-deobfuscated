/- Reading edition
Proves flatness by descent from norm mean degree axioms, using the mean property on scaled
points to control the given valuation-normed family under the hypotheses.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem flatness_by_descent_holds2 : FlatnessByDescentOfInputs := by
  intro hA L Ω V _ _ _ _ _ t hb ν W f ψ hν hf hψ hle
  have hMean := hA.mean L Ω t hb
  have hon : ∀ b : NormalizedPlace L t, IsOrthonormal2 b.1 (fun c : Ω => b.1 c) (fun _ : Fin 1 => (1 : Ω)) := fun b a => by simp
  have hSpanTop : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Ω)) = ⊤ := by simp
  have hSpanProp : HasGaloisOrthonormalBasis (fun (b : NormalizedPlace L t) (c : Ω) => b.1 c) ⊤ :=
    ⟨fun b => ⟨1, _, hSpanTop, hon b⟩, FiniteIntermediateField.baseField9, 1, _, hSpanTop, fun γ b b' h a => by simpa using h (a 0),
      1, one_ne_zero, fun b _ => hon b⟩
  have hl : (fun b => size2 ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) = (-1 : ℝ) • ψ := by
    funext b
    change -Real.log (Real.exp (ψ b)) = -1 * ψ b
    rw [Real.log_exp, neg_one_mul]
  have h := (hA.degree L Ω t hb V Ω Ω).map_le ν (fun b c => b.1 c) f W
    (fun b => ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) hν (hf ▸ hSpanProp) (fun b => Real.exp_pos _)
    (hl ▸ hMean.map₂ (fun u _ => -1 * u) ψ ψ (by simp) hψ hψ) fun b v hv => hle b v hv
  have h1 := ((hA.degree L Ω t hb Ω Ω Ω).line _ ⊤ 1 hSpanProp trivial one_ne_zero).2
  have h2 : vectorDegree (fun (b : NormalizedPlace L t) (c : Ω) => b.1 c) 1 = 0 := (hMean.product 1 one_ne_zero).2
  rw [show (Ω ∙ (1 : Ω)) = ⊤ by simp, h2] at h1
  rw [hf, h1, hl, hMean.linear2.smul _ _ hψ] at h
  simp only [finrank_top, finrank_self, Nat.cast_one] at h
  linarith

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
