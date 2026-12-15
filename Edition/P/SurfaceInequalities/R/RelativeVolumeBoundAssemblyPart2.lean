/- Reading edition
Produces admissible scale parameters n0 ≥ 2 and odd n1 ≥ 2 with a local spread gain. It
combines these with further estimates to prove the relative volume implication.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.W.WeightSetsBoxesAndHeightBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val NumberField
open scoped Classical NNReal

theorem exists_admissible_scale_parameters2 (hN : RefinedLocalMinorBound) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, LocalSpreadGain g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  obtain ⟨S, M, P, h3, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  refine ⟨S, M, P, h3, h4.trans ?_⟩
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem relative_frame_existence_of_estimates : RelativeFrameOfMinorAndHeightBounds := by
  intro hN hL hS hF g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := exists_admissible_scale_parameters2 hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have hPolyBound := fun (m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (hPolyBound m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C hCHyp
  obtain ⟨L, X, s, b, e, hX, hS2⟩ := hSt F K C hCHyp
  have hVanishing : IsEvaluationBound X s 1 ((N + 1) ^ 2) := (vanishing_weights_of_index_le hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch hVanishing).1 hCHyp hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch hVanishing).2 f hf
  refine ⟨X, s, b, e, V, hS2, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T hT => (hV.2 E T hT).2.ge⟩, ?_⟩
  intro m hm r n' p u hu ε hε
  have key := Classical.choose_spec (hPolyBound m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV hS2.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
