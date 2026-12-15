/- Reading edition
Defines iterated signed-digit contraction along a chain and bounds the distance of a
folded chain of nonexpanding maps, yielding a summed estimate for contracting a twisted
cone point.
-/

module

public import P.Zeta.S.SingleContractionOfTwistedCone
public import P.Zeta.T.TriangularPrefixContraction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

def contractChain {K : Type} [Field K] (W : EquivariantModel K) {r : ℕ} (B : Fin (r + 1) → SignedDigitExpansion) (ϱ : ℝ≥0)
    (y : W.M.F) : W.M.F :=
  (List.finRange (r + 1)).reverse.foldl (fun x l => addScaledSignedDigits W (B l) ϱ x) y

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem Iterate2.dist_foldl_le_sum {X : Type*} [PseudoMetricSpace X] : ∀ (m : ℕ) (f : Fin m → X → X)
    (_ : ∀ l a b, dist (f l a) (f l b) ≤ dist a b) (Z : ℕ → X) (e : Fin m → ℝ)
    (_ : ∀ l : Fin m, dist (f l (Z ((l : ℕ) + 1))) (Z l) ≤ e l) (a : X),
    dist ((List.finRange m).reverse.foldl (fun x l => f l x) a) (Z 0) ≤ dist a (Z m) + ∑ l, e l
  | 0, f, hf, Z, e, hStepDistLe, a => by simp
  | m + 1, f, hf, Z, e, hStepDistLe, a => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.foldl_map]
    have ih := Iterate2.dist_foldl_le_sum m (fun l => f (Fin.castSucc l))
      (fun l a b => hf _ a b) Z (fun l => e (Fin.castSucc l))
      (fun l => by simpa only [Fin.coe_castSucc] using hStepDistLe (Fin.castSucc l)) (f (Fin.last m) a)
    have h1 := hf (Fin.last m) a (Z (m + 1))
    have h2 := hStepDistLe (Fin.last m)
    simp only [Fin.val_last] at h2
    have h3 := dist_triangle (f (Fin.last m) a) (f (Fin.last m) (Z (m + 1))) (Z m)
    rw [Fin.sum_univ_castSucc]
    linarith

theorem dist_contractChain_cone_le (S : Scheme2 D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, ZeroEstimates.IsDecreasingProfile n (A x)) {ϱ : ℝ≥0}
    (hGammaLe10 : ∀ x, ∀ μ ∈ admissibleWindow p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → SignedDigitExpansion) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, SampleDomain → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, SampleDomain → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (partitionValue W (G l)) (partitionValue W (G' l)) ≤ η₁ l)
    {T : SampleDomain → Θ} {E : SampleDomain → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, determinedBy T (G' l))
    (affine_height_le_projection_add_const : ∀ l, determinedBy (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, Uniform2 (pair2 (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (hNearFixed3 : ∀ l, ∃ y₀ : W.M.F, (B l).On2 y₀ ∧
      dist (ZeroEstimates.Cone.coneSum2 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (hNearAdapted2 : ∀ l, ∃ z₀ : W.M.F, (B l).IsAdapted W z₀ ∧
      dist (ZeroEstimates.Cone.coneSum2 S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (contractChain W B ϱ (ZeroEstimates.Cone.coneSum2 S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)))
      (ZeroEstimates.Cone.coneSum2 S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  have hNonexpansive : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (addScaledSignedDigits W (B l) ϱ a) (addScaledSignedDigits W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold addScaledSignedDigits
    have h1 := dist_box_eq_of_compatible (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).neg2 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).neg2 W)
    have h2 := dist_box_eq_of_compatible a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set Z : ℕ → W.M.F := fun k => ZeroEstimates.Cone.coneSum2 S n A fun ω x =>
    if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x with hDataZ
  have key := Iterate2.dist_foldl_le_sum (r + 1) (fun l => addScaledSignedDigits W (B l) ϱ) hNonexpansive Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l)
    (fun l => TriangularPrefix.dist_contract_prefix_step_le S hA hGammaLe10 B G hG G' η₁ η₂ h₁ hT affine_height_le_projection_add_const hU u φ hφ hNearFixed3 hNearAdapted2 l)
    (Z (r + 1))
  have hZSuccEq : Z (r + 1) = ZeroEstimates.Cone.coneSum2 S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    simp only [hDataZ]
    congr 1
    funext ω x
    rw [if_pos x.1.isLt]
  have hZZeroEq : Z 0 = ZeroEstimates.Cone.coneSum2 S n A E := by
    simp only [hDataZ, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, hZSuccEq, hZZeroEq] at key
  exact key

end ZetaTheory.GridApproximation
