/- Reading edition
Combines rankwise partition and approximation errors to bound the distance from a
contracted triangular cone sum to the original cone sum by ∑ₗ(2ϱη1ₗ + 4η2ₗ).
-/

module

public import P.Zeta.I.IteratedContractionDistance
public import P.Zeta.T.TriangularMapsAndConeSplitting

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.ResidueReconstruction

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem dist_contract_triangular_cone_le (S : Scheme2 D) {n r : ℕ} {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
    (rk : ι → Fin (r + 1)) {A : ι → ℕ → ℝ → ℝ≥0} (hA : ∀ x, ZeroEstimates.IsDecreasingProfile n (A x)) {ϱ : ℝ≥0}
    (hGammaLe10 : ∀ x, ∀ μ ∈ admissibleWindow p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → SignedDigitExpansion) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, SampleDomain → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, SampleDomain → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (partitionValue W (G l)) (partitionValue W (G' l)) ≤ η₁ l)
    {V : SampleDomain → Θ} {E : SampleDomain → ι → ZMod (p ^ n)} (hIndep48 : Uniform2 (pair2 E V))
    (affine_height_le_projection_add_const : ∀ l, determinedBy (fun ω (x : {x : ι // rk x < l}) => E ω x) (G' l))
    (hU : ∀ l, Uniform2 (pair2 (fun ω (x : {x : ι // l ≤ rk x}) => E ω x) (G' l)))
    (u : ι → (ZMod (p ^ n))ˣ) (φ : ι → Θ → (ι → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : ι → ZMod (p ^ n)), (∀ x', rk x' < rk x → X x' = X' x') → φ x t X = φ x t X')
    (hV : ∀ l x, rk x ≤ l → determinedBy (fun ω => φ x (V ω) (E ω)) (G' l))
    (hNearFixed3 : ∀ l, ∃ y₀ : W.M.F, (B l).On2 y₀ ∧
      dist (ZeroEstimates.Cone.coneSum2 S n (fun x : {x : ι // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) y₀ ≤ η₂ l)
    (hNearAdapted2 : ∀ l, ∃ z₀ : W.M.F, (B l).IsAdapted W z₀ ∧
      dist (ZeroEstimates.Cone.coneSum2 S n (fun x : {x : ι // l ≤ rk x} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (contractChain W B ϱ (ZeroEstimates.Cone.coneSum2 S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)))
      (ZeroEstimates.Cone.coneSum2 S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  classical
  have hNonexpansive : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (addScaledSignedDigits W (B l) ϱ a) (addScaledSignedDigits W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold addScaledSignedDigits
    have h1 := dist_box_eq_of_compatible (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).neg2 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).neg2 W)
    have h2 := dist_box_eq_of_compatible a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set M : ℕ → SampleDomain → ι → ZMod (p ^ n) := fun k ω x =>
    if (rk x : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) else E ω x with hM
  have hMNondegenerate : ∀ k, Uniform2 (M k) := by
    intro k
    have h := TriangularConeTools.nondegenerate_triangular_transform rk hIndep48 (fun x => if (rk x : ℕ) < k then u x else 1)
      (fun x t X => if (rk x : ℕ) < k then φ x t X else 0) (fun x t X X' h => by
        split_ifs
        · exact hφ x t X X' h
        · rfl)
    convert h using 1
    funext ω x
    simp only [hM]
    split_ifs <;> simp
  have hTransformedENondegenerate : Uniform2 fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) :=
    TriangularConeTools.nondegenerate_triangular_transform rk hIndep48 u φ hφ
  set Z : ℕ → W.M.F := fun k => ZeroEstimates.Cone.coneSum2 S n A (M k) with hDataZ
  have hStepDistLe : ∀ l : Fin (r + 1), dist (addScaledSignedDigits W (B l) ϱ (Z ((l : ℕ) + 1))) (Z l) ≤ 2 * ϱ * η₁ l + 4 * η₂ l := by
    intro l
    have hPQ : ∀ x, l ≤ rk x ↔ ¬ rk x < l := fun x => not_lt.symm
    have sp := fun k => TriangularConeTools.cone_eq_add_of_complementary_predicates S (fun x => rk x < l) (fun x => l ≤ rk x) hPQ hA (hMNondegenerate k)
    have hLowerStable : ∀ k, (l : ℕ) ≤ k → (fun ω (x : {x // rk x < l}) => M k ω x) =
        fun ω (x : {x // rk x < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
      intro k hk
      funext ω x
      have : ((rk x : Fin (r + 1)) : ℕ) < k := lt_of_lt_of_le (Fin.lt_def.1 x.2) hk
      simp only [hM, if_pos this]
    have hUpperEq : (fun ω (x : {x // l ≤ rk x}) => M l ω x) = fun ω (x : {x // l ≤ rk x}) => E ω x := by
      funext ω x
      have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l := not_lt.2 (Fin.le_def.1 x.2)
      simp only [hM, if_neg this]
    let f : ι → Γ' l → ZMod (p ^ n) := fun x g =>
      if h : ∃ ω, G' l ω = g then φ x (V h.choose) (E h.choose) else 0
    have hf : ∀ x, rk x ≤ l → ∀ ω, f x (G' l ω) = φ x (V ω) (E ω) := by
      intro x hx ω
      have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
      simp only [f, dif_pos h]
      exact hV l x hx _ _ h.choose_spec
    have hUpperSuccEq : (fun ω (x : {x // l ≤ rk x}) => M ((l : ℕ) + 1) ω x) =
        fun ω (x : {x // l ≤ rk x}) => ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
          (if rk x = l then f x (G' l ω) else 0) := by
      funext ω x
      by_cases hx : rk x = l
      · have : ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by rw [hx]; exact Nat.lt_succ_self _
        simp only [hM, if_pos this, if_pos hx, hf x hx.le ω]
      · have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by
          intro h
          exact hx (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 h) (Fin.le_def.1 x.2)))
        simp only [hM, if_neg this, if_neg hx, Units.val_one, one_mul, add_zero]
    have hFixedByStabilizer : Invariant2 (G' l) (ZeroEstimates.Cone.coneSum2 S n (fun x : {x // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) := by
      refine Invariant2.mono (ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S (fun x => hA x)
        (TriangularConeTools.nondegenerate_subtype (fun x => rk x < l) hTransformedENondegenerate)) ?_
      intro ω ω' h
      funext x
      have h1 := congrFun (affine_height_le_projection_add_const l ω ω' h) x
      have h2 := hV l x (le_of_lt x.2) ω ω' h
      simp only at h1 h2 ⊢
      rw [h1, h2]
    have key := dist_contract_twisted_cone_le S (σ := {x // l ≤ rk x}) (fun x => hA x) (fun x => hGammaLe10 x) (hG l) (h₁ l)
      (F := fun ω x => E ω x) (hU l) (η₃ := 0) ⟨_, hFixedByStabilizer, by rw [dist_self]⟩ (hNearFixed3 l) (hNearAdapted2 l)
      (fun x => if rk x = l then u x else 1) (fun x g => if rk x = l then f x g else 0)
    have e1 : Z ((l : ℕ) + 1) = ZeroEstimates.Cone.coneSum2 S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        ZeroEstimates.Cone.coneSum2 S n (fun x : {x // l ≤ rk x} => A x) (fun ω x =>
          ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
            (if rk x = l then f x (G' l ω) else 0)) := by
      simp only [hDataZ]
      rw [sp, hLowerStable _ (Nat.le_succ _), hUpperSuccEq]
    have e0 : Z l = ZeroEstimates.Cone.coneSum2 S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        ZeroEstimates.Cone.coneSum2 S n (fun x : {x // l ≤ rk x} => A x) (fun ω x => E ω x) := by
      simp only [hDataZ]
      rw [sp, hLowerStable _ le_rfl, hUpperEq]
    rw [e1, e0]
    refine key.trans (le_of_eq ?_)
    ring
  have key := TriangularConeTools.dist_foldl_le_sum (r + 1) (fun l => addScaledSignedDigits W (B l) ϱ) hNonexpansive Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l) hStepDistLe (Z (r + 1))
  have hZFinal : Z (r + 1) = ZeroEstimates.Cone.coneSum2 S n A fun ω x =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
    simp only [hDataZ, hM]
    congr 1
    funext ω x
    rw [if_pos (rk x).isLt]
  have hZZero : Z 0 = ZeroEstimates.Cone.coneSum2 S n A E := by
    simp only [hDataZ, hM, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, hZFinal, hZZero] at key
  exact key

end ZetaTheory.GridApproximation.ResidueReconstruction
