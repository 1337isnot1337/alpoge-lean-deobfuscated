/- Reading edition
Defines iterated forward closures of a point under a finite successor map avoiding an
error set, proving monotonicity, invariant propagation, stabilization by cardinality, and
characterization as reachability.
-/

import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.HasLocalProductExpansion
namespace OrbitExploration
open Polynomial NumberField Finset
open Polynomial.Bivariate (swap)
open scoped Classical

variable {L : Type}

def forwardClosure (hxPolar : L → Finset L) (errorSubspace : Finset L) (x : L) (i : ℕ) : Finset L :=
  Nat.rec (motive := fun _ => Finset L) {x} (fun _ R => R ∪ (R \ errorSubspace).biUnion hxPolar) i

variable (hxPolar : L → Finset L) (errorSubspace : Finset L) (x : L)

theorem forwardClosure_monotone : Monotone (forwardClosure hxPolar errorSubspace x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem forwardClosure_invariant (I : ℕ → L → Prop) (m : ℕ) (h0 : I 0 x)
    (hs : ∀ i v v', i < m → I i v → v ∉ errorSubspace → v' ∈ hxPolar v → I (i + 1) v') :
    ∀ i ≤ m, ∀ v ∈ forwardClosure hxPolar errorSubspace x i, ∃ j ≤ i, I j v := by
  intro i
  induction i with
  | zero => intro _ v hWitness; exact ⟨0, le_rfl, by rw [mem_singleton.1 hWitness]; exact h0⟩
  | succ i ih =>
    intro hi v hWitness
    rcases mem_union.1 hWitness with hWitness | hWitness
    · obtain ⟨j, hj, h⟩ := ih (by omega) v hWitness
      exact ⟨j, by omega, h⟩
    · obtain ⟨u, hu, hWitness⟩ := mem_biUnion.1 hWitness
      obtain ⟨j, hj, h⟩ := ih (by omega) u (mem_sdiff.1 hu).1
      exact ⟨j + 1, by omega, hs j u v (by omega) h (mem_sdiff.1 hu).2 hWitness⟩

theorem exists_stabilization_of_card_le (m : ℕ) (hc : (forwardClosure hxPolar errorSubspace x m).card ≤ m) :
    ∃ i < m, forwardClosure hxPolar errorSubspace x (i + 1) = forwardClosure hxPolar errorSubspace x i := by
  by_contra h
  push Not at h
  have : ∀ i ≤ m, i + 1 ≤ (forwardClosure hxPolar errorSubspace x i).card := by
    intro i
    induction i with
    | zero => intro _; simp [forwardClosure]
    | succ i ih =>
      intro hi
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨forwardClosure_monotone hxPolar errorSubspace x (Nat.le_succ i), (h i (by omega)).symm⟩)
      have := ih (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
  have := this m le_rfl
  omega

theorem mem_closure_iff_reflTransGen (i : ℕ) (hs : forwardClosure hxPolar errorSubspace x (i + 1) = forwardClosure hxPolar errorSubspace x i)
    (hB : ∀ v ∈ forwardClosure hxPolar errorSubspace x i, v ∉ errorSubspace) (v : L) :
    v ∈ forwardClosure hxPolar errorSubspace x i ↔ Relation.ReflTransGen (fun a b => b ∈ hxPolar a) x v := by
  constructor
  · intro hWitness
    obtain ⟨_, _, h⟩ := forwardClosure_invariant hxPolar errorSubspace x (fun _ v => Relation.ReflTransGen (fun a b => b ∈ hxPolar a) x v) i .refl
      (fun _ _ _ _ h _ h' => h.tail h') i le_rfl v hWitness
    exact h
  · intro h
    induction h with
    | refl => exact forwardClosure_monotone hxPolar errorSubspace x (Nat.zero_le i) (mem_singleton_self x)
    | tail _ h' ih =>
      rw [← hs]
      exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2 ⟨ih, hB _ ih⟩, h'⟩)

end OrbitExploration

open OrbitExploration Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

theorem generic_fiber_closure : embeddingDist_pseudometric_facts → GenericFiberStep → FiberStepHeightAndDistanceBounds → GenericFiberClosure := by
  intro localStep e2 e3 K L _ _ _ _ S thetaChar O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD hC
  obtain ⟨errorSubspace, hB, hGood⟩ := e2 K L S thetaChar O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨hAdapted5, -, -, r₁, r₂, r₁₂, -, -⟩ := hD
  set hxPolar : L → Finset L := fun v => (periodPoints2 O₁ v).biUnion fun y => periodPoints2 (swap O₂) y with hnx
  have hStep17 : SharesFiber O₁ O₂ = fun a b => b ∈ hxPolar a := by
    funext a b; simp [SharesFiber, hnx]
  have dist := localStep K L S.s S.s' S.P.p₀ S.P.D S.Λ
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have hwt : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => ((dist 0 0 0).1 w hw).le
  have hm := S.P.hCubeLe
  have hM : 1 ≤ S.P.M := by have := S.P.hM; omega
  have hM' : 1 ≤ S.P.M' := le_trans (by have := S.P.hQ; have := S.P.hD; exact Nat.succ_le_of_lt (by positivity)) S.P.hM'
  have hT : 16 * S.P.m ≤ S.P.T := by
    refine le_trans ?_ S.P.hT
    calc 16 * S.P.m = 16 * 1 * S.P.m ^ 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  have hs₀ : 1 ≤ S.P.s₀ := Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  have hE : 1 ≤ S.P.E := le_trans (by have := S.P.hs₁; exact Nat.succ_le_of_lt (by
    have : 0 < S.P.s₁ := by omega
    positivity)) S.P.hE
  have hG : (1 : ℝ) ≤ 12 * S.P.m * S.P.quarticScaleBound := by
    have : 1 ≤ 12 * S.P.m * S.P.quarticScaleBound := Nat.succ_le_of_lt (by unfold Orthogonal2.quarticScaleBound; positivity)
    exact_mod_cast this
  let I : L → ℕ → L → Prop := fun x i v => (∃ n, n + 2 * i = 2 * S.P.m + 2 ∧ SplitsToDepth thetaChar n v) ∧
    S.P.E * S.A.hh v ≤ (i + 1) * (12 * S.P.m * S.P.quarticScaleBound) * S.U ∧ S.P.s₀ * S.A.hh v ≤ S.U ∧
    S.P.T * S.shiftDist τ₁ x v ≤ 2 * i * S.Λ.wt ∧ S.P.T * S.shiftDist τ₂ x v ≤ 2 * i * S.Λ.wt
  have hI0 : ∀ x ∈ S.X, I (S.s x) 0 (S.s x) := by
    intro x hx
    have h := (S.admissibleScale_weightTarget x hx).2.2
    have h0 := S.A.nonneg (S.s x)
    have a : (1 : ℝ) ≤ S.P.s₀ := by exact_mod_cast hs₀
    have b : (1 : ℝ) ≤ S.P.E := by exact_mod_cast hE
    refine ⟨⟨_, rfl, (hAdapted5.2 x hx).1⟩, ?_, ?_, ?_, ?_⟩
    · have : S.P.E * S.A.hh (S.s x) ≤ S.U := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.E) h0]
      push_cast; nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.s₀) h0]
    · simp [PairedEmbeddingData.shiftDist, (dist _ 0 0).2.2.2.1 S.P.hD]
    · simp [PairedEmbeddingData.shiftDist, (dist _ 0 0).2.2.2.1 S.P.hD]
  have hTPow2 : (0 : ℝ) ≤ S.P.T := Nat.cast_nonneg _
  have hI : ∀ x ∈ S.X, ∀ i ≤ S.P.m, ∀ v ∈ forwardClosure hxPolar errorSubspace (S.s x) i, ∃ j ≤ i, I (S.s x) j v := by
    intro x hx
    refine forwardClosure_invariant hxPolar errorSubspace _ (I (S.s x)) S.P.m (hI0 x hx) ?_
    rintro i v v' hi ⟨⟨n, hn, hd⟩, h₁, -, h₃, h₄⟩ hWitness hv'
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    obtain ⟨y, hy, hv'⟩ := mem_biUnion.1 hv'
    obtain ⟨g₁, g₂⟩ := (hGood v hWitness n hd).2.2 y hy
    obtain ⟨g₂, hd'⟩ := g₂ v' hv'
    obtain ⟨k₁, k₂, k₃, k₄⟩ := e3 K L S ρ₁ ρ₂ τ₁ τ₂ v y v' i r₁.1 r₁₂ r₂.2.1 hi.le g₁ g₂ h₁
    have t₁ : S.shiftDist τ₁ (S.s x) v' ≤ S.shiftDist τ₁ (S.s x) v + S.shiftDist τ₁ v v' := (dist _ _ _).2.2.1
    have t₂ : S.shiftDist τ₂ (S.s x) v' ≤ S.shiftDist τ₂ (S.s x) v + S.shiftDist τ₂ v v' := (dist _ _ _).2.2.1
    refine ⟨⟨n, by omega, hd'⟩, ?_, k₂, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₁ hTPow2]
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₂ hTPow2]
  have controlled_approx_of_same_point : ∀ (b : ℝ) (j : ℕ), j ≤ S.P.m → S.P.T * b ≤ 2 * j * S.Λ.wt → 8 * b ≤ S.Λ.wt := by
    intro b j hj h
    have a : (16 : ℝ) * S.P.m ≤ S.P.T := by exact_mod_cast hT
    have a' : (j : ℝ) ≤ S.P.m := by exact_mod_cast hj
    have a'' : (3 : ℝ) ≤ S.P.m := by exact_mod_cast hm
    by_contra hb
    push Not at hb
    nlinarith [mul_le_mul_of_nonneg_right a' hwt, mul_le_mul_of_nonneg_right a hwt]
  refine ⟨errorSubspace.biUnion fun b => S.X.filter fun x => b ∈ forwardClosure hxPolar errorSubspace (S.s x) S.P.m, ?_, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ S.P.m fun b _ => ?_).trans ?_
    · rw [← card_image_of_injective _ S.s.injective]
      refine hC (τ₁.u S.s b) _ fun v hWitness => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hWitness
      obtain ⟨hx, hb⟩ := mem_filter.1 hx
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl b hb
      exact ⟨(hI0 x hx).2.2.1, controlled_approx_of_same_point _ j hj h.2.2.2.1⟩
    · calc _ ≤ 3 * S.P.m * S.P.quarticErrorBound * S.P.m := Nat.mul_le_mul_right _ hB
        _ = _ := by unfold Orthogonal2.fail; ring
  · intro x hx hF
    have hoff : ∀ v ∈ forwardClosure hxPolar errorSubspace (S.s x) S.P.m, v ∉ errorSubspace := fun v hWitness hb =>
      hF (mem_biUnion.2 ⟨v, hb, mem_filter.2 ⟨hx, hWitness⟩⟩)
    have hcard : (forwardClosure hxPolar errorSubspace (S.s x) S.P.m).card ≤ S.P.m := by
      refine hC (τ₁.u S.s (S.s x)) _ fun v hWitness => ?_
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl v hWitness
      refine ⟨h.2.2.1, ?_⟩
      rw [(dist _ _ 0).2.1]
      exact controlled_approx_of_same_point _ j hj h.2.2.2.1
    obtain ⟨i, hi, hs⟩ := exists_stabilization_of_card_le hxPolar errorSubspace (S.s x) _ hcard
    have hsub := forwardClosure_monotone hxPolar errorSubspace (S.s x) hi.le
    refine ⟨forwardClosure hxPolar errorSubspace (S.s x) i, fun v => ?_, (card_le_card hsub).trans hcard, fun v hWitness => ?_⟩
    · rw [hStep17]; exact mem_closure_iff_reflTransGen hxPolar errorSubspace _ i hs (fun v hWitness => hoff v (hsub hWitness)) v
    · obtain ⟨j, hj, ⟨n, hn, hd⟩, -, -, -, h⟩ := hI x hx i hi.le v hWitness
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have g := hGood v (hoff v (hsub hWitness)) n hd
      refine ⟨g.1, g.2.1, h.trans ?_⟩
      have : (j : ℝ) ≤ S.P.m := by exact_mod_cast (by omega : j ≤ S.P.m)
      gcongr

end TwoEmbeddingInterpolation.HasLocalProductExpansion
