/- Reading edition
Shows for a p-semilinear operator in characteristic p that a derivation-stable filtered
chain with bounded rank must reach a stage whose image lies within the stage plus a fixed
closure.
-/

import P.AdditionalResults.C.CartierOperatorSubmoduleChains

set_option autoImplicit false
noncomputable section
namespace DifferentialHeightBounds.FieldTensorLift
open Submodule Set Module
open UniformBounds2.Weierstrass2
theorem stop {k Ω R τ : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {p : ℕ} {C : R →+ R} {Y : R} (h1 : ∀ a b, C (a ^ p * b) = a * C b) [Fact p.Prime] [CharP R p]
    (δ : τ → Derivation k R R) (h4 : ∀ g, ∀ F : Submodule Ω R, (∀ c : Ω, C (c • g) ∈ F) → g ∈ frobeniusSpan p C Y F)
    (h5 : ∀ S ≥ cartierKernel Ω C, (∀ a, ∀ g ∈ S, δ a g ∈ S) → ∀ g ∈ S, C g ^ p * Y ∈ S) (hDerivMem17 : ∀ a, ∀ g ∈ cartierKernel Ω C, δ a g ∈ cartierKernel Ω C)
    {F V : Submodule Ω R} {K : ℕ → Submodule Ω R} {ρ J : ℕ} (f : V.FG) (r : finrank Ω V < ρ) (hRhoLe17 : ρ ≤ J)
    (ch : ∀ i < ρ, ∀ v ∈ F, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)) (cl : ∀ i ≤ ρ, ∀ g ∈ F ^ (J - i) * K i, C g ∈ V) :
    ∃ n ≤ ρ, frobeniusSpan p C Y (cartierImage h1 (F ^ (J - n) * K n)) ≤ F ^ (J - n) * K n ⊔ cartierKernel Ω C := by
  obtain ⟨finBound, hDimBound⟩ := fin (p := p) (C := C) (Y := Y) f
  have lt : ∀ {U U' : Submodule Ω R}, cartierKernel Ω C ≤ U → U < U' → U' ≤ frobeniusSpan p C Y V → finrankModKernel C U < finrankModKernel C U' := fun n l q => rank_strictMono_of_lt (finBound.of_le (map_mono q)) n l
  have hChainLe : ∀ j ≤ ρ, F ^ (J - j) * K j ⊔ cartierKernel Ω C ≤ frobeniusSpan p C Y V := fun j l => sup_le (fun g m => h4 g _ fun c => cl j l _ (smul_mem _ c m)) le_sup_right
  have hSubSucc : ∀ j < ρ, J - j = J - (j + 1) + 1 := fun j l => by omega
  have hSupMono : ∀ j < ρ, F ^ (J - j) * K j ⊔ cartierKernel Ω C ≤ F ^ (J - (j + 1)) * K (j + 1) ⊔ cartierKernel Ω C := fun j l => sup_le_sup_right (by
    rw [hSubSucc j l, pow_succ, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le.2 fun v m η q => (ch j l v m η q).1)) _
  obtain ⟨n, hNLt, hStable⟩ : ∃ n, n < ρ ∧ F ^ (J - n) * K n ⊔ cartierKernel Ω C = F ^ (J - (n + 1)) * K (n + 1) ⊔ cartierKernel Ω C := by
    by_contra! H
    have : ∀ n ≤ ρ, n ≤ finrankModKernel C (F ^ (J - n) * K n ⊔ cartierKernel Ω C) := fun n => by
      induction n with
      | zero => exact fun _ => Nat.zero_le _
      | succ n ih => exact fun l => (ih (by omega)).trans_lt (lt le_sup_right ((hSupMono _ l).lt_of_ne (H n l)) (hChainLe _ l))
    have c := this ρ le_rfl
    rcases (hChainLe ρ le_rfl).eq_or_lt with e | l
    · rw [e] at c; omega
    · have := lt le_sup_right l le_rfl
      omega
  refine ⟨n, hNLt.le, sup_le (span_le.2 ?_) le_sup_right⟩
  rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩
  refine h5 _ le_sup_right (fun a g m => ?_) g (mem_sup_left m)
  obtain ⟨g, u, z, v, rfl⟩ := mem_sup.1 m
  rw [map_add, hStable]
  refine add_mem (mem_sup_left ?_) (mem_sup_right (hDerivMem17 a z v))
  rw [hSubSucc _ hNLt] at u
  refine Submodule.mul_induction_on (C := fun g => δ a g ∈ F ^ (J - (n + 1)) * K (n + 1)) u (fun x c η q => ?_) fun _ _ p q => map_add (δ a) _ _ ▸ add_mem p q
  rw [(δ a).leibniz, smul_eq_mul, smul_eq_mul, mul_comm η]
  refine add_mem ?_ ?_
  · have : F * span Ω {δ a η} ≤ K (n + 1) := mul_le.2 fun v m z l => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 l
      exact mul_smul_comm c v _ ▸ smul_mem _ c ((ch _ hNLt v m η q).2 a).2
    refine mul_le_mul' le_rfl this ?_
    rw [← mul_assoc, ← pow_succ]
    exact mul_mem_mul c (subset_span rfl)
  · have : span Ω (δ a '' F) * span Ω {η} ≤ K (n + 1) := by
      rw [span_mul_span]
      refine span_le.2 ?_
      rintro _ ⟨_, ⟨v, m, rfl⟩, _, rfl, rfl⟩
      exact ((ch _ hNLt v m _ q).2 a).1
    refine mul_le_mul' le_rfl this ?_
    rw [← mul_assoc]
    exact mul_mem_mul (derivation_mem_pow_mul_span _ F _ x c) (subset_span rfl)
end DifferentialHeightBounds.FieldTensorLift
