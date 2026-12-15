/- Reading edition
Combines constant subtraction and multiplication of shifted q-expansions to obtain
integral coefficients for products of translated scaled Fricke functions of index zero
raised to a common power.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3
public import P.AdditionalResults.Q.QExpansionArithmeticAndUniqueness

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem hasQExpansion_one (p : ℕ) :
    HasShiftedQExpansion p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem HasShiftedQExpansion.sub_const3 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : HasShiftedQExpansion p B f φ) (c : ℂ) :
    HasShiftedQExpansion p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem HasShiftedQExpansion.mul {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : HasShiftedQExpansion p a f φ) (hg : HasShiftedQExpansion p b g ψ) :
    HasShiftedQExpansion p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.hasSum_cauchy_product_pow (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private theorem scaledFricke_sub_pow_hasQExpansion (hFrickeExpansion3 : frickeIntegralExpansion) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (cyclotomicIntegers p : Set ℂ) ⊆ A) {v : Fin 2 → ZMod p}
    (hWitness : v ≠ 0) {c : ℂ} (hc : c ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      HasShiftedQExpansion p B (fun z => ((frickeScale 0 p : ℂ) * frickeFunction 0 p v z - c) ^ μ) φ := by
  obtain ⟨β, hβ, hBetaSpec⟩ := hFrickeExpansion3 0 p v hWitness
  have h1 := hBetaSpec.sub_const3 c
  have hDiffMem : ∀ n, (β n - if n = p then c else 0) ∈ A := fun n =>
    A.sub_mem (hA (hβ n)) (by split_ifs; exacts [hc, A.zero_mem])
  induction μ with
  | zero =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using hasQExpansion_one p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | succ k ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih
    refine ⟨B + p, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      φ x.1 * (β x.2 - if x.2 = p then c else 0),
      fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (hDiffMem _), ?_⟩
    simpa only [pow_succ] using h.mul h1

theorem prod_scaledFricke_sub_pow_hasQExpansion (hFrickeExpansion3 : frickeIntegralExpansion) {p : ℕ} [Fact p.Prime] (A : Subring ℂ)
    (hA : (cyclotomicIntegers p : Set ℂ) ⊆ A) {ι : Type} (s : Finset ι) (v : ι → Fin 2 → ZMod p)
    (hWitness : ∀ i ∈ s, v i ≠ 0) (c : ι → ℂ) (hc : ∀ i ∈ s, c i ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      HasShiftedQExpansion p B (fun z => ∏ i ∈ s, ((frickeScale 0 p : ℂ) * frickeFunction 0 p (v i) z - c i) ^ μ) φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using hasQExpansion_one p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | insert i s hi ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih (fun j hj => hWitness j (Finset.mem_insert_of_mem hj))
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    obtain ⟨B', ψ, hψ, h'⟩ := scaledFricke_sub_pow_hasQExpansion hFrickeExpansion3 A hA
      (hWitness i (Finset.mem_insert_self i s)) (hc i (Finset.mem_insert_self i s)) μ
    refine ⟨B' + B, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ψ x.1 * φ x.2,
      fun n => A.sum_mem fun x _ => A.mul_mem (hψ _) (hφ _), ?_⟩
    simpa only [Finset.prod_insert hi] using h'.mul h

end ArithmeticResults
