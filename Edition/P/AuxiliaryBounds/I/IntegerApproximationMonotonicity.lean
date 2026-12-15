/- Reading edition
Integer version proving monotonicity of approximation predicates, the zero-weight case,
invariance under renaming and reindexing, scale enlargement, and passage from integer
lifts to the existence statement.
-/

module
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
import P.AuxiliaryBounds.N.NondegenerateFamiliesAndWeightedSupport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.HasWeightedApproxAtRadius.mono {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → SampleDomain → ℤ} {R R' B B' e e' : ℝ} (h : w.HasWeightedApproxAtRadius ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e') :
    w.HasWeightedApproxAtRadius ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem Setup2.HasWeightedApprox.mono {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → SampleDomain → ℤ} {B B' e e' : ℝ} (h : w.HasWeightedApprox ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.HasWeightedApprox ω S n a V B' e' := by
  exact Setup2.HasWeightedApproxAtRadius.mono h le_rfl hB he

theorem Setup2.approx_zero_weights (w : Setup2) (ω : PrimeWeights2) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → SampleDomain → ℤ) :
    w.HasWeightedApprox ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (IsRat.topPath w.additionLawsExistIff).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hz : w.coneSum2 P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.conePoint_zero_profile P h7 hE.1
  rw [hz, ← norm2, (degree_reduce P 0).2, normOf_zero]

private theorem closeness_rename_inverse {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → SampleDomain → ZMod m} {V : σ → SampleDomain → ℤ}
    (hV : ∀ α, Loc (V α)) (g : RenamingGroup) (h : Bounds5 τ E fun α => rename2 g (V α)) :
    Bounds5 τ (fun α => rename2 g⁻¹ (E α)) V := by
  refine ⟨h.1.rename2 g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ project2 m (rename2 g (V α)) o := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, hJ⟩ := (hV α).rename2 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : rename2 g (V α) o = rename2 g (V α) o' :=
      hJ fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [project2, h1, h2]
  have e : (fun o => rename2 g⁻¹ (E α) o ≠ project2 m (V α) o) =
      rename2 g⁻¹ (fun o => E α o ≠ project2 m (rename2 g (V α)) o) := by
    conv_lhs => rw [← Locality.rename_rename_inv g⁻¹ (V α), inv_inv]
    rfl
  rw [e, prob_rename g⁻¹ hA]
  exact h.2 α

theorem Setup2.HasWeightedApprox.move {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) {V : σ → SampleDomain → ℤ} (hV : ∀ α, Loc (V α)) {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e) (g : RenamingGroup) :
    w.HasWeightedApprox ω S n a (fun α => rename2 g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨g • y, f, IsRat.g w.additionLawsExistIff hy g, hf, hs, fun P hP E hE => ?_⟩
  have hRenamedE := closeness_rename_inverse hV g hE
  have hm : g • w.coneSum2 P n (a P) (fun α => rename2 g⁻¹ (E α)) = w.coneSum2 P n (a P) E := by
    rw [w.smul_conePoint_eq_rename P (ω.primeGe P hP) (hst.1 P hP).1 g hRenamedE.1]
    simp only [Locality.rename_rename_inv]
  rw [reduce_smul_action, ← hm, _root_.dist_smul]
  exact hd P hP _ hRenamedE

theorem Setup2.has_of_integer_lift_approx {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → SampleDomain → ZMod (q α)}
    (hX : Uniform2 fun o α => X α o) {B e : ℝ} (h : w.HasWeightedApprox ω S n a (fun α => lift2 (X α)) B e) :
    w.Has2 ω S n a q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := Uniform2.conj hX hX'
  have hV : ∀ α, Loc (lift2 (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      unfold lift2
      rw [h']⟩
  have key := Setup2.HasWeightedApprox.move hst hV h g
  have e : (fun α => lift2 (X' α)) = fun α => rename2 g (lift2 (X α)) := by
    funext α
    have hx : X' α = fun o => (rename2 g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem Setup2.HasWeightedApprox.reindex3 {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) {V : σ → SampleDomain → ℤ} {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.HasWeightedApprox ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hReindexedE : Bounds5 (tau2 S) (fun α => E (eq α)) V :=
    ⟨Uniform2.reindex3 hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.coneSum2 P n (a P ∘ eq.symm) E = w.coneSum2 P n (a P) fun α => E (eq α) := by
    rw [w.conePoint_eq_core_shift P h7, w.conePoint_eq_core_shift P h7]
    congr 1
    obtain ⟨ℒ, hFamily, hmem, -, -⟩ := (w.sys P h7).exists_flat_subcone_orthogonal_cones (E := fun α o => E α o) hE.1
    have hu : ∀ α', layeredDigitSum (w.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.layered_digit_sum_mem_cone _ ((hst.1 P hP).1 _))
    unfold Cone.coneSum2
    rw [← Finset.map_univ_equiv eq, hFamily.cone_sum_map eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ hReindexedE

theorem Setup2.HasWeightedApprox.scale_transfer_props {w : Setup2} {ω : PrimeWeights2} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (hSLe11 : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ} {B e : ℝ} (h : w.HasWeightedApprox ω S₁ n a V B e) :
    w.HasWeightedApprox ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : tau2 S ≤ tau2 S₁ := by
    unfold tau2
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) hSLe11
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 hSLe11 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end ZeroEstimates
