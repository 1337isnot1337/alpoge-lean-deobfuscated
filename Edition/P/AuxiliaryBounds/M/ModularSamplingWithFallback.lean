/- Reading edition
Defines a sampler using residues below a cutoff and an independent fallback elsewhere,
then proves its coordinate dependence and nondegeneracy.
-/

module
public import P.AuxiliaryBounds.M.ModularSamplingProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroEstimates.ModularSampling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

def sampleWithFallback {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) (X : SampleDomain → ZMod r) (F : SampleDomain → Γ) : SampleDomain → Γ :=
  fun ω => if (X ω).val < s * u then ψ ((X ω).val % s) else F ω

theorem sample_with_fallback_of_lt {r : ℕ} {Γ : Type} {s u : ℕ} {ψ : ℕ → Γ} {X : SampleDomain → ZMod r} {F : SampleDomain → Γ} {ω : SampleDomain}
    (h : (X ω).val < s * u) : sampleWithFallback s u ψ X F ω = ψ ((X ω).val % s) := by
  simp [sampleWithFallback, h]

theorem depends_on_sample_with_fallback {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) {X : SampleDomain → ZMod r} {F : SampleDomain → Γ}
    {I J : Finset CoordSlot} (hX : DependsOn X (I : Set CoordSlot)) (hF : DependsOn F (J : Set CoordSlot)) :
    DependsOn (sampleWithFallback s u ψ X F) ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := by
  intro x y h
  have hx : X x = X y := hX fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
  have hf : F x = F y := hF fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
  simp only [sampleWithFallback, hx, hf]

theorem nondegenerate_sample_with_fallback {r s u : ℕ} [NeZero r] {Γ : Type} [Fintype Γ] (hs : Fintype.card Γ = s)
    (hsu : s * u ≤ r) {ψ : ℕ → Γ} (hψ : ∀ c, ∃ v, v < s ∧ ψ v = c ∧ ∀ v', v' < s → ψ v' = c → v' = v)
    {X : SampleDomain → ZMod r} {F : SampleDomain → Γ} (hX : Uniform2 X) (hF : Uniform2 F) (hIndepXF : Indep X F) :
    Uniform2 (sampleWithFallback s u ψ X F) := by
  have hloc : Loc (pair2 X F) := hX.1.pair2 hF.1
  have hs0 : 0 < s := by
    obtain ⟨v, hVCond, _⟩ := hψ (F (fun _ => 0))
    omega
  refine ⟨hloc.of_determined fun ω ω' h => ?_, fun c => ?_⟩
  · simp only [pair2, Prod.mk.injEq] at h
    simp only [sampleWithFallback, h.1, h.2]
  obtain ⟨v₀, hv₀, hVZeroSpec, huniq⟩ := hψ c
  have hB : Loc fun ω => s * u ≤ (X ω).val ∧ F ω = c :=
    hloc.of_determined fun ω ω' h => by simp only [pair2, Prod.mk.injEq] at h; simp only [h.1, h.2]
  have hsplit : prob (fun ω => sampleWithFallback s u ψ X F ω = c) =
      prob (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) +
        prob (fun ω => s * u ≤ (X ω).val ∧ F ω = c) := by
    rw [← prob_or_eq_add_of_disjoint hB fun ω h h' => by omega]
    apply prob_congr
    intro ω
    simp only [sampleWithFallback]
    split_ifs with h
    · constructor
      · intro e
        exact Or.inl ⟨h, huniq _ (Nat.mod_lt _ hs0) e⟩
      · rintro (⟨_, e⟩ | ⟨h', _⟩)
        · rw [e, hVZeroSpec]
        · omega
    · constructor
      · intro e
        exact Or.inr ⟨by omega, e⟩
      · rintro (⟨h', _⟩ | ⟨_, e⟩)
        · exact absurd h' h
        · exact e
  have h1 : prob (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) = u / r := by
    rw [prob_val_eq_card_div hX (fun v => v < s * u ∧ v % s = v₀)]
    congr 2
    rw [show (Finset.range r).filter (fun v => v < s * u ∧ v % s = v₀) =
        (Finset.range (s * u)).filter (fun v => v % s = v₀) by ext v; simp; omega]
    exact card_filter_mod_eq hv₀
  have h2 : prob (fun ω => s * u ≤ (X ω).val ∧ F ω = c) = ((r - s * u : ℕ) : ℝ) / r * (1 / s) := by
    rw [prob_and_eq_mul_of_indep hIndepXF (fun x => s * u ≤ x.val) (· = c), prob_le_val hX hsu, hF.2 c, hs]
  rw [hsplit, h1, h2, hs, Nat.cast_sub hsu]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
  field_simp
  push_cast
  ring

end ZeroEstimates.ModularSampling
