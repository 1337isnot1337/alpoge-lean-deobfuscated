/- Reading edition
Transfers approximation and size conditions across index changes and constructs a
bijection interleaving two equally sized dyadic index sets by parity.
-/

module
public import P.AuxiliaryBounds.T.TruncatedRampProfileLemmas
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.L.LiftPropertyStability
public import P.AuxiliaryBounds.H.HasPropertySplitting
public import P.AuxiliaryBounds.I.IntegerWeightedApproxDrop
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.Has2.reindex3 {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q' : σ' → ℕ} [∀ β, NeZero (q' β)]
    (eqv : σ ≃ σ') {B e : ℝ} (h : w.Has2 ω S n a (fun α => q' (eqv α)) B e) :
    w.Has2 ω S n (fun P => a P ∘ eqv.symm) q' B e := by
  intro X hX
  have hX' : Uniform2 fun o α => X (eqv α) o := by
    have := Locality.nondegenerate_comp_equiv hX (Equiv.piCongrLeft (fun β => ZMod (q' β)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').reindex3 hst eqv
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → lift2 (X β₁) = lift2 (X β₂) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α => lift2 (X (eqv α))) ∘ eqv.symm) = fun β => lift2 (X β) := by
    funext β
    exact key _ _ (eqv.apply_symm_apply β)
  rw [h2] at h1
  exact h1

theorem size_params_const_of_unit {ω : PrimeWeights2} {S : ℝ} {n Q : ℕ} (h : SizeParams ω S n fun _ : Unit => Q) (ι : Type) :
    SizeParams ω S n fun _ : ι => Q := fun _ => h ()

theorem size_params_of_between {ω : PrimeWeights2} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : SizeParams ω S n fun _ : Unit => q₀)
    (h₁ : SizeParams ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    SizeParams ω S n fun _ : Unit => Q := by
  intro _
  refine ⟨(Real.log_le_log (by exact_mod_cast hq₀.trans_le hlo) (by exact_mod_cast hhi)).trans (h₁ ()).1,
    fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

omit [Fintype σ] [DecidableEq σ] in
theorem size_params_sum_elim {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ} (h : SizeParams ω S n q)
    (h' : SizeParams ω S n q') : SizeParams ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

def dyadicInterleaveEquiv (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β => ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk : (k : ℕ) < 2 ^ r * 2 := lt_of_lt_of_eq k.2 (pow_succ 2 r)
        rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
        · exact ⟨Sum.inl ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩
        · exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩)

theorem dyadic_interleave_inl_val (r : ℕ) (β : Fin (2 ^ r)) : ((dyadicInterleaveEquiv r (Sum.inl β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β :=
  rfl

theorem dyadic_interleave_inr_val (r : ℕ) (β : Fin (2 ^ r)) :
    ((dyadicInterleaveEquiv r (Sum.inr β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β + 1 :=
  rfl

end ZeroEstimates
