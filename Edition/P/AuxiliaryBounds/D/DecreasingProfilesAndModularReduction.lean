/- Reading edition
Establishes basic facts about decreasing level profiles, nondegeneracy under injective
reindexing, and reduction from modulus pⁿ to pʲ, showing digit cone values depend only on
the reduced residues.
-/

module
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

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

theorem isDecreasingProfile_zero (n : ℕ) : IsDecreasingProfile n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem measureReal_mono_of_imp2 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

theorem nondegenerate_comp_injective {τ : Type} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Function.Injective i) {E : σ → SampleDomain → ZMod m} (hE : Uniform2 fun o α => E α o) :
    Uniform2 fun o β => E (i β) o := by
  let f : (σ → ZMod m) →+ (τ → ZMod m) :=
    { toFun := fun x β => x (i β), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨Function.extend i y 0, funext fun β => hi.extend_apply y 0 β⟩
  exact hE.comp (uniform_fibers_surjective_add_hom f hf)

theorem nondegenerate_component2 {m : ℕ} [NeZero m] {E : σ → SampleDomain → ZMod m} (hE : Uniform2 fun o α => E α o) (α : σ) :
    Uniform2 (E α) :=
  (nondegenerate_family_iff.mp hE).1 α

theorem reduce_eq_castHom {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (x : ZMod ((P : ℕ) ^ n)) :
    reduce2 (P : ℕ) j x = ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]; rfl

theorem reduce_intCast {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (z : ℤ) :
    reduce2 (P : ℕ) j ((z : ZMod ((P : ℕ) ^ n))) = (z : ZMod ((P : ℕ) ^ j)) := by
  rw [reduce_eq_castHom hjn, map_intCast]

theorem nondegenerate_reduce_of_le {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : Uniform2 fun o α => E α o) : Uniform2 fun o α => reduce2 (P : ℕ) j (E α o) := by
  let g := ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  let f : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ j)) :=
    { toFun := fun x α => g (x α), map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp }
  have hf : Function.Surjective f := fun y =>
    ⟨fun α => (ZMod.ringHom_surjective g (y α)).choose,
      funext fun α => (ZMod.ringHom_surjective g (y α)).choose_spec⟩
  have := hE.comp (uniform_fibers_surjective_add_hom f hf)
  have e : (fun o α => reduce2 (P : ℕ) j (E α o)) = f ∘ fun o α => E α o := by
    funext o α; exact reduce_eq_castHom hjn _
  rw [e]; exact this

theorem Bounds5.reduce2 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ} {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)}
    {V : σ → SampleDomain → ℤ} (h : Bounds5 t E V) : Bounds5 t (fun α o => reduce2 (P : ℕ) j (E α o)) V := by
  refine ⟨nondegenerate_reduce_of_le hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine measureReal_mono_of_imp2 fun o hA hB => hA ?_
  simp only [project2] at hB ⊢
  rw [hB]; exact reduce_intCast hjn _

theorem Setup2.cone_eq_cone_reduce (w : Setup2) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, IsDecreasingProfile j (a α)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n a E = w.coneSum2 P j a (fun α o => reduce2 (P : ℕ) j (E α o)) := by
  unfold Setup2.coneSum2
  congr 1
  funext α
  unfold Setup2.cone2
  split_ifs with h
  · exact congrArg _ (Cone.layered_digit_sum_truncate (w.sys P h) (ha α) hjn (nondegenerate_component2 hE α)).2
  · rfl

end ZeroEstimates
