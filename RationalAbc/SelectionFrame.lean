import RationalAbc.LocalRanks

/-!
# An invertible change of frame

Scale the second coordinate by the chosen power of q, and add a
multiple of it to the first. Surjectivity preserves uniformity on a
finite set. For a compatible representative this change converts
translation by its residue into translation by a cleared integer.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

variable {ι : Type} {dep : ι → ℕ} {N q : ℕ}

-- Project 11 · P.M97351 · lines 192–195
def frame {Ω : Type} {dep : ι → ℕ} {N : ℕ} (q : ℕ) (cap : ι → ℕ) (z : ι → ℤ)
    (E : Label dep → Ω → ZMod N) : Label dep → Ω → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (slotOf β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ cap (slotOf β) * E (β, true) ω

-- Project 11 · P.M15248 · lines 27–51
private def frameMap (u c : ι → ZMod N) : (Label dep → ZMod N) →+ (Label dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false) + c (slotOf β) * v (β, true)
    | (β, true) => u (slotOf β) * v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring

private theorem frameMap_surjective (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (frameMap (dep := dep) u c) := by
  intro w
  let x : WittCoordIdx dep → ZMod N := fun β => ((hu (slotOf β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (slotOf β) * x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false) - c (slotOf β) * x β + c (slotOf β) * x β = w (β, false)
    ring
  · change u (slotOf β) * (_ * w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]

private theorem frame_apply {Ω : Type} (cap : ι → ℕ) (z : ι → ℤ)
    (E : Label dep → Ω → ZMod N) (ω : Ω) :
    (fun α => frame q cap z E α ω) =
      frameMap (fun l => (q : ZMod N) ^ cap l) (fun l => (z l : ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl

-- Only the locality part of uniformity needs a closure assumption.
-- A bijection merely changes the name of each fibre.
def LocalComposition (A : ArithmeticData) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : A.Ω → Γ) (f : Γ → Γ),
    A.localMap E → A.localMap (f ∘ E)

variable {A : ArithmeticData}

private theorem uniform_comp (hlocal : LocalComposition A) {Γ : Type} [Fintype Γ]
    (E : A.Ω → Γ) (hE : A.uniform E) (f : Γ → Γ) (hs : Function.Surjective f) :
    A.uniform (f ∘ E) := by
  have hinj := Finite.injective_iff_surjective.mpr hs
  refine ⟨hlocal E f hE.1, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  simpa only [Function.comp_apply, hinj.eq_iff] using hE.2 x

-- Project 11 · P.M15248 · lines 93–100
theorem frame_uniform [Fintype ι] [DecidableEq ι] [NeZero N] (hlocal : LocalComposition A)
    (cap : ι → ℕ) (z : ι → ℤ) (E : Label dep → A.Ω → ZMod N)
    (hq : IsUnit (q : ZMod N)) (hE : A.uniform fun ω α => E α ω) :
    A.uniform fun ω α => frame q cap z E α ω := by
  have hs := frameMap_surjective (dep := dep) (fun l => (q : ZMod N) ^ cap l)
    (fun l => (z l : ZMod N)) fun l => hq.pow _
  convert uniform_comp hlocal _ hE _ hs using 1
  funext ω
  exact frame_apply cap z E ω

-- Project 11 · P.M15248 · lines 103–115
theorem shift_frame {Ω : Type} (cap : ι → ℕ) (z : ι → ℤ) (E : Label dep → Ω → ZMod N)
    (y : ι → ZMod N) (hy : ∀ l, (q : ZMod N) ^ cap l * y l = z l) :
    shift dep y (frame q cap 0 E) = frame q cap z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω + ((0 : ι → ℤ) (slotOf β) : ZMod N) * E (β, true) ω +
        y (slotOf β) * ((q : ZMod N) ^ cap (slotOf β) * E (β, true) ω) =
      E (β, false) ω + (z (slotOf β) : ZMod N) * E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl

-- Project 11 · P.M39455 · lines 97–103
theorem clear_congruence {k e : ℕ} {z z' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * z' ≡ z [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((z' : ℤ) : ZMod N) =
      ((z * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  push_cast at h₂ ⊢
  rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]

end Selection

end RationalAbcReading.Preliminary
