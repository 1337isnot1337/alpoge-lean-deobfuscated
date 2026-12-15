import RationalAbc.FrameAgreement
import RationalAbc.LevelSystems

/-!
# Why neutral weights forget the shear

The upper and lower label of a Witt coordinate use the same depth.
When s ≤ t, every tail of the upper weight is bounded by the
corresponding lower tail. Apply the single-coordinate shear law to
one label at a time. The resulting identity transfers a residue
estimate for the sheared integer frame back to the original one.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

namespace IntegerFrame

open ResidueSampling
variable {A : ArithmeticData} {G : ResidueGeometry A} {D : RankReduction G}
  {T : RuleSystem} {S : SizeWitness A T.n} {J t : ℝ} {Q b C : ℕ}
  {B : IntegerFrame (T := T) S J} {H : CutGeometry D}

variable {L : Levels.Geometry A}

private def masked {ι : Type} {dep : ι → ℕ} {N : ℕ} (z : ι → ℤ)
    (U : Finset (WittCoordIdx dep)) [DecidableEq (WittCoordIdx dep)]
    (u : Label dep → ZMod N) : Label dep → ZMod N
  | (β, false) => u (β, false) + (if β ∈ U then (z (slotOf β) : ZMod N) else 0) * u (β, true)
  | (β, true) => u (β, true)

-- Project 11 · P.M46515 · lines 82–107, 109–125
-- P.M40186:187–198 also needs this when the shear vanishes on the
-- exceptional slot. At that slot the tuple stays unchanged.
theorem neutral_frame_on_support (hlocal : LocalComposition A) (model : Levels.LocalModel L)
    (P : Nat.Primes) (hP : P ∈ S.primes) (z : T.ι → ℤ)
    {s t : WittCoordIdx T.dep → ℝ≥0}
    (hst : ∀ β, s β ≤ t β ∨ z (slotOf β) = 0)
    (E : Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n)) (hu : A.uniform (fun ω α => E α ω)) :
    S.ζ P (frame 1 0 z E) (weights T.dep s t) = S.ζ P E (weights T.dep s t) := by
  let F (U : Finset (WittCoordIdx T.dep)) (α : Label T.dep) (ω : A.Ω) := masked z U (E · ω) α
  have uniform : ∀ U, A.uniform (fun ω α => F U α ω) := by
    intro U
    apply uniform_comp hlocal _ hu (masked z U)
    intro u
    refine ⟨masked (-z) U u, ?_⟩
    funext ⟨β, b⟩
    cases b
    · by_cases hb : β ∈ U <;> simp [masked, hb]
    · rfl
  have key : ∀ U, S.ζ P (F U) (weights T.dep s t) = S.ζ P E (weights T.dep s t) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      have he : F ∅ = E := by funext ⟨β, b⟩ ω; cases b <;> simp [F, masked]
      rw [he]
    | @insert β U hβ ih =>
      have he : F (insert β U) = Function.update (F U) (β, false)
          (fun ω => F U (β, false) ω + (z (slotOf β) : ZMod ((P : ℕ) ^ T.n)) * F U (β, true) ω) := by
        funext ⟨γ, b⟩ ω
        by_cases h : γ = β
        · subst γ
          cases b <;> simp [F, masked, Function.update, hβ]
        · cases b <;> simp [F, masked, Function.update, h]
      rw [he, ← ih]
      by_cases hzero : z (slotOf β) = 0
      · simp [hzero]
      have hle := (hst β).resolve_right hzero
      have ht : ∀ m, tailWeight (fun j => weights (n := T.n) T.dep s t ((β, false), j)) m ≤
          tailWeight (fun j => weights (n := T.n) T.dep s t ((β, true), j)) m := by
        intro m
        unfold tailWeight
        apply Finset.sum_le_sum
        intro j _
        simp only [weights, Bool.false_eq_true, ite_false, ite_true]
        split_ifs <;> first | exact hle | exact le_rfl
      simpa only [one_mul] using (model.witness_rules S hP).shear (F U)
        (weights T.dep s t) (β, false) (β, true) 1 (z (slotOf β)) (by simp)
        isUnit_one (uniform U) ht
  have he : frame 1 0 z E = F Finset.univ := by
    funext ⟨β, b⟩ ω
    cases b <;> simp [F, masked, frame]
  exact he.symm ▸ key Finset.univ

theorem neutral_frame (hlocal : LocalComposition A) (model : Levels.LocalModel L)
    (P : Nat.Primes) (hP : P ∈ S.primes) (z : T.ι → ℤ)
    {s t : WittCoordIdx T.dep → ℝ≥0} (hst : s ≤ t)
    (E : Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n)) (hu : A.uniform (fun ω α => E α ω)) :
    S.ζ P (frame 1 0 z E) (weights T.dep s t) = S.ζ P E (weights T.dep s t) :=
  neutral_frame_on_support hlocal model P hP z (fun β => Or.inl (hst β)) E hu

-- Project 11 · P.M72146 · lines 189–199
theorem CloseOn.neutral_on_support (h : fromArithmetic A = Coordinates.experiment) (model : Levels.LocalModel L)
    {x : IntegerAtom T} {y : A.Global} {e p m : ℝ}
    (hst : ∀ β, x.s β ≤ x.t β ∨ x.y (slotOf β) = 0)
    (close : CloseOn S (shearInteger x.y B.Z) (weights T.dep x.s x.t) y e p m) :
    CloseOn S (shearInteger 0 B.Z) (weights T.dep x.s x.t) y e p m := by
  have he : shearInteger 0 B.Z = B.Z := by
    funext ⟨β, b⟩ ω
    cases b <;> simp [shearInteger]
  rw [he]
  obtain ⟨bad, count, good⟩ := close
  refine ⟨bad, count, fun P hP outside E hE => ?_⟩
  have bound := good P hP outside _ (coupled_shear h x.y hE)
  rw [neutral_frame_on_support (localComposition_of_coordinates h) model P hP x.y hst E hE.1] at bound
  exact bound

theorem CloseOn.neutral (h : fromArithmetic A = Coordinates.experiment) (model : Levels.LocalModel L)
    {x : IntegerAtom T} {y : A.Global} {e p m : ℝ} (hst : x.s ≤ x.t)
    (close : CloseOn S (shearInteger x.y B.Z) (weights T.dep x.s x.t) y e p m) :
    CloseOn S (shearInteger 0 B.Z) (weights T.dep x.s x.t) y e p m :=
  CloseOn.neutral_on_support (B := B) (x := x) h model (fun β => Or.inl (hst β)) close

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
