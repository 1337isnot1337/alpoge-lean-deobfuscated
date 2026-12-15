import RationalAbc.RankDensity
import RationalAbc.FrameSamples

/-!
# From a nearby filtration to a rank cut

First shear the random variables. The failure event for the new
coupling is contained in the old one. Unit invariance handles the
remaining frame change. Compare the lift to the exact family by
the triangle inequality, then move the rounded cut by its known
displacement.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

open ResidueSampling
variable {A : ArithmeticData} {G : ResidueGeometry A} {D : RankReduction G}
  {T : RuleSystem} {S : SizeWitness A T.n} {J t : ℝ} {Q b C : ℕ}

-- Project 11 · P.M99433 · lines 98–118
-- Project 11 · P.M88351 · lines 131–159
-- These are the consequences of the Gaussian law needed for cuts.
-- The same-cut bound compares a reduced global filtration to the
-- exact family. The density bound moves a threshold within that family.
structure CutGeometry (D : RankReduction G) where
  step : A.Global → ℝ → D.carrier
  triangle : ∀ P x y z, A.distance P x z ≤ A.distance P x y + A.distance P z y
  anti : ∀ P z, Antitone (G.step P z)
  exactCuts : ∀ (P : Nat.Primes) {n : ℕ} (ζ : ResidueFamily A.Ω (A.Fibre P) P n)
    (κ : ℝ), A.exactFamily P ζ κ →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n))
      (a : σ × Fin n → ℝ≥0), A.uniform (fun ω α => E α ω) →
    let w := ζ E a
    let v := gramVariance κ a
    0 < v →
      (∀ u u', |G.rank P (G.step P w u) - G.rank P (G.step P w u')| ≤
        |u - u'| / √(2 * Real.pi * v)) ∧
      ∀ y e r u, 0 < r → A.distance P (A.reduce P y) w ≤ e →
        rankGap (G.rank P) (D.red P (step y u)) (G.step P w u) ≤
          2 * (e / r) ^ 2 + 2 * r / √(2 * Real.pi * v)

-- Project 11 · P.M88351 · lines 23–29
theorem CutGeometry.gap_le (H : CutGeometry D) (P : Nat.Primes) (z : A.Fibre P) (u u' : ℝ) :
    rankGap (G.rank P) (G.step P z u) (G.step P z u') ≤
      |G.rank P (G.step P z u) - G.rank P (G.step P z u')| := by
  unfold rankGap
  rcases le_total u u' with h | h
  · rw [sup_eq_left.2 (H.anti P z h), inf_eq_right.2 (H.anti P z h)]
    exact le_abs_self _
  · rw [sup_eq_right.2 (H.anti P z h), inf_eq_left.2 (H.anti P z h), abs_sub_comm]
    exact le_abs_self _

-- Project 11 · P.M38138 · lines 23–25
def shearInteger {ι Ω : Type} {dep : ι → ℕ} (z : ι → ℤ) (Z : Label dep → Ω → ℤ) :
    Label dep → Ω → ℤ
  | (β, false) => fun ω => Z (β, false) ω + z (slotOf β) * Z (β, true) ω
  | (β, true) => Z (β, true)

-- Project 11 · P.M17587 · lines 12–28
-- Project 11 · P.M88351 · lines 88–96
theorem coupled_shear (h : fromArithmetic A = Coordinates.experiment)
    {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ} [NeZero N]
    (z : ι → ℤ) {Z : Label dep → A.Ω → ℤ} {E : Label dep → A.Ω → ZMod N} {p : ℝ}
    (hE : A.coupled N Z E p) : A.coupled N (shearInteger z Z) (frame 1 0 z E) p := by
  have mono : ∀ U V : A.Ω → Prop, (∀ ω, U ω → V ω) → A.probability U ≤ A.probability V := by
    change ∀ U V : (fromArithmetic A).Ω → Prop, (∀ ω, U ω → V ω) →
      (fromArithmetic A).probability U ≤ (fromArithmetic A).probability V
    rw [h]
    exact fun _ _ => Coordinates.probability_mono
  refine ⟨frame_uniform (localComposition_of_coordinates h) _ _ _ (by simp) hE.1,
    le_trans (mono _ _ ?_) hE.2⟩
  rintro ω ⟨⟨β, b⟩, hbad⟩
  by_contra ho
  have he : ∀ α, E α ω = (Z α ω : ZMod N) := fun α => of_not_not fun hn => ho ⟨α, hn⟩
  apply hbad
  cases b <;> simp [frame, shearInteger, he]

namespace IntegerFrame
variable (B : IntegerFrame (T := T) S J)

-- Project 11 · P.M88351 · lines 15–21, 99–113
-- The first family ignores the unit scaling on the second component.
theorem zeta_frame (P : Nat.Primes) (hP : P ∈ S.primes)
    (hq : IsUnit ((B.q : ℕ) : ZMod ((P : ℕ) ^ T.n)))
    (z : T.ι → ℤ) (E : Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n))
    (a : Label T.dep × Fin T.n → ℝ≥0) (hE : A.uniform fun ω α => frame 1 0 z E α ω) :
    S.ζ P (frame B.q B.cap z E) a = S.ζ P (frame 1 0 z E) a := by
  let units : Label T.dep → (ZMod ((P : ℕ) ^ T.n))ˣ :=
    fun α => if α.2 then hq.unit ^ B.cap (slotOf α.1) else 1
  have e : frame B.q B.cap z E =
      fun α ω => (units α : ZMod ((P : ℕ) ^ T.n)) * frame 1 0 z E α ω := by
    funext ⟨β, b⟩ ω
    cases b <;> simp [frame, units]
  rw [e]
  exact S.unit_invariant P hP _ _ units hE

-- Project 11 · P.M96521 · lines 154–156
-- Project 11 · P.M72146 · lines 171–185, 201–215
-- The remaining arithmetic input supplies a regular lift near each
-- translated first-family vector, before comparing any ranks.
def LiftAt (H : CutGeometry D) (Q : ℕ) (x : IntegerAtom T) (l : ℤ) (X : D.carrier) : Prop :=
  ∃ y : A.Global, X = H.step y l ∧ D.regular X ∧ -D.degree X ≤ J ^ 2 ∧
    S.exceptAtMost (J ^ 6) fun P => ∀ E,
      A.coupled ((P : ℕ) ^ T.n) (shearInteger x.y B.Z) E (90 * tolerance J) →
      A.distance P (A.reduce P y) (S.ζ P E (weights T.dep x.s x.t)) ≤
        (S.lam : ℝ) / (Q : ℝ) ^ 52

def LiftedAtoms (H : CutGeometry D) (Q : ℕ) (f : IntegerAtom T → D.carrier) : Prop :=
  ∀ x, B.admissible Q x →
    ∃ (y : A.Global) (l : ℤ), f x = H.step y l ∧ D.regular (f x) ∧ -D.degree (f x) ≤ J ^ 2 ∧
      x.β * √S.κ' ≤ l ∧ (l : ℝ) ≤ x.β * √S.κ' + 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 4) ∧
      S.exceptAtMost (J ^ 6) fun P => ∀ E,
        A.coupled ((P : ℕ) ^ T.n) (shearInteger x.y B.Z) E (90 * tolerance J) →
        A.distance P (A.reduce P y) (S.ζ P E (weights T.dep x.s x.t)) ≤
          (S.lam : ℝ) / (Q : ℝ) ^ 52

variable {B} {H : CutGeometry D}

-- Project 11 · P.M88351 · lines 67–194. After rescaling, the level
-- l can be fractional. c bounds the degree loss and the bad-prime count.
theorem approximation_of_reduction (h : fromArithmetic A = Coordinates.experiment)
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    {x : IntegerAtom T} (hx : B.admissible Q x) (l : ℝ) (c : ℕ)
    {X : D.carrier} {y : A.Global} (he : X = H.step y l) (reg : D.regular X)
    (degree : -D.degree X ≤ c * J ^ 2)
    (close : S.exceptAtMost (c * J ^ 6) fun P => ∀ E,
      A.coupled ((P : ℕ) ^ T.n) (shearInteger x.y B.Z) E (90 * tolerance J) →
      A.distance P (A.reduce P y) (S.ζ P E (weights T.dep x.s x.t)) ≤
        (S.lam : ℝ) / (Q : ℝ) ^ 52)
    (u δ : ℝ) (hl : |l - u| ≤ δ) :
    B.Approximates D X (B.atLevel (G := G) x u)
      (1 / (Q : ℝ) ^ 32 + 2 * δ / S.lam) (c + 2) := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hp : 0 < (Q : ℝ) := by linarith
  have hlam : 0 < (S.lam : ℝ) := by linarith [pre.ranges.2.1]
  have hJ := pre.scale.J_large
  have avoid : S.exceptAtMost 1 (fun P => P ≠ B.q) :=
    ⟨{B.q}, by simp, fun P _ hP => by simpa using hP⟩
  refine ⟨reg, ?_, exception_mono S _ _ _ _
    (exception_and S _ _ _ _ avoid close) ?_ fun P hP good => ⟨good.1, fun E hE => ?_⟩⟩
  · push_cast
    nlinarith
  · have : 1 ≤ J ^ 6 := one_le_pow₀ (by linarith)
    push_cast
    linarith
  · have hq : IsUnit ((B.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
      (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
        (Nat.coprime_primes B.q.2 P.2).2 fun e => good.1 (Subtype.ext e.symm)
    let a := weights (n := T.n) T.dep x.s x.t
    let F := frame B.q B.cap x.y E
    let w := S.ζ' P F a
    let v := gramVariance S.κ' a
    have hF : A.uniform (fun ω α => F α ω) :=
      frame_uniform (localComposition_of_coordinates h) B.cap x.y E hq hE.1
    have hE' := coupled_shear h x.y hE
    have hy : A.distance P (A.reduce P y) (S.ζ P F a) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 52 := by
      rw [show F = frame B.q B.cap x.y E from rfl, B.zeta_frame P hP hq x.y E a hE'.1]
      exact good.2 _ hE'
    have hw : A.distance P w (S.ζ P F a) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 52 :=
      (S.comparison P hP F a hF).trans (comparison_error pre (weight_sum bounds hx.2.1))
    have near : A.distance P (A.reduce P y) w ≤ 2 * ((S.lam : ℝ) / (Q : ℝ) ^ 52) := by
      linarith [H.triangle P (A.reduce P y) (S.ζ P F a) w]
    have hv : (S.lam : ℝ) ^ 2 / 12 ≤ v := by
      obtain ⟨hl, hk, -⟩ := pre.num.mass
      have hv' : S.κ' / 4 ≤ v := weight_variance bounds (S.mass_nonneg.trans hk) hx.2.2
      linarith
    obtain ⟨small, density⟩ := cut_error hQ hlam hv
    obtain ⟨shift, fixed⟩ := H.exactCuts P _ _ (S.isExact P hP) F a hF
      (show 0 < v by nlinarith)
    have hfixed := (fixed y _ ((S.lam : ℝ) / (Q : ℝ) ^ 35) l (by positivity) near).trans small
    have hshift : rankGap (G.rank P) (G.step P w l) (G.step P w u) ≤ 2 * δ / S.lam := by
      refine (H.gap_le P w l u).trans ((shift _ _).trans ?_)
      have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
      rw [div_le_div_iff₀ (by change 0 < √(2 * Real.pi * v); linarith) hlam]
      nlinarith [mul_le_mul_of_nonneg_right hl hlam.le, mul_le_mul_of_nonneg_left density hδ]
    rw [he]
    exact ((D.localRank P).triangle _ (G.step P w l) _).trans (add_le_add hfixed hshift)

-- Project 11 · P.M88351 · lines 67–194, specialized to N = c = 1
theorem LiftAt.approximates (h : fromArithmetic A = Coordinates.experiment)
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    {x : IntegerAtom T} (hx : B.admissible Q x) {l : ℤ} {X : D.carrier}
    (lift : B.LiftAt H Q x l X) (u δ : ℝ) (hl : |(l : ℝ) - u| ≤ δ) :
    B.Approximates D X (B.atLevel (G := G) x u) (1 / (Q : ℝ) ^ 32 + 2 * δ / S.lam) 3 := by
  obtain ⟨y, he, reg, degree, close⟩ := lift
  exact approximation_of_reduction (H := H) (y := y) h pre bounds hx l 1 he reg
    (by simpa using degree) (by simpa using close) u δ hl

-- Project 11 · P.M72146 · lines 201–215
theorem LiftedAtoms.atomic (h : fromArithmetic A = Coordinates.experiment)
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    {f : IntegerAtom T → D.carrier} (lift : B.LiftedAtoms H Q f) : B.AtomicSteps D Q f := by
  intro x hx
  obtain ⟨y, l, he, reg, degree, hlo, hhi, close⟩ := lift x hx
  have atLevel : B.LiftAt H Q x l (f x) := ⟨y, he, reg, degree, close⟩
  exact ⟨l, hlo, hhi, atLevel.approximates h pre bounds hx⟩

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
