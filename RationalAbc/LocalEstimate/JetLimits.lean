import RationalAbc.LocalEstimate.JetSteps

/-!
# From integral steps to the two order laws

The finite model uses the same nodes, radii and evaluation matrices
for the ambient object and a quotient. The only changing inputs are
the kernel and the subspaces attached to the coefficients. This makes
the order comparison possible before taking a limit.

The input below is convergence to the prescribed interpolator with
the specified steps. Proving existence and convergence of the finite
filtrations is outside this reduction.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedLattice LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K A B Y : Type} [Field K] [CompleteValuedLattice A] [CompleteValuedLattice B]
  [MetricSpace Y] [MetricCone Y] {M : ValuedSpace.{0} K}

-- Project 11 · P.M34577 · lines 17–23
theorem clipRound_order {g : A → B} (bot : g ⊥ = ⊥)
    {x : LatticeFiltration A} {y : LatticeFiltration B}
    (h : ∀ a, g (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    g ((clipRound R x).step a) ≤ (clipRound R y).step a := by
  simp only [clipRound, step_discretize, step_truncate]
  split_ifs
  exacts [le_top, h _, bot.le]

-- Project 11 · P.M34577 · lines 25–35
theorem integerInput_order {g : A → B} (bot : g ⊥ = ⊥)
    {x : LatticeFiltration A} {y : LatticeFiltration B}
    (h : ∀ a, g (x.step a) ≤ y.step a) {q : ℕ} (hq : 1 < q) (f : ℕ) (a : ℝ) :
    g ((integerInput q f x).step a) ≤ (integerInput q f y).step a := by
  have pos : 0 < (q : ℝ≥0) ^ f := pow_pos (Nat.cast_pos.2 (zero_lt_one.trans hq)) f
  apply clipRound_order bot
  intro b
  rw [step_smul_of_ne_zero pos.ne', step_smul_of_ne_zero pos.ne']
  exact h _

-- Project 11 · P.M67832 · lines 23–38
-- Project 11 · P.M12300 · lines 30–32
/-- In native coordinates the kernel parameter is ⊥. Lifting a
quotient by O to ambient coordinates changes that parameter to O.
We keep the original node indexing and apply σ f to each node and
query. The unscaled output is read at level a q^f. -/
def HasJetLimits (J : ProjectiveInterpolation K (LatticeFiltration A) Y)
    (O : M.Sub Unit) (lift : A → M.Sub Unit) (q : ℕ) (σ : ℕ → OnePoint K → OnePoint K) : Prop :=
  ∀ (N : Finset (OnePoint K)) (z : OnePoint K → LatticeFiltration A) (s : OnePoint K),
    ∃ y : ℕ → LatticeFiltration A, Tendsto y atTop (𝓝 (J.interpolate N z s)) ∧
      ∀ f a, lift ((y f).step a) =
        JetSteps.output N (σ f) (f * q ^ f) O
          (fun v b => lift ((integerInput q f (z v)).step b)) s (a * (q : ℝ) ^ f)

variable {Y' : Type} [MetricSpace Y'] [MetricCone Y'] {q : ℕ}
  {σ : ℕ → OnePoint K → OnePoint K}
  {J : ProjectiveInterpolation K (LatticeFiltration A) Y}
  {I : ProjectiveInterpolation K (LatticeFiltration B) Y'}
  {O O' : M.Sub Unit} {u : A → M.Sub Unit} {v : B → M.Sub Unit}

-- Project 11 · P.M34577 · lines 25–42
/-- The comparison through g is equivalent to plain inclusion of lifted
subspaces. Passing to the limit uses the relative value bound for g. -/
theorem HasJetLimits.compare (up : J.HasJetLimits O u q σ) (down : I.HasJetLimits O' v q σ)
    (hq : 1 < q) (hO : O ≤ O') (g : A →o B) (bot : g ⊥ = ⊥)
    (incl : ∀ a b, g a ≤ b ↔ u a ≤ v b)
    (contract : ∀ a b, b ≤ a → val (g a) - val (g b) ≤ val a - val b)
    (N : Finset (OnePoint K)) (z : OnePoint K → LatticeFiltration A)
    (z' : OnePoint K → LatticeFiltration B) (s : OnePoint K)
    (hz : ∀ i ∈ N, ∀ a, g ((z i).step a) ≤ (z' i).step a) (a : ℝ) :
    g ((J.interpolate N z s).step a) ≤ (I.interpolate N z' s).step a := by
  obtain ⟨x, hx, sx⟩ := up N z s
  obtain ⟨y, hy, sy⟩ := down N z' s
  refine step_le_of_tendsto g.monotone contract hx hy (fun f b => ?_) a
  rw [incl, sx, sy]
  exact JetSteps.output_mono N (σ f) _ hO
    (fun i hi c => (incl _ _).1 (integerInput_order bot (hz i hi) hq f c)) _ _

-- Project 11 · P.M67548 · lines 49–51
-- Project 11 · P.M12300 · lines 69–72
theorem HasJetLimits.preservesSteps (up : J.HasJetLimits O u q σ)
    (hq : 1 < q) (embed : ∀ a b, a ≤ b ↔ u a ≤ u b) : J.PreservesSteps :=
  fun N x y s => up.compare up hq le_rfl (⟨id, monotone_id⟩ : A →o A) rfl embed (fun _ _ _ => le_rfl) N x y s

variable {W : M.Sub Unit → Type} [∀ T, MetricSpace (W T)] [∀ T, MetricCone (W T)]
  {P : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
  {Q : ∀ T : M.Sub Unit, ProjectiveInterpolation K (LatticeFiltration (Set.Icc T ⊤)) (W T)}

-- Project 11 · P.M34577 · lines 80–82
theorem HasJetLimits.quotientOrder (up : P.HasJetLimits (M := M) ⊥ id q σ)
    (down : ∀ T, (Q T).HasJetLimits T Subtype.val q σ) (hq : 1 < q) : P.QuotientOrder Q := by
  intro N z s T a
  have bot : intervalProjection T ⊤ ⊥ = ⊥ := Subtype.ext (by
    change (⊥ : M.Sub Unit) ⊓ ⊤ ⊔ T = T
    simp)
  have incl (x : M.Sub Unit) (y : Set.Icc T ⊤) : intervalProjection T ⊤ x ≤ y ↔ id x ≤ y.1 := by
    change x ⊓ ⊤ ⊔ T ≤ y.1 ↔ x ≤ y.1
    rw [inf_top_eq, sup_le_iff, and_iff_left y.2.1]
  exact up.compare (down T) hq bot_le (intervalProjection T ⊤) bot incl
    (fun x y h => by simpa using interval_projection_val_sub_le T ⊤ x y h)
    N z (fun i => restrictInterval T ⊤ (z i)) s (fun _ _ _ => le_rfl) a

/-- Derive the order comparisons from separate jet limits upstairs and
in every quotient, sharing q, σ and the matrices. Four-point probes and
the transfer law on arbitrarily small quotients remain inputs. -/
theorem transfer_of_jet_limits {p : ℕ} [Fact p.Prime] (e : OnePoint (ZMod p) ↪ OnePoint K)
    (L : OnePoint K → LatticeFiltration (M.Sub Unit)) (B : Set (LatticeFiltration (M.Sub Unit)))
    (hq : 1 < q) (up : P.HasJetLimits (M := M) ⊥ id q σ)
    (down : ∀ T, (Q T).HasJetLimits T Subtype.val q σ)
    (four : P.FourPointProbe) (four' : ∀ T, (Q T).FourPointProbe)
    (small : ∀ ε > 0, ∃ T : M.Sub Unit, val T ≤ ε ∧
      (Q T).TransferLaw e (fun i => restrictInterval T ⊤ (L i)) (restrictInterval T ⊤ '' B)) :
    P.TransferLaw e L B :=
  P.transfer_of_quotients Q (up.preservesSteps hq (fun _ _ => Iff.rfl))
    (fun T => (down T).preservesSteps hq (fun _ _ => Iff.rfl)) (up.quotientOrder down hq)
    four four' e L B small

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
