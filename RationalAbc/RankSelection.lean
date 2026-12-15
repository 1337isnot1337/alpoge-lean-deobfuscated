import RationalAbc.SelectionApproximation

/-!
# From integer tests to the simultaneous rank selection

Clear the denominators before picking the second prime. The resulting
list has exactly the same leaf count. Choose a single residue sample
for the entire list and change its frame by an invertible scaling.
Only now consider an arbitrary compatible representative. It yields
the same evaluated expression because the frame absorbs its powers
of the first prime.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

variable {A : ArithmeticData} {G : ResidueGeometry A} {T : RuleSystem}
  {S : SizeWitness A T.n} {J t : ℝ} {b C Q : ℕ}

-- Project 11 · P.M52671 · lines 18–22
theorem leaves_map {α β : Type} (f : α → β) (x : LatticeExpression α) :
    leafCount (x.map f) = leafCount x := by
  induction x with
  | atom a => rfl
  | sup _ _ ih ih' | inf _ _ ih ih' => exact congrArg₂ (· + ·) ih ih'

-- Project 11 · P.M41727 · line 52
private theorem eval_map {α β L : Type} [Lattice L] (h : β → L) (g : α → β)
    (x : LatticeExpression α) : (x.map g).eval h = x.eval (h ∘ g) :=
  eval_bind h _ x

-- Project 11 · P.M09776 · lines 7–8
private theorem abs_le_exp {x : ℤ} {a : ℝ} (h : integerLogHeight x ≤ a) :
    |(x : ℝ)| ≤ Real.exp a :=
  (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

namespace IntegerFrame
variable (B : IntegerFrame (T := T) S J)

def clearAtom (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) :
    RankAtom T → IntegerAtom T :=
  RankConstraint.map fun v : Tagged T => cleared B.q B.cap y e v.1

-- Project 11 · P.M98938 · lines 71–84
-- The global model is independent of any second prime and of the query
-- list. It realizes the ranks of all expressions at cleared points.
def Encodes (Q : ℕ) (directions : List (T.ι → ℝ≥0)) : Prop :=
  ∀ {s : LocalParameters} {m Q' : ℕ}, RuleSize T s m → Q = 100 * m ^ 3 → Q ^ 12 ≤ Q' →
    ∀ y e, AdmissibleData T Q' J B.q y e →
    (∀ r ∈ T.rules, r.ω ∈ directions ∧ ∀ l, r.ω l = T.τ l ∨ r.ω l = 0) →
    (∀ v, InBox B.q B.cap J Q (cleared B.q B.cap y e v)) →
    cleared B.q B.cap y e T.o = 0 →
    (∀ v ∈ T.small, SmallPoint B.q B.cap J Q (cleared B.q B.cap y e v)) →
    ∃ L : RankModel T s m (fun v l => integerLogHeight (y v l) / J)
        (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∀ x : LatticeExpression (RankAtom T), L.rank (x.eval L.val) =
        B.value (x.map (B.clearAtom y e))

-- Project 11 · P.M39455 · lines 96–108, 116–125
-- The same frame works for every representative. The only equation
-- used about a representative is its defining congruence.
theorem eval_eq (G : ResidueGeometry A) (P : Nat.Primes) [Fact (P : ℕ).Prime]
    [NeZero (P : ℕ)] (E : Label T.dep → A.Ω → ZMod ((P : ℕ) ^ T.n))
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hle : ∀ v l, e v l ≤ B.cap l)
    (y' : T.V → T.ι → ℤ) (hy' : ∀ v, CompatibleRepresentative B.q
      (((P : ℕ) : ℤ) ^ T.n) (y v) (e v) (y' v)) (x : LatticeExpression (RankAtom T)) :
    (x.map (B.clearAtom y e)).eval (B.localAtom G P E) =
      (reduceTest T P y' x).eval
        (G.localAtom (p := (P : ℕ)) (S.ζ' P) (frame B.q B.cap 0 E) (√S.κ')) := by
  have hfr : ∀ v, shift T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n)))
      (frame B.q B.cap 0 E) = frame B.q B.cap (cleared B.q B.cap y e v) E :=
    fun v => shift_frame B.cap _ E _ fun l =>
      clear_congruence (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
  unfold reduceTest
  rw [eval_map, eval_map]
  congr 1
  funext i
  exact congrArg
    (fun F => G.step P (S.ζ' P F (weights T.dep i.s i.t)) (i.β * √S.κ'))
    (hfr i.y.1).symm

end IntegerFrame

-- Project 11 · P.M61457 · lines 76–80
-- Project 11 · P.M70656 · line 175
-- Project 11 · P.M39455 · lines 52–59
-- This input selects the first prime with the common frame. The only
-- approximation requested here concerns one integer expression at a
-- time and allows its own exceptional set.
def IntegerSupply (G : ResidueGeometry A) : Prop :=
  ∀ {T : RuleSystem} {S : SizeWitness A T.n} {b C Q : ℕ} {J t : ℝ},
    Preconditions S b C J t Q → FrameBounds T Q →
    ∀ (directions : List (T.ι → ℝ≥0)) (M : ℤ), directions.length ≤ Q →
      M ≠ 0 → |(M : ℝ)| ≤ Real.exp (Q * J) →
      ∃ B : IntegerFrame (T := T) S J, ¬ ((B.q : ℕ) : ℤ) ∣ M ∧
        B.HasSamples ∧ B.Compares G Q ∧ B.Encodes Q directions

-- Project 11 · P.M39455 · lines 39–136
theorem rank_selection (hlocal : LocalComposition A) (supply : IntegerSupply G) :
    RankSelection A G.ranks := by
  intro T s m Q' tests S b C J t pre hT tol hw hsum
  let Q := 100 * m ^ 3
  have hQ : Q = 100 * m ^ 3 := rfl
  have hQpos : 0 < Q := lt_of_lt_of_le (by norm_num) pre.large
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  obtain ⟨bounds, hlen, -⟩ := size_facts hT hQ
  have hm : 1 ≤ m := hT.wf.card.2.2.trans_le hT.k
  have hmQ : m ≤ Q :=
    (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM hM_size
  have hsize : |(M : ℝ)| ≤ Real.exp (Q * J) := (abs_le_exp hM_size).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hmQ) hJ.le))
  obtain ⟨B, hqM, samples, compare, encode⟩ := supply pre bounds (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM hsize
  refine ⟨B.q, B.q.2, hqM, (pre.num.prime_range B.q B.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, hz, hsmall⟩ := clear_bounds T B.q B.cap y e hJ hQpos tol B.lower hy
  obtain ⟨L, hL⟩ := encode hT hQ tol y e hy (fun r hr =>
    ⟨List.mem_map.2 ⟨r, hr, rfl⟩, fun l => (hy.wt r hr l).imp_right And.left⟩) hadm hz hsmall
  refine ⟨L, ?_⟩
  let g := B.clearAtom y e
  have hvalid : ∀ x ∈ tests.map (·.map g), x.All (B.admissible Q) := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact all_bind (g := fun i => .atom (g i)) (q := RankAtom.Bounded T m) (q' := B.admissible Q)
      (fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩) (hw x₀ hx₀)
  have hwidth : ((tests.map (·.map g)).map leafCount).sum ≤ Q := by
    simp only [List.map_map, Function.comp_def, leaves_map, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hP, hne, hpM, E, hE, all_tests⟩ :=
    B.simultaneous pre samples compare _ M hvalid hwidth hM hsize
  let _ : Fact (P : ℕ).Prime := ⟨P.2⟩
  let _ : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hunit : IsUnit ((B.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes B.q.2 P.2).2 fun hq => hne (Subtype.ext hq.symm)
  obtain ⟨hsq, hσ, hcube⟩ := pre.scale_bounds hP
  let W : LocalWitness A P T.n T.dep (√S.κ') :=
    ⟨S.ζ' P, frame B.q B.cap 0 E, by rw [hsq]; exact S.isExact P hP,
      frame_uniform hlocal B.cap 0 E hunit hE⟩
  refine ⟨P, inferInstance, inferInstance, √S.κ', W, ?_, ?_, hcube, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact hne <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 B.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact hpM hd
  · exact (show (m : ℝ) ≤ Q by exact_mod_cast hmQ).trans hσ
  · intro y' hy' x hx
    have hb := (all_tests _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left (rank_precision hm hQ) (Nat.cast_nonneg _))
    rw [leaves_map] at hb
    change |L.rank (x.eval L.val) - G.rank P ((reduceTest T P y' x).eval
      (G.localAtom (p := (P : ℕ)) (S.ζ' P) (frame B.q B.cap 0 E) (√S.κ')))| ≤ _
    refine le_trans (le_of_eq ?_) hb
    exact congrArg abs (congrArg₂ (· - ·) (hL x)
      (congrArg (G.rank P) (B.eval_eq G P E y e hle y' hy' x).symm))

-- Project 11 · P.M35315 · lines 34–41
theorem raw_rule_estimate_of_integer_supply
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (sample : Sampling A) (lift : LevelLiftEstimate A)
    (model : Exchange.LevelRealization A) (hlocal : LocalComposition A)
    (integer : IntegerSupply G) : RawRuleEstimate G.model explicitGrowth :=
  raw_rule_estimate_of_levels hc supply degree_nn sample lift model (rank_selection hlocal integer)

end Selection

end RationalAbcReading.Preliminary
