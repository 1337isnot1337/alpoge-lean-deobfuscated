import RationalAbc.IntegerPotential

/-!
# Building the rank model on cleared points

Every atom is evaluated in one global lattice, with the same rank
independent of the chosen direction. Divide the potential, defect
and congruence costs by σJ. Pairwise coprimality allows all factors
of one rule to pay for their costs out of the same defect. The
Liouville inequality bounds that defect from above.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

namespace IntegerFrame

variable {A : ArithmeticData} {G : ResidueGeometry A} {T : RuleSystem}
  {S : SizeWitness A T.n} {J t : ℝ} {b C Q : ℕ} {B : IntegerFrame (T := T) S J}
  {D : RankReduction G} {f : IntegerAtom T → D.carrier} {directions : List (T.ι → ℝ≥0)}

-- Project 11 · P.M98938 · lines 71–239
theorem IntegerPotential.encodes (V : IntegerPotential B D Q f directions)
    (pre : Preconditions S b C J t Q)
    (value_eq : ∀ x, B.value x = D.rank (x.eval f)) : B.Encodes Q directions := by
  intro s m Q' hyp hQ _ y e hy supported hadm hz hsmall
  obtain ⟨-, -, facts⟩ := size_facts hyp hQ
  obtain ⟨budget, four⟩ := potential_budget pre hQ
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have hσ : 0 < √S.κ' := lt_of_lt_of_le
    (show (0 : ℝ) < Q by exact_mod_cast (show 0 < Q by have := pre.large; omega))
    (pre.scale_bounds B.mem).2.1
  have hc := mul_pos hσ hJ
  have hε : 0 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 2 * J := by positivity
  let g := B.clearAtom y e
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (cleared B.q B.cap y e)
  have inBox : ∀ o, InBox B.q B.cap J Q (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have reg : ∀ x : LatticeExpression (RankAtom T), D.regular (x.eval fun a => f (g a)) := by
    intro x
    induction x with
    | atom a => exact V.regular _
    | sup _ _ ih ih' => exact D.regular_sup _ _ ih ih'
    | inf _ _ ih ih' => exact D.regular_inf _ _ ih ih'
  have atom : ∀ {a}, RankAtom.Bounded T m a → B.admissible Q (g a) :=
    fun ha => ⟨hadm _, ha.1, ha.2.1⟩
  have valid : ∀ {x : LatticeExpression (RankAtom T)}, x.All (RankAtom.Bounded T m) →
      (x.map g).All (B.admissible Q) :=
    fun hx => all_bind (g := fun a => .atom (g a)) (q' := B.admissible Q) (fun _ ha => atom ha) hx
  have ev : ∀ x : LatticeExpression (RankAtom T), (x.map g).eval f = x.eval (fun a => f (g a)) :=
    fun x => eval_bind f _ x
  have zero : ∀ u v β, g ⟨0, u, v, β⟩ = ⟨0, u, v, β⟩ :=
    fun u v β => congrArg (fun z => (⟨z, u, v, β⟩ : IntegerAtom T)) hz
  have nonneg : ∀ r ∈ T.rules, ∀ a ∈ r.pl, 0 ≤ a.g * s.N * √S.κ' := fun r hr a ha =>
    mul_nonneg ((facts r hr).2 a ha).2.1 hσ.le
  have away : ∀ r ∈ T.rules, ∀ a ∈ r.pl, ¬ (B.q : ℕ) ∣ (y r.z a.ϖ).natAbs :=
    fun r hr a ha hd => ((hy.factors r hr).1 a ha).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    𝔏 := D.carrier
    rank := D.rank
    val := fun a => f (g a)
    Ψ := fun o X => potential (T := T) D B.q V.height (pt o) X / (√S.κ' * J)
    io := fun X Y => awayDefect D B.q X Y / (√S.κ' * J)
    cost := fun r a X Y => V.cost (y r.z a.ϖ).natAbs (a.g * s.N * √S.κ') X Y / (√S.κ' * J)
    io_nonneg := fun x y => div_nonneg (V.lattice 0 _ _ (reg x) (reg y)).1 hc.le
    cost_le := fun r hr a ha X Y => by
      rw [div_le_iff₀ hc, height_eq_log]
      calc _ ≤ _ := V.cost_le _ _ X Y (nonneg r hr a ha)
        _ = _ := by field_simp
    triangle := fun r hr a ha X Y Z => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (V.triangle _ _ X Y Z (nonneg r hr a ha)) hc.le
    cost_sup := fun r hr a ha x y Z => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (V.cost_lattice _ _ (reg x) (reg y) _ _ Z
        (nonneg r hr a ha) (away r hr a ha)).1 hc.le
    cost_inf := fun r hr a ha x y Z => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (V.cost_lattice _ _ (reg x) (reg y) _ _ Z
        (nonneg r hr a ha) (away r hr a ha)).2 hc.le
    top := fun o x hx hw => by
      have upper := V.top (pt o) (x.map g) (inBox o) (valid hx) (by rw [leaves_map, hQ]; omega)
      rw [ev] at upper
      exact (div_le_iff₀ hc).2 (upper.trans (by linarith only [budget, hε]))
    potential_sum := fun o x y => by
      have h := div_le_div_of_nonneg_right (V.lattice (pt o) _ _ (reg x) (reg y)).2 hc.le
      have h4 := (div_le_iff₀ hc).2 four
      simp only [add_div] at h
      linarith only [h, h4]
    potential_atom := fun o a ha hf => by
      have condition : (g a).y = pt o ∨ ((g a).y = 0 ∧ (g a).s ≤ (g a).t) ∨
          (pt o = 0 ∧ SmallPoint B.q B.cap J Q (g a).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, hsmall _ (ha.2.2.2 hf)⟩)
        · rcases (hf : a.y = (v, true) ∨ RankAtom.Neutral T a) with h1 | ⟨h0, hst⟩
          · left
            change cleared B.q B.cap y e a.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change cleared B.q B.cap y e a.y.1 = 0
            rw [h0]
            exact hz
      have lower := V.atom (pt o) (g a) (inBox o) (atom ha) condition
      rw [le_div_iff₀ hc]
      linarith only [lower, budget, hε]
    con := fun r hr a ha => by
      obtain ⟨depth, ha0, haQ⟩ := (facts r hr).2 a ha
      have hpos := ((hy.factors r hr).1 a ha).1
      have key := V.congruence (cleared B.q B.cap y e r.z) a.ϖ (y r.z a.ϖ).natAbs
        (a.g * s.N) (coordinateCount T.dep {a.ϖ} * s.A - r.θ * s.N)
        (fun β => if slotOf β ∈ ({a.ϖ} : Finset T.ι) then 1 else 0)
        (hadm r.z) depth (mul_pos hpos (pow_pos (by exact_mod_cast B.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) ha0 haQ (fun β => by simp)
      have eq : g (point T.dep s (0 : Tagged T) {a.ϖ} (a.g + r.θ)) =
          ⟨0, fun β => if slotOf β ∈ ({a.ϖ} : Finset T.ι) then 1 else 0, 0,
            coordinateCount T.dep {a.ϖ} * s.A - r.θ * s.N - a.g * s.N⟩ := by
        unfold point
        rw [zero]
        congr 1
        ring
      rw [eq, div_le_iff₀ hc]
      exact key.trans (by linarith only [budget])
    balance := fun r hr x x' hx hx' _ _ hw hβ hcut => by
      have hw' : leafCount (x.map g) + leafCount (x'.map g) ≤ Q := by
        rw [leaves_map, leaves_map, hQ]
        omega
      have hsupport : ∀ l, r.ω l ≠ T.τ l → cleared B.q B.cap y e r.z l = 0 := fun l hl => by
        rcases hy.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp [cleared, h0]
      have upper := V.liouville (cleared B.q B.cap y e r.z) r.ω (r.γ * s.N)
        (x.map g) (x'.map g) (hadm r.z) (supported r hr).1 (supported r hr).2
        (facts r hr).1 hsupport
        (valid hx) (valid hx') hw'
        (fun β => by rw [ev, ← zero]; exact hβ β)
        (by rw [ev, ev, ← zero]; exact hcut)
      rw [ev, ev] at upper
      have cop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
        intro i j hij
        have pairs := (hy.factors r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 pairs i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 pairs j i j.2 i.2 h1))
      have lower := V.coprime _ _ (reg x) (reg x') (Fin r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * √S.κ')
        (fun i => nonneg r hr _ (List.getElem_mem i.2))
        (fun i => away r hr _ (List.getElem_mem i.2)) cop
      simp only [← height_eq_log] at lower
      have key := normalize_balance (κ := Fin r.pl.length)
        (fun i => integerLogHeight (y r.z r.pl[i].ϖ))
        (fun i => V.cost (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * √S.κ')
          (x.eval fun a => f (g a)) (x'.eval fun a => f (g a)))
        (fun i => r.pl[i].g * s.N) hσ hJ
        (R := rel D.rank (x.eval fun a => f (g a)) (x'.eval fun a => f (g a))) lower upper
        (ε := 1 / (1200 * (m : ℝ) ^ 6)) (by linarith only [budget, hε])
      rw [← sum_by_index, ← sum_by_index]
      exact key }, ?_⟩
  intro x
  exact (congrArg D.rank (ev x).symm).trans (value_eq _).symm

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
