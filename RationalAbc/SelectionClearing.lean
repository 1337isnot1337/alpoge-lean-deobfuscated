import RationalAbc.WitnessSelection

/-!
# Clearing all powers of the first prime

For each slot choose one exponent whose logarithmic size covers
the entire weight allowance. Every admissible denominator exponent
then fits beneath that cap. Multiplying the numerator by the missing
power puts all vertices in a common box, with the small vertices in a
smaller dilated box.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

-- Project 11 · P.M92248 · lines 13–19
def cleared {ι V : Type} (q : ℕ) (cap : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) :
    ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (cap l - e v l)

private theorem length_le {β : Type*} (f : β → ℕ) (l : List β) (hf : ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf

-- Project 11 · P.M97351 · lines 14–17
structure FrameBounds (T : RuleSystem) (Q : ℕ) : Prop where
  depth : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  weights : ∀ l, T.τ l ≤ 1
  count : Fintype.card (WittCoordIdx T.dep) ≤ Q

-- Project 11 · P.M92248 · lines 21–59
theorem size_facts {T : RuleSystem} {s : LocalParameters} {m Q : ℕ}
    (hyp : RuleSize T s m) (hQ : Q = 100 * m ^ 3) :
    FrameBounds T Q ∧ T.rules.length ≤ Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ Q := by
  have hk := hyp.wf.card
  have hm : 0 < m := hk.2.2.trans_le hyp.k
  have hmm : m * m ≤ Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m * m) hm]
  have hkQ : T.k ≤ Q := hyp.k.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.wf.dep, hyp.tau, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (WittCoordIdx T.dep) ≤ Fintype.card T.ι * T.n :=
          card_le T.dep T.n fun l => (hyp.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans hyp.k) (hk.2.1.trans hyp.k)
      _ ≤ Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => leafCount (r.K T.o)).sum :=
          length_le _ _ fun r _ => leaves_pos _
      _ ≤ T.k := hyp.wf.size
      _ ≤ Q := hkQ
  · have hrule := hyp.wf.rule r hr
    have hK := hrule.2.1
    unfold Rule.K at hK
    rw [all_join] at hK
    have hc : (Constraint.weightCut r.ω r.γ : Constraint T.ι T.V).Bounded T.k :=
      hK.1.1
    have hS : (Constraint.atPoint r.z r.T r.θ : Constraint T.ι T.V).Bounded T.k :=
      hrule.1
    simp only [Constraint.Bounded] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hfactor := hrule.2.2 f hf
    have ht : (Constraint.atPoint T.o {f.ϖ} (f.g + r.θ) : Constraint T.ι T.V).Bounded T.k :=
      ((target_structure T hyp.wf r hr).2 f hf).2
    simp only [Constraint.Bounded] at ht
    have hkQ' : (T.k : ℝ) ≤ Q := by exact_mod_cast hkQ
    refine ⟨hfactor.1, mul_nonneg hfactor.2 s.N_pos.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left hyp.N hfactor.2
      _ ≤ Q := by linarith [hS.2.1, ht.2.2]

-- Project 11 · P.M97351 · lines 135–140, 170–183
def InBox {ι : Type} (q : ℕ) (cap : ι → ℕ) (J : ℝ) (Q : ℕ) (z : ι → ℤ) : Prop :=
  ∀ l, |(z l : ℝ)| ≤ (q : ℝ) ^ cap l * Real.exp (J / (Q : ℝ) ^ 12)

def SmallPoint {ι : Type} (q : ℕ) (cap : ι → ℕ) (J : ℝ) (Q : ℕ) (z : ι → ℤ) : Prop :=
  ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (J / (Q : ℝ) ^ 12)) ∧
    z = fun l => y l * (q : ℤ) ^ cap l

-- Project 11 · P.M92248 · lines 61–100
theorem clear_bounds (T : RuleSystem) (q₀ : Nat.Primes) (cap : T.ι → ℕ)
    {Q Q' : ℕ} {J : ℝ} (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (hJ : 0 < J) (hQ : 0 < Q) (hQ' : Q ^ 12 ≤ Q')
    (hcap : ∀ l, (T.τ l : ℝ) * J ≤ cap l * Real.log (q₀ : ℕ))
    (hy_data : AdmissibleData T Q' J q₀ y e) :
    (∀ v l, e v l ≤ cap l) ∧ (∀ v, InBox q₀ cap J Q (cleared q₀ cap y e v)) ∧
      cleared q₀ cap y e T.o = 0 ∧
      ∀ v ∈ T.small, SmallPoint q₀ cap J Q (cleared q₀ cap y e v) := by
  have hpow : 0 < (Q : ℝ) ^ 12 := by positivity
  set q : ℝ := ((q₀ : ℕ) : ℝ)
  set c : ℝ := Real.exp (J / (Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 q₀.2.one_lt
  have hq_pos : 0 < q := one_pos.trans hq
  have hQR : (Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have hQ'_pos : (0 : ℝ) < Q' := hpow.trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : integerLogHeight (y v l) - e v l * Real.log q ≤ J / Q' := by
      rw [le_div_iff₀ hQ'_pos]
      linarith [(hy_data.adm v l).2]
    have h2 : J / Q' ≤ J / (Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left hJ.le hpow hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (integerLogHeight (y v l)) := by
          rw [integerLogHeight, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + J / (Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq_pos]
  have he : ∀ v l, e v l ≤ cap l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * J := (hy_data.adm v l).1
    have h2 : (T.τ l : ℝ) * J ≤ cap l * Real.log q := hcap l
    have hk : 0 ≤ 1 / (T.k : ℝ) * J := mul_nonneg (by positivity) hJ.le
    have h3 : (e v l : ℝ) * Real.log q ≤ cap l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [cleared, hy_data.zero], fun v hs => ?_⟩
  · calc |((cleared q₀ cap y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (cap l - e v l) := by
          simp [cleared, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (cap l - e v l) := by gcongr; exact hy v l
      _ = q ^ cap l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := hy_data.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [cleared, h0]⟩

end Selection

end RationalAbcReading.Preliminary
