/- Reading edition
Derives depth, weight and rule count bounds for a rule system and verifies that rescaled
integer shifts satisfy the required size and divisibility conditions.
-/

import P.ExplicitBounds.P.PrimeFrameAndStageData
import P.ExplicitBounds.S.ScaleParameterInequalities
import P.ExplicitBounds.L.LiftedConstraintAtomCounts

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore ArithmeticCore.E
open ArithmeticCore.G (SignedDigitExpansion)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount one_le_atomCount)

def iteratedDerivPoly {ι V : Type} (q : ℕ) (weights5 : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) :
    ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (weights5 l - e v l)

private theorem length_le_sum_map_of_one_le {β : Type*} (f : β → ℕ) (l : List β) (hf : ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf

theorem rule_system_scale_bounds {A : ArithmeticModel} {d : DegreeTheory A} {T : ArithmeticCore.RuleSystem} {K : ScaleParameters d
    T.n}
    {s : CoordinateModels.InfiniteDepthScaling} {m : ℕ} (hyp : LatticeRealization.StandingAssumptions T s m) (hQ : K.Q = 100 * m ^ 3) :
    DepthWeightBounds K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q := by
  have hk := hyp.valid2.card
  have hm : 0 < m := hk.2.2.trans_le hyp.hkLeM2
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m * m) hm]
  have hQAux4 : T.k ≤ K.Q := hyp.hkLeM2.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.valid2.dep, hyp.hTauLeOne2, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (SignedDigitExpansion T.dep) ≤ Fintype.card T.ι * T.n :=
          LatticeRealization.card_signedDigitExpansion_le T.dep T.n fun l => (hyp.valid2.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans hyp.hkLeM2) (hk.2.1.trans hyp.hkLeM2)
      _ ≤ K.Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => atomCount (r.K T.o)).sum :=
          length_le_sum_map_of_one_le _ _ fun r _ => one_le_atomCount _
      _ ≤ T.k := hyp.valid2.size
      _ ≤ K.Q := hQAux4
  · have hPushforward := hyp.valid2.rule r hr
    have hK := hPushforward.2.1
    unfold Rule2.K at hK
    rw [LatticeExpression.everyAtom_supList] at hK
    have hc : (Constraint.c r.ω r.γ : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k :=
      ((LatticeExpression.everyAtom_atom _ _).1 hK.1).1
    have hS : (Constraint.t r.z r.T r.θ : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k :=
      (LatticeExpression.everyAtom_atom _ _).1 (by simpa only [Rule2.S] using hPushforward.1)
    simp only [Constraint.withinBounds] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hKey2 := hPushforward.2.2 f hf
    have ht : (Constraint.t T.o {f.ϖ} (f.g + r.θ) : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k :=
      ((LatticeRealization.rule_K_atomCount_and_piece_bounds T hyp.valid2 r hr).2 f hf).2
    simp only [Constraint.withinBounds] at ht
    have hQCast : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hQAux4
    refine ⟨hKey2.1, mul_nonneg hKey2.2 s.N_pos.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left hyp.hNLe7 hKey2.2
      _ ≤ K.Q := by linarith [hS.2.1, ht.2.2]

theorem rescaled_shift_bounds {A : ArithmeticModel} {d : DegreeTheory A} (T : ArithmeticCore.RuleSystem) {K : ScaleParameters d T.n}
    (a : PrimeFrame K T.dep T.τ) (Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (h : K.NumericalBounds3) (hQ' : K.Q ^ 12 ≤ Q') (hWitness : AdmissibleCoordinates T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.exponent2 l) ∧ (∀ v, a.IsBounded2 (iteratedDerivPoly a.q a.exponent2 y e v)) ∧
      iteratedDerivPoly a.q a.exponent2 y e T.o = 0 ∧
      ∀ v ∈ T.small, isSmallPrimeMultiple K a.q a.exponent2 (iteratedDerivPoly a.q a.exponent2 y e v) := by
  set q : ℝ := ((a.q : ℕ) : ℝ)
  set c : ℝ := Real.exp (K.J / (K.Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have hqPos2 : 0 < q := one_pos.trans hq
  have hQR : (K.Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have hQPrimePos : (0 : ℝ) < Q' := (h.q_pow_pos 12).trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : ArithmeticCore.integerLogHeight (y v l) - e v l * Real.log q ≤ K.J / Q' := by
      rw [le_div_iff₀ hQPrimePos]
      linarith [(hWitness.adm v l).2]
    have h2 : K.J / Q' ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left h.j_pos.le (h.q_pow_pos 12) hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (ArithmeticCore.integerLogHeight (y v l)) := by
          rw [ArithmeticCore.integerLogHeight, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hqPos2]
  have he : ∀ v l, e v l ≤ a.exponent2 l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * K.J := (hWitness.adm v l).1
    have h2 : (T.τ l : ℝ) * K.J ≤ a.exponent2 l * Real.log q := (a.tauBound l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) h.j_pos.le
    have h3 : (e v l : ℝ) * Real.log q ≤ a.exponent2 l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [iteratedDerivPoly, hWitness.zero], fun v hs => ?_⟩
  · calc |((iteratedDerivPoly a.q a.exponent2 y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (a.exponent2 l - e v l) := by
          simp [iteratedDerivPoly, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (a.exponent2 l - e v l) := by gcongr; exact hy v l
      _ = q ^ a.exponent2 l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := hWitness.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [iteratedDerivPoly, h0]⟩

end ArithBounds.InfiniteDepthScaling
