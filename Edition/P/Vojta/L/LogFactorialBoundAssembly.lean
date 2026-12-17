/- Reading edition
Proves the evaluation volume reduction from the stated inputs. It uses computability of
the log factorial function and a positive smallness constant, then bounds determinant
values at infinite and finite places and sums the resulting estimates. The name
`total_layout_size_le` is a sum, not an inequality.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame
open Module ValuedFunctionFields NumberField Coordinates4
open scoped Classical

theorem log_factorial_bound_holds : EvaluationVolumeReduction := by
  intro P L hD ⟨c₁, hc1Pos, hc⟩
  have t1 : ShiftChainCondition fun n : ℕ => Real.log n.factorial := .log_natCast (by fun_prop)
  refine ⟨fun p => Real.log p.2.2.factorial + p.2.2 * c₁ (p.1, p.2.1) +
    p.2.2 * (p.1 ^ 2 * p.2.1 + 1 : ℕ) * Real.log p.1.factorial,
    ((t1.comp (by fun_prop)).real_add (by fun_prop)).real_add (.real_mul (by fun_prop) (t1.comp (by fun_prop))),
    fun N₀ m N hm => ⟨_, rfl, ?_⟩⟩
  obtain ⟨A, eA, -, hA⟩ := hc N₀ m hm
  obtain ⟨k, hk⟩ : ∃ k, k = N₀ ^ 2 * m + 1 := ⟨_, rfl⟩
  dsimp only
  rw [← eA, ← hk]
  clear eA hc
  intro F K _ _ _ _ _ _ n C E _ _ _ E' _ _ _ T X Y s b f γ γ' hT hE hP hf hN
  obtain ⟨D⟩ := P.below E E' T hE
  obtain ⟨p1, -, -, -, p2⟩ := P.plain E'
  obtain ⟨factorialWitness, hWitnessSpec⟩ := p2 _ N₀.factorial_ne_zero
  obtain ⟨l, l1, hlEq⟩ := p1 T (fun v => Real.log (D.inf v (γ (D.inf v)).det) - (Real.log N.factorial + N * A))
    fun v => D.t v * Real.log (D.fin v (γ' (D.fin v)).det) + N * k * Real.log (v N₀.factorial)
  have hSupportFinite : (Function.support fun v : FinitePlace E => Real.log (v (γ' v).det)).Finite :=
    hN.unit.subset fun v hWitness h => hWitness (by simp [h])
  have f1 : (Function.support fun v => D.t v * Real.log (D.fin v (γ' (D.fin v)).det)).Finite :=
    (hSupportFinite.preimage' fun w _ => D.fibre w).subset fun v hWitness => right_ne_zero_of_mul hWitness
  have f2 : (Function.support fun v : FinitePlace E' => N * k * Real.log (v N₀.factorial)).Finite :=
    factorialWitness.subset fun v hWitness => right_ne_zero_of_mul hWitness
  obtain ⟨-, -, y⟩ := (L.form K X).2.2 Y
  obtain ⟨hy1, y2, -⟩ := y m
  have mem : ∀ a : Fin N → Qbar, ∑ j, a j • f j ∈ X.R m 0 := fun a => sum_mem fun j _ => Submodule.smul_mem _ _ (hf j)
  have eq : ∀ a : Fin N → Qbar, ∑ j, a j • (f j * Y.D X.x ^ m) = (∑ j, a j • f j) * Y.D X.x ^ m := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  have det := fun v (M : Matrix (Fin N) (Fin N) E) B hB => hD K Y s b hP.branch v m N (fun j => f j * Y.D X.x ^ m)
    ((algebraMap E Qbar).mapMatrix M) B hm hB fun j => (hy1 _).1 (hf j)
  simp only [eq, ← RingHom.map_det] at det
  refine ⟨l, ?_, ?_, ?_⟩
  · simp only [hlEq]
    exact (f1.union f2).subset (Function.support_add _ _)
  · rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩) Q hQ
    · obtain ⟨σ, hσ⟩ := hT.inf v
      obtain ⟨n1, hApproxE⟩ := hN.inf (D.inf v)
      have := (det (T.inf v) (γ (D.inf v)) _ (Real.exp_pos A).le (fun i Q hQ ρ hρ h => by
        rw [hσ]
        exact hA F K n C X Y s b σ hP _ (mem _) (hApproxE i σ fun a => by rw [← hσ, D.inf_eq]) Q hQ ρ hρ
          fun j => hσ _ ▸ h j) Q hQ).1
      rw [l1, Real.exp_sub, Real.exp_add, Real.exp_log (InfinitePlace.pos_iff.2 n1), Real.exp_log (by positivity),
        Real.exp_nat_mul, div_mul_eq_mul_div, div_le_one (by positivity), ← D.inf_eq]
      exact this
    · obtain ⟨n1, hApproxE⟩ := hN.fin (D.fin v)
      obtain ⟨v', r1, r2⟩ := P.root E (T.fin v) (D.fin v) ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.finPow v⟩
      have c : T.fin v N₀.factorial = v N₀.factorial := by simpa using T.finPow v N₀.factorial
      have c0 : 0 < v N₀.factorial := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
      have := (det (T.fin v) (γ' (D.fin v)) (1 / v N₀.factorial ^ k) (by positivity) (fun i Q hQ ρ hρ h => by
        rw [le_div_iff₀' (by positivity), ← c, hk]
        exact L.fin K Y s b hP.branch _ N₀ m (hT.fin v) (le_of_add_le_left hP.le) _ ((hy1 _).1 (mem _))
          (fun V hV => y2 _ _ (hApproxE i v' V r1 fun a => (hV a).trans (r2 a).symm)) Q hQ ρ hρ h) Q hQ).2 (hT.fin v)
      rw [hlEq, Real.exp_add, mul_comm (D.t v), Real.exp_mul, Real.exp_log (FinitePlace.pos_iff.2 n1), mul_assoc (N : ℝ),
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log c0, ← D.finPow, mul_right_comm, ← le_div_iff₀ (by positivity),
        ← one_div_pow]
      exact this
  · have d0 : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
    have s0 : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
    have s1 := D.sumMultFormula fun v => Real.log (v (γ v).det)
    have s2 := D.finsum_fibre_eq_finrank_mul _ hSupportFinite
    simp only [Ext.total_layout_size_le, l1, hlEq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, s0]
    rw [finsum_add_distrib f1 f2, ← mul_finsum, hWitnessSpec, TangentFrame.determinantNorm, ← mul_div_assoc, mul_add, ← s1, ← s2, ← mul_add,
      mul_div_cancel_left₀ _ d0.ne']
    exact le_of_eq (by ring)

end ArithmeticCore.Vojta
