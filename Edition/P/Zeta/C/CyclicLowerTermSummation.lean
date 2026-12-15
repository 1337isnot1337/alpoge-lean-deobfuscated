/- Reading edition
Shows that summing over a cyclic shift of node indices equals summing over all nodes, and
uses this to compute the total of the cyclic lower terms in closed form.
-/

module

public import P.Zeta.C.CyclicWeightLogEstimates

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.LogBound

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem sum_cyclicShift_reindex (M : ℕ) (f : ℕ → Fin k → ℝ) :
    ∑ c : Fin k, ∑ n : Fin M, f n (F.cyclicNodeIndex c n) = ∑ w, ∑ n : Fin M, f n w :=
  calc ∑ c : Fin k, ∑ n : Fin M, f n (F.cyclicNodeIndex c n) = ∑ n : Fin M, ∑ c : Fin k, f n (F.cyclicNodeIndex c n) :=
        Finset.sum_comm
    _ = ∑ n : Fin M, ∑ w, f n w := Finset.sum_congr rfl fun n _ => sum_cyclicShift_eq_sum F (fun w => f n w) n
    _ = ∑ w, ∑ n : Fin M, f n w := Finset.sum_comm

theorem sum_cyclicLowerTerm_eq (a : ℕ) :
    ∑ w, ∑ n : Fin (k * (2 * F.radius8)), cyclicLowerTerm F a n w =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.radius8)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n)) +
        (∑ w, F.localNodeWeight w) * (∑ n : Fin (k * (2 * F.radius8)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n)) -
        ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n := by
  have e : ∑ w, ∑ n : Fin (k * (2 * F.radius8)), cyclicLowerTerm F a n w =
      ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.radius8)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) * Real.log a +
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.radius8)),
          (((n : ℕ) : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n) * F.localNodeWeight w -
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.radius8)), ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            F.nodeContribution v n := by
    simp only [cyclicLowerTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.radius8)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) * Real.log a =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.radius8)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.radius8)),
      (((n : ℕ) : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n) * F.localNodeWeight w =
      (∑ w, F.localNodeWeight w) * ∑ n : Fin (k * (2 * F.radius8)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun n _ => by ring
  have h3 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.radius8)), ∑ v ∈ Finset.univ.erase w,
      (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        F.nodeContribution v n =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n := by
    calc _ = ∑ w : Fin k, ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n :=
          Finset.sum_congr rfl fun w _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin k, ∑ w ∈ Finset.univ.erase v,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n :=
          Finset.sum_comm' fun w v => by simp [Finset.mem_erase, ne_comm]
      _ = _ := Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  rw [e, h1, h2, h3]

end ZetaTheory.Probabilistic.LogBound
