/- Reading edition
Shows that pole-order lower bounds multiply over finite products and powers, and uses this
to bound the degree of trace polynomials of powers of weighted functions.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open ValuedFunctionFields

namespace PowerTraceDegree

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (y : Place5 k K)

theorem upper_tail_prod (hM : OrderMul) {ι : Type} (t : Finset ι) (n : ℤ) (f : ι → K)
    (h : ∀ j ∈ t, y.OrderAtLeast3 n (f j)) : y.OrderAtLeast3 (t.card * n) (∏ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Or.inr (by simp [y.order_one13 hM])
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := y.bounded_mul67 hM (h j (Finset.mem_insert_self j t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact y.bounded_mono232 (le_of_eq (by push_cast; ring)) this

theorem order_ge_pow (hM : OrderMul) {n : ℤ} {a : K} (ha : y.OrderAtLeast3 n a) (m : ℕ) : y.OrderAtLeast3 (m * n) (a ^ m) := by
  have := upper_tail_prod y hM (Finset.range m) n (fun _ => a) (fun _ _ => ha)
  simpa using this

end PowerTraceDegree

open PowerTraceDegree in
theorem power_trace_degree_proof : PowerTraceDegreeStep := by
  intro hc hO hT k K _ _ _ _ X s b hb w φ hφ i
  have hM := hc.existence3
  have hA := hc.dualSpan
  have hC := hc.valZero
  obtain ⟨-, -, -, -, hy⟩ := hO k K X s b hb
  have hφ' : ∀ y : Place5 k K, y.OrderAtLeast3 (-((w : ℤ) * X.K y)) φ := by
    intro y
    have := ((hc.spaceMono k K _ φ).1 hφ) y
    simpa using this
  have hfin : ∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 0 (φ * exists_conjugating X b ^ w) := by
    intro y hx
    have h1 := hc.valMul k K y X.x hx
    obtain ⟨-, -, hK, hnb, -⟩ := (hy y).2 (y.val X.x) h1
    have hz : ∀ j, y.OrderAtLeast3 0 (X.x - algebraMap k K (b j)) := fun j => y.bounded_sub8 hM hA hx (y.ordGe_zero_algebraMap hC _)
    have hUpperTail10 : y.OrderAtLeast3 (X.K y) (exists_conjugating X b) := by
      by_cases hr : y.val X.x ∈ Set.range b
      · obtain ⟨i₀, hi₀⟩ := hr
        unfold exists_conjugating
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h2 := y.bounded_mul67 hM (n := y.order3 (X.x - algebraMap k K (b i₀))) (Or.inr le_rfl)
          (upper_tail_prod y hM (Finset.univ.erase i₀) 0 _ fun j _ => hz j)
        refine y.bounded_mono232 ?_ h2
        rw [hK, hi₀]
        omega
      · rw [hnb hr]
        have := upper_tail_prod y hM Finset.univ 0 _ fun j _ => hz j
        simpa [exists_conjugating] using this
    have := y.bounded_mul67 hM (hφ' y) (order_ge_pow y hM hUpperTail10 w)
    exact y.bounded_mono232 (le_of_eq (by ring)) this
  have hinf : ∀ y : Place5 k K, ¬y.OrderAtLeast3 0 X.x →
      y.OrderAtLeast3 (2 * w - w * s) (φ * exists_conjugating X b ^ w) ∧ y.order3 X.x = -1 := by
    intro y hx
    obtain ⟨hK, ho⟩ := (hy y).1 hx
    have hUpperTail10 : y.OrderAtLeast3 (s * (-1)) (exists_conjugating X b) := by
      have := upper_tail_prod y hM Finset.univ (-1) (fun j => X.x - algebraMap k K (b j))
        fun j _ => Or.inr (le_of_eq (ho (b j)).symm)
      simpa [exists_conjugating] using this
    have hPhiY := hφ' y
    rw [hK] at hPhiY
    refine ⟨y.bounded_mono232 (le_of_eq (by ring)) (y.bounded_mul67 hM hPhiY (order_ge_pow y hM hUpperTail10 w)), ?_⟩
    simpa using ho 0
  obtain ⟨hTMem, hTBound⟩ := hT k K X ((φ * exists_conjugating X b ^ w) ^ i) fun y hx => by
    simpa using order_ge_pow y hM (hfin y hx) i
  refine ⟨hTMem, hTBound _ fun y hx => ?_⟩
  obtain ⟨hIndep, hInfBound⟩ := hinf y hx
  refine y.bounded_mono232 (le_of_eq ?_) (order_ge_pow y hM hIndep i)
  rw [hInfBound]
  push_cast [Nat.cast_sub hb.two]
  ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
