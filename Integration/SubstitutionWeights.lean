import P.M46214
import P.M81211
import P.M04901

/-!
# Controlling weights under the two Witt substitutions

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M41035.
The two conclusions are stated in P.M41697, lines 67–71. A polynomial of
weight at most γ acquires weight at most (e + 1)γ under the two-coordinate
substitution, or (r² + 1)γ under the three factorization relations.

A Witt vector has weight at most d through level m if its jth coefficient
belongs to filtration level d·p^j for every j ≤ m. The evaluation lemma
then turns a bound on each substituted variable into one on the polynomial.
-/

namespace RationalAbcReading.Original

open MvPolynomial

-- The coefficient condition and its arithmetic in Q.M32042 and Q.M31110.
open w548559 renaming w265716 → WittWeightLE
open w548559.w265716 renaming v712382 → changeWeight, v480196 → negWeight

-- Coordinates, filtrations and substitution from P.M36453, P.M28137 and P.M01690.
open w357961.w560388.w846893 renaming
  w317477 → wittVariables,
  w100584 → weightFiltration,
  w278581 → variableWeight,
  w158898 → constantDepth,
  w296434 → pairSubstitution
open w357961.w560388.w846893.w270500 renaming
  w994173 → filtration_mono,
  w435199 → weight_of_substitution
open w357961.w560388.w846893.w600693 renaming w724631 → weight_of_totalDegree

-- The relations in P.M41697 encode the three values a, b and a + b.
open w439130.w564828 renaming
  w937576 → PointIndex,
  v489398 → tripleEntry,
  v748800 → relationPoly,
  w601466 → wittRelation

-- Project 11 · P.M41035 · lines 9–30
-- Each of the r powers has degree at most r. The extra linear factor adds one.
private theorem relation_totalDegree (r : ℕ) (v : Fin 3) :
    (relationPoly r v).totalDegree ≤ r ^ 2 + 1 := by
  have hLinear : (tripleEntry r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [tripleEntry, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have hProduct : (∏ e : Fin r, (X (.inr (.inr (v, e))) : MvPolynomial (PointIndex r) ℤ) ^
      ((e : ℕ) + 1)).totalDegree
      ≤ r ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e : Fin r, ((X (.inr (.inr (v, e))) : MvPolynomial (PointIndex r) ℤ) ^
        ((e : ℕ) + 1)).totalDegree
        ≤ ∑ _e : Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r ^ 2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (hLinear.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega

-- Project 11 · P.M41035 · lines 32–74
section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

-- All depths equal m + 1. The weight multiplier p^((m + 1) − depth) is one.
private theorem variable_weight_one {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    WittWeightLE (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (wittVariables p (fun _ : ι => m + 1) K i) :=
  changeWeight (variableWeight (p := p) (K := K) (dep := fun _ : ι => m + 1)
      (n := m + 1) Finset.univ i m) (by simp)

-- Every coordinate is either a product, a variable or their difference.
private theorem pair_weight (v : Fin 3) (e : ℕ) (l : Fin 2) :
    WittWeightLE (weightFiltration p (constantDepth 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
        (pairSubstitution p K m v e l) := by
  set z := wittVariables p (constantDepth 3 (m + 1)) K
  have hMono := filtration_mono (p := p) (dep := constantDepth 3 (m + 1)) (K := K) (n := m + 1)
      (T := Finset.univ)
  -- Raising a variable to the power e costs e units. Multiplying by the last variable costs one.
  have hA : WittWeightLE (weightFiltration p (constantDepth 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2) :=
    changeWeight (((variable_weight_one p K m 1).pow e).mul (variable_weight_one p K m 2)) (by push_cast; ring)
  have hB : WittWeightLE (weightFiltration p (constantDepth 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 0) :=
    (variable_weight_one p K m 0).mono hMono (by omega)
  have hC : WittWeightLE (weightFiltration p (constantDepth 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add (negWeight hB)
  have hCoords : pairSubstitution p K m v e l = ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v,
      ![z 0, z 1 ^ e * z 2, z 0] v] l := rfl
  rw [hCoords]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB

-- Apply the total degree estimate with input weight one.
private theorem relation_weight (r : ℕ) (v : Fin 3) :
    WittWeightLE (weightFiltration p (fun _ : PointIndex r => m + 1) K (m + 1) Finset.univ) ((r ^ 2 + 1 : ℕ) : ℤ) m
      (wittRelation p K r m v) :=
  changeWeight (weight_of_totalDegree (filtration_mono) zero_le_one (variable_weight_one p K m)
      (relation_totalDegree r v))
    (by push_cast; ring)

end Prime

-- Project 11 · P.M41035 · lines 76–82
-- Use the appropriate coordinate bound for each evaluation map.
theorem substitution_weights : w403962.w233010.w854193.w141026 := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := weight_of_substitution (fun _ => le_rfl) (fun l => pair_weight p K m v e l) hP
    simpa using h
  · have h := weight_of_substitution (fun _ => le_rfl) (fun l => relation_weight p K m r l) hQ
    simpa using h

end RationalAbcReading.Original
